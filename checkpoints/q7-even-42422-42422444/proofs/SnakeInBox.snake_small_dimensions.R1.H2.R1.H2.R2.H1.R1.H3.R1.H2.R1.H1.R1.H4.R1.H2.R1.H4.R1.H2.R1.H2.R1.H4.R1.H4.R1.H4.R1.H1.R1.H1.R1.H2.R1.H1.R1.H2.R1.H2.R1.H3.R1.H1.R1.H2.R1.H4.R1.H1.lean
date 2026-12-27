import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s40410 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473755) (lf 7453250294686092181516) (lf 90117)) (node (lf 1008911880453079196) (lf 1117009264881107028) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 58829979639883) (lf 981879284283686956) (lf 58829979639883) (lf 58829979639883)) (node (lf 1108016365787996386) (lf 138004682154094) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 1663115) (lf 9059893259) (lf 127553281507348) (lf 1663115)) (node (lf 11068316686594672508940) (lf 94565113888792) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 16040845519) (lf 9150620988537844842550) (lf 16040845519) (lf 16040845519)) (node (lf 1657386792662171696) (lf 1130517866014703642) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10403094675) (lf 864785690750451719) (lf 936849887898239002) (lf 10403094675)) (node (lf 1515699) (lf 7379472334386467536924) (lf 1515699) (lf 1515699)) (node (lf 2040021) (lf 918839884214009920) (lf 2040021) (lf 2040021)) (node (lf 17249018081) (lf 666609712007053320) (lf 17249018081) (lf 17249018081))) (node (node (lf 51129237069837) (lf 9329049658) (lf 101166881488944) (lf 51129237069837)) (node (lf 1153027619828400288) (lf 8412724189696705167388) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1843297) (lf 1008918474234003532) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 111063023042568) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335429) (lf 3424613) (lf 127552744636428) (lf 1335429)) (node (lf 15235080355) (lf 123154631311456) (lf 15235080355) (lf 15235080355)) (node (lf 51132727140427) (lf 900819985864540214) (lf 51132727140427) (lf 51132727140427)) (node (lf 59930565173291) (lf 138002668584968) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 7527046280383705464964) (lf 9060171800) (lf 7231871356900223533078) (lf 7527046280383705464964)) (node (lf 1062946280693907596) (lf 123151745237016) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 101553901350691461298487312) (lf 1008916274136809530) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2056403) (lf 138001058676774) (lf 2056403) (lf 2056403))) (node (node (lf 10182981044251920580612) (lf 1116987273641295883) (lf 1044931881311010848) (lf 10182981044251920580612)) (node (lf 135802102669463) (lf 819740901202378780) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765570287955625000986) (lf 8486511185782886891584) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3211529) (lf 792714901499052040) (lf 3211529) (lf 3211529))) (node (node (lf 121506840682637) (lf 105562176831552) (lf 999906881764573252) (lf 121506840682637)) (node (lf 55531042021443) (lf 8043600165833586163756) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101305041) (lf 1008922871877861460) (lf 15101305041) (lf 15101305041)) (node (lf 3359035) (lf 127556905418760) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630585349) (lf 3309935) (lf 5903651739295679725588) (lf 4630585349)) (node (lf 6912598055) (lf 126452897808486) (lf 6912598055) (lf 6912598055)) (node (lf 130305886871749) (lf 8486367065097252634678) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315693645) (lf 1130485979774369812) (lf 7315693645) (lf 7315693645))) (node (node (lf 1302663) (lf 136348502523928) (lf 882787995034877974) (lf 1302663)) (node (lf 16040452267) (lf 1035937872303685656) (lf 16040452267) (lf 16040452267)) (node (lf 14698586323) (lf 1117009263874179130) (lf 14698586323) (lf 14698586323)) (node (lf 16712130791) (lf 1130534359763107882) (lf 16712130791) (lf 16712130791))) (node (node (lf 10256632915856606773254) (lf 1008906381418037302) (lf 828755801064947750) (lf 10256632915856606773254)) (node (lf 3959840811) (lf 8043645193033766928412) (lf 3959840811) (lf 3959840811)) (node (lf 6241869901) (lf 8265096218100487585864) (lf 6241869901) (lf 6241869901)) (node (lf 3178773) (lf 127553415331848) (lf 3178773) (lf 3178773))) (node (node (lf 6375596055) (lf 1026930675532202056) (lf 7674755369545411149892) (lf 6375596055)) (node (lf 125908377247941) (lf 1116987273641410604) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181459491) (lf 1026940569324912730) (lf 7181459491) (lf 7181459491)) (node (lf 3227973) (lf 7674512144379207122956) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1368199) (lf 3506553) (lf 7674593213570546450452) (lf 1368199)) (node (lf 162730942447624) (lf 954848888546885656) (lf 162730942447624) (lf 162730942447624)) (node (lf 1695823) (lf 954863184077553718) (lf 1695823) (lf 1695823)) (node (lf 7449960551) (lf 1130500273559961622) (lf 7449960551) (lf 7449960551))) (node (node (lf 5436088337) (lf 1008892087766876188) (lf 720660607472500762) (lf 5436088337)) (node (lf 106114751783085) (lf 1117012562409111576) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916741) (lf 126451354222650) (lf 14295916741) (lf 14295916741)) (node (lf 2056411) (lf 138001863196740) (lf 2056411) (lf 2056411))) (node (node (lf 50031738707987) (lf 112159514787898) (lf 936839987327451174) (lf 50031738707987)) (node (lf 450607) (lf 8486421093999130017820) (lf 450607) (lf 450607)) (node (lf 14832803997) (lf 1117002666804641864) (lf 14832803997) (lf 14832803997)) (node (lf 3244315) (lf 91264163037192) (lf 3244315) (lf 3244315))) (node (node (lf 53328528744465) (lf 1035940071326973963) (lf 53328528744465) (lf 53328528744465)) (node (lf 1646665) (lf 8265060173910305767468) (lf 1646665) (lf 1646665)) (node (lf 130307766132933) (lf 125351842627684) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375437) (lf 7453178237092054122508) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 155655) (lf 3277151) (lf 828759097855049740) (lf 155655)) (node (lf 1335331) (lf 1035947767908483083) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385855918090) (lf 1008900881645305900) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1108016365720846502) (lf 82471224000520) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 42334217805837) (lf 109960223064075) (lf 5903651740395191353366) (lf 42334217805837)) (node (lf 11068532865973856059404) (lf 864791188308672536) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 53331750412361) (lf 900825483422728250) (lf 53331750412361) (lf 53331750412361)) (node (lf 958563) (lf 1130494776672829472) (lf 958563) (lf 958563))) (node (node (lf 12013723795) (lf 900814492802809900) (lf 1044942876024799258) (lf 12013723795)) (node (lf 12349489300) (lf 8264916049926136627228) (lf 12349489300) (lf 12349489300)) (node (lf 15101239497) (lf 8265096213702441074752) (lf 15101239497) (lf 15101239497)) (node (lf 3162371) (lf 765688905285599240) (lf 3162371) (lf 3162371))) (node (node (lf 51129505521677) (lf 136348770959418) (lf 882802288686039088) (lf 51129505521677)) (node (lf 5570601027) (lf 9150593952646429409308) (lf 5570601027) (lf 5570601027)) (node (lf 1585320401457348688) (lf 9150611993433217990732) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522857) (lf 130854232637448) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1335431) (lf 3359079) (lf 1044949472155140108) (lf 1335431)) (node (lf 15369347235) (lf 1117015860944044043) (lf 15369347235) (lf 15369347235)) (node (lf 51132727140421) (lf 1008906378532044854) (lf 51132727140421) (lf 51132727140421)) (node (lf 13355938164705535475786) (lf 1130484879725854732) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 385041) (lf 109960223064088) (lf 1044926383081701398) (lf 385041)) (node (lf 401455) (lf 7516667928) (lf 401455) (lf 401455)) (node (lf 123709085556881) (lf 1117002666804314170) (lf 123709085556881) (lf 123709085556881)) (node (lf 1728691) (lf 1130517866820010022) (lf 1728691) (lf 1728691))) (node (node (lf 14295408787) (lf 100064886734902) (lf 127555698163744) (lf 14295408787)) (node (lf 1107986675685277846) (lf 900805692213379100) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 122610379350171) (lf 1026926275271098432) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178765) (lf 936830091722391560) (lf 3178765) (lf 3178765))) (node (node (lf 990879889489084556) (lf 105560632983563) (lf 114361557975110) (lf 990879889489084556)) (node (lf 55531042086981) (lf 819749697295401004) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101206689) (lf 1026937270790029396) (lf 15101206689) (lf 15101206689)) (node (lf 3244351) (lf 127558247759880) (lf 3244351) (lf 3244351)))) (node (node (node (lf 10000375941) (lf 3457393) (lf 693635711173345300) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 1117019159478976523) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306155323589) (lf 7527172402059630149686) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676909) (lf 1130496974890811412) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695903) (lf 819740903416971292) (lf 1044942875756363798) (lf 1695903)) (node (lf 4362477615) (lf 1008918473160097816) (lf 4362477615) (lf 4362477615)) (node (lf 1728707) (lf 119853881704506) (lf 1728707) (lf 1728707)) (node (lf 16577781943) (lf 1130514568956166192) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619768341) (lf 100064618692662) (lf 1044931881713664038) (lf 18143619768341)) (node (lf 4094124077) (lf 864776897476165660) (lf 4094124077) (lf 4094124077)) (node (lf 6510321693) (lf 981894677043822664) (lf 6510321693) (lf 6510321693)) (node (lf 3326229) (lf 84667093172232) (lf 3326229) (lf 3326229))) (node (node (lf 14966595743) (lf 109960491778120) (lf 1044957172494745668) (lf 14966595743)) (node (lf 7822338331541218279556) (lf 8043645201829859950636) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007363) (lf 119854284488794) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 5682272791614206427148) (lf 3211591) (lf 3211591)))) (node (node (node (lf 40133852274697) (lf 3375485) (lf 7674638249566820237332) (lf 40133852274697)) (node (lf 90067113590792198824411146) (lf 1035913683047514136) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 981884781439172662) (lf 7449747535) (lf 7449747535)) (node (lf 7449927759) (lf 1130517865746268182) (lf 7449927759) (lf 7449927759))) (node (node (lf 14026940557) (lf 1035913683047514123) (lf 1044926383350136858) (lf 14026940557)) (node (lf 97318457409680) (lf 1117015860944044056) (lf 97318457409680) (lf 97318457409680)) (node (lf 14832803989) (lf 136347495825466) (lf 14832803989) (lf 14832803989)) (node (lf 1711431637323710524) (lf 138002265882694) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 85232590957989897410068490) (lf 119855827861562) (lf 1071984265803972646) (lf 85232590957989897410068490)) (node (lf 4362575921) (lf 8043735265026314502172) (lf 4362575921) (lf 4362575921)) (node (lf 53332690034767) (lf 8486457149184428113996) (lf 53332690034767) (lf 53332690034767)) (node (lf 3440925) (lf 93463186325512) (lf 3440925) (lf 3440925))) (node (node (lf 87046201075363972919820304) (lf 981901276059746388) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 44535120437257) (lf 9150503889449974857772) (lf 44535120437257) (lf 44535120437257)) (node (lf 1062977070778040516) (lf 1117019159479009382) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3178833) (lf 6272613637970259607564) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548875) (lf 3408225) (lf 882806691430170636) (lf 548875)) (node (lf 3422904355) (lf 1117012562409111563) (lf 3422904355) (lf 3422904355)) (node (lf 120410282221763) (lf 1026915280557473836) (lf 120410282221763) (lf 120410282221763)) (node (lf 136904835899593) (lf 137999849668616) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 95118293082253) (lf 85770966892568) (lf 6125039690877872898070) (lf 95118293082253)) (node (lf 130304007577771) (lf 100062672109592) (lf 130304007577771) (lf 130304007577771)) (node (lf 62127843418185) (lf 1008911876090232890) (lf 62127843418185) (lf 62127843418185)) (node (lf 811059) (lf 1130511269347491872) (lf 811059) (lf 811059))) (node (node (lf 7748434236364146507923) (lf 1008900883591462956) (lf 747685503771656224) (lf 7748434236364146507923)) (node (lf 3691307031) (lf 774704905331245084) (lf 3691307031) (lf 3691307031)) (node (lf 136354475966664) (lf 954868681635692608) (lf 136354475966664) (lf 136354475966664)) (node (lf 3252619) (lf 909804095508938760) (lf 3252619) (lf 3252619))) (node (node (lf 85837127663780156267462668) (lf 918839882200645643) (lf 127555160555568) (lf 85837127663780156267462668)) (node (lf 13624713411) (lf 1035913683316555804) (lf 13624713411) (lf 13624713411)) (node (lf 15101321437) (lf 1117004865827897420) (lf 15101321437) (lf 15101321437)) (node (lf 3309867) (lf 999906875724562440) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597579) (lf 3359083) (lf 6272568606372032331796) (lf 1597579)) (node (lf 15369347205) (lf 125353654567012) (lf 15369347205) (lf 15369347205)) (node (lf 100344827939109294114947140) (lf 100063074795574) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 1130496974353940492) (lf 1941613) (lf 1941613))) (node (node (lf 1187979) (lf 123154362794008) (lf 792716002487304214) (lf 1187979)) (node (lf 7449468971) (lf 1008911876090232856) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322190992) (lf 112157300195386) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958549) (lf 1130500274902138922) (lf 958549) (lf 958549))) (node (node (lf 14295408773) (lf 900819990360948790) (lf 1044942876427452448) (lf 14295408773)) (node (lf 12953526455) (lf 1026906483658801180) (lf 12953526455) (lf 12953526455)) (node (lf 120410684874907) (lf 105560633327680) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293453) (lf 720658405899026440) (lf 3293453) (lf 3293453))) (node (node (lf 2214846491) (lf 918844284475113544) (lf 936859785516154954) (lf 2214846491)) (node (lf 97926681115941660810297348) (lf 918828887084318764) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859683) (lf 116555749605460) (lf 1859683) (lf 1859683)) (node (lf 3408193) (lf 5903624713299868942348) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221666949) (lf 3359091) (lf 828750302298767380) (lf 13221666949)) (node (lf 819750800901554310) (lf 136347495776267) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793800333) (lf 7822338321638029361206) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856929895) (lf 1130514567077117972) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1140957193) (lf 864776894657298443) (lf 1044946174291296278) (lf 1140957193)) (node (lf 3288702993) (lf 1117004865827602456) (lf 3288702993) (lf 3288702993)) (node (lf 1744981) (lf 1035951066443415610) (lf 1744981) (lf 1744981)) (node (lf 206716307161204) (lf 127555160940592) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1261025489527685140) (lf 100064887177270) (lf 909828290939273254) (lf 1261025489527685140)) (node (lf 4094009373) (lf 8265042150715703230492) (lf 4094009373) (lf 4094009373)) (node (lf 15101305051) (lf 1026930673317609544) (lf 15101305051) (lf 15101305051)) (node (lf 3277079) (lf 882793492458504200) (lf 3277079) (lf 3277079))) (node (node (lf 1318945) (lf 1117002668079775816) (lf 127556905418822) (lf 1318945)) (node (lf 8412670172896167501956) (lf 864785693569187884) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13134604257418382426180) (lf 1026943867859796064) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3342663) (lf 7453160222693544607756) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1138699) (lf 3473789) (lf 127555698065428) (lf 1138699)) (node (lf 783720904639398026) (lf 819749693805658136) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989319) (lf 8486511180285328752694) (lf 6375989319) (lf 6375989319)) (node (lf 16040902830) (lf 1130494776270176282) (lf 16040902830) (lf 16040902830))) (node (node (lf 1204243) (lf 85771236016156) (lf 8191120065332397817882) (lf 1204243)) (node (lf 3959873587) (lf 1117018059967332376) (lf 3959873587) (lf 3959873587)) (node (lf 1827027) (lf 8486403099391829803072) (lf 1827027) (lf 1827027)) (node (lf 2105581) (lf 1130517869235929162) (lf 2105581) (lf 2105581))) (node (node (lf 8043492070650799079562) (lf 125353654517818) (lf 909828291207708714) (lf 8043492070650799079562)) (node (lf 106115288670369) (lf 954848890023739420) (lf 106115288670369) (lf 106115288670369)) (node (lf 6376087631) (lf 8265123241897275113548) (lf 6376087631) (lf 6376087631)) (node (lf 3178785) (lf 882802288551657480) (lf 3178785) (lf 3178785))) (node (node (lf 123705863954589) (lf 1008922871206674443) (lf 123705863954589) (lf 123705863954589)) (node (lf 14027399365) (lf 8486457131592242069548) (lf 14027399365) (lf 14027399365)) (node (lf 61029808136231) (lf 137998105485324) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391829) (lf 7453205258689818394636) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 127555697999884) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 1035951066443415563) (lf 1466531) (lf 1466531)) (node (lf 981896882577490058) (lf 9150620983040286703660) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136355080093896) (lf 138001863180296) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 112711552835717) (lf 100064618266648) (lf 720658408449245206) (lf 112711552835717)) (node (lf 11879686285) (lf 109955995090968) (lf 11879686285) (lf 11879686285)) (node (lf 53331750363153) (lf 105560632983610) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023651) (lf 1130525562998865952) (lf 2023651) (lf 2023651))) (node (node (lf 46731190542357) (lf 94567328989228) (lf 6494019613846566944800) (lf 46731190542357)) (node (lf 101717107957927) (lf 7379517370382741323804) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909905995) (lf 981890278997311552) (lf 52232909905995) (lf 52232909905995)) (node (lf 3350935) (lf 675621309442588680) (lf 3350935) (lf 3350935))) (node (node (lf 121506840682651) (lf 1026926274868150279) (lf 1071984266475061296) (lf 121506840682651)) (node (lf 15235375299) (lf 819749694074175532) (lf 15235375299) (lf 15235375299)) (node (lf 17248821471) (lf 981901274516242516) (lf 17248821471) (lf 17248821471)) (node (lf 3506477) (lf 122052099489800) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7158066364012550996100) (lf 3506539) (lf 675621312663830548) (lf 7158066364012550996100)) (node (lf 3154436131) (lf 1117018059967332363) (lf 3154436131) (lf 3154436131)) (node (lf 121510062301387) (lf 7822284278442500816950) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315742765) (lf 1130514566540247052) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695889) (lf 126450682494987) (lf 882806692101259286) (lf 1695889)) (node (lf 11879702699) (lf 1116998268757737496) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 1008922871206674490) (lf 6107603027) (lf 6107603027)) (node (lf 8121147447) (lf 1130514568553513002) (lf 8121147447) (lf 8121147447))) (node (node (lf 30238650343447) (lf 954863185889493046) (lf 1044946174962384928) (lf 30238650343447)) (node (lf 136352328261814) (lf 1116978477548388380) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224362949183415074970) (lf 8412634141893413404744) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244303) (lf 882787994900283400) (lf 3244303) (lf 3244303))) (node (node (lf 2080595991) (lf 981894679258415176) (lf 1071971072872398928) (lf 2080595991)) (node (lf 125907840311491) (lf 1026915279751823404) (lf 125907840311491) (lf 125907840311491)) (node (lf 6778806307) (lf 1008926170412744794) (lf 6778806307) (lf 6778806307)) (node (lf 3522881) (lf 828743704692031500) (lf 3522881) (lf 3522881)))) (node (node (node (lf 188423) (lf 3408249) (lf 1044923084412551188) (lf 188423)) (node (lf 8486322024707295297670) (lf 136348770959472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707800064226900869260) (lf 8043735279319965663286) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211047) (lf 1130488178931875862) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214731785) (lf 954848891969896476) (lf 6125039693076896153626) (lf 2214731785)) (node (lf 7583834161) (lf 1117009263874179096) (lf 7583834161) (lf 7583834161)) (node (lf 12544308438262509879316) (lf 125351439925306) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17249018089) (lf 138002669437008) (lf 17249018089) (lf 17249018089))) (node (node (lf 50029859676187) (lf 105562176487482) (lf 1071957877524906022) (lf 50029859676187)) (node (lf 532535) (lf 7822338307344378200092) (lf 532535) (lf 532535)) (node (lf 15101305045) (lf 1035937872975020104) (lf 15101305045) (lf 15101305045)) (node (lf 3490073) (lf 127554086502408) (lf 3490073) (lf 3490073))) (node (node (lf 35736342732825) (lf 1008918476045942860) (lf 8191291228506517274698) (lf 35736342732825)) (node (lf 98531217785703672605851654) (lf 900814490588217388) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307766132963) (lf 123152819372128) (lf 130307766132963) (lf 130307766132963)) (node (lf 3162443) (lf 6272586616372495335436) (lf 3162443) (lf 3162443)))) (node (node (node (lf 614411) (lf 3383707) (lf 8191237155624174780436) (lf 614411)) (node (lf 1417261) (lf 981879282806915096) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 1026920777712959542) (lf 14966989007) (lf 14966989007)) (node (lf 131407076245678) (lf 138001058578458) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5570224147) (lf 819749699509993516) (lf 792718201510559770) (lf 5570224147)) (node (lf 1466531) (lf 136347495825432) (lf 1466531) (lf 1466531)) (node (lf 2023575) (lf 7822338327135587500096) (lf 2023575) (lf 2023575)) (node (lf 974959) (lf 138004280246352) (lf 974959) (lf 974959))) (node (node (lf 1286173) (lf 9060565050) (lf 1044942877098541098) (lf 1286173)) (node (lf 106115221553312) (lf 8412697168098940895260) (lf 106115221553312) (lf 106115221553312)) (node (lf 15101321375) (lf 9150566957436944203852) (lf 15101321375) (lf 15101321375)) (node (lf 3326241) (lf 127555160375304) (lf 3326241) (lf 3326241))) (node (node (lf 123708011454621) (lf 1035944469373550603) (lf 123708011454621) (lf 123708011454621)) (node (lf 127557309112516) (lf 8265123224305089069100) (lf 127557309112516) (lf 127557309112516)) (node (lf 128108608643239) (lf 16845283398) (lf 128108608643239) (lf 128108608643239)) (node (lf 3539285) (lf 7453232280287582666764) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 8191120057635816423436) (lf 155653)) (node (lf 8265006124671624773776) (lf 1117009263874179083) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 58829979607107) (lf 9150566939844758159404) (lf 58829979607107) (lf 58829979607107)) (node (lf 1071984270166999206) (lf 137998104625160) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1155085) (lf 100064886702087) (lf 7674755343157132083220) (lf 1155085)) (node (lf 11068532865974057410602) (lf 94565516541976) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1071978771065200842) (lf 100063075188790) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 13577312605488510795824) (lf 1130525562596212762) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013707411) (lf 864785690750451723) (lf 127555698114586) (lf 12013707411)) (node (lf 12416606357) (lf 7527046286976412385308) (lf 12416606357) (lf 12416606357)) (node (lf 1843401) (lf 918839884616663104) (lf 1843401) (lf 1843401)) (node (lf 17249018049) (lf 675616911396012040) (lf 17249018049) (lf 17249018049))) (node (node (lf 18143888187405) (lf 136347495383047) (lf 936849889374634032) (lf 18143888187405)) (node (lf 1597507) (lf 8486511165991677591580) (lf 1597507) (lf 1597507)) (node (lf 53332690051153) (lf 9150593979034708475980) (lf 53332690051153) (lf 53332690051153)) (node (lf 3326247) (lf 114361557975048) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597573) (lf 3457381) (lf 7674755338759085572108) (lf 1597573)) (node (lf 12013887651) (lf 123154362925152) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921869) (lf 918834384642457654) (lf 44535388921869) (lf 44535388921869)) (node (lf 59930564976683) (lf 138003608223752) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 7527046286980976582794) (lf 3892510731) (lf 747680006213517334) (lf 7527046286980976582794)) (node (lf 1433647) (lf 125351036928024) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298454544) (lf 1026930672914726970) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056371) (lf 1130511269750145062) (lf 2056371) (lf 2056371))) (node (node (lf 10182981046450943836164) (lf 1116987274916986924) (lf 882806692772347936) (lf 10182981046450943836164)) (node (lf 135801968320663) (lf 819740901605031964) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765570287955624935450) (lf 1008911876761583680) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3227913) (lf 101165002031112) (lf 3227913) (lf 3227913))) (node (node (lf 121506572181645) (lf 105560230330379) (lf 127556503666756) (lf 121506572181645)) (node (lf 46734412161093) (lf 8264961094718503436332) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101304993) (lf 1008922872280514644) (lf 15101304993) (lf 15101304993)) (node (lf 3522875) (lf 999913472794427400) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 3375473) (lf 6125012668180596998164) (lf 1409392645)) (node (lf 6912663591) (lf 126451354222603) (lf 6912663591) (lf 6912663591)) (node (lf 112713566560397) (lf 864791191127326774) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693613) (lf 1130488178797658132) (lf 7315693613) (lf 7315693613))) (node (node (lf 1433735) (lf 136347495104523) (lf 7453367393773962166294) (lf 1433735)) (node (lf 16040452263) (lf 109958276907032) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 1008926169741606970) (lf 14295916739) (lf 14295916739)) (node (lf 2040055) (lf 138001058758704) (lf 2040055) (lf 2040055))) (node (node (lf 12282159251) (lf 1026920779659116598) (lf 7453250308979743342630) (lf 12282159251)) (node (lf 3959775259) (lf 8265006121918684200988) (lf 3959775259) (lf 3959775259)) (node (lf 6241869853) (lf 954873079279550536) (lf 6241869853) (lf 6241869853)) (node (lf 3195157) (lf 720660604922314760) (lf 3195157) (lf 3195157))) (node (node (lf 778271) (lf 1035937874518523976) (lf 1044946177378304068) (lf 778271)) (node (lf 117111747289221) (lf 7379562415175108132908) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504023779) (lf 9150612001129799385178) (lf 15504023779) (lf 15504023779)) (node (lf 3260741) (lf 8191020978444014092300) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1677795333) (lf 3539321) (lf 8191102047635353419796) (lf 1677795333)) (node (lf 19864616968) (lf 981870486713761816) (lf 19864616968) (lf 19864616968)) (node (lf 5436465227) (lf 9150539923744552026166) (lf 5436465227) (lf 5436465227)) (node (lf 61030076833871) (lf 138001058545686) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5436219409) (lf 1026906486007955484) (lf 6272640667264605274138) (lf 5436219409)) (node (lf 106114751766673) (lf 1026943867054456856) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916693) (lf 1117019159478976570) (lf 14295916693) (lf 14295916693)) (node (lf 893021) (lf 1130517868833275972) (lf 893021) (lf 893021))) (node (node (lf 85231410240267290920763402) (lf 116557292929082) (lf 999890383050162214) (lf 85231410240267290920763402)) (node (lf 450591) (lf 918820093004709916) (lf 450591) (lf 450591)) (node (lf 14832738461) (lf 8043735291414593568844) (lf 14832738461) (lf 14832738461)) (node (lf 3277083) (lf 936839987327189000) (lf 3277083) (lf 3277083))) (node (node (lf 53330676293657) (lf 112159515033676) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535120453701) (lf 8412634126500250615852) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709733) (lf 1117018059967381604) (lf 15906709733) (lf 15906709733)) (node (lf 3391821) (lf 7674539165976971395084) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548871) (lf 3318163) (lf 7231916387398939181068) (lf 548871)) (node (lf 2886000675) (lf 119856096428122) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385788735498) (lf 1008900882047959084) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835916005) (lf 137998775795720) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 80999653353768227677749252) (lf 123154362793995) (lf 6272586621870053474326) (lf 80999653353768227677749252)) (node (lf 11068532865974057410572) (lf 900819985864507416) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 62127843434569) (lf 918839882200645690) (lf 62127843434569) (lf 62127843434569)) (node (lf 974947) (lf 1130496975696117792) (lf 974947) (lf 974947))) (node (node (lf 14161207443) (lf 918828891312324652) (lf 1044949473094664218) (lf 14161207443)) (node (lf 1499191) (lf 8412490002516081475612) (lf 1499191) (lf 1499191)) (node (lf 16711950549) (lf 8412670166292385923136) (lf 16711950549) (lf 16711950549)) (node (lf 3195139) (lf 101164465094664) (lf 3195139) (lf 3195139))) (node (node (lf 51129237020685) (lf 900825487650652224) (lf 7674728336952530599984) (lf 51129237020685)) (node (lf 5033746499) (lf 1026906484061798428) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457348640) (lf 1035940071595622476) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3195179) (lf 107756837699592) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597575) (lf 3408231) (lf 5682272796012252938260) (lf 1597575)) (node (lf 1876131) (lf 1035953267681312868) (lf 1876131) (lf 1876131)) (node (lf 59928820162629) (lf 1026920777309962294) (lf 59928820162629) (lf 59928820162629)) (node (lf 13355938164705535475754) (lf 1130488178260787212) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 647185) (lf 112159246352408) (lf 7453250300183650320406) (lf 647185)) (node (lf 7449485359) (lf 136347495383064) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322191048) (lf 954875276826345530) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1126035161941164210) (lf 1130525563401519142) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10537312389) (lf 864791193073483830) (lf 882793492593016864) (lf 10537312389)) (node (lf 9076626847213796245654) (lf 954848888547131420) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066955) (lf 1026926275673751616) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 999880487445102600) (lf 3195149) (lf 3195149))) (node (node (lf 990878240020267148) (lf 1116998269764829248) (lf 122058139484230) (lf 990878240020267148)) (node (lf 55531042021381) (lf 819749697698054188) (lf 55531042021381) (lf 55531042021381)) (node (lf 17248821409) (lf 9150611997831264501844) (lf 17248821409) (lf 17248821409)) (node (lf 3277119) (lf 130857453862920) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1155205) (lf 3482023) (lf 6125039689778361270292) (lf 1155205)) (node (lf 127005338427555) (lf 9060614250) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912724033677) (lf 8412616117599299239990) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906480301) (lf 1130500273425743892) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695919) (lf 85770967138332) (lf 936831191234428950) (lf 1695919)) (node (lf 7583703087) (lf 1026932871938015256) (lf 7583703087) (lf 7583703087)) (node (lf 1728659) (lf 119854284357690) (lf 1728659) (lf 1728659)) (node (lf 2023607) (lf 936845487368699952) (lf 2023607) (lf 2023607))) (node (node (lf 13745439023113) (lf 100062672109579) (lf 8781442903887011250214) (lf 13745439023113)) (node (lf 4094124061) (lf 864776897878818844) (lf 4094124061) (lf 4094124061)) (node (lf 6241820749) (lf 9150566955237920948296) (lf 6241820749) (lf 6241820749)) (node (lf 3162391) (lf 127553683800072) (lf 3162391) (lf 3162391))) (node (node (lf 10671579287) (lf 109960223391816) (lf 1071984267817238596) (lf 10671579287)) (node (lf 8412634141899923931268) (lf 8265006130714777223212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007331) (lf 1117012562409242714) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 5903633720499123699724) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4899086345) (lf 3391869) (lf 1044931880505704468) (lf 4899086345)) (node (lf 90068884478223274941366282) (lf 85769020735512) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 981884781841825846) (lf 5302214727) (lf 5302214727)) (node (lf 7449927727) (lf 1130525562327777302) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879587985) (lf 85771235967004) (lf 6494019610548032061466) (lf 11879587985)) (node (lf 105564995960976) (lf 1035953265466703896) (lf 105564995960976) (lf 105564995960976)) (node (lf 14295802005) (lf 7822320312737077985344) (lf 14295802005) (lf 14295802005)) (node (lf 2105595) (lf 138002668585030) (lf 2105595) (lf 2105595))) (node (node (lf 120407194837147) (lf 119856096297018) (lf 828759099868315690) (lf 120407194837147)) (node (lf 4362575905) (lf 8265096193911231774748) (lf 4362575905) (lf 4362575905)) (node (lf 6510338139) (lf 954875278302806092) (lf 6510338139) (lf 6510338139)) (node (lf 3473693) (lf 999892582073188360) (lf 3473693) (lf 3473693))) (node (node (lf 87046201075363972919787536) (lf 981901276328181844) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1477224663142154308) (lf 8043735273822407524396) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1892455) (lf 1117019159479058534) (lf 1892455) (lf 1892455)) (node (lf 3211601) (lf 828750301761896460) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286739) (lf 3440993) (lf 101164465569804) (lf 286739)) (node (lf 6644129827) (lf 1026943867054456839) (lf 6644129827) (lf 6644129827)) (node (lf 8043708269824413548682) (lf 9150611975841031946284) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136355080093924) (lf 138000118136840) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 112711552868493) (lf 85771235328024) (lf 6493974572352735019030) (lf 112711552868493)) (node (lf 11611234445) (lf 100063074762776) (lf 11611234445) (lf 11611234445)) (node (lf 62128917192781) (lf 1026926274868150330) (lf 62128917192781) (lf 62128917192781)) (node (lf 679987) (lf 137999447277600) (lf 679987) (lf 679987))) (node (node (lf 1220629) (lf 1008900883859898412) (lf 7674593220167616217120) (lf 1220629)) (node (lf 7986405415) (lf 9150359765465805717532) (lf 7986405415) (lf 7986405415)) (node (lf 1794139) (lf 9150539929242110165056) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 936825693675814920) (lf 3260675) (lf 3260675))) (node (node (lf 85837127663781805736230924) (lf 981890280943468608) (lf 1071953475719970864) (lf 85837127663781805736230924)) (node (lf 14161584323) (lf 85769424027676) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212113) (lf 8265123246295321624660) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375405) (lf 127556502716424) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335443) (lf 3391851) (lf 6493929535256949604372) (lf 1335443)) (node (lf 1876101) (lf 125353386180708) (lf 1876101) (lf 1876101)) (node (lf 100344827939109294114947084) (lf 1116992771199549494) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194667) (lf 792710508083281932) (lf 7584194667) (lf 7584194667))) (node (node (lf 1187975) (lf 125353386082328) (lf 7674638250666331865110) (lf 1187975)) (node (lf 385063) (lf 1026926274868150296) (lf 385063) (lf 385063)) (node (lf 1008921229322158224) (lf 112157702848570) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023543) (lf 138001058709546) (lf 2023543) (lf 2023543))) (node (node (lf 954848892909928580) (lf 918834388602028086) (lf 936836688792567840) (lf 954848892909928580)) (node (lf 16711622839) (lf 1035913683047759900) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675210) (lf 1116998268758081600) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326221) (lf 747680004065902600) (lf 3326221) (lf 3326221))) (node (node (lf 2214846487) (lf 954873081225707592) (lf 127556906319946) (lf 2214846487)) (node (lf 112713432342723) (lf 954857684640153644) (lf 112713432342723) (lf 112713432342723)) (node (lf 6913040483) (lf 1117009263874359380) (lf 6913040483) (lf 6913040483)) (node (lf 3440961) (lf 6124985642184786214924) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1613957) (lf 3391859) (lf 7231844334202947633172) (lf 1613957)) (node (lf 1035923583015338118) (lf 136348770959466) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886822541) (lf 8265060179407863906358) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211051) (lf 1130517865612050452) (lf 7584211051) (lf 7584211051))) (node (node (lf 2214731789) (lf 864776899690758172) (lf 1044949472826228758) (lf 2214731789)) (node (lf 7583703085) (lf 981901273039798296) (lf 7583703085) (lf 7583703085)) (node (lf 51132995625029) (lf 123152416636986) (lf 51132995625029) (lf 51132995625029)) (node (lf 206716307161204) (lf 138004279984176) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1261021641035644936) (lf 1116992772206690358) (lf 936849888703545382) (lf 1261021641035644936)) (node (lf 4362559543) (lf 8486403079600620503068) (lf 4362559543) (lf 4362559543)) (node (lf 14832853205) (lf 1026930673720262728) (lf 14832853205) (lf 14832853205)) (node (lf 3293463) (lf 87965628104712) (lf 3293463) (lf 3293463))) (node (node (lf 53328528793629) (lf 954875280248963148) (lf 127557308121158) (lf 53328528793629)) (node (lf 56629748359235) (lf 864785693971841068) (lf 56629748359235) (lf 56629748359235)) (node (lf 1603345246266892386) (lf 9150612004428334268512) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3408201) (lf 1044917586317459468) (lf 3408201) (lf 3408201)))) (node (node (node (lf 106507) (lf 3506557) (lf 882786895523250196) (lf 106507)) (node (lf 95669055742090) (lf 94561892663320) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449731143) (lf 1008906379203444790) (lf 7449731143) (lf 7449731143)) (node (lf 131407076245678) (lf 765696606900404250) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1543675923) (lf 1116978478555529244) (lf 1044928582373425178) (lf 1543675923)) (node (lf 3959840803) (lf 1117019159478976536) (lf 3959840803) (lf 3959840803)) (node (lf 1728663) (lf 900825485704495168) (lf 1728663) (lf 1728663)) (node (lf 2105565) (lf 1130525565817438282) (lf 2105565) (lf 2105565))) (node (node (lf 981871590655615114) (lf 126452897726522) (lf 936849888971980842) (lf 981871590655615114)) (node (lf 141300197695665) (lf 954848890426392604) (lf 141300197695665) (lf 141300197695665)) (node (lf 12913153249393756454942) (lf 8412697194487219961932) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211553) (lf 96761721257992) (lf 3211553) (lf 3211553))) (node (node (lf 123708011454623) (lf 1008922874092453972) (lf 123708011454623) (lf 123708011454623)) (node (lf 128107132035269) (lf 954857686116761644) (lf 128107132035269) (lf 128107132035269)) (node (lf 13208400242012121219142) (lf 137998776573974) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3424597) (lf 1044923083875680268) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1106053) (lf 3539297) (lf 7674728317161321299980) (lf 1106053)) (node (lf 1859747) (lf 123152416636935) (lf 1859747) (lf 1859747)) (node (lf 981897982089117834) (lf 94565517049900) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136355080077512) (lf 16844898312) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 112711552966797) (lf 100059182202891) (lf 8191075027137100775446) (lf 112711552966797)) (node (lf 15906250925) (lf 112155286781976) (lf 15906250925) (lf 15906250925)) (node (lf 62127843385361) (lf 1116998268757737530) (lf 62127843385361) (lf 62127843385361)) (node (lf 2023635) (lf 1130534359092019232) (lf 2023635) (lf 2023635))) (node (node (lf 46730922074117) (lf 94567060602924) (lf 7231916398394055458848) (lf 46730922074117)) (node (lf 101717107957911) (lf 7822239228152575868956) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909840411) (lf 981890279399964736) (lf 52232909840411) (lf 52232909840411)) (node (lf 3482023) (lf 693635708220506120) (lf 3482023) (lf 3482023))) (node (node (lf 86322065875085) (lf 1026926274868150283) (lf 107764488126532) (lf 86322065875085)) (node (lf 1017928978064244931) (lf 7084369473998944649260) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15101321377) (lf 9150566961834990714964) (lf 15101321377) (lf 15101321377)) (node (lf 3522861) (lf 15569829896) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1089541) (lf 3539307) (lf 7674521155976508391444) (lf 1089541)) (node (lf 3691307043) (lf 1117018061242564708) (lf 3691307043) (lf 3691307043)) (node (lf 130306155323595) (lf 8043645207327418089526) (lf 130306155323595) (lf 130306155323595)) (node (lf 7584194661) (lf 1130517865075179532) (lf 7584194661) (lf 7584194661))) (node (node (lf 1302667) (lf 9060565016) (lf 101165136658454) (lf 1302667)) (node (lf 11879702695) (lf 918844280247222296) (lf 11879702695) (lf 11879702695)) (node (lf 5704933443) (lf 1026937269984591930) (lf 5704933443) (lf 5704933443)) (node (lf 974951) (lf 1130517867088445482) (lf 974951) (lf 974951))) (node (node (lf 84022336846697872777953286) (lf 981884783385329718) (lf 1044949473497317408) (lf 84022336846697872777953286)) (node (lf 4094124075) (lf 7379562406379015110684) (lf 4094124075) (lf 4094124075)) (node (lf 1810525) (lf 8486421118188385828936) (lf 1810525) (lf 1810525)) (node (lf 3260687) (lf 82468069883912) (lf 3260687) (lf 3260687))) (node (node (lf 253979) (lf 1008916276754251848) (lf 130857454469230) (lf 253979)) (node (lf 125908377182403) (lf 1035922479140782124) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181492323) (lf 1008926170815397978) (lf 7181492323) (lf 7181492323)) (node (lf 3547567) (lf 7231790286609372577804) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 3424633) (lf 6272640663966070390804) (lf 319495)) (node (lf 3288653833) (lf 774704900767711256) (lf 3288653833) (lf 3288653833)) (node (lf 8707854109071898132620) (lf 8265096208204882935862) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856897103) (lf 1130491477466808342) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 3288473609) (lf 981870489734168604) (lf 6272613645666841002010) (lf 3288473609)) (node (lf 7583703057) (lf 1026940568519524376) (lf 7583703057) (lf 7583703057)) (node (lf 12544308434414017740820) (lf 125351842578490) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17249018041) (lf 138003608961118) (lf 17249018041) (lf 17249018041))) (node (node (lf 50029725442067) (lf 105557411708939) (lf 882796791127900198) (lf 50029725442067)) (node (lf 483383) (lf 8043699236229295472668) (lf 483383) (lf 483383)) (node (lf 15101305037) (lf 9150620998433449492552) (lf 15101305037) (lf 15101305037)) (node (lf 3522841) (lf 1071944679626637320) (lf 3522841) (lf 3522841))) (node (node (lf 53328528777241) (lf 1026932874287022156) (lf 1044949476315889738) (lf 53328528777241)) (node (lf 12027736542807803314182) (lf 9150485875051465343020) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638241507) (lf 1117015860944126048) (lf 15638241507) (lf 15638241507)) (node (lf 3195211) (lf 828747003226963980) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1155211) (lf 3408255) (lf 1044942875622146068) (lf 1155211)) (node (lf 33538393350187) (lf 1008900880973791256) (lf 33538393350187) (lf 33538393350187)) (node (lf 16040730831) (lf 1026920778115612726) (lf 16040730831) (lf 16040730831)) (node (lf 62129856716849) (lf 1130511268944838682) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3422773267) (lf 94561892663303) (lf 1044931880908357658) (lf 3422773267)) (node (lf 1466515) (lf 6715389547731715719196) (lf 1466515) (lf 1466515)) (node (lf 135254830104726) (lf 8043699256020504772672) (lf 135254830104726) (lf 135254830104726)) (node (lf 974943) (lf 1130534362313244752) (lf 974943) (lf 974943))) (node (node (lf 18143888236565) (lf 7114014731) (lf 127554757902378) (lf 18143888236565)) (node (lf 140750441873584) (lf 981870487788011548) (lf 140750441873584) (lf 140750441873584)) (node (lf 14967070927) (lf 8412724216084984234060) (lf 14967070927) (lf 14967070927)) (node (lf 3211559) (lf 1071953475719790600) (lf 3211559) (lf 3211559))) (node (node (lf 123708011454609) (lf 116557293109332) (lf 123708011454609) (lf 123708011454609)) (node (lf 1663051) (lf 8412697176895033917484) (lf 1663051) (lf 1663051)) (node (lf 135805726957799) (lf 138002266234954) (lf 135805726957799) (lf 135805726957799)) (node (lf 3359067) (lf 1044926382410612748) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 286725) (lf 3211615) (lf 1044928581433901068) (lf 286725)) (node (lf 1008911880453079184) (lf 1008926172627337306) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 99739700883462732043010058) (lf 8412724198492798189612) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108013067185963174) (lf 81371712356360) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 24740957921293) (lf 100064618266635) (lf 1044949472692011028) (lf 24740957921293)) (node (lf 11068532859376786292748) (lf 1116987273641295896) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1712209) (lf 1116992771199942710) (lf 1712209) (lf 1712209)) (node (lf 1657386792661942320) (lf 138004279803930) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14161191059) (lf 864785695783780396) (lf 882790194058133530) (lf 14161191059)) (node (lf 1466517) (lf 7822194192156302082076) (lf 1466517) (lf 1466517)) (node (lf 2040033) (lf 9150503900445091135552) (lf 2040033) (lf 2040033)) (node (lf 17248821441) (lf 693631310173929480) (lf 17248821441) (lf 17248821441))) (node (node (lf 33537319477269) (lf 136348502523962) (lf 127555698294832) (lf 33537319477269)) (node (lf 4765294659) (lf 1008892085552283676) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 1026932872340865100) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424553) (lf 122058139484168) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1138823) (lf 3506533) (lf 8191264172823892541452) (lf 1138823)) (node (lf 15235113123) (lf 123152819290123) (lf 15235113123) (lf 15235113123)) (node (lf 59928551710789) (lf 954863182198292534) (lf 59928551710789) (lf 59928551710789)) (node (lf 61030076604459) (lf 16846225416) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7527046286980775231620) (lf 9328607256) (lf 7674593214670058078230) (lf 7527046286980775231620)) (node (lf 3288719403) (lf 126450682773528) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573325) (lf 109958276907066) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859795) (lf 137999849930790) (lf 1859795) (lf 1859795))) (node (node (lf 10182981046451145187332) (lf 100064618299446) (lf 101165807747104) (lf 10182981046451145187332)) (node (lf 828762948696850582) (lf 9150404801462079504412) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12765561280206010400794) (lf 1008911877164236864) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3260681) (lf 882786895388639240) (lf 3260681) (lf 3260681))) (node (node (lf 720662262378037388) (lf 105562445267008) (lf 1071964475802632260) (lf 720662262378037388)) (node (lf 55530505183301) (lf 8412535047308448284716) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709890896033) (lf 9150593983432754987092) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162431) (lf 127557308121096) (lf 3162431) (lf 3162431)))) (node (node (node (lf 4630618117) (lf 3408241) (lf 6272586620770541846548) (lf 4630618117)) (node (lf 30239724199971) (lf 126453166243942) (lf 30239724199971) (lf 30239724199971)) (node (lf 130305886871693) (lf 864791191529979958) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315497005) (lf 1130491477332590612) (lf 7315497005) (lf 7315497005))) (node (node (lf 1695879) (lf 774704907143184412) (lf 7674728322658879438870) (lf 1695879)) (node (lf 1071953480082866342) (lf 109958679560216) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14295916691) (lf 1026940568519524410) (lf 14295916691) (lf 14295916691)) (node (lf 16712130743) (lf 1130511270421233712) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282224791) (lf 1026920779927552054) (lf 1044928583178731558) (lf 12282224791)) (node (lf 11584825526706189451290) (lf 8412580074508629049372) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6510321749) (lf 954873079682203720) (lf 6510321749) (lf 6510321749)) (node (lf 3227925) (lf 765696601867108360) (lf 3227925) (lf 3227925))) (node (node (lf 10805829787) (lf 1035937872303685643) (lf 8191291225207982391364) (lf 10805829787)) (node (lf 125907840311429) (lf 7527136367765052981292) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789635) (lf 1035947768177016922) (lf 15369789635) (lf 15369789635)) (node (lf 3342661) (lf 1044916486805815308) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4899020805) (lf 3187075) (lf 1044926382947483668) (lf 4899020805)) (node (lf 1400875) (lf 1008892084880637976) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 8265123229802647207990) (lf 5436465223) (lf 5436465223)) (node (lf 61030076833839) (lf 137998776188950) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10805715085) (lf 1026906486276390940) (lf 828753601236353050) (lf 10805715085)) (node (lf 864788446912544912) (lf 123152416636952) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 117112149942421) (lf 7517061178) (lf 117112149942421) (lf 117112149942421)) (node (lf 892989) (lf 1130525565414785092) (lf 892989) (lf 892989))) (node (node (lf 85232590831888008332066826) (lf 116557561364538) (lf 127554489466918) (lf 85232590831888008332066826)) (node (lf 11732417493144888000542) (lf 918820093407363100) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 8265136760400524181660) (lf 8265096220299510841420) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3293467) (lf 999890383049900040) (lf 3293467) (lf 3293467))) (node (node (lf 87045020344130017658339344) (lf 112159246647372) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 40136939708425) (lf 918828889097732140) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 1117018059967430756) (lf 15638241477) (lf 15638241477)) (node (lf 3457357) (lf 8191048000041778364428) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 155659) (lf 3342687) (lf 7674638245168773726220) (lf 155659)) (node (lf 3422871587) (lf 119855828041818) (lf 3422871587) (lf 3422871587)) (node (lf 113813212455107) (lf 9150593961442522431532) (lf 113813212455107) (lf 113813212455107)) (node (lf 128108608659657) (lf 137999044263944) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 81000833945388945089052676) (lf 9060614155) (lf 7231817313704694988822) (lf 81000833945388945089052676)) (node (lf 11879686315) (lf 954863182198259736) (lf 11879686315) (lf 11879686315)) (node (lf 62128917192783) (lf 954868679756480570) (lf 62128917192783) (lf 62128917192783)) (node (lf 974931) (lf 1130500274231050272) (lf 974931) (lf 974931))) (node (node (lf 12013756563) (lf 954857688331354156) (lf 828753601639006240) (lf 12013756563)) (node (lf 3691405351) (lf 8486276978811053899804) (lf 3691405351) (lf 3691405351)) (node (lf 16711852233) (lf 8486457142587358347328) (lf 16711852233) (lf 16711852233)) (node (lf 3219847) (lf 882782497342062600) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663781805736280084) (lf 900825483422728203) (lf 8781532981377116962864) (lf 85837127663781805736280084)) (node (lf 5570617411) (lf 1026906484464451612) (lf 5570617411) (lf 5570617411)) (node (lf 1585320401457250336) (lf 112157703094348) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244331) (lf 909834881834975240) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1204363) (lf 3424615) (lf 5903633724897170210836) (lf 1204363)) (node (lf 1417349) (lf 1035953265466703883) (lf 1417349) (lf 1417349)) (node (lf 44535388872717) (lf 1035927976698921014) (lf 44535388872717) (lf 44535388872717)) (node (lf 13355938164705535279146) (lf 1130491476795719692) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 647199) (lf 116557292929048) (lf 828759098526138390) (lf 647199)) (node (lf 3154468903) (lf 900825483422728216) (lf 3154468903) (lf 3154468903)) (node (lf 8265082710607389065360) (lf 1008918473160097850) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 991349) (lf 1071947978631921702) (lf 991349) (lf 991349))) (node (node (lf 117108525670533) (lf 864791188308672523) (lf 7674728328156437577760) (lf 117108525670533)) (node (lf 1107986675685179542) (lf 981870486714007580) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 122610245066907) (lf 9150611986836148224064) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 127553281097736) (lf 3244301) (lf 3244301))) (node (node (lf 990879889489035404) (lf 1116998268757737483) (lf 15570763846) (lf 990879889489035404)) (node (lf 97926090784102505085681668) (lf 9150404810258172526636) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 141302345375905) (lf 1035944469642133588) (lf 141302345375905) (lf 141302345375905)) (node (lf 3309887) (lf 5534689831825006821388) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221601413) (lf 3506545) (lf 6272613642368306118676) (lf 13221601413)) (node (lf 127005875298467) (lf 7517061131) (lf 127005875298467) (lf 127005875298467)) (node (lf 121510062301325) (lf 900819988146356278) (lf 121510062301325) (lf 121510062301325)) (node (lf 130307430383788) (lf 138001058529300) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 7600842271574581133446) (lf 85765799510027) (lf 999881586957139990) (lf 7600842271574581133446)) (node (lf 62126769446959) (lf 112157300195352) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698569923) (lf 1117012562409111610) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 1130517867491098672) (lf 2039929) (lf 2039929))) (node (node (lf 18143619768329) (lf 100064887128118) (lf 882806693175001126) (lf 18143619768329)) (node (lf 4362575917) (lf 9150449837458353291292) (lf 4362575917) (lf 4362575917)) (node (lf 6241820701) (lf 1008916274808094792) (lf 6241820701) (lf 6241820701)) (node (lf 3211543) (lf 747685501624123400) (lf 3211543) (lf 3211543))) (node (node (lf 14966579355) (lf 109960491827272) (lf 936859778536783942) (lf 14966579355)) (node (lf 8412670170696942895236) (lf 8412580083304722071596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1035953273856082082) (lf 1117012562409291866) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260743) (lf 828744804203675660) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4899151881) (lf 3416479) (lf 101165002440724) (lf 4899151881)) (node (lf 90068884532267570048622602) (lf 85769423388696) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989323) (lf 9150566945342316298294) (lf 6375989323) (lf 6375989323)) (node (lf 110620845065368920025317422) (lf 1130534358420930582) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14027071633) (lf 85770967580700) (lf 828755800259641370) (lf 14027071633)) (node (lf 105564995944592) (lf 125351439925272) (lf 105564995944592) (lf 105564995944592)) (node (lf 121510330671253) (lf 8265042170506912530496) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056429) (lf 138003608223814) (lf 2056429) (lf 2056429))) (node (node (lf 120407060603027) (lf 123154631229498) (lf 1044931881982099498) (lf 120407060603027)) (node (lf 4362477601) (lf 8412670146501176623132) (lf 4362477601) (lf 4362477601)) (node (lf 6510338127) (lf 954875278705459276) (lf 6510338127) (lf 6510338127)) (node (lf 3490077) (lf 127554757672968) (lf 3490077) (lf 3490077))) (node (node (lf 87046201075363972785569808) (lf 1008922871206674439) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1477220814650114056) (lf 8265096202707324796972) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 56631493189671) (lf 136347495825514) (lf 56631493189671) (lf 56631493189671)) (node (lf 3244369) (lf 7231844329804901122060) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548883) (lf 3473761) (lf 909828289194442764) (lf 548883)) (node (lf 1368227) (lf 1026943869403299936) (lf 1368227) (lf 1368227)) (node (lf 927853687049044106) (lf 1035922479409578028) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 128108541542600) (lf 138000520839176) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 95118293049477) (lf 94567060045848) (lf 828750302432985110) (lf 95118293049477)) (node (lf 15906218155) (lf 1116992771199516696) (lf 15906218155) (lf 15906218155)) (node (lf 62127843418129) (lf 1035933474257109050) (lf 62127843418129) (lf 62127843418129)) (node (lf 13651122103079349665842) (lf 1130514567882424352) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 46730922074131) (lf 1035922479140667403) (lf 8191102054232423186464) (lf 46730922074131)) (node (lf 65424633159703) (lf 819740897981153308) (lf 65424633159703) (lf 65424633159703)) (node (lf 52233044189259) (lf 8265123235300205346880) (lf 52233044189259) (lf 52233044189259)) (node (lf 3285391) (lf 999876089398525960) (lf 3285391) (lf 3285391))) (node (node (lf 88521223397525) (lf 1008911878707740736) (lf 1044949474571059248) (lf 88521223397525)) (node (lf 15235326147) (lf 1116978477548781596) (lf 15235326147) (lf 15235326147)) (node (lf 123710025212065) (lf 8412697198885266473044) (lf 123710025212065) (lf 123710025212065)) (node (lf 3391789) (lf 1071964470836232200) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597587) (lf 3441003) (lf 828744804740546580) (lf 1597587)) (node (lf 125355869618308) (lf 125351842578443) (lf 125355869618308) (lf 125355869618308)) (node (lf 100344827939107644646129676) (lf 7379562420672666271798) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742821) (lf 1130500272888872972) (lf 7315742821) (lf 7315742821))) (node (node (lf 1302673) (lf 125353654517784) (lf 1044931880639922198) (lf 1302673)) (node (lf 7449468967) (lf 105560230330392) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229187940496) (lf 1117004865827602490) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 991351) (lf 1130511270018580522) (lf 991351) (lf 991351))) (node (node (lf 1237015) (lf 918834388870463542) (lf 999887084515278880) (lf 1237015)) (node (lf 136902151184567) (lf 85769020981276) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029675162) (lf 1116998268758130752) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162383) (lf 792716001010696200) (lf 3162383) (lf 3162383))) (node (node (lf 270367) (lf 954873081494143048) (lf 999913478834339920) (lf 270367)) (node (lf 125907571876035) (lf 981879282807029804) (lf 125907571876035) (lf 125907571876035)) (node (lf 7181475939) (lf 1117009263874408532) (lf 7181475939) (lf 7181475939)) (node (lf 3473729) (lf 6272559594774731063308) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1105927) (lf 3252619) (lf 720657308937617428) (lf 1105927)) (node (lf 1035927981061849222) (lf 136348502524016) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854109071898132676) (lf 8412634131997808754742) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856929871) (lf 1130525562193559572) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 3288473613) (lf 900805696441352220) (lf 1044957169407737878) (lf 3288473613)) (node (lf 62126769446957) (lf 116555346771992) (lf 62126769446957) (lf 62126769446957)) (node (lf 46734814781461) (lf 123152819290170) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956299961) (lf 1130534360165761072) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1261025489527668744) (lf 1116992771199516683) (lf 999900283486847014) (lf 1261025489527668744)) (node (lf 4362559535) (lf 900805694495195164) (lf 4362559535) (lf 4362559535)) (node (lf 14832853197) (lf 9150611991234194735176) (lf 14832853197) (lf 14832853197)) (node (lf 3326231) (lf 936836688792256520) (lf 3326231) (lf 3326231))) (node (node (lf 35736342749209) (lf 954875280517398604) (lf 127558247759942) (lf 35736342749209)) (node (lf 56630151028807) (lf 9150449846254446313516) (lf 56630151028807) (lf 56630151028807)) (node (lf 1603345245797105732) (lf 1035951066711900256) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3424585) (lf 5903651734897633214476) (lf 3424585) (lf 3424585)))) (node (node (node (lf 221195) (lf 3539325) (lf 7453367392674450538516) (lf 221195)) (node (lf 94569476931722) (lf 864785690750451736) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449862223) (lf 1008906379606097974) (lf 7449862223) (lf 7449862223)) (node (lf 16040706222) (lf 1130496975293464602) (lf 16040706222) (lf 16040706222))) (node (node (lf 1812111379) (lf 1116978477548142603) (lf 8781415875692177211418) (lf 1812111379)) (node (lf 3959840787) (lf 7517061144) (lf 3959840787) (lf 3959840787)) (node (lf 2023647) (lf 900825486107148352) (lf 2023647) (lf 2023647)) (node (lf 1941725) (lf 1130534361910591562) (lf 1941725) (lf 1941725))) (node (node (lf 981870491076804746) (lf 126450682773515) (lf 127555698245674) (lf 981870491076804746)) (node (lf 141300197695649) (lf 9150539909450900865052) (lf 141300197695649) (lf 141300197695649)) (node (lf 15101321435) (lf 981896876067078220) (lf 15101321435) (lf 15101321435)) (node (lf 3244321) (lf 936845484885409800) (lf 3244321) (lf 3244321))) (node (node (lf 106113677893777) (lf 1026937272333533268) (lf 106113677893777) (lf 106113677893777)) (node (lf 15638012101) (lf 954857686519414828) (lf 15638012101) (lf 15638012101)) (node (lf 13208400242012121219110) (lf 137999045009434) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3473749) (lf 6272640659568023879692) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1138821) (lf 3375461) (lf 909804095509413900) (lf 1138821)) (node (lf 11476983971) (lf 123154362876000) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 1116987273641803820) (lf 1679437) (lf 1679437)) (node (lf 61030211084331) (lf 111058526748680) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 6346382602072256233604) (lf 100064886702104) (lf 1044923084546768918) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 116553870163992) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553310987325458780586000) (lf 918844280247222330) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023603) (lf 1130496976098770982) (lf 2023603) (lf 2023603))) (node (node (lf 10182728842672787832836) (lf 94565516541963) (lf 792721500045443104) (lf 10182728842672787832836)) (node (lf 101717107859607) (lf 8043600157037493141532) (lf 101717107859607) (lf 101717107859607)) (node (lf 50033349713947) (lf 9150566950839874437184) (lf 50033349713947) (lf 50033349713947)) (node (lf 3514795) (lf 720657306387382280) (lf 3514795) (lf 3514795))) (node (node (lf 88521223348365) (lf 1035933476472012864) (lf 909834889216999492) (lf 88521223348365)) (node (lf 1613893) (lf 7379517379178834346028) (lf 1613893) (lf 1613893)) (node (lf 141302345490641) (lf 8412724220483030745172) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309873) (lf 936859778536783880) (lf 3309873) (lf 3309873)))) (node (node (node (lf 872488965) (lf 3244399) (lf 8191029990041315360788) (lf 872488965)) (node (lf 6912532515) (lf 126450951569419) (lf 6912532515) (lf 6912532515)) (node (lf 114912724082829) (lf 8265006136212335362102) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194637) (lf 1130525561656688652) (lf 7584194637) (lf 7584194637))) (node (node (lf 1433739) (lf 9329000472) (lf 936849887629803542) (lf 1433739)) (node (lf 16040468655) (lf 981894675969933336) (lf 16040468655) (lf 16040468655)) (node (lf 5704933395) (lf 116555346772026) (lf 5704933395) (lf 5704933395)) (node (lf 974903) (lf 1130525563669954602) (lf 974903) (lf 974903))) (node (node (lf 10256524826167014998022) (lf 981884783653765174) (lf 1044957170078826528) (lf 10256524826167014998022)) (node (lf 4094124059) (lf 7527136358968959959068) (lf 4094124059) (lf 4094124059)) (node (lf 6510321755) (lf 918844282260521032) (lf 6510321755) (lf 6510321755)) (node (lf 3293455) (lf 936831191234035720) (lf 3293455) (lf 3293455))) (node (node (lf 6375596059) (lf 1008916277022687304) (lf 936856480001867844) (lf 6375596059)) (node (lf 117111747322053) (lf 94565114003500) (lf 117111747322053) (lf 117111747322053)) (node (lf 6913024067) (lf 9150593986731289870426) (lf 6913024067) (lf 6913024067)) (node (lf 3178821) (lf 666609715362562060) (lf 3178821) (lf 3178821)))) (node (node (node (lf 581639) (lf 3449251) (lf 828753600833699860) (lf 581639)) (node (lf 19864616998) (lf 819740897712504856) (lf 19864616998) (lf 19864616998)) (node (lf 8707854107422429315212) (lf 8412670160794827784246) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211023) (lf 1130494776001740822) (lf 7584211023) (lf 7584211023))) (node (node (lf 5435957257) (lf 981870490002604060) (lf 828750302701420570) (lf 5435957257)) (node (lf 62126769446929) (lf 119853881704472) (lf 62126769446929) (lf 62126769446929)) (node (lf 102762974726246480931749908) (lf 1117018059967332410) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16712016057) (lf 130854232694894) (lf 16712016057) (lf 16712016057))) (node (node (lf 50031738724379) (lf 109960491499578) (lf 7674728331454972461094) (lf 50031738724379)) (node (lf 483375) (lf 8265060165114212745244) (lf 483375) (lf 483375)) (node (lf 15101304989) (lf 109958679838792) (lf 15101304989) (lf 15101304989)) (node (lf 3162395) (lf 101166210138120) (lf 3162395) (lf 3162395))) (node (node (lf 53330676293661) (lf 1026932874555457612) (lf 1044957173300052048) (lf 53330676293661)) (node (lf 12027736546106405347334) (lf 7822338316140471222316) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15906676963) (lf 1117015860944175200) (lf 15906676963) (lf 15906676963)) (node (lf 3260747) (lf 7231817308207136849932) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1269899) (lf 3473791) (lf 936830091722801172) (lf 1269899)) (node (lf 26941055131661) (lf 1026915279751708696) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 9150611981338590085174) (lf 14966972619) (lf 14966972619)) (node (lf 62129722499121) (lf 137999044624410) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5570256915) (lf 94561892663307) (lf 101165405093914) (lf 5570256915)) (node (lf 12282388643) (lf 774704901707366428) (lf 12282388643) (lf 12282388643)) (node (lf 1843413) (lf 8265060184905422045248) (lf 1843413) (lf 1843413)) (node (lf 909407) (lf 138004280361054) (lf 909407) (lf 909407))) (node (node (lf 18143888236557) (lf 9329000506) (lf 1044949474168406058) (lf 18143888236557)) (node (lf 140750441873568) (lf 981870488190664732) (lf 140750441873568) (lf 140750441873568)) (node (lf 14967070879) (lf 8486511192379956658252) (lf 14967070879) (lf 14967070879)) (node (lf 3227943) (lf 107764488110088) (lf 3227943) (lf 3227943))) (node (node (lf 864779649745649808) (lf 116557561544788) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 50032947060803) (lf 8486484153190006341676) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407277777063) (lf 138002668888144) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391835) (lf 6494019602851450667020) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 548869) (lf 3244383) (lf 8781415867995595816972) (lf 548869)) (node (lf 1008911880453062800) (lf 1035947770123173978) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 99740291179273090748661770) (lf 8486511174787770613804) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1108016365787996326) (lf 137998641561608) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 24740957888517) (lf 9060171787) (lf 1044957169273520148) (lf 24740957888517)) (node (lf 90673421238059478307651596) (lf 100059450884120) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62127843434573) (lf 1116992771199991862) (lf 62127843434573) (lf 62127843434573)) (node (lf 1657386792527724592) (lf 1130534358689366042) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 10403111059) (lf 900814492534374444) (lf 7674728324857902694426) (lf 10403111059)) (node (lf 1515669) (lf 8043555121041219354652) (lf 1515669) (lf 1515669)) (node (lf 2040009) (lf 8043735284817523802176) (lf 2040009) (lf 2040009)) (node (lf 141303889002688) (lf 720652908340805640) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 51129505521685) (lf 136347495383051) (lf 1071957878195994672) (lf 51129505521685)) (node (lf 5033730115) (lf 1008892085954936860) (lf 5033730115) (lf 5033730115)) (node (lf 53332555735073) (lf 1026932872743518284) (lf 53332555735073) (lf 53332555735073)) (node (lf 3457321) (lf 15570763784) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1204359) (lf 3539301) (lf 8781559983183671934988) (lf 1204359)) (node (lf 1417379) (lf 1117015861950873696) (lf 1417379) (lf 1417379)) (node (lf 42336231399437) (lf 981884780365168694) (lf 42336231399437) (lf 42336231399437)) (node (lf 58830516477995) (lf 138004682096648) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 253969) (lf 105562176487448) (lf 8191102048734865047574) (lf 253969)) (node (lf 3288719399) (lf 7114014744) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556937) (lf 109958679560250) (lf 123709085556937) (lf 123709085556937)) (node (lf 1859763) (lf 1130514568285077542) (lf 1859763) (lf 1859763))) (node (node (lf 10537312403) (lf 100059450884107) (lf 936849888300892192) (lf 10537312403)) (node (lf 1107986675685277862) (lf 864776894657544220) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 122610379350219) (lf 9150593972437638709312) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326217) (lf 81368558239752) (lf 3326217) (lf 3326217))) (node (node (lf 990879889489084564) (lf 105562176880704) (lf 111063023042630) (lf 990879889489084564)) (node (lf 55531042054213) (lf 8486322023603420708908) (lf 55531042054213) (lf 55531042054213)) (node (lf 17248821457) (lf 1026937270387376212) (lf 17248821457) (lf 17248821457)) (node (lf 3211583) (lf 1071971067906097160) (lf 3211583) (lf 3211583)))) (node (node (node (lf 4630683653) (lf 3441009) (lf 7231817312605183361044) (lf 4630683653)) (node (lf 56628003266595) (lf 1117019160485757030) (lf 56628003266595) (lf 56628003266595)) (node (lf 121510062301381) (lf 9150449851752004452406) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676941) (lf 1130494775867523092) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433759) (lf 819740903148535836) (lf 8191237156723686408214) (lf 1433759)) (node (lf 1450033) (lf 1117002666804314136) (lf 1450033) (lf 1450033)) (node (lf 1794259) (lf 1035947767908483130) (lf 1794259) (lf 1794259)) (node (lf 2023655) (lf 138000521019440) (lf 2023655) (lf 2023655))) (node (node (lf 819742003734659206) (lf 1035927978913873974) (lf 828759099599880230) (lf 819742003734659206)) (node (lf 4362575931) (lf 8486367050803601473564) (lf 4362575931) (lf 4362575931)) (node (lf 6510321741) (lf 9150539933640156676168) (lf 6510321741) (lf 6510321741)) (node (lf 3277077) (lf 101165404733448) (lf 3277077) (lf 3277077))) (node (node (lf 10805829783) (lf 109960223342664) (lf 1044949475913236548) (lf 10805829783)) (node (lf 8412670172896167502018) (lf 7822284272944942678060) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789603) (lf 1035947768579670106) (lf 15369789603) (lf 15369789603)) (node (lf 3162439) (lf 8781316788803793485836) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1677860873) (lf 3219847) (lf 6494019607249497178132) (lf 1677860873)) (node (lf 58827831877675) (lf 1026906483658555416) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376005711) (lf 8412697182392592056374) (lf 6376005711) (lf 6376005711)) (node (lf 7449960527) (lf 1130514567211335702) (lf 7449960527) (lf 7449960527))) (node (node (lf 11879456909) (lf 1035913685262712860) (lf 747682205236772890) (lf 11879456909)) (node (lf 105564995961004) (lf 123152819290136) (lf 105564995961004) (lf 105564995961004)) (node (lf 14832804037) (lf 136347495776314) (lf 14832804037) (lf 14832804037)) (node (lf 761917) (lf 1130534361507938372) (lf 761917) (lf 761917))) (node (node (lf 85232590957989897477251082) (lf 119852807700487) (lf 1044949473899970598) (lf 85232590957989897477251082)) (node (lf 1581121) (lf 9150503880653881835548) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 8412670172889455689804) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 127554489204744) (lf 3391773) (lf 3391773))) (node (node (lf 87046200935750735069642768) (lf 1117004865827602443) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 44535120453641) (lf 918828889500385324) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676933) (lf 126451354255462) (lf 15906676933) (lf 15906676933)) (node (lf 3490125) (lf 8781343810401557757964) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 286731) (lf 3375457) (lf 1044931879968833548) (lf 286731)) (node (lf 6644097059) (lf 1117012563415990362) (lf 6644097059) (lf 6644097059)) (node (lf 120410416455883) (lf 1026915280154820652) (lf 120410416455883) (lf 120410416455883)) (node (lf 136904835915977) (lf 137999446966280) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81000834017446539126980612) (lf 136348502523915) (lf 1044919786011836438) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 981884780365135896) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750395977) (lf 981890277923356730) (lf 53331750395977) (lf 53331750395977)) (node (lf 811091) (lf 101165808132128) (lf 811091) (lf 811091))) (node (node (lf 14161240211) (lf 981879286095626284) (lf 7231871362397781671968) (lf 14161240211)) (node (lf 30239992635415) (lf 774704904928591900) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711950537) (lf 954868681233039424) (lf 16711950537) (lf 16711950537)) (node (lf 3227907) (lf 76970511663112) (lf 3227907) (lf 3227907))) (node (node (lf 85837127663781805736280076) (lf 900825487919087680) (lf 936845484885590064) (lf 85837127663781805736280076)) (node (lf 6644359235) (lf 9150611967044938924060) (lf 6644359235) (lf 6644359235)) (node (lf 1585320401323032608) (lf 1117004865827848268) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3260715) (lf 936856480001851400) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335435) (lf 3457383) (lf 6124994653782087483412) (lf 1335435)) (node (lf 1876141) (lf 125351439925259) (lf 1876141) (lf 1876141)) (node (lf 51132458639373) (lf 100062672142390) (lf 51132458639373) (lf 51132458639373)) (node (lf 13355929156955920744490) (lf 1130494775330652172) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 81605370723245044590002182) (lf 119855827861528) (lf 7231916392896497319958) (lf 81605370723245044590002182)) (node (lf 385067) (lf 981890277923356696) (lf 385067) (lf 385067)) (node (lf 941365585509941392) (lf 1026932871938015290) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 958565) (lf 1130534359494672422) (lf 958565) (lf 958565))) (node (node (lf 14295474325) (lf 900819990092513334) (lf 8191237162221244547104) (lf 14295474325)) (node (lf 1107986125593821334) (lf 1008892084880883740) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122610245001371) (lf 9150620994035402981440) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 1071938082556772360) (lf 3260685) (lf 3260685))) (node (node (lf 1302559) (lf 918844284206678088) (lf 130854232637510) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 864785690750566444) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9445746397716005126304) (lf 1035944470044786772) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3350935) (lf 5682263784414951669772) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1220741) (lf 3539313) (lf 6493974571253223391252) (lf 1220741)) (node (lf 127005875364007) (lf 9329049706) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306155323533) (lf 9150485880549023481910) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 137998641971220) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 85771235573788) (lf 127553415725078) (lf 1187857)) (node (lf 4362477613) (lf 112157702848536) (lf 4362477613) (lf 4362477613)) (node (lf 14698569875) (lf 1026943867054456890) (lf 14698569875) (lf 14698569875)) (node (lf 206716307161204) (lf 1130525564072607792) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 18143619751945) (lf 100064618741814) (lf 101166210400294) (lf 18143619751945)) (node (lf 4362575901) (lf 8043681221830785957916) (lf 4362575901) (lf 4362575901)) (node (lf 6241755165) (lf 9150593976835685220424) (lf 6241755165) (lf 6241755165)) (node (lf 3227927) (lf 101165807435784) (lf 3227927) (lf 3227927))) (node (node (lf 14966579351) (lf 1117002667811340360) (lf 999910174259494982) (lf 14966579351)) (node (lf 8412670172895966150788) (lf 8486367059599694495788) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 1026943867457142880) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 7231799293808627335180) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79791760533807327459983364) (lf 3441021) (lf 936849887495585812) (lf 79791760533807327459983364)) (node (lf 90068884532267569981440010) (lf 1116978477548142616) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 8412724203990356328502) (lf 7449731147) (lf 7449731147)) (node (lf 16040902862) (lf 1130491477735243802) (lf 16040902862) (lf 16040902862))) (node (node (lf 14027202705) (lf 85769423388683) (lf 7674611231267590848538) (lf 14027202705)) (node (lf 1466419) (lf 125351842578456) (lf 1466419) (lf 1466419)) (node (lf 990909030104334484) (lf 8412616123096857378880) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056413) (lf 138004682096710) (lf 2056413) (lf 2056413))) (node (node (lf 711654513434574986) (lf 125351036928007) (lf 101166478835754) (lf 711654513434574986)) (node (lf 1441187618913386528) (lf 8486457122796149047324) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6510338079) (lf 9150539935839179931724) (lf 6510338079) (lf 6510338079)) (node (lf 3522845) (lf 101166881308680) (lf 3522845) (lf 3522845))) (node (node (lf 106113677910173) (lf 1008922873824018516) (lf 106113677910173) (lf 106113677910173)) (node (lf 1477224663142137864) (lf 8412670155297269645356) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 65428391780423) (lf 16845283336) (lf 65428391780423) (lf 65428391780423)) (node (lf 3342673) (lf 720652910891106316) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548899) (lf 3490145) (lf 936849886958714892) (lf 548899)) (node (lf 1400995) (lf 1035951068658057312) (lf 1400995) (lf 1400995)) (node (lf 981897982156300426) (lf 1035922479812231212) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1117020816129425608) (lf 16845832200) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 112710479093893) (lf 94567328481304) (lf 7231844335302459260950) (lf 112710479093893)) (node (lf 130303739125901) (lf 105557411708952) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192777) (lf 105560230330426) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056439) (lf 1130517866417356832) (lf 2056439) (lf 2056439))) (node (node (lf 46731190509587) (lf 94565113888779) (lf 1044926383752790048) (lf 46731190509587)) (node (lf 11437512780695877238806) (lf 7084369465202851627036) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 51133398212635) (lf 8412697187890150195264) (lf 51133398212635) (lf 51133398212635)) (node (lf 3318163) (lf 127552744161288) (lf 3318163) (lf 3318163))) (node (node (lf 88521223397517) (lf 1008911876090232843) (lf 1044957171152568368) (lf 88521223397517)) (node (lf 14161633475) (lf 1116978477548830748) (lf 14161633475) (lf 14161633475)) (node (lf 15101321425) (lf 981901274113589332) (lf 15101321425) (lf 15101321425)) (node (lf 3457325) (lf 114354578571272) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597603) (lf 3457387) (lf 7231799298206673846292) (lf 1597603)) (node (lf 1368103) (lf 125353654616164) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 7527136373262611120182) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742797) (lf 137998105100300) (lf 7315742797) (lf 7315742797))) (node (node (lf 1433745) (lf 126452897726488) (lf 8781442895090918227990) (lf 1433745)) (node (lf 909359) (lf 105560632983576) (lf 909359) (lf 909359)) (node (lf 1728595) (lf 981901273039798330) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 138000118366250) (lf 8121147495) (lf 8121147495))) (node (node (lf 30238247673875) (lf 954863185621057590) (lf 127554086813728) (lf 30238247673875)) (node (lf 16711688377) (lf 85769423634460) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029609626) (lf 7822338331533634011208) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211535) (lf 101165136265224) (lf 3211535) (lf 3211535))) (node (node (lf 6375612447) (lf 981894678989979720) (lf 127557308973136) (lf 6375612447)) (node (lf 117111747289283) (lf 1008900880973905964) (lf 117111747289283) (lf 117111747289283)) (node (lf 6778806339) (lf 8412724223781565628506) (lf 6778806339) (lf 6778806339)) (node (lf 3506497) (lf 6493920523659648335884) (lf 3506497) (lf 3506497)))) (node (node (node (lf 73735) (lf 3375481) (lf 8191075026037589147668) (lf 73735)) (node (lf 1035927981531652230) (lf 136347495825419) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8117504253868195217548) (lf 918834386655871030) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856929839) (lf 1130534358286712852) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5435957261) (lf 918820095219302428) (lf 1071984264730230806) (lf 5435957261)) (node (lf 4362477585) (lf 116555749425176) (lf 4362477585) (lf 4362477585)) (node (lf 12544308438262509879364) (lf 1117015860944044090) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712130745) (lf 114361558278224) (lf 16712130745) (lf 16712130745))) (node (node (lf 1269787) (lf 1116992772475125814) (lf 127555698212902) (lf 1269787)) (node (lf 532539) (lf 9150485866255372320796) (lf 532539) (lf 532539)) (node (lf 14832853149) (lf 1035937872572366920) (lf 14832853149) (lf 14832853149)) (node (lf 3424537) (lf 999887084514967560) (lf 3424537) (lf 3424537))) (node (node (lf 53328528793625) (lf 981896878281670732) (lf 130857453862982) (lf 53328528793625)) (node (lf 12027628456416746422278) (lf 8486403088396713525292) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1603345246266892356) (lf 1035951067114553440) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3457353) (lf 6125012663782550487052) (lf 3457353) (lf 3457353)))) (node (node (node (lf 352267) (lf 3359103) (lf 7674728321559367811092) (lf 352267)) (node (lf 95668988559498) (lf 900814488306286616) (lf 95668988559498) (lf 95668988559498)) (node (lf 14027448523) (lf 9150593966940080570422) (lf 14027448523) (lf 14027448523)) (node (lf 131407076245678) (lf 1130500273828397082) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1812127763) (lf 819749699241558060) (lf 828759098794573850) (lf 1812127763)) (node (lf 1499315) (lf 136347495776280) (lf 1499315) (lf 1499315)) (node (lf 1826967) (lf 9150485886046581620800) (lf 1826967) (lf 1826967)) (node (lf 140754267504860) (lf 1130525566220091472) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 981871590588432522) (lf 7114014727) (lf 1071957877793341482) (lf 981871590588432522)) (node (lf 141300197630113) (lf 8265123215508996046876) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101321423) (lf 981896876469731404) (lf 15101321423) (lf 15101321423)) (node (lf 3277089) (lf 999895880608120840) (lf 3277089) (lf 3277089))) (node (node (lf 123705863938193) (lf 1035944471588290644) (lf 123705863938193) (lf 123705863938193)) (node (lf 15638077641) (lf 9150539918246993887276) (lf 15638077641) (lf 15638077641)) (node (lf 131407277777123) (lf 137999850315814) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490133) (lf 828753600296828940) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 936825693676290060) (lf 1204357)) (node (lf 12013854883) (lf 123152416636939) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 1116987273641852972) (lf 44535388921925) (lf 44535388921925)) (node (lf 59930565173323) (lf 138002265882632) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 7526974222789667537028) (lf 3892510727) (lf 828753600967917590) (lf 7526974222789667537028)) (node (lf 15906218125) (lf 119852807700504) (lf 15906218125) (lf 15906218125)) (node (lf 101553901283135817486237712) (lf 981894675969933370) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056419) (lf 1130500274633703462) (lf 2056419) (lf 2056419))) (node (node (lf 83418980732527781374738436) (lf 94567329038380) (lf 7674638256163890004000) (lf 83418980732527781374738436)) (node (lf 135802102669479) (lf 8264961085922410414108) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765570287955625001034) (lf 8412724209487914467392) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3178761) (lf 747678904554258440) (lf 3178761) (lf 3178761))) (node (node (lf 121506840682645) (lf 1035933474257109003) (lf 936856486981271620) (lf 121506840682645)) (node (lf 42336097181763) (lf 7822239236948668891180) (lf 42336097181763) (lf 42336097181763)) (node (lf 123710025113761) (lf 8486511196778003169364) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359031) (lf 999910174259494920) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1044917586854330388) (lf 1409359877)) (node (lf 3691372583) (lf 126453166194790) (lf 3691372583) (lf 3691372583)) (node (lf 121509793849541) (lf 8412580088802280210486) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584194605) (lf 1130534357749841932) (lf 7584194605) (lf 7584194605))) (node (node (lf 1695883) (lf 9060614168) (lf 127555698081814) (lf 1695883)) (node (lf 11745452199) (lf 1008916274136809496) (lf 11745452199) (lf 11745452199)) (node (lf 1745107) (lf 116555749425210) (lf 1745107) (lf 1745107)) (node (lf 7986798647) (lf 138004279935018) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256632915856673923078) (lf 1008906381149601846) (lf 1071984265401319456) (lf 10256632915856673923078)) (node (lf 33539064422427) (lf 7822284264148849655836) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241869909) (lf 9150503904843137646664) (lf 6241869909) (lf 6241869909)) (node (lf 3326223) (lf 999881586956746760) (lf 3326223) (lf 3326223))) (node (node (lf 253975) (lf 1026930675263766600) (lf 127556502732868) (lf 253975)) (node (lf 125907840344261) (lf 94565516656684) (lf 125907840344261) (lf 125907840344261)) (node (lf 6913024035) (lf 1026940568922259546) (lf 6913024035) (lf 6913024035)) (node (lf 3195205) (lf 7453151215494289850380) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1237127) (lf 3473785) (lf 747678906701889556) (lf 1237127)) (node (lf 19864535048) (lf 900805692213133336) (lf 19864535048) (lf 19864535048)) (node (lf 8707854109071898083468) (lf 954863183674900534) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584210991) (lf 1130496975025029142) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288604689) (lf 1008892087498440732) (lf 7231844337501482516506) (lf 3288604689)) (node (lf 91882494649641645491191824) (lf 119854284357656) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12544308438262509764628) (lf 126450951569466) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1153058410315186360) (lf 138004682702958) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 50031738740763) (lf 112155286781963) (lf 8191237165519779430438) (lf 50031738740763)) (node (lf 483359) (lf 8412634117704157593628) (lf 483359) (lf 483359)) (node (lf 14832804045) (lf 1117002666804592712) (lf 14832804045) (lf 14832804045)) (node (lf 3195163) (lf 882796790993436680) (lf 3195163) (lf 3195163))) (node (node (lf 35736342700049) (lf 1035940073541779532) (lf 35736342700049) (lf 35736342700049)) (node (lf 12027736546106338197510) (lf 8043699245025388494892) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369789637) (lf 1035953265735155812) (lf 15369789637) (lf 15369789637)) (node (lf 3342667) (lf 693631313126834188) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1400971) (lf 3506559) (lf 999880487445512212) (lf 1400971)) (node (lf 33538124898317) (lf 1035922479140667416) (lf 33538124898317) (lf 33538124898317)) (node (lf 16040714443) (lf 1035927977370370102) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792662171728) (lf 1130514567479771162) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10134659219) (lf 94567328596012) (lf 909828290133966874) (lf 10134659219)) (node (lf 12282388627) (lf 7084324429206577840156) (lf 12282388627) (lf 12282388627)) (node (lf 1745097) (lf 8412634137495366893632) (lf 1745097) (lf 1745097)) (node (lf 210014640652382) (lf 1130534363252768862) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 15944730714125) (lf 7516667915) (lf 882806693846089776) (lf 15944730714125)) (node (lf 140750441808032) (lf 9150566931048665137180) (lf 140750441808032) (lf 140750441808032)) (node (lf 1008928926708908190) (lf 1008918473831350348) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260711) (lf 12348604424) (lf 3260711) (lf 3260711))) (node (node (lf 1008894837821505680) (lf 116557293158484) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 58829979623499) (lf 981879283881033772) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805324288167) (lf 138003608412254) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440987) (lf 828755799320117260) (lf 3440987) (lf 3440987)))))))
set_option maxRecDepth 524288 in
private def p40410 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ce49358df3185e1af44bc86e11992310c99986eb2696140467388770da6397442c885710da21e49a387fd0f3e0dfc18b81f90d26334c2b591ee90ef14046738df30d7a08dc1218cdf0da6215c43c887709fa1b84664869f0d2e334c2b586ff0c9e18229a5d26b197a4ce473186e1199214fc25c8df3185e1af462193330d2e1a8419b8ce70da6216443687fd0a424d262b384faa67330bc18886bd12f225f43708cc918864ccc3758aa726720df41bf833719ce4d24089925d197a04bc0948b3502ea39bc0ed84fd19a5497635684b90a7e497238ec71d0fed4d269a38e890292391a9a3c2bb24c14ce6617897d0dc2332462193330d46074499c81c502ee05cc08081f90612334c19b856b0a7a339c35691e9096a162a99ccc2f062204d462193330d2e1a8473c8e7106e24ce41619345a62e13ea9a1c6b50da14d0614c81aca67f21b43fe533d829e382a99dc14f1c19216e42e885aa6531cf40574e639cc649ac73c47f190da1fc2621c36718864ca299cce871cee1b8437e8e8324223a0499bc67b19c94cd65de835717a14cce6218c96a6574cac5de53319d0e4cbe37e8e82a65b310c617532b86b62ea2621c35b06ae310a994c359185d4c9e0fc837ea64b17ac337532380fa09d41398033018e497a935c1cb24d54c8603e86e10202066c0ba52a581ca4a9298fc14d0296391494e8e28a63b11ec33a47438e86219c390531b9cea189473f5213a426383298cc6a10d2e13ea98bc4810ce94c5623d80cca62712042bf531188e23a92932c0b501764992987c3071c0d4c362308674a5574aac985c05b0e761dfc057866904914c261359307815e1c343c55305841617c4124530390aa1df2980c0f70f394bfe72f8e491c264bf60a5813aa5f7036c06a8e02a5f31dd4391c8550e454bde02c813ca5eb189475352f3829a0792978c4731d491e7602c879ca5df038c05747a190f21e82976c0ed0b520812953c0db01aa4a9c9398e02a5d71b8404084171c6e10f477552e981be036c70752e79d4e17c477452e590ce1caa971ce710be239f2901c6950dd2480c42852e1a3da207293ac5d30d2a49d440e52df81d24b76025809ca5b71dec96cc8670f154b5e0d8817d015e023496ac73510ca1ca2969c65319bd49ce23b9272a5a311bc2398ee8a59f1f4438cc0af0e321cfa388c711259b1ce405752cb870a4b2605783d90e724b1e42a87caa58b016c02e8ea4a587082413b52c18be24afa939c07b0dc249ca95fc38b07bd4af60198276a5774a7474652b988e63b1a935c07d24d54ade3a7813a85bf0b7c05747178e2e11a471052b5810211dc06652b3a55e02ba956d2ad015d4ac642a874ea55f1d3c42a8738a55b1cec955d23302751e7605787390e221d3c0a0471785564a9c71080af0cf60b7e39e82df0e2e1e72954c07500ee39d2953c0e301b63882952c07b033a4992951c8650e954a2e02c928aa4d349a438f52a1907e1d8a94fc1b902754a760cb928ea537096c76a529990ce1d7a94bc21704ed485620e86e1088610f47778ee71df60174232838507c64a4c77f847d0afe160490a529590ca1f1a949c46500ba06f43eec0af0e721c443e583d68e2b1d7c386c8670e6d002e0b2875f0ec61c3438a87370fba02bc0058404a5231dc40f3528f8dc24a3603e8172a4cf499c0be807b1c7d4a2e07b9289815e4a1e39c92858e221d3c09e528384b63aba940c0ff028d49fe3a8883f0efd49f63a588650e3d49ee0f29279823a1dcc93bc8670e8549d643c8850a4e710f420b5229810248a2938c7170f0149be4368832a4d71b84935526d80fa49ae0838176a4d3219439a526782f205ec0be8e571c7e4996024809ca4c711c47775261842a0942424c6810e371c6c424525f8dc2088603e8176843f087c11086aaa4bb13643fb86d30e3b1c74430525b8a92076c2c5525982ba063292bc2f7061149569158038a4a70b646085251842e012c11a524f90f21e7a926c58924971fc44368810a493155437b47698ed21fce42e87f28eb31c743ac47fb90f21fea16ec69f2411077e16e81df06dd491e15f8270a48b157c32383c108a9210e37f867f10ee21e442152438d9e49062c484b590b6217440944ab895602e425a523f803e00d41e4523d8de6156c1bd8200a4771c0430d5239816a02e42bf47a590ca1e9291bc0b9019207fa91ac7cd246720fc3a85231817e031401c522f8d5e175c916c6e910422174437522b8432086c355522988fa106a913c6dd0a2148962ad845aa447118c250522181fe04ca103c55b08bd080610380b50401487e32586f6a43b167c90dc47909654866075921786e20baa90ac3d7093a1f1c2d6c8650fd1169615e86768b3b16b42d286f68b2716742c986f6a427387c28d8e228b2b07240fe81ff0e0a165437b520f81020e4490752118392167c23c857ea41f10dc23b8412a41b1324265920b846608ac01c52098ac61bda903c54107fe18dc902c51f0dd21fec901c87910d1480631b83ff0c5947fe35686d10ba647f642c881f90da207a8fdc28323f31ba43cb884b10e147de32591f58ab61bda8f9c6a90d36072c19451f18a820ffc29251ef8a7a14828f6c87910ed47ae35691e98d721b4a8f3c34f06a22f4a8f2cb4b069a2c428f1c4c3098a00e28f0c63f05aa1a1a218c63d0a8e10c2367c6ad0d9d477e24884971b05) (ReplayFast.packedGroup 6 0x6bc06380bb00ae4a141a193b2a5e34ee4738807506aa053406c81af018e02ec02b817d03ca4a143bb8343107e3a74397827304f200f4045528581ee01d43a58162988705e40f292850ee91d2e942876086ab0d641b3814d01b24ee40d7805706aa1dfc738807526c21d2c3a88865107e1ca439d8c43015e4ee4738807506ce036405a80c705923a7c96e82e51c5e09e401e93bc98870db49788e9e8eff4ee405a80c704b61dfc1758e768eff06bc12d814d01b2015c03a93610ea220fc39d877f271a310a9dfc5eb0cf14ef60be808aa7774dac7604c43835e0324063938304160ab40578249257217ac33c8ed486ab0d9c0e893b90dde06a41aa8c4300ea1bbc0e893b90352015c0a681af18864d8412d874f10aa1d8407b8179018e058c9dd938304ca4dba9ddc0c72665310e9dc80c704b64ccc73b43558dde07449dc81a902f2053406c8135035e032405d80570dc239c403a80f726c21d2c3a8874f10ca20fc42a871f0e761d840b1816506aa3a9c20b927308863a947548ea307ce0104037435580ea06bc3518697065e310c1aa8401015d4ee60e693b7a4d64c629dac6251de54ece94b8e9ca76319d475753af807a00fc71793211c8d4eb615b8ec0a7570c2c930c0c7018249829d4c3e507b14e9e2f58252a74b161425153a386ce0baa9d0c0c9018e4e7e2fe8678a73b11d4931539b8dc24e661ab8c26a72f015c0a6813ea72b1bf47605393907e1eaa9c8d36b1d154e3e05a80c701b20344716829905d14e3605a80c705d54e2e1ad895aa7130d9c13c82e4a70f0c447304e55819e03640688e6f1c560dc472a466383664a3c370807d02ee040437781d1035a039c0788179055a082c03b813b0e961d44432883f0ee21cec3bf81e7015e09242c086e100fa05dc01384610cc603342bf82bd24c63bfa9c2d2b10ec11c3600c80af0e1a1c2a3c8c80b0f214e0e758938180fe4a5a39ec20b0e7a0d941a186fd26e63a1a39ec7a90f5a2154405877d0e7a092405785eb08ea1694931537ba6f63a1a9b5c21726d54dfe06584b2a6fb1bf4340537b86863b023e0c8550f814de61fa83c8a6ef1ebc3e8537580f60a3c13952f188c24bc47579373857a19d296ad2d5015d4dc639b80ae8e2b0d0c057871502c516b605784a30b5a1cd23a1c03f00ae03640bd806f0e8604729b7c3431d614db603f8876a6774cec1b7536b80fe390a9b4c34302c54d9602b80d126c94d9e06c80d11d1a4b747165365811601bc9b1c7230e594d8607b813aa6bf0d0c134534381d64d0a9aec061268d4d0e93586a30d2e4cf41974df380ee09a23c3c69315221e1c9a18df2a6b31ff412e926910bd4d0e935807d0d461a5c37681c5253a0ca41978877054203ac1b8933c8ffb1ab49a1417380fa1bbc37082bb05ca02d4073817324be04040d64787952249ac03e86930dc21a8c3c38df303a207140b9819506121ff41998d33183a4d6c3d9885d0f0a4d629adc34d059e0dba3c3c6ad152249ac03e86930dc237cc0e28173032a1ff49a1885f10961e1c99a93598d461a5c9ac825d046e0cba9acc2cf05a634c2721c2b904ed37ce3498df30662390a98fc05701b206cc0f2813b1c9b4ac43ba4e4180fa1b840b986ef24be04040d6808324d63902721ca9124d61a4c35186970651390698f8e41029e396a6f9ca9124d61a4c351869706522a44726926b1be649ac7214e459be6390e72d814b060e39126f9c14f029a0c1c7204a91952237cc721535786620ca29aac0eb05d54d4e3f793518f5e1cca9a7c307064d4d2e3c8873190161cc299ec2bb05d54cce073829905c94b7603d80e705324b72548ce791c1a2a4434993331c994cee42d87b2a667044c377814b029e396473781c7063a39c412d8e7701d607f40d58e5585320bb238cc7190fdd3936553835715692a4608987fd0d2521de10e82bf04ed1ff6351833106111a4e72687fd2696390c349933b10ed1ff672681d126961a4c37786e100fa4cf43fe81cd02e606b40418a9110ee4c7c7034a918d264d2c726934f26791ff6349934b1c9a4cf41ad87fd1caa052454847fd8dc231a40e88c4326661bf42b58c730ffa395c9a7c14910ed4cf69358e41267a21da9a6c2bb04a11b4636893398dd22164436886aa4d3212c3c34e4d9c9a0d6c3494e4d9c9a4d32731c0af24d201ba726d34f129a1b84634934b0d264ce462193331cc6390c0e2925f02e600cc0fc8e4d18e60dc42b58e4b1caa096c2bf8e4701960942731c69310ee4d3c99c8c432666052c731837126a2396473b81c704b6051c7388e85006613dc12a85fd26614d464a686e118d249ac0e2925f1cc205cc019825b03f2397463982510ad6032c2bf8e6aa69f1a4c1af835d129a1b84634894b18864ccc706926b038a497c94e8e0b02e603c470181f918e615ac70b8e2306e215fc70a846101aa1e729a6d34b1cde39149358e5b1c1e052c548534b9be649ac080925f039a4c6299cc35b129137ce1838e7890ef0d6c548469398864ccc3708cc912f24ce43498e5910ee03fc0a381c7039e3a0c37e856b1d0e1ff46694877a6721a4c72c887709ee3a0a43bc6931c861b846648c432666159c37e856b1d0e334c3fe8aa709fa07e465e811916691ff637786eb06fe16bc3cfc2bd26391a4e99c897d0dc249ac3498173018e03240e68e6b0dfa1b4e33a8e6c8d27)) (q (ReplayFast.packedGroup 6 0x58405a80c70686058c009826904f20ba29ebc4eb0a214f5620e8416a7474ee4034936d2552498c0d78057277a4ea4057873b107e1eac0b093d506864e8a9eac17900d24db40b08e8b02fa4b7471853d3883a12729e8c14b02794f3e02b814d02794e8e034936d275206bc05a80c7018208549d15285a50a4e3a9d1c25106164e8c1b253cd816a4f2e06382e8a793095c172830b06ce0d929c4c057015e1cec41f87ab0e7221543e5873710ce1e2c1f2838507b217ac129825704120c2c134938906c94f1e10982110c8a480a9e2c06926da4ee49d9c787275b4c6c74353ab8c4a102a942d3b900d24db473a81af00ae073c72f814d26c24a141a981e4a7530abc9d6539b8e7221543e58383006e015c1f293a707b14d261858250a4c74ef4034936d277206bc02b847308e211949688e871d823bfc77d92730392073c71f83431d3639b40be814d25093b4e20d8eb88b5b16142d647a98e461fb20b0c1610192031c3d492b90cea3b52748c17d165139be1a892029c8b0abc1a18015002e05a4201826e8f534ee4034936d2552058475882af035e015c0578ed30e7221543a793b902c239dc03481af00ae4e8476a87a91d1a1bf476781cf1cc2053407b93ab02751ea60e4873d8dfa3b3a0b0c0c9018e19d43d4806926da0aa40b093b9255206bc02b86eb24c61cf40578e910e7239bc745837f10aa0d0c64b87cb0c4a3912748c1c902c201a49b682a90f52498c9dc92a9035e015c057873b107e1eac37e93491d7a0d0c7485263a77201a49b692a9035e015c74d937b03923bfc93180af0e7620fc3d58e91a7560d923d4c06926da0aa40b093b9255206bc06480bb00ae1b843d48e871d364dec0e381c91cda3bfc07b9263015e1cdc39c886710aa1d7c3e581690a363bd420d8eef07060e4473cc3d707ca3b9a3d4c057277201a40b0936d05524aa40d787a92736189439e80af0e7221543e58e458e7a032405d80570dc21bf43308e4503923a5420d8e9307060e441ec83e51d21391606480bb00ae1b84779841b1dda0e0c1c88e788e7b1cf423a8e448f534aa454887a927373a2c0e4938f8dfa3af23d4c1af06861bf43d4878b10ce1cdc057873d1c8b11cc0e48eec8f530b3c136416182c20b6403480c9018e19d437581d106fe05841548e45042a01a49b693b926f63a1c0d780c70182015c1288edf06160c741b28e6d0f52053407b92b790aa4ada722c06924c24ee4034936d255206bc02b865d015e1cec41f87ab0e6a21943b881d10dc20c2c1b28653152234641a1815d1d66079418e8e4482c31bac0e880690192031c33a837f26da4ee4370938f059e346c64c8d3104ce3b0473a86fd02c205741ad8ebd039e397c98fc14d263d4e3e034936d0192031c33a82a90dd607441bf93b9035e015c1b692a905be3264698866726f54b469688eef08d63bd272cc735015d01a606480c70cea01a263fc343198501a60348355856e0acc757406998fe01a40e38355018e02ec72c8eaf1d363bfc9c79391a52e3b029c7d3b91d0e01d40d7805724c602bc39b88670f161d7c06480b501761b841a1820b04d209e4933816302ce0054001851b1dea105c20d8eef083a0e4496b8ee71c7e0f9493992931df5396663f835527721bf47558e831cb23af41a1938f08e63bb29c7ce591d7a082c9dc8e8300ea06bc06480bb00ae1b8405787370e72219c42a878b0f9609bc3128ef308363bb41c183910be239e69d48ee49cb3031c05d92969cab39c412d8e768da71b843694c7f80d2071c1aa93b9018e1b8406c80db01a203747378e991d363a347168e9726ea49cc74586d39d2a0d0c312851b199101a603480c9018e1b4c03483550dfa39aa1aac06927721a8c34b81cf065e396472e825b1cc24dac72f8343277a39b41aa82430cc230ba1aac069039e397412d8e61277a4ee472c936b1cbe0d0c1aa869f0d2e182466f4355839e01a472e825b1cc24ef473693b91cb24dac72f834306aa194c67043558d3e1a5c30440698d461a5c09a835518fe4e6c19780688e7b11cc749406986220acc9dc81af0192015c12d80691cde4d2473c8e7706e24dac72a892d0e7a39d2034c25b06220acc0d780c9018e015c03a80691d1a4e3c9c8820b06860d943d487ab10aa20fc3be930b04924efc74d406984b60c4415981c900d24ecc76d83711d9d01a6063806906864e0c9e2837124ca05742b58b1703e230f29e2d36b1d6501a63708069184d4f0e09784ee90a721b44298694a7370d9c63f83550ae24e6c9d947318e621e029d9c0b5018e096c1758ecea763082c1a1827904d14e6e0e480b5018e096c1758e8ca6933a0c0e48e6e8ae304d434b86a1269101a607b8075035e15c42b5879d1852140c543806918414bc61ac939a98ff031c0648c7f276149963708c3b98760d6c6474c7f86aa3a240e4877f8dfa3aaa1aad265276604d43518697065e0d549dc80c9018e1a7c3bf87870cea3a1c97186090ca631fa3bfc1af029a036415981d10192031c02b86e10dd601d407b9361263e1d443a7883f10aa1dfc39d87a906fe02bc1b28675068605749dd8c690caa31aa932d3b327720d540a681af00ae39c407b936125e24c7c3a78e2f02f205ec42a8e470f5249941498e9d055e4f061a18364a7674ee41888e71276605ec72383071d414ef606480c70ce94ece9dc8e71029a) (q (ReplayFast.packedGroup 6 0xf9c772920f1ded3a6604082b9252d056e01286d31dfe3bcc0ad80d901b6034474c8ecf1c7a37fc75e862506864dd415d92191db5500632c8ce4a6eb3aac77f869f0d2e3bb4949c6091cf317c466f4dff85724dd20adc6d31de600943698eff08de01d402b81bb056e02bc39b88670ebe1e2c3ed815b26da3af431283431bfe09bc009816282b700943698eff08de01d40dd8057056e02bc39b88670f163aac0ad8ebd0c4a0d0c105826e82b71b4c75580251dfe11bc03a81bb00ae0adc057815b07fb096c767415b80fe1cdc433870b0e6a219439486d300ea015c15c937504e609dc71e8279041200f4a01808b07fa056c00c46d3804a500436992931cf14f5613e93d4a52706f403a941305765034a0982bb2525504ea0982af282a4a4e37e939d055e015c057873910aa1f2c39a88650fd21ca47778ed52526020437092631df609f423b93d5a7aa500aa0ac6fd00d24e449ce8057015e1ce442a87cb0e6a21943f48eef25263beaa02c0b905d539e6a008025280a020437080cb08360e441c182a3273a06f403a80571cf202bca09c0d101ba1bf49314e798dfa1ce442a87cb273a015c73c8eeea8230f941eb539181021b849c85405804a500436981bd00ea1bf4a02540f8722039c22f5405a80a034406e9262a80b0abc9ce8057015e1cd439c886510aa1fa43e594070dc23bbc040939d00d24a4c77d939188ee03bc769ced308354a4e02b83e701021b842b583d7093a0e0c20e84189723194c32c92d302ba2e42369d401010200949ce81bd00ea015c37086ed2722032c15184170836107401b802307060e44a02936d05763adc75a8eb1252601041f280db0da602bc0418735054221943de83af2817173c11a5405a722501415c940aa81b036c06e8e3524e63b32a05c02528131bf4a03d29b1d5d50160129394a7230094a0086fd2721500e01e808ea72302049c85401804a146c9f5c6fd1de9009601293eb28024f8a9f5c02528024c7401293eb28030af416193ff9d9e4ff612d8eaaa7d74fac33a53f988c6015c1c593f8a7f7015c9fcc3e707b14fae0128ef31dee009477683e7071602fc23180dd00ea015c0dd92971d7a0abc057873910aa1f2c1ec87118bd619c2012d3eb004a0b0c15e82a3019602f428d81bd00ea1b849f9841724e610dc20d83831c6a19bc2f593e700ae11c438893f89c6b036c0688e34a7f3015c3e583d907ca3a8c12d8ec4a7ef3ac49fac25b1d394fce16182bd27894fc613d9202a7d7009416182bd0546032c05e851b0dc24f1420d838327d54fbe3f4849ea7d74fac9f6cea904b63b329f5d29327cf3a949f2c25b1d8d4f16764936984b63a9a012d31d27c64f1415793eb0a3606f4012807500ae4da477880f701ba119c05787350e6e1ce4432886710aa1fa43af878b0f96058c33a8ef108ce037405f80c501723ba41f393a727ce09a29e2c51b0dc24f949e2808108fe00ac20d53eba63a017c01293c5055e4f8c33a80750a363bc406e81bd00ae119c057873910aa1f2c39b88670f161d7c39a88650fd2017c05f80b91dd20f9c9d3826927ce058c9f4c01507ad4e9e02b8209002e082c1ec93a71d4d4f9e0bc86ef0dda09e49f3809d0146013422a53e79de2119c71c80890ad612729e2c51b27ca4f849e28eb6a7cb4e0475c4025804a4f929dcd2d501153b4e01580cc804b146c3708343277200a4012802b0186031413b8ed2a7cb0d0c0b08ebca7c711fc33a53b986864ee40b08eb6a7c301fc1608277006e1b8423f841aa7730d0c28d815d02be01d403480570dc211c49f093b9090a03b423d93df1d721b4c040841701a200f4066841d011a0a8c96a53b98a3601a437786e10dda38ac040847f082e106c01b83830722117c9dc80e5252603341608ebaa7c311c428d807500ae1b849e2848508f64f7c75c8e8b0da6020420b80d9007a107496b82a30ce94f7e23d93dd858219d29e2c51b00d21bbc37086ed1c56020423f8417083600dc1c1839108be020c9dc92930da60b0413b529380ea03741f39292a7730a8c15480cd04ee039c7584e2b9d72058603f82c1252d01a606380c92772058406880dd00d238ac74092730cea4f129ecc6751ddd4d9e2d484b280d34f6403453479c7a49cc77b52639c7e49cc77d46d39d7a38c475d851b24e63ae2034c16101b2034471680dd1d2e49cc034936d1d164ef474d80db1d1a4ee406086ef0d461a5c3698e99039e4d9c9a381a682c34ee493181611cf94f6e7778e9325a211a40be92eaa78f0d0c0b453b58dfa4ed2933ce9b24ce0d0c13c8169002609a239fc73f015d0586931816103924f6a6ffc5430686189428d851d1c8a09b413784071bfe1be41a893c6a6d339ac28d8e668e971bf47764161a7ba05840e79263277201a49b692a9035e015c7498e6526d203dc0a6874aa6d3399475b80f726d10586931816102f23a4c0be92dd1c6d4f7693193dba77a4e6e77686fd1ddd4a163298ccaa4c701a49de93b926da4aa493181af00ae4ea4057939b250a4f660e381c926314e8e9c78ec0a68f4d1c1838328a737498c9de80692772032406380c101761b849e2841b27360e4473d5285a77201a49b692a924c606bc02b93bd275202bc39c88550e9e1cd4432877127464f6476092851d154f669d193b900d24db49549263035e015c9de93a9015e1cdc433878b0ebe) (ReplayFast.packedGroup 6 0xb1406c80d101ba38b403d80db1d1a3b6c1a180cf00d21b84055857f240a2e44939859b1d2d481603082bb019902ae012847d015538b63708e3b242238b25c8c6e10d3e1a5c9b986091722484474a8e9b1d12189473c4b919de23bec3128b909d1b1b8474692111d993b6e3708ea324223a2c6ff8e2c9d4738ec6ff8eba9d233b046ff8e3e81570b1406e80d101b602ac012805708f24a6c7788ecd1c760e2c6ff8ebb0686189428b88670f9201aca0083d88a2f1d7c3c587db0a2d2e4634f869725263aa2162c02500d21b847518343058a11f42bf8edb1d222e449ec926326ea48143338eeea4c711a49d34b91804a11f47528b9126e64f925c8c6e108fa055c377869f0d2e3bbc304846925d63bac041921127b606a45c88b369d233b6c01282c508fa3a8c1a182af08e611947489375242b1b8423e80690afe4dcc2cb93ec9d230204370802508fa106c1c880690afe105c03a81570dde3b9c90a92631df60f9490884a71d3606a47484edb8dc2009403482c508fa15fc2c0808108360e441c18417083a3a8c15781bb00ea015c05787350e72219442a87290fd21f2c76d8ee100824c9475293d91d8e4fcc975827d011d4fce1f4849ca7b30204370841b072200ac20b86ed05764e4406680e7040d4c9616280810dc2009423e841b072201a42bf83831d460abc03a81bb00ae02bc39c88550f963b6c771c3fd09ee399276dc0571db60f5c1f285971dc50b16162861d1dd2009475182c50c3a0d0c231840126494e9e9ba8eeea64b11849029207a6e64b42902c6e10dd63bac76392111d260dfc77ec36d192d1876235846525a23bc49f9931c858b3a8c15781bb00ea015c057873710ce1d7c3c587db058a187428b8ee88c3b0b1401285ef1dde4dd430e4dfb857619d230ec0251d4a3bbc9f282bd0c390ff60dd807507f918769ec85ef89023bba162cea3055e01d40dd8057015e1ce442a87cb0e6e219c3ed878b0ebe0d0c012856700d21b8416285171bf617bc2bf8df10c3a0f5a6f8c3e70b2e3bc230ec78b0ebe01d400a8017071a058c13782690a860d4430e92048bdf3a8c15780750376015c057873710ce1d7c3c587db058a145c6fd85ef00c21ce442a87cb0e6a21943f48343004a159c06584791de20f9c9d3826f04d209e437c8ec91dfa09ec33d83d9093e0e3490346f98172147606582e88a2f0d0c15781bb00ea147428b8e450c4a101c137897d04da107432280130426084413c86f902c605e41a88089240637c402580a48bdf0b143278ea3055e01d40dd8057015e1cdc43387db0f161d7c1a1869f0d2e18242f792d3a5ce37de9698ce08bdf193c34b869f0c120d0c15781bb00ea147428b8e450c4a101c1378cdf04da1914009820b042608442f781631bee39ba162c025058a4c9477a941f89024dd2992cea3055e01d40dd8057015e1ce442a87cb0e6e219c3c5875f004a01a43708e452846032c161857f07ae0f9c9a342c5a83e0b149e24833906621b443d86fe858b3a8c15780750376015c057873910aa1f2c39b88670f161d7c13280251c8a3b6c94d941d058a4c941ef54239d460abc03a81bb00ae02bc39c88550f961cdc433878b0ebe00947228edb2839507e012941f0da63bd2a0fcea3055e01d40dd8057015e1ce442a87cb0e6e219c3c5875f004a01a43708e451db64a6ca0e857f057a4d1aa0ec06900ae1b8494d857f07be17ac33c93478b2e3bea94dc47909023bea76dc057283d3a8e0dd802500ea1b8494d808108fa106c01b8ea31d6a21dc9f0827705724f9c23994069d6b0204370847d08360e44034857f082e055c37786eb1d6e3ad4239846507ca3b0475d927327c648442538e3103520af4745837f02fa3ac41b68b3a9d471b8423e808108360e441c1803700ae3b6c43b93e104ee0d5415c80af0e7221543e5940727ce015c1eb83df07ca17c47514edb8dc211f4040841b0706015c75b8edb0f96215439c80af05464f8c9d4529b804a4d1c968929b056e06ec012807500ae02bc39c88550f9650749b68eb91d6e50869b6838b28423b6e03480570dc215fc1eb83e71db550861c5936d00ae11e475d941f87ce0f5aa0ed29b004a50549b593e7056e06eca0dd3c500ea015c057873910aa1f2c03486e10716505c9c080cb0afe0f5c1f394198b2e3aa2a0bc38b00ae504e057873910aa1f2ca095415856e01d40dd8057015e1ce442a87cb1d723a7475b80572581504e2f883dea53700949a38ec100fe21dc75793bb2535503623c93d58b2e15fa9a3c481268e4dd61618674a68f120436993dd27ed4a5e23584651d724f7c7784ee585520acc74f4edb8b2e3aea369c48126e50ff607b815b86221e72012c0250da6056c1fe8e999db601d40dd83431d313b6e06880dd268d3a6677f82b11db61b8477684730102015c05787350e72219442a87290f963a6494b8ecf1dca3bf477b927308ee4f5471e4efd8cf619846724ee580ae02bc39c88550f961cdc433878b07b2005c1c28efd04d23b9410a85e500a609e411a52979db63bfc77684730562015c057873510ca1ce442a87cb1d32018439b88670f161fa403482bb27223bdc94b93fb0bd6094c104866104dd4a5e15880810dc20e0c00b841904de1074329849e9d333bfc776847300ae3aac2f883dc87fb1b4c0ad8ebd010221dc7558e9907f93b6e3708eed07ca)))) (q (q (ReplayFast.packedGroup 6 0x4db403a80570bda31fc9d480af0e6e219c3ed835d18fe0b149b6802500ea4eec74c847908fa4a6c1de8ef098ff120423d8ef68bdb0d74162936d004a015c63f93a900ea015c057873710ce1f6c3c5875f01720d7416282bb00c200943709217068633249c4816902ce1bf437d8ee7002a004c07e80fb1c023bec907826927d60d4431c86270bda101263fc0750dc211fc23d8ef11bfa3aec1c582af068602bc66487370c46189c37d88670ebe1e2c3ed81691cde059a1aec1bb06ba0b146fd8c7f26ea50969b6802500d21b84776857f1dde4f6475b8343199250863128ee89bf70d74162936d00ea015c1f38c7f1bf64ea405793c78e7221543e5873710ce1f6c3af82c526da009403a806900ae1b8474c857f27b20f5c64f8015278d3a6601280751dfe3af474c83bd1de531fea10835d058a0aec9b68061004a055c03486e118fe03ac066896b0dfa4dea63fc5670dfa31faa10c35d1bf737ec16253ab9c9a07aa1dec38b27550d76162936d06ba0ef401286e11dde3adc1a193c9a50a33221dec1bb058a4db41ae93a900ea015c057873b107e1eac39c88550f961cdc433878b0ebe0ef405c82bb00c200949dd834302d2005400993fb04d217ac13c93c8a7774db475e847d193f1ce442a87cb26da508475c43bd86ba01d402b80af0e6e219c3af84850ace120c1f380b9017e0b1415d8061004a1b8490b83432712327c0b381690dfa3b9c0bc80f101ea0e4472b841900a20ef409952178dfa4eea1aec2c526da009403a80570dc2120423f81bb06ba37e475b8eed1dd20d0c1578cc9015e188c31386fb0e6e219c3af878b0fb6059c0b48e451cdf10142a7801301fa03ec737826886bb01d402b9217015e0abc162936d06ba3aca90bc47f28490d7623f848101720b1415d936d00ea015c1ae9425015e485c1578e8aa84f0dc4102435d890a0b149b6802500ea015c37786eb03a216bca1280af06ba16141578ebc86bb1b841ae8cc2a84b0b1415d93478e22499e39c88550f961cdc433875f284a4fea771c6e124cd17b62a79202858b0b142f684611dc64dcc9a393518dc211840349426a68f1b8423080690afe11cc9a34ee39dc64e7477f847327353b8e23093728bdb17b41628ee3037601d402b806926e60d54057873910aa1f2c9a893db0dc2509e2bf85971dd54d463708069268e15fa771c0250dc21a7c34b847909024a6c5c88ea90c12499a2f6cee326e64d440dd807500ae3b8c9b983550bda02ba961c0ef1dc117b61aa82c5004a1b8434f86970c124e6c2f692678be237143298dc68bdb1cdc433878b0ebe06ec01280750dc23bfc7008efb277603bc1a1820b1992059c0b48269198e1bec93380f501fa03ec13c83510c7217b49018e5703024a9471f4ee3858a3b8c1aa92c32735505677b86fd1df54b0e34f86970c124d440dd807500ae02bc39c88550efa032c05f80250dc250542f88cc706860d6c37e8ebd25860922a0ac1bb00ea015c057873710ce1f6c3c5875f004a1b8477f8e011df64eec23b93eb0686082c7228cc902ce05a413492e7880a188c31386fb0a9e03f407d8e6e9dc7032c0dd82c500ea015c23f847b1de23aa4775838b056602bc39c88550f961c441ef4e2b8f921f4643387da858b0b14230846508d24dcc77742c58fa20b149b983551c553b8603f82b9019938ae9b980750376015c057873910aa1f2c2048ee31d4937fe04084168813015c1f38e2a858b06ec3e8807500ae120423e8355015e1ce442a87cb08123a941628ea6881301d40dd8057015e1cdc43387db0f161cd4432872908fa032c05f802525ce0f9c2f78ee91dc210242028625000e37fa973c0750376015c057873710ce1f6c3c5875f090211f401294151dd23b849738404a82b01d40dd8057015e1ce442a87cb0e6e219c3af8025282a0d0c9f4d3e902d150569dd936b282938de2338eec8fa338dc3e8937327354ec607581fe9c6f1f4402b80251c6e4e6a9a8ceab0dfa3aba71bc1bb08c2032c05f807508fe3ba475282b3015e1cd439b886510ce1ca43af878b0fb63b8420280071c8a37fe75b8dff04e638dc13c808e9dc30acc05c80bf00ea107420f84231dc238dc6ff804d1d6e4ec405052e7837601d4722936b1d6d1f463e8937306aa0f9c232807500ae06ec057873910aa1f2c7154e899d3a37fc7174c7f890a1bac37785af004a1b8477f8e9b2776161463f4e2b87ae0f741c1838b28324b9c77a47d188ca121403a805703761f441aa8483015e1ce442a87cb0e6e219c3af873510ca1fa438f81bb017202fc1f38465004a01d403480570dc20f5c1ee8383000e005420c806f02d2059420e834302f212749dd858103b617c40ff8e888fa311fc0dd80cb017e0f9c232807500ae509c05782af056638ac74e838b1bfe09cc1eb8e2f04f21f4421193512805509e02b87370e72219c42a875f0f960f5ca12c1bb004a01d400a838b02d20d0c7155423815e1cd439c886510aa1c7c3e5806f000e0f5aa0dc0e724094f6e23986e100d215fc02b93db07060e2ca0c92e71be20f72a0cc6e127cb020420d53db88e61b84034857f00ae0f7c2f89418a74f096c752532584b63aa2949c73910aa1f2c162c3e700ae0b12716ce95263e399a162c38b07ad02aea0d82ab056a3a7a012c0250dc20b1406c80dd01563bac9088e92972311e477540ab804a) (q (ReplayFast.packedGroup 6 0x5dc73380f102b531fe07380eb03592e4694a871e8bdb009403486e11cfa17b475b473d804a01a43708e7f1d7217b695e817686bb06fc0e18e6b24d63a0a162c7110157015c03c92cf27f1009616280ab01b603741ae80d9004a3a3439e40258156034406e835d01b23a4476d802526da4e3a012c0ab01a23a2406c80dd1db60d74748802506ba1a7c34b86091dc64e6a1aec5ed08f64dcc05580db058a0d722f6c0ab01ba034406d8ecd1d460b161a180ab004a1b840338a9e81fb3b242368ece815703f416280250dc21bac2f680ab273a1dfc5c883431992199c77f921106fe3a6c30ec36d191d02ae07e80ab05864c32055c0ab1bf231fc2f682c5004a1b8437583430c3a48441bf8c8f06da3a4a30ec61d27fa31fa30ec0fd18fe096c98840ab9bf231fc2f680fd08e211ac05582c5004a0d0c6fd92150c3937ee13286e10dda3bcc93982a11c7a09f45da4df981563bac07e846126ea02ac23584711de2485477b4c7f81fa11849ba82c518fe3b1a663d2f124c931fe07e80ab058a11ac2388ec9242a3b3a2f6c0fd01560b142f6939d0efe21dc2398dfa90ef3b0403f887725052e4607e939d01563bec77b847326a11dfe95c8ed48bdb03f42f68eb708e24a5c75a8ebc8bdb11849ee435d82c23ac207ec0fd0156009403a805703760aa4057873710ce1d7c3c585ed06ba331c5c882a9037601d43708343199225ac0b4816718fe004c07a817904d209e413e92eb28421dfa663c35d0bda02ac0dd807500ae03f415480af0e7221543e5873710ce1e2c3af80250dc20d0c664896b02d2059c00a801301ea05e4134827904fa31fc3bf866107bd1dfe72b8e3f009e1dfa63fc6e119924a1477d435d86ba4db47598eb706ba4db40558ebb0bda3b040dd807500ae03f416282a9015e1cdc43387db004a1b843758cc725e249941bf921118fd331e9b6807506160c749808e5e98ff1bf474c45ed815606ec03a805701fa0d7415480af0e6e219c3c5875f0bda0b0c055802500ea1b841a1896b02d2059c00980f502f209a413c827d263a394c71d9375009e02e404e45ed85864db475d847b0cf217f475f4483a5ea3aba1aec35d09063a921aec35d0bda0d0c34b869f0c120b1401286e11992331c33094068eff03a404e45ed81560d740dd807500ae0d54057873910aa1f2c2418eaf1d3a17b49ed877e8bdb032c9c0448384b603f21aec1bb09060d7415780fd004a01d402b86e1015e1cdc433875f0f16096c1a1896b02d2059c009817904d209e413e92df1c5d120e07e835d27be4fd2204c41d095d0d7607e80ab264903f61628ec7058a06ec03a805701fa3b5415b80af0e7221543e5873710ce1f6c0558ecd00d21b841ae936d0906503474c435d9daa3b3439e847927b503f616280ab1d9a11ec9ba82c5037601d402b8ee5015e1cdc433875f1d8e0b140dd80ab1d9a009403a93df1d624dbc2f6816902ce0f9407880f502f23b14725805109d604ca055c2c50156118423292631d8e11949d340fb86860c4461340ab8156009437080fd08124db407d867b19960d0c75b40fb81f610249b693a900ea015c07e81bb015e1cdc433878b0ebe055c760937b1c0103f616280ab1d8d03ee055802500ea015c370835d08124db49ba82a9090211fc0dd8df91dd23bb475b80af06861cdc66488670c46189c37d875f0f161f6c7228169080a004c07e80fb08424fc4134440981564e9c1aec2c51d8d02ae0dd835d08124db49d4807500ae02bc39b88670f161d7c39a88650fd200941628dfd01560f9c0348e370dc23b0433d84a30dfa16042bf8ebc88130d74055807500ae0d5420481bb015d102639c88550f96102239ec73d1da90d76055937503760f9c03a805706ba0abc057873710ce1d7c3c58e370bdb01d402b82c5055e02bc39c88550f961cdc433875f04ca00949b793e886bb0b14772835d015601d402b80af27ea4f8416093bf24cd0d761628eb127c20b0463f40ab8376009416280ab26da0d746fe93a900ea015c05787370e72219c42a875f0f161f2c2f68e378686380601280750dc205a4665801305a609a26fec6e126de4f2476a45ed8dc23ac4760867b1b921bf43308ebd27f211f475c435d837611fc065807500ae17b423f80ab26da032c162807500ae3ac4154835c815706ec1628dfd06aa02ac132807500ae02bc34b869f0c1200947008e3704b63aac757847d06864a4c9694e378d2e1a7c30486e11d3e4dbc76a85f1198d3806162940889071bf476a40ab858a032c05f84851bfa4fdc13b803700ea015c057873510ca1fa49c18e01090602ac9414e0187ce1b8420c841d093e19eca034dfd858a12046fe81bd27fd37f623f80cb18ff0b1403a80571dca0d722f6c2af06bb4d1c05742c580d20b1415d835d08c217b463f8675273a37ee9a88eec98ff17b423082bb08d611c463f9391240d31fe3708ef71de24f642bf45ed88c21b8423284631c6e15fc9ec8ee886bb06ec2f6835d058a0aec9b68061004a01a45c88675284a4e543708c7e97232e443a58eef08f63baa64fc0af0fa21cda2f6c35d058a0aec9b6802500ea01a402b86e10bda19d49d480af0e6e1ce443388550fb61f2c6fd93c71d3215fc9ec8c9f1be20e2c1de941c9bf70b1415d835d0bda19d4030802500d21b8490b8c7f868625ac37e80cd01de3bea2f6c35d058a) (ReplayFast.packedGroup 6 0x198a63fc6a30d2e0cbc18680250f0e1b84375846308024fb4663921106fd198e1868ec681fb17b4752830d082e01f493580690f021b840bb80f11dca096c1868ec9270e398407e80790f39145628c8515240517b61629375058a17b493587c7061a1e0433a82c10cc64f123e3c02500d21b840df81b506ba396c2cd857e8f0301a406c80db257638d2331c38b08d601e477286e100fa01a40bb810101e249ac02b80af0e6e1ce443388550e161d3c9fb86631cba4f4472346638dc201f40348177020203c402b820b003200fc12d8e4a8bdb0b149ba830d082f009472a42c5861a009403480570dc202fc06280cb08c211ec2408dfd06ba105c9358177006603c408082770bde0b147638ee91cca393c03c814b015e1ce442a874f04b604ec9a48ea4858b0c3406580bf0dc201a420b8177006609dc2f7810124d60094240835d08f6031416282530bd617f42f645ef855e0aa475845ed9cde3be2162c30d08f64fb49e28461061a3b94012848106ba11ec6fe80cb0589105e012848106ba11ec6fe8461019639dc73f8e811cfa0aa4162430d9bf201a437786e10dda17b4186936d057631fc7448e01090a020420b841b281e4812186c5ed004a01a4370830d0bde020420d8e7d006a05da2f7c30d1bf20d542f680250f0e01a47418c7f05723bbca10926b1d72397c0df83138dc201f40348177020203c493580250f0e015c03c846f0c4a3a747248e5f02960c4409d8751107e1cec05780d901a23a2c94e8e30861b37e41aa85ed004a01a402b86e10bde020420b841b083a00dc01a83830722497c73d8e871ce24b8c02083e508e60f7c3e387c90f9e2194433880b0f7a1c2c3c083af075a390c01287870c6a16d46fa8057255239d4105930500320c4c18684bd24e917be2f686e100d238b42bf8df9004a1e1c35186970bde49ac63f832f0572165c281859b1bfa39043318e3f07ce37c43128eba9c7f2a2c1ad8a988cc701a4720926b004a1e1c02b8e6d1d823abc74d83110cc538b66fc85ed004a01a43708e2d0102106c01a925f266138b66fc83550bda00943c3806925a237ec63f82b9274601dc9da86e100fa01a40bb80f124d600941ae8e6d1d5e0c443ce80d901a238fa63fc6ef0dc231fa700c025276517b66fc80250bda39ac1ae8e0126da4ea406580c51bf24db4744926b0dc202fc0348177006603c4947817908c21a8c34b934d06160ca471693911bfa39a475d8e8d80ee1e72716c0b9019600943c3921905d60d9c7468e910c4a38b2748ce6d263e3a6a746ce5f263e3a2a744c0250f0e01a47408e8727224c6a700c5ed1c0239ae06580bf004a1e1c03486e108f24a6c23e8e811de205dc312803304ee3aea700cdf90bda032c0348e0127225052700c02506ba37e41aa80cb017e1e1c03486e10bde49ac0bb803301e2040413b873d01b203449d18e3f0c4a3a5494e8e388bdf00943c38e6b1d0d17b623080c5017e37e4012806900ae1b8406e8e010bda0d742f7936d27523a0c9358177006603c40808eb71cca393c03b814b015e4d3439c830b256d17be0128e010bda0d746fc83551d1117b606580bf004a1e1c2f7847d284217b2744c0dd08c2032c05f806900ae1b84741926b02ee00cc078810104ee3adc7528e651c9e01dc188814b25591cf623080250f0e015c39e8077015e1ce442a874f1d1218947538e671ca63942744c0571cda395c7298eae8e7b118406580bf00ae1cf474e8e5f00f20c4405792af25fd3a0e0128e7c9cd74dac98d4e018196031405f8df9004a1e1c03486e11c0249ac0bb8033020209dc9d4848304a617ac735847d1c7a39be1f380dd08c2032c05f805701561cf47338e5100ee00fc0a58e629cd71a8c34b8df91c0249ac24180c50dc202fc03481770066032c129934d065217ac13b93a907ce0374230802500ae0d749d18077015e1cd439c886510aa1c7c3e583d9000e4864720806e8907032c05f86e100d205dc0198277020203c493580250f0e4edc23e84831c7b06fc7368e671c6f189472f4483a752037423080250f0e015c71e8e3700ee02bc39c88550e9e120c02b85f11cda395c729c31125f938f606e8461019602fc02b80ab1dea3a9c39e8e671c7a394271fce9b253a38fa71ec07704160c440a592aa9c6f3b042f88e9c9c030094743878726d64c6c23e932e9bf700949984df9857a19d43cf80250d2e1a842408dfb1bf238047404dfb804a12041ae8461018a02fc3cf8dfd057a01a402b86e10bda39f403b82af24d605dc0578e6501e2040439c8e4f10aa052c3a7813b1bf60c447524df9804a120423f86970d4237e473f8e01a4d613ea6fccdf926da0094240835d08c2031405f879f1bfa0af403480570dc238049358177006603c408082530bd64fe405587cd055e20fc72f8e490ea24f42700cdf926da0094240835d08c21e7c6fe82bd1cea0abc1624df9804a12041ae847f08c202fc3cf8dfd057a01a43708e011d4e1cf473f82b300ee37e2700c02509020d7423080bf057a01a43708e0102ee00cc13b8e371c770abc1598e9c9c6f1e7c6fe82bd05893806012848106ba11843cf8dfd057a39c415982c498ff01f49478177004e040463f80cc9bfb009403480d901a2037474b8e3b253a3a026fdc02500d2015c3708e7d24d605dc732803301e20404727814b02760c2c9a64df9a4d6))) (q (ReplayFast.packedGroup 6 0x389c3128e13057209dc019925f039a198a134c07900b6009415e879f1c42099423180af0e7221543be82690492082410582771c2509a615e871081f703ec9b68269082e0b0c33885fd1d0909a628b826901f64db4012874b0e8e385a3a5c0251c2a387c3708e270e9648443b14747842a0b0c03086970d42094418e93448a2f09a428b80fa8e2f03ac15d82e88a2f03ac15d851705d518760e380cc8a2f00941b88e16858b0aec2fe867084d3009470f80fb058a1bac1bf8268861b085411a4269a6da009470a861d283e09a2162c30d01f60b149b680250dc2389c709846f0c4a0d0c664851710ce1f2470d846f071625dc672865907bd0b1616280fb05764c5a333c0251c490b16162866685a34c1c13742c581f64db43cf80251c260d0c3a340fb81f61bea0b3c2c10cf103ee07d830c81fb32641ad8c4481f701d40dd816701f60b4437082c524221dec39a80fd0f0e1c5c3709211004a388433d878101ca07242cd82048f03009471086ef0dda380c22d84230eff0d5c659473d86ae1cf207ec16701f60b44162877b01fa1b8490887630e691dee3709211037601d41b387350ef61e1c38bc07f004a384402d871704f2085c13a477b8e6a1b8490887870ec700947098e210686189499b474b804a198a168c0251c3e059c07d878705a20b5e0128e0e85a33b940128e110e6a06ec03a80df00b611bc057873910aa1f2c01292c11c350b1607d866684d300947138e131c1e18941a18efc81fb3b9437082c51d3e3ac49b7877f1daa25dc6648c9706b2145c433877b260a3b1a07dc161277a009470f81670e961e0409e878706861b8490881671dca06ec03a80251c2203ec9098e2300b6082c23680fd10ce1cdc3d380af04d20b5c647426980be0d0c0dd807506ce4f04185814701e205a43b1883f0f1e0b4413447818e9611ec37093d50f011e1e0128e148e771cec05747818dd6059c1bf861d804a1b847098e151c1e484c1a1861c8e97059c3a5475f88c64bba3a5cee5037601d40128e111c42384c70a805b01c6118c1a1820b015e1cdc39d8867107e1d7c3c587ab04d209e413e8e0300f6012c3a592a501ca381c04e80f502f2058a3a5c34303760094707874706da4f0418884f71c151d1e37586ef0b5e009437092131c463884707858519851cf63708c2f184e0ffc6114735804a389a37dc0251c191b4e07784790199199e0128e270cc71bf47114167a6d6059a28ad2d5011d059e0b385150376105a28ac1bb0da60d7220dcb1506b22c9a189c6fb06760d0428a40fb8d461a5c19780250dc23844705921301f5059e09e81670626105e9d68a908627009434f86971c22387c71383430c4a182473c8e1a82cf4dcc0128e0d0902009418681671c450c360128e1e82cf4b14230813d1c764aa40b388670e6e1f2440280af0a364b14230879f004a388470d838b061a15ca0b3c48108c203f63ed878b0ebe146c0128e111bde082c1a18e4504de03f40b492e702cd0c3624c83d684cb009470780e11c4104f60128e1281fb09a4009820b02d23a9c28d8eaa80d320fc3a34025861a009407e813d26da17bc189806906ba11f427b87c680d31b84040802500d209947778e7d02ee00d420d847d0e950996370808100d2105c1328177006a106c23e93188bdb0f9c241c67b093d0996012805704c9105e012805724d6099673b92a91d0e036c23980af0e7221543e5826528320e0c1c894111cf50c4e23f9374827b0c349f3830d01fa04f4370808100d2105c0bb80350836120c23b847d2829099623e8dfa827b0094034847f283200d492f8e5481fb00943c380fd04ca4db4700926b1c7a03f4132936d1c021b8403e806902ee0404078830d0f0249ac0128787275204f402b83131dde399c7288eb9029601dc2f68667015d17b602b9286862703f4132936d1c021b8403e806902ee0404078830d0f0249ac0128787058a4ea402b86eb00f2198c18980af08da11bc20084631cae3bfc77d814b24220dfc74d836d155d0c4e012878726da198c02b873910aa1d3c18986250e790c4e39c88550e9e015c63f4265827a0c3420b926b04ca06fc7324265861a04f413293691d8d099607e8355061a04f420b831304ca17b43bf846f10ed17b6991827900f21b8403e806902ee0404078928f02f21e049358057015e1cd439c886510aa1ca43a785ed04b64ebc04582931c5d17b602b8e611c96394c74f431386263bba09ec0fd061a00943c3813d26da380493587811c7a4ea42f6475186da07922f6ce010dc201f40348177020203c493592d1004a1e1c02b85ed00f202bc39c88550e9e198c3a8862518ff4f4472b475180ae1cf69e88e488cc738dc73645ed80ae3ae47338e5100ee052c94442c59d923ac43128ed4827b03f4186802506aa04f493582c506ba1f1c2418e6a858b0c3407e8355027a1b8403e806902ee040407880330d461a5c935832f0f024b4416285ed0afe166c28185971c8238fc1f38df11df63aa403c94168bdb03f41aa830d276e04f2162c0cb04ee1cf209ec6970d3e182496880251d0e39fc73885f1027a0d7c6fb413d80f2009473b80db282d03f61629375058a0c3420b926b0f8e0c34162841700fa49ac03487810dc205dc0808675058203c4772805701fa17b474e8e5d1c8e3a9c03b814b027a1d4441f873b18fe02ba2f6c5ed04b6) (q (ReplayFast.packedGroup 6 0x186a72ec03d07d210b40378e5ba6c6023272cc1cf028d395e36c861a9cab0af4174461d80be18723c6c78d2562198a729c2b12599394606584ac9c9f157c37b4e4d868606ec0b14e4b870a0f5a724c1e7011a391e97287729c8b31fc1e64e438a961ba2720c7450e5938f693b811e9c2f385c08e4e37a5624bda71ac42d011938be95192f69c5b4bdc91980189c4f1794712c6dd0c35388e14f86f6834703a40d1844d013d1e863d088689c4317ac30c4e1f806e0f2a70dd22b0469386672692f69c2f4a8c3a04e158fb24a42709c7d927dd384693c81e69c1f4bdc9c281649bf737ec0a34e0d870a0f62705c59d0409381e3dc86e89c0718ec40c4e018fd212726fed22d0ba137ee084830885bb0efc32382dd0bd137e62f283cc9bef022c6fac72d0e8a04726f8c0e9089602826f7c79104d5331e07681fe98ff0e541c986aa9887012c14f8453014130de43788170b11309e07684ac984705344bb4b1581ee050243cc6dd0c311d1e024819d0e8d0cb63658326864b0c9434e832c8f1f1e3c9c98364801701e4005451580e6145243ac2b5261521ce06992d68bdb038c2f640ab88d602aa438c07726bd21b606e93f290d7119c9d243bd80f20ef21fec2b307f9219e02e930490cb11b495f474381ea1d0a42ec07326c921562b1923c82ef06cc0bb484b83664f3a420c46527f520fe039940280df015c03745d58d5e17520b1c07502c5023e039808e84d701dc135416580ea05920b4c07502d10f6e02e83da87b301741ec408b80e6022a203c079080d0f5e02e83d687bf01741ef43dd80ba0f72124c05b0491050602c8140827f016409f413b80b204ea202c07908090236039808c8863124c21844db8d62136a26fc6b109bd137635884dc89b31ac426c426f80ee09ba205c0790815135e35884d684db01dc1364837a3ce47922ebc6af0bad174635785d08ba71abc2e9482d90ba20b23eac85d0fa91e1642e87848eaf21743ab482190ba208240cc86d10d51f8e43687e28f2b21b43ca476790da1d9a387c8550e1d1d1642a87448fb3219472c470990ca1c223ddc8650fb11ee63dd87b88f471eec3d1479b8f761e6a3c4c7bb0f111dbe3dd876e8eb71eec3ad48179032205a401c81910051fde40c87f68fcf20643f3476d90321db2418c84b106d20be425882e8fcb212c3f247d790961f5a411c84b10451a5643c8694905321e4418480d90f220a23d7c7af10191fbe3d787ee8f8b1ebc3e2480b90162102404c83f10111dde41f87768e17219c38547bf90ce1efa374c8750dd121be43986e890d721ac374486990d21ba2428c8710dd11c4e43786e88d2b214434a40198e260062387c70f00311c2e38580188e131c2400c4a91868606ec157836492ef03dc02c929e8ec706c43b1487780c24d32402c07f248d1f7e076921c8827020420940a580f60292050c07b014109460308250882b020420a44198102106212cc06104b10956030825484a70184129425780c2095a13bc07f04ed09c603f827084e701fc139427580fe09d229ac6e10a6914de37085368a731b8429c45338dc214ca0a3c05f028d027e03d809e813b01ec04e40a380f6028a0b8c07d02e105be03e816e82eb01f40ba435d83760d723edc0251c451f2e0128e208f8f009470d47ad804a38623d5c0251c211e9e0128e0a8f2f0094703478b804a380a3c0c6470ded1df60e3877b80be4a023b1c07501ea05ec0b1475f889612ba3aec7070ded1d3e42587968e970dd437b864704691d1e072807b013e02740ff873703f91cf638291f48e73017c0e381468e6f1c148fb472b8c961152331c1bb00b60c449b046278b46188e2d586f68bdf07242cd81fe882f15fc26385388627202c3d642c58de60dea134c7af0fbd03ee39480af90ca1d7200bc711002e03ec01282691c3e01e40e2928f032a05e494e926b004a1b8470a8e0b25f6380c70382a900b206fc02182c501161cac43387370ebe02bc710846d2422388a162c02504f209f49918e1284d3009470f801704d24db42f786eb06fe03ec03c926b004a38549748e0b1c1e01640df836d058a381c079814906260734711846d25110c4e012926b1c160164621928e858b00947098e151bde1b8437693210202380c150925f04fa4cd45e481cd175e188c31383131c4509a60128e1f01f649ac3518697065e1bac00b837f198e055c349840100f23b949358417004a384470a92e91c16383c18881bf015e1ce442a874f261e05de07981490275005e134806101f649ac03e86e10d461a5c00b81c502ee00cc9a6832906e24d0a00bc0fb24d6055c3518697002e0ca4162401781f6055c00b82c58d2609a49b680251c3e384c16286251c4d145e01a83ce802f09a415d806101f6009470f82c51c4e005c331817380fa07343694017804a4db4709862508de0abc9358e0b00b2383c0da80790576388413280af0e6e219c3c587db066205cc13c826b002e101c21193331c050b16162866684d303ec03e86e104d207140bb80331c8603ec134926b0d461a5c19781c5251e065494e81570d2649ac351851706111c460128e168a2f0dc466380250dde1bb47088e1f1c16384c18883ff0c4a145c713879f08b509a607d926b0d461a5c19782688a2f1cf461b441780b2016c72e426982ae1a4c935807d004a384470f8e0f1c160acc0da831104d2) (ReplayFast.packedGroup 6 0x19149c19214a3d34ce48f4538380f601f429d854b0a8e06ac09789f2a6f70d24356807b00fa24d44ec91e910b64dec389853b0a8a06ac09789d4a6f718e44f1537587fe147a9b7c08100fa154c9b7502ba0563eb40be902ca06340c41a1902aa6cb4d944c45373805a007409950ab84ce0ffc855514389721362855d0ab0622450a9b7c4c10a714da603d807d060e06aa86cc6f503513f5e7eb8311205642240c18fc8a08717dc3554fd780f601f486c904303063f5a739c8510e3619fa3d0c07f00fa0d1473987a090932124428536586b6255a9b1c07b00fe01f47ec90db030641129b0c2a126a302f49a8535f8b6a174a9a8c0b105d53bde1ad88c8949f3bdc3154a0b82ba282a48fc91f149e18fc48c491f8c6618e448f534da69a18ec31a8a4ea69b28c43198a36a6970a6c174534984161c229a3c63912994d16259845aa68715ac2905337810201f499ac4c70a714cc638e84d8a65f00b405d8146a64b02f405882e8a6431c6c428531d897240368068712a5274a4c26b531b8d5a1b42988c2bf043a094a93ed27d02754c3e15d9306844b0134050422384460894355530d9022162a985c077054a4ca2983c21504a5102e235838b07be38ac205446f88de0e2c2f883dea60b17c41ee5301882a4f9497fc55511714bf603c846d0fb14bee15981c325994bd606a80df1e0d4bbe2ad84410ded4bae1b882e6a5d303ac973c1c901991ef63de8729085a3a2c1d7827928154b8e01a8eeb23c604ca96fc63b13894b5e2eb92d3a3fa1b3a968c5b50ba14b160298e4493b74b044d783a713b54b061d483a3137d4afe211841f1f754af6776862aa5771a0495cc71b10bd3aae75583d6a567096c7d9529181da03947e05289807a108c046528187ce0f7293ac51b0809491e13e808b269637ca90bc72f0119481e40b886ea3b3043411051cd80b24a22777c05300713bae2e48a498d921aaa43fc1b3256604fa400c80310fe200441886530c52290e34586fe947b13f428183c8945b0a74176c0e701410b9e17680b705cd28661be819f0ded28262b1809b035927e624085a493c347b437f49c58b66174a406c5f5101a20724cfc81710fd25d638186f6922b156477148e98d6a497245cc4c70a69148e080816e87a3148c474921707a220e448a876d00e6148c4748075031e064445c91d9143122e629188e9240e292428588b913f1245629188e9240e29242a6854913f2142c50c4523922a28244ba8a190ad614f403c80750a464cfc4088589240e292428391cc92eb481c2828a48922b481c524891512ea28642a2850113f125d648a85570dc2481c524850b13f24a4428789c4922b290c2ab86e1240e292448a86f70e06267c1ab8974922b18c494089151432491c7758a2d13c21abc7774915a50218c49038a4900f201cc03b8a3d242220c428589f90d623bbc42889e124ea10d448a83a90c9228b2940c07900ee4a043f052b781d212c2940c82925014abe2e892ab904220d2941d29309bd0f4603c807725050f1e1e3802307a14aa6428929f8e361a1a94ec0e901414a6e0268443252f0e441e452938fee21ba777c6310c963bbc48a883124ea2142948c6e30a9627849488eef0c8e28f441a8a2d0b6a20841d385d0a523481c524928f8e021bda45cc11911714a1e2b5853d0b153b9631a8ee4a50b1fc440f85d10d1e135a941ca43250328f4908c633242149e626084eea4eb0d244ba5267878213ba316c63910d220a431652658d9613ea931c6cb0651491e03c80770c62191c4f08a43147a3bac8f392108c5f2144418862ea47b20a43c9521d90b21ff290bc34b12e94856389885b0ff9481e52192070d6a01e403b8a3d24223b9e7738834a427407426c52118ca618b2903ca3d0c66290a901c70503f20df28f3c8290fc147964088588a3b3076c45c51cf896a1b3a8e6c9c5092e290a291c56b0a4540763fb88610d9d40363f984d89dff0ebc3df87ea9dfb21643674efb892610ce31e8432825b04b42774ef98b8e171401c4ee98a923ba277bc82910d13bd624285889de713042994edb80f201dc319862c83ef14fc76d41f183ee07c40664ef185aa0a1a777c647147a3b945164eeb80f201cc7754ee580f201dc7724eed90b620d2775c49308653ba603a8073069e07740c74ee790b61b3a772c5b50c5d3b8e38286f69db712e42924ecf80f211bc3ec4ecd80f603940664ec98aaa14e2763c1e51c8e022a762c04d013d3b066ff93e50722081a75fd2e50f913aee06e80d101b64032432c05910ca48d40a04eb7808601640698eb502ee4a8c3944eb58306022a758c55d03593abe02083e507b23aae5c8806e9d53409c2f8901c9d4f15442ad8171003e027a752c47b0ce515ee2bd84c70a653a8e0e5810702dd3a7e325845c9d3b02e405b86749d3704340b74e998396051a74bc1bf062204ea74ac4c70aa215d42994e93820207140ca816e9d2308d417c83089d17035c022842d011d3a260b7928d021e14ca742c2e9019612ba741c5a70ded3a0607782e89cf739ec2338471239939ee8ec8465239d39e62e686aa9cef0a6495247158ac21bda0d1d2a5033a012414e81a28b3b01dc157871485a301dc157834305a1068e0d1859d1cda0802737c5a9095539b61bb86f69cd70dcc37b4e698972147a71bce370e59399e07782ea9ccb119c3ec4e618bca))))) (q (q (q (ReplayFast.packedGroup 6 0x224c1178612917b45048a8862522b1224e05e802f04a21b44449895111062912449c6d1017e02f4040807f112645d48d98673147e18948dd4893817a1b4405f8673017a00bc1288883112646ea44ec821108d224e328894c9107090c8ab47a18d82021e38186de810b021404389890da224a435c86cf0f421ab447f88bd10b220644c088ff017a02c403d807f05d20b4c804827f22d51e86441896d11ba233c2a1854d0f41220e2a2853d0f4325949b7896a8c4345d480c827d230902161ad808485e718342f442f1892219fa043c7030da202f405882e906f5021604286d112ae021c17882f31279100e354830885e71c0c36880bb01624cdc2ab81ff06f90bc603d807d05e2232478482f285eb481c2c542f385e2232447c8939128202fc0588031003a141c49882f30ac624d425683c9091e0e8c8cf42f38d6214f49a3834900f601f40d5811326390bc64a080bb016200b400e807d02f205742808939113a07fc09981db02324102043c0850a0a255a042c6d1265e0204178862111260d6c464894111c2021474a893c810b24e42a6934706921ab40ae84b910d21fec41481f70a4211b40ae89390a9a4d1c441834900f601c403f807d12a2253413384031fb2422c3d08085010e070434882f505e618ac385865726e123869b7893d02ba01fc03e90ed04ce2532449cf4511ba020403f88930ac6155c4ec8a051442099c1ff917091af1fdc26b489391ba27cc4a086b900f601f40d58113266e4974502462185e2188444948c58ac6116a449c6d106b60d24356934711923d1449c854510de1fdc40b854500f601f446281d1035206942ab8892918b1514040807b0b1e162c2b388c50ac6155c49a893d0972235c26b48c58a8a020403d807d035614dc449c113228624f2310c2f10a920d243568621268e4852310c3490d5a47ac42c891f10310bc636888f911260bc230fc42d09bd0bc648688e5118a1ae4178890d06961534356808100fe1b3c42c881911c2242c47888531232187c310917091e3020403e84b709723b2448748e58d72237448988e5097223c42ab890e91cb1514040807b00fa1b3c42c88610fe2205c47284d909ae0744089858f0356158c48588d7885a107c80a48938da24dbc48788930ac21564462815d11ad224e9b7890f112623140ae84fd11af231444b80bb016201f448981ff03b64372449c07b00fa3bda368d32f066e4d9436888d711260d6c47c48f1810201f425b84b90a72243a472c07b00fa06a40d285570226450c48748e18c6e2462449c8e111e2239411789450c76224c464834b11d615342a1893926de24f2475c6b52635239647088f1017a00bc1288371045e224c35c83070d9e216440f897111ca18ec9af88ea91e302f4017825112a20dc4183807b00fa069447889719fd20d0c50548e180f601fc15086310dea192c32486ad26d2238434586b9126a251446485d30696153c91648e18d9e216440f897126be277447088e492e323ac4f188e18696238246bc33726ca24a435c8efd0da223fc183932f066e4d944948893119e1ae405e807b00fe00bc03e881f04a21b3c42f926911ae0a84163837104ba282c188902b02f605fc7e548d78c6219244be935f12e1224e183807b00fe01f40d281ab06e21bd415046d1866e4d949c2932f017a00bc368892904a2224c46e896d23d63d1442c88d712c93d1603d807d1e13158477bc12f0355237603d807d26f5235e3f886b9010201ec03e91eb0a8a218440b88d712d612e492e84d7022606940d581d10ac6163c4b0841f085a3f441888ff891af155c99b4893917a1ab44678351112625b42a491e8917b18e44be4893919e1ae404088bd26e625944498e9512d5224e38288930dee156c4b08089010201ec452897d02320ffc7df48bd8e0a1ae49b7855912d61bdc449c54306a218c498d46d1866e4d949979339112622f403f80bd005e094405d80b100f60c1c77b837103fe3d142a8855b0da2235c46e80891ffa3c2412d8ff491bb020403f88c92156237277bcfe91ded22f605e827901620ba445e4a0b80f601f47eb48bd91261bcc19b9365267222f41bf46d18a760d24356894d14161ae42aa89e30c8a1b4245ec267017602c445e8a0b0aa207fa45ec0bb016201ec03e830711d622f40ff85590ab627f44f1811901123eba449d32f066e4d9499c834904f24e144498371200a3d1413390449e8b02f4017825100fe01f487190eb04b63d12802d33906860dd437b801d06e202f4017825104f201ec03f8307046a1d2c2f1904d200a01fc03e817f011240c482d831112693ff603d807f1ffa05fc833504d80fe23c4169916ca08b253447586b906ea1bdc318801d005e1d2c4f188e18a9e4c6a449d32f066e4d9499c904d112641141a482792706247c4708fe902ba4dcc9b78a05127a15249b148e1869201fc46488e111e21ae416986cf2636446442f8587253d4116133904491af235c0ae89d6a08b4cdc505489380fa224c1338307117a23ac51081db211241040a58f42912701fc03e908b00fe01f486d83071fd241140a48892a6c71ae498d504d8e0a09e405e80b105d20dfa7f4c07f26c63fa40be817f20993fa69b1807b00fe3ed40bd8fe8a70b020400b538384f24c92505ca0b11d54ce603d807d26724dee2ae81f903514ce699c937b0ac64da299cc3490d5a) (q (ReplayFast.packedGroup 6 0x17c79d84890932030405988ed1ea607fc0df831105660ff47a48197032a3c3c793807301e61e72476c3e1026e12ec288805f1e76125c818814903b63c9c09788ec911b192c04d845e8977122424c8497026e0f9c1f18a550ffa216442b88610fe247b440b8f4313fe151426f84d70b161a3425d888d029222fa446c88d00c2017c02a8f330dfe06d41599412a1174b3c1ef4f439e86125c24789e507c240c425f813714aa1ff4430881724b623b42af93c30782186a7a1c137092e29543fe8861102e216440f848f13ca0f8c1f383e11f9a3e4c9eb8f2d1e860f0451990310292162c37185d10b6a292a7a1c3e11e8542261c58404a06b06e49454ff58182009c90481709e8704dc2884f1b818a0304370857f0fb539065208f1d1e0205f478d4a4194823c1c0bf8f429483060c0bd8f0491130234720811e882f22048e64137818202cc20b813711121b745208ff5040a40d41f383e31efa13ac3de9030a06b1b7482090309feb030c0598061206a453c1758ff4a06b0f84015801b07ce0f8c6fc8f7c9e4b4a7c7bf43ab875624fa520ca410a0e030409b80b3040a222436e806100be4224497910d06224252444c137082e22242838a41206a42ac06080b3040a3c947ac8fcd02923cb41838f86a06b03040598205125e422c7928f589f9b017c7a04f2580be0f9c867814d226d27be020806f075e1efc39049438c86175a453c3e9218104de09b8889882e141c81888a8826f290409b485590aa0f9c1f4907290ab3c9c1f18f248f7b017c81a41378a0245c436e84170056006c42a88a70f7a141c1e68137137627bc7e68a14826f141c20b86dd114e250c2f58137125e0eae24b894e826f00ac00d83cd00be015411d8f371efa3dfc09b8465070a0f8c1ee8889136626fc3e483ab0e15250e015801b079a419c4a190ad04863df47bf83e3138542b64978fcd874e3df23dec41722e2215445386dd0056006c28383cd253e26ec4d989bf125e222406e80c30166017c02a801b0052090c11f823b00c6096c4e5848d0c764abc1d08139217642b41ee82e9252a0a643de8fcc827304e409b870ca55f151485c9285029a4c3294fc3e707d2466a42ad1710dba105c283929f255e01843d587030056006c8a683cd10aa0f22957c0dd018202cc030805f07d2010484f914f029a052c2328385221a41741eb81ff033a1f240bc8ff725ca38d294fc0611eb93afe75f808ca52f00ac00d85e10799491e31d82f4a42f1b1419a8086a3d30f9c7d451e58d861b7a8d7c6490ded45c63618337010d40c6458902b892e22fa520c6c5066640aa515c2d906dd229e3058a2b114e125c4a7824314813abe1c28eae9457182c30890309287250c1218a2aa0cf27dc1218936a0a3053440748a7927e090c50b480fa0ce226220bc80f0a0e105c4535035a06a4144791805f02923cda828c05f1e9e40d6828814d029e40d2828d0510296425286ac24924fe050220bc41721aa1b747eb8fa52276017c0a690d2882f0314060857f0dc2144c28080b300be00ac00d820503fe05e42ab8fd7066e45c4837819d032a105c8d783cd1f0646a485e90172202467c01e80d101ee06e41f2816513664a849609216a35f1c0c062802b10aa10528b8c05f1f063fa60a590bc914f141c4538fe8a1ab031405984b32011229e283880f018a02cc36e88a721aa12cc7d150d5a1aa053489e50d580be4352871c05f1e7e438c7ab48a7818202cc45350e382923caa453c3370409203e4538501116222b435d85450b12203c8f686ff0cb222fa7f4cfd72369229e45388b70c1e182c2808fe8a1570d644c548a7a156438c45391198d86021a453c8a71131438e030805f064942ae8558333113142ae19b88a786b2229a845c93f03c624aa844c9bb1152078c4c5503b829a053c81d5067848622da82dc5610ac60f22826c0c301660baa784cf091eb141162ab86f6a083017c85d8f7f029a4492818c92f0486270a42ac0c30166191c42a822f05d1215637b8855070140ae030805f05ee0caa804c05f217a3e0c0a691269fd322a445f88b111663fa4456500580c23ff62e186049feb3dfc12d91809fd31514498c93123c93f5e06280b309653f4639287cd07ce0f5c003806e81f7035c0de817f0a3638d407d87649f97155c0d64f09a242096c88b4ef7819202e41024e0f817202dc33c4a458722104a3b2c0f502fe0592397c2ab01aa4b32296c52d0441058e10f8250800b0d0c13e800502c6000c0098a44800b1d9495087910e5e21c4002808a962b146c0b44a45854a491a510c1b91629282e26483990d552816156824893e7066c29149dd837e0502207c555081e15ea4ecc1b901ee05ec0a48e0e930306a47588101044125c623f8965873210524abc851106218a24a8c3fb0c51238e4fa811911c525360308253005e03324a2c859103e17424a0c4bf127b1b2c3554939874e4b4249ac55d0b5d20ce319856b126a1a3c34688330c5124d62b586331002243a498c63b0a8a24a61d3928485e7170c17949198bd2014c94b49138c76194c2da92af0c51243e29e856b0a3d243632885bb0c51242e325809b0541145e00f851691f3190c1a682cf051523c602680a491bb46947c483e5235d224e042822f11261b4436188dc91cb185404348e19eba45341f2914e91bb021c2838614919319842fa4893810a) (ReplayFast.packedGroup 6 0x181e38c8e2107c22674303879707c23f5c36e89fb20d24b3c5068e619cd64132506c4e7244d27ee030825b20c1181e06280b30c0d267606280b309663ca238cc3ed07ce3cb42f2899c89431c64250499d87da0f9c7108f2d0dba41e21f6ce2107da42042ecc6dd07c239821f6c7c71c420e74107856707c2017c015801b09d60f242ec906d0de61b6c38283ed1d2a22e429884fb0d661b1c365899d0ffa26ac1ab8984933b216442f87f1105e2674506868f0b76136c4fd4a0d8be64e443308a4a933b26744b98353128d0fb671084eb003600ac1f0820f0ace0f243e385d90db60e7402f8f1f07da283450789e90d6a1b3c42c885f0fe220bc26d84b70d1e13ec3638a07272319642f9538980be2806352869909f50fb61f08e210f8e00ac00d84eb0792176436d839d2712280429f84df07da1fd29c4c39d0d6a1b3c42f83ed8fae01b41f64f1f915a3c7c460501d8d6a407299cc6f70db61442836d3d70db61762710d06d07c2388438880c5016612cc8d0c38f1d0541fe2d48fd6a0db41fc2758f2320da0f9c837507f87c2468483f83e107ce37e47c3507fa35241fc7bf4e218e220f8437984e727124ce4710906ca7131c4427386f31c423c8a99cc3e10056006c27383c9088e0f9c8d0cdf9236d421e354869d09f51c7638e84d69f3f096c8c74f7784b642c27b5d2b90ff90e3e06280b3071d3c5601286f69c4300ac00d90868f03156c1e4438f889212ba107ce21041e0f843c0838f0b2e16a42d085a71f0a3d5c7d487db0dba3c547bb92cf0ded3c5602f8f3f0366037c06280b3095e1f6c2ec8f910dee10740308f65054e3e64061805500524d8c325844f1f3e09c478a846b1ed6011413e85148bb313ac99c438f8f02083c1c783071f090e3e1078e210f020e3c1f085910b3217641f1802b00364e4438891a11ef94ce69c49338a7234e1c9c48f930dba4e3e2f1861aa71313ac8e453878dee4e16062802b1f3b506400b45d98f02083c7108f830bb23e924facf9d084e3c4a2ecc6dd0f9616642c883e10dee0c0c27a84f10bb1274e4ed89d3074a27d21c7c781071d44d629f91428bb31aac2ec861a8f033884107878109fa44d29b1c0c5016610ec257513587ca0fa41ce802507c20314059805f26c6165c2d485a10b4e433489a814d115a1bdc1d384af0c8e22ca9b1c307205541fe1f083e71bf246b23c0ce21041e1e042cc8597004a0f84015801b20fe468494f919ea39300ac00d83cd0c8e0f22896d12b07ce44b28d0c4eb210f0f3484383c8a25f47142d4912ea10f191c99c47818f020c1c8d5478187c20f9c84385a10b4e13f401280c501661e048e491a10dba1bdc94bc4af21c3191c30d4781804a00ac00d83cd0f020f22843d1c523ba13ac6fc4f2f87c21862710c137041e0f849eb90e11e5e38841f080c5016641fc7be83e326c541fe183820e93c31b3c4f088569e5f3cbc1c7c38f041d41e61f0861a871f0c1c7bf420f871e083c7938f2fa1c238821c7c20f1e4e0e3c83e83e91e4e017c81c907f0b3641540a6908120da1b7446084fd115a15d478fc8af0ffa14fc42c87f109bd0e3e107907f0b2e4dea107c3e1018a02cc10783e7071e42148438f198b2e12ca1c7c20f21c20e3c710c06d11610e3e1f0820f07ca0f9c1c74e05818a02cc257438f89fa0e3c6fc9078871f13f42cb8df920ed083e1078505026d083e79590e10f2e0f8427884f5041e13f42c885970b324a5a107cf2307c2289c9bd8f291e5a11941c78e051c42222c1078a169c0b030405980e101c63c74a138f20871f017c0df8f18841f083c0308f1f00be3c64702879700aa4e1418a8f2f05de410a107c06105663c7a106c20f041a1a5218ad2cd258e0f7c00a838f071a1e7418a9364a70b17c415a92cd258e0f7c00a838f071a1e7418a830f26cb1b3c34a8856a52f3ca442a8f2d252e1bda870c581093243849b2937b1e514e0e3e692c724664b3400692f6a6f70f847eb53658b020c1c9b253698b6a18d42e95365818a02cc1f090e109324d8e2598f82a68f1ff44605339804e006c98ed20902654c362f886771f4d4b3e06180b30c36192417452c180ea21ca870d2c1060e4382960c49907c2031405992c10c0f12cc84246038c0e1a6430152c189320f8406280b3258212cc83e52c189320f8409b83e51fae398483b52af818202cc10250e189320f8406280b321c212cc83750e189320f8409b851109d63f5c81550aba1720534891502ba3523c6e1f2919e9bf300ac00d8df889330f8409b84bb09323dfc94f8f1b27ae41b278dc4bb09323dfc02f90bb029640aa4f2c5e5053208d2444c183111125164a290e102fe3fba4a2c18302f63f7a24cc49907d212ec247849707c204dc02f902b215625149eb90c1029a44aa4a2cf1b026e030405981ff040a067c1ba89e512894a2e1fe910493cb1bdc32389e4a15740ac24c83e90976125c1f08f1b026e0304059805f22e242b40ff820506ea4a2c0a590cf21564302945c4bb093240ac02f9171215a0304059820506ea07fc1f4849707c23c6c09b8855210242ae28890ab0ac2499e2f086f6a2e3053c0a69038a15b017c84c814b20a942ae78d8137018202cc0ff82050ac20dd44a2c6f70c62292c52a8a330b6a25143fe5031897e157c9334f438d6a1bfa4ffc311056621fa476c52f0afd126625d80611ec2))) (q (ReplayFast.packedGroup 6 0x3924107806100be458486580f3209a0d9c188931ea043407c724820f029e224280fc4db1c92083c0bc81832042407c96e80611f3f3e7c8b05021841e05e472483e920da408287cc4e70791439e2aa845aa0db0304013816ea04305ec0bc87c70166018400d894521ce43f4882809f08a2114c730825b21f1404e85c88de9ed3136c724820f029e46a485c88b09e934b9404544db87c2031405984db09653a9e95880f302ee08ec38744db89b61f1c1f08e838b4241b226dce49041e053c0898eb1112203040bc8027041e3a9c4a281710aa2060c80983e11d0640842cb86dd09b53a0e3e38e829d4f05e4059801b013e156c7534f0f845e22ca753c7c707c241b2724c7c7041e0f8402f8f7f1e7603cc7248f53029206cc97b92b10eea3da47538f970b423d240698f0e9e9316842c0805f1e7606cc0a487c703ce060c787d06d1e1d3a9e2c0805f1e7606cc079814925ee4ac43ba87550f5e1f1c06080b3004e006c07081e702f2060c0bd8f0f1e92027c04e81711d4e192c28986f70b323e6423385729ed3017c79d820f1efe39247a981b301e6052497b92b10eea0f847eb8f9701c242e40f3817903063da478750b98b0a12627b4d19b21723da28cdc0e100be3cec0d980f302924bdc958877500c23d84060802700ee0ab48e6848903ce05bc0bd8f489f17060c7c550b98166006c149809c9f17034c0464e4980be3cec07983e11f1639247eb8f969c934abc02f8f3b037e01847b083711ee60a9c1888e4901c642e43ce83fd00e63d240cb8f0ea17312242458a229f1716a402f8f3b0b363e640e08f9708ce16ac724855d00c23d8406184fd1f163d2490c8f7301c60ff27c5cf9702f201847b087c707c2030c02a81971e1e1bdc039804301ae47247c58e3524321ca47b982a70fb139260308f6100be3cec06080b3004e17bc0fe81ff1f320dc42d48f731f2e038c23383fd02de3d223c0c02b003615643c048bf9156124445f40fb808e03ea444c1831c910fae02180d31111083e1f080c50166083c25983eaa0d314447a8c55f07db12fc27743eb87d60fb47a88f7f1efa0f8c7c14f5187da0fac8344f279ea23d541f18f529e273e6c702cf9307c63e923a3c3e31ec5145678983e31e19138e7b883e31ee9083e1f583ed041e030c060805f00aa00a42718e05233642e43e38f8b1ea63cec79385a903823e5c3a384671e1e011406b842d24323dcc153851504f209f41388f68a17342e41f0905f234e3d443118505271e3e4a8d3d1a70b523d6436e85a720be42e41f091bd8dee159c26d51a7870a0f8c82f8471018a030c060805510aa41f47aa81c10e8e3c4c90c8f7523424ddc1ef85eb2619468603982a701aa1cfa8cdce0507d60fb47bf8f7d1e9e0f8c2d48f829c0b138c1f583ed041e0f840db8e050e223dfc7be847107c60e147c185a11f12466c8368f0aa337015403980d305661cfa7c4cf7f08e20314061937707be17ac2f886771f1141b62d3906d0ded381627e8e04a0db0314059844f095d3816107856703a20fb41f590b920da0f847028f2d0a0a136a895c0610d8e1812702c3ed07d6083c013801b0266159c0e890b920da1bc42d780c11c0a113c21d81a91d2a0882702c3e11c0942e6013801b0b4215642ae813310a941f602f8f3920e70f8c79e506d841e0fb41f5905f0dee169c834c30710a9274e1f089d290ab2154794505f8ace017c98c44db8de21bd426d85ae9e5f1ff495c867e9e2b0f8402f87a71e720f8c79e8f410b42169c36e8f2e89c70fac1f683e100c23d847ae8f5f07c63d8c7b385a10b4e1b7403087ab1e5d0fae1f08061004a138c1f583e91e2a453c82f916122ca1b747eb90690b4e3cbe26d86f69e2b3cbc83690730b4e168478a5073a6f641b61f583e909c646a4183907ca0d3009c00d84e902661574288501d8d8e13ea797cf2f07d601041f484e307da083c1f080c5018602cc02f8055005240ac85d936320fe070425791a7224a1074325844f08da0364138901322de0ab428a827d05d24602797c4e31e5e030c059825b26964642797c3eb07d2138c1f086dd259e3e7c26dc0c501664a5a1f5c4e3004a0fb410783e1233641cc1f591bf0dba3cbc26d912b0b4616ac37b806122b64b3c12d918889b746f4233805f2182053426d4f2fa37a119c06e805f21823cbc8968585029a22c2797c06122b6017c86080c1016607fc0ca928a87d70f8406280b307d612ca439c5c30bd10fae1f684e300be43042d4912b029a12148cd91bf07d61b743eb88c110be1ff2271c06d09c5181e153887289c70f9c1f2820f07da0f8406280b31e5e138c81584b308e2136a271c20f07c20fb41f283e71e5e11c406280b309b612cc83b83ed07ca0f9c06280b307c2083c2388f2f09b612cc8e38567004a138c30344db8382160428284fd118222b43fe88590fe2136c25e84b9141b4bdc2b987af0ea9138e9c4806100be1b1c27d860509c61b74506901d11813cbe02f90b9060e40da506c8ad06064e2436384db096e1aaa303c6dd1e5d0fb61f080c5016600ac00d83ed0c0e0f242758a0d20d20f9c78f9084a0d30f84015801b079213ac7964f1f947a12b2710c5e50795181e71083070c0d1c6602f81b703823cc2303c3e10f2e1c64303855b1e3e46848424f1f8c0e0f8427e8df8941b176471049fb84b63eda4ced2cf1cc1) (q (ReplayFast.packedGroup 6 0x3c1c78b4f1fa70a02cc00d8e11014207e432486269e0f0f84015801b07964e149334ec787c20f9c015801b1eb238841f38f0708860f847ac86dd090a186c9228ec69c330fb408f8e191e3e13f427383e10056006c0148f37270a4abc7bb86f70bce0f2c7afc64b0e953cde1f38f590dba3d7c24292451f293c7e1f6811f1c32139c062802b28323c7c79b8f8907821bdc36d8f771f2b0f9c83c8f589f133cdc78f802b018a50641f6811f1c32139c1f386f71ebe3dde1ba92ae9ebf006c1f0802b079617947ac4f37818a00ac22084149e3f0fb408f84fd1c330f846fc83e107ce472401580c501063864a0c801b079210fc78f8f590b564bba78fc3e1267138661f091c90056006c1e48485018202cc70c92250ac614440ff86dd1eb13866015801b0792472422d44a181c206cc23280f300aa386425082d903d53b1e1f08df91eb13a9e903858e9caf14bc0b843ab83660eaa724cdf30f224c2a71ec0d31d8d38de7d383e31f291d1e03087471ebd27669c280c5018602cc36e8e67259e12cc2d08e6a91b306cc0798e9725621dd40f381eb03060d9c733900a8e3b16040d980d9004a02cc00d8e9725621dd40f381791c460272123c3ed07ce083c07983e1048e139c228884b0056006c1e4841d007e1d349728f8b1bf240a2123c53b07da0f9c1f2811f041e030401391c70dba091c2b185550abe05c488389d902f623cc46c87fd09721c724f2c7f109ad091e1f683e507ce01848ae81b301b214ec107803f01e6031402a802b13ca155c20991c100f211ac1c5884b239a1d343aa870b26ee091c1ef49e5823e0fb41f283e7238e1b74030915d01b2083c05980550036027c80d80730306237c47987fd10c2205c2c4847113fd1d7e28d89d88b33166437b44bb8a9238f43a64417822629040d288908757037c8e641778c8e482208fc20f0226047c3de83ed07c2017c0bb8f3707ce41fc7f44177841e047c0a58177041e044c08f87bd07da0f847be83e320fe3e0a0bbc11f041e052c1f081130f7a41fc7c1801b07c200ac08f820f02963e1c2f283cb1bf2139c01481770c9608d20bbc11f041e044c3de87110c46018408f820f02963d7402f832506220eaa08fc3ed041e017c00d802902ee3cdc079875f1f060f8c2328f871efa12ec0e084171ede047c02189e51e15047e0bb83e1041e1d7c7c183ed07c63df4724874d24ee38dc7c38df900be3cdc07980c10166134408f817909fa07fa45dc02b0036388220bc05f1e6e01847ae82a701c6105a25dce3702ee0fb43af8f8300c2017c7c2859b097622ec02f8f3700c20c447ae4e4982ee083c02f8f3701e6018474b8f5c9c6f05dc3af8f8307da1194107805f1e6e03cc0308f5d1e9e22040708f7700be3cdc0d980611eba015415992cc8ebf05dc0308f5d07da1d7c7be83851c6e1d549bd85971f123e1271bc3e120fe05dc107805f1e6e03cc7a781b325ed1d7e1f080c501661d7c2594245808601cc07981b31f16034c396872925621c3c3ec824502751d7e724841d041e05dc1f0875f1e16010c02f8f3701e616a47a781b31c6e3e2a724c3e1018a02cc015801b1e3d1d7e06280b30ebd05de035817688a300ac00d845121f105de1f683e70e220f84030801b005205dc8159153236e096c8c18df90bca139c11a829b1cae1bda0bbc3ed07ca1c441f080c5018602cc0308177229a096c8bf82e91cce0a6c25985a11dc505de38883e1018a02cc015801b071e05dc2f283cb088e1bdc91d84b282ef0f8406280b302ee46cc11cc437095d05de1f6820f00c2455c02f90bf01e600fc1f0805500f211ac1c582390e9a41fc894817703663a9c11f92cc8473017c85f806122ae0154385823b047206fc95644db8b4e168437b449983824bda1f6c3ed1c92083c02f90bb029603cc1f084db20fe46a406e84990b363e7a24cc3ed1c92083c02f90bb029603cc1f084db20fe46a406e84991f3f46ac0e0846700be42ec030914f00aa0c941598311110a4ab224cc3ed07c2136c02f90bb20fe46a4030914f0ace126418888bb864a24fa1f6c3e107da392426d8e271175384606080b3003607f40ff809f0b46114c77148bb9c220184453d16504b646421f6c4db1c920f841f6907f1ed10fb626d820f02260f8406080b3114e489c0ff856107d9229e26d87c70b4616ac37b8e49041e136c7cf86dd114e052c460801b005213f445687fd10b2178c40f88bb04693fbe16a834d06dd22ee3188649116624e445d48a780be229c8654f9f87c241fa7b4d1bf07d2474a708c0c32431189e31392ae89b7392410784db224a384488e8f690532030c05982e89ed3044c856803f1fde03447b48f9f0e5a022c13c805f2132018488880c301660b94198831111313e7e02f909901e601848888113215a3dde9588e969ed30304013817902de2512708ce4909b6018412d911089b73924030805f09b6407c7088f6903663ddc8514f699c9201847cf8e49041e053c06c803f07c2018402f83e92172079c3ba87452042096c851915b1ed24592810c05f231246448588f699bf203cc268811e9c23392410787c70226030c059902120da38447b4929f0aba3ac46218ee32665384683690b91c920fa4810901f041e053c06c803f07c2416c07981b31c2142e62c090b8a0b71f1c02f802b0036430486786dd20b62672836d01f09b6) (ReplayFast.packedGroup 6 0xf9c1e98409082e3f5c85290d30dba26741ea4417883a0f8402f87a700c2015437a86f30aaa3fd420b8447087242848648fcf211a430c4ec807308d6181c85744178abe0f8402f820d1bf2434a204c3d307c21024228844d041910261f080c5016612cc1f3805f0f4e018410690a508a639841eac25b21650f4e1f083e700be0314059802b003612b41068e2121a50c3e0e8824700320fb4107811307c20314059805f0056006c1878f0303060f4c256820d1e7a0f2480984e703590f4e107801900be0c3c781818303a2091c08983e1018a02cc1c7901309663cf21c7c56303590c3e00c805f1c12091c3d3811f07da083c1f0937b041a3cf42288fcd21721b744ce8a271e6a0e3c18788df030a061c3fe8a2310b219f440c438f9f9a0f8445d430f8032017c1f0811f07da091c9bd8f3d1f9a1b7410684510f4e267479a90b9013624441698a22848f00641f6820f07c2091c18783e5007e16842cb85a70b52160402f87a7018a02cc37b8e83071e425c8638fcf01b2053c0db840911110c3e123805f00321e9c08f83ed09b60f841c78f14848f006408f83ed07c208341238fcd0dba3c7c1f68019041a091c02f8fcd07c21e043d386f70bca48ea123c3e107da0064106878100be047c1f390d30dba00641f6805f07ce434c1f087a7023e091c4ce90b2848f006402f83ed07ce018412d90a4841b017c83e83e507ce431200cc3ed07a600641f283e7041a091c1ea912d0b3644bc0e0830e87ab091c08f83ed00320f941f383d3041a471c36e83e100c2457401281b304b60c3c8c591c5259e16442cc4247823e0fb400c83e507ce0f4c10691c70dba083c0a5803f02260f842889347097e21842778817048e105a106c3e120fe0f8406280b3041a12ca18ac55f09dd0836107801902960fb41f283d301e6047c1f080c300c216042d385970b4208340d980d9061e457c12d871d11b10c3e2c0820f0032052c1f683e501e611c424c84fd0eaa141445687af118215cc45f87fc841b0184887913113b2096c88d401987a6083c08f83ed07c200640a4938507aa083418784850b52169c2cb85a109750c3e1f683d3041e047c00c8149041a3c9c2cd8315018a00ac26a8415061d0c567c883e31f450c3e10783ed023e0f4c00c84d50292083479385a30b563c4c1ea938507c21bdc18786c70bc6185a187c3ed08e20704107801902920f4c7938747023e030c02a921909c60a9c2ec851500e603548d093770c460fb41e987470382083c0798471023e00640a4820d0f3a0c3c793859b27120f5403080551c6e18242f8846f148e387418a4623818a030c33a45d98166006c14f80a089ab05241068f270b463c4c1ea938509a916360cb809e89ab0f84870862289773d5c8de86b287ab0f8436e83d51c09083608983e1018a0304059820d0a2212fc27785610abe07fc2568f2680330f4c08f83ed041e0f8400c84bb041a144225dc113018202cc013801b097e13bc2b0855f0aa607fc4488171013e2902106c3e10dba3f5c702401980321414460401987a6083c07983ed09fa22b43fe88590fe200641f184650942160445785751f22070450640198ffa217c3eb8857041e13f445686ad110203cc1f6806100aa0fbc1c28047074613541d388ab1166191c35a80190f56136c7b14019841a00621e9c11f0bb20f4a250c53f0972135a20bc0f3116214442c684d10b1e12ec24c43d389420f84107841707a6052c359cfa507ab41fc7ac43d387a6140408f83d30dae105c250839d00be22b428288b1026e15142b384fb096e135c3f888110b1d0f4e440841709420f841ce820f01e60fb4015801b11821ab445083cd0792144435986cf10be215c3eb89e5200a22dc1e983d507de00fc0df858100c2015497b874d0eaa1ebc3858e1120fe10dc2cb9117227a44e410685190ae53846030805f22ce44ec106859b096e13ea4f2c3e1114214448e48781082e128434b84db0dee16ac89d48a1882e128402f84e109fa22c49a38861102e16342b384fb0d961b6e44c862786b6228220bc4a1073a083c07983e1029206cc3138581082e14449a384d110be4bdc3eb874d24ee0fbc01f8120882f189c2c0820f029207441f0811f00be00ac00d86d70db604dc2b3905f0a0213ec1e491c9098e3fd437b844708a2091c20b4627841e05244588505041e052445883e103660e7407983ed0056006c46084fd079a22b497b87550f5e1acc31386cf08e215cc45fc8590a7e12e44f246b38d661adc80288b68c4f083c0a488c1110206cc250839d01e60fb4367885f10ae1f5c8f686ff08e60adc8e680d907dd178631d867e8943083c2f08149117e0f8410785e1029242e44588781110203840d983ed07ce018420e8e110c4e3c5c7b384531c32052415384a09c330fb41f3820f029206cc07090b91c223c5c333811f01863de47359332803300649198e969c23010c44446278bca083c2f0814907c242e4458802b003613f41e645e187da0f9c1f0820f023e044c70c86270bc23d6436e8511117640c430d45e1818202cc015801b270a4abc0ff8f771c220f241e584e70dee178432480a11e2d38469c2801b0052158c7af86f68c4f38641f683e707c2047c3c08ec7270a16ac7838f371e2e384422981f90c4d3cde36e93871e3f178430d4f078b560f843c083ed07ce00ac00d83cb1e3e)))) (q (q (ReplayFast.packedGroup 6 0x358a6b2cd650a82364a524c5c314914d0e25c9342a57b4af436747d78fae18cc31c8bf4a73b0b4c9824dbd8a8a14fc6de539b8a8a14fc68a534580f6020405880bf268922a600c88a8a72b151426f53918a7a366a9c7c5bb0ca218aa9c3c561097e4f0a1fcc0b3018a12c41fc537b840a06a29b2d27726e141fe6ff907f09f54d8e0d381ab01ca0812857d0af08b94d1e15c8270a6770e4420a4be78ca63d0a419c3ff10652f965f286370c7218cc5f35339a672372431c8c00a67318cc31f8bfea5eb4bd431c8633183d4cce99986370c722fa2999cc1d0c8a363a98cc6390c662eaa986c6330c72302a982d2bb0ff94bee32c867ea00b191c802452582ae149297acded0c7e3072977c5450a7a365a5f2cbe51b1a191460d52d78a92151c5b142f583b60bd2969c39108312f9631e863f17c94b3e967863f0c76303a967cde10c86306a94bc14709f539f62a48e7ca527151c29e8d72a5174a2c2a0853d1b054a2e6de85471af1499e63683591a39496636485cb0d5549060368154a40f1a9434d9206a25f0d34897523b9af615046db5227968214f45a15207849a1822773cee7221d473e69385491699472636386aaa38b154c26091c180a6013c2774beb97d614f45f64b6ba38214f42a18b6aa383364c2a48b68a37f49043fe51bd8c6a4b4c96848d78c862062412c8d710492dde2a68b76848b016c12251ab8a7e152c6b951a787520e9c69e51a18a7e15146dc4b778a7e15145bb519b80a60f328b2c6610d761bfa8b0c4b92235457e1d492849ae314fc2a585451ae14576072809ca1f343e4412515b8a96214258fc545163d44f62d986b723fd44be0f18ea6a2371ac4949418d82ae06323fcc7f90eb60552887c5bb0cc218a2883c0ef05c92d765ae910716b2151c5b551078a92153c6b24b5d8a9615142a68b5ca20b012c04f50fd96ea153c6b750f98fee137a870c3990b99433e23b8414a1930d6462c50c78b6a18d4861d22d0ba5255e2da863512ad42ee0ae8dcaa1731b043044ae383ba076457150b38d8e1822857d3e508ee117a743ce87168942b60ee8a6aa12f473c2c5508d806a4f92096c55f078604b241ac83510424b424e7c019139d262e00c898a938f00644e3507f8192051a83ec033006a09dc06593e4a017031c064900aa0f318ec90a506d892e19fa82fc4c90071416e99d86cea04312cc07681a8a03f16ec35b9364a0371fdc412501388fe0b04805c277006e4f92802c3bf05e53fd607684b29dcf1ad47734fe983ba064a439c60b10e53f5e24b8ea69fa349bc7e7c8450cfd3f3635d86590dfd3e9e6d886591b59356632986611ab1375e32986611bad36be32986611b5d243e25c890e9f47132c3554f9f8996050c9324f9581c6384a7c8c6351a3d3e2e08c925c9f13031c10244b5896a1ff27bbc6530a293da61ab8cdc8e3b1c746ae4f63818600e279bc6090c313c7e029845e90ff016443f4f158c761ba2789c5b51d693c1e95585d29e0718cc6f24ec7874e4b5a75ac6b523fd3a6615c82ea9d0f076c55948d580322352741ceed242139fe00c89b28c5f1abc3174e7d83ba063273ac24326b139c63048612840707141014e618c6618d45c64e5d8c6618d46e8462f8c6a16d43174e579bda18ec6f14e37a70a39824c0c55d1301001615480048b3b06ec2ce42d183760b4271ac0dd1fa11cbe039872e9c4f016c97d4865838221922f6c4690bd902ae06e80aa901b18d44064747890a1d1a2ecc34b0bb120ce3298832962b06f458a49398c6a24e2400c6331001388623993049c3b035c71a4e1980863ad2708c0d71cb921c6157887090d7038443543bd88d60ef2433c2b110cd1d0e0a7874290bb00f442e467d80a619f2271c46309c5105e0e684169c13073472b4e058b563dda6fcc0431f1522362b1888c921b18cc4864d8781b64bd26abc1071d3120fe068883e940b01d403c8e7f1cfa01dc73a936d1ce24f84743869f0d2e28125adc6e102ea00d494680c9148f4f9400b452d839a14b214bc445052e291c0508021004609c40658414948f02dc05c8271006e1052506c48105820332502c5f10c120f424f2c4930b1124d60fc893493c3085412849d9a3f20a1a4cec90d24de211434049118c862712476d4230002004475548df842a095246cc7d9117f00441eb48bb9ed61a1a45bc6a906550f6e1c283da916303a4051416788fe059a450c20b14091ebe29f87ae911346cc8dd862522e920361d492d0900b2014406863d0c763612406c8051bc219046c648058c6618dc31a8d868faf2fcc31f8db08f5f15342a58b5a8f032b4c2a18a608e8f0f9c7b4471d8cb2194c6ab470d8d92170c30046d79eb23c5c7a08eb71e591ace44e86808a5b043c296467d851a1794338c217046919be26085348c0f073429145d98a8649622ccc5cb0071145635a89e089c70e1c20f840489ab087440244bb8bca014c11a861b052a1b6426d86f7088e12aa228c10f0a62088220bc47d11d91026363860087db19bc065867087ab16cc96f865910190f4e15d8252861f01d407b81b90e19091e1c284651d161cb4107d2c707ad083632085d0823f19048ff401980be006408f83ed07c2091c107830f1e6241fc1068e271f990c3e1f080c5016612cc1f083e700be083471390d2841f091c02f80190f4e047c1f6820f07c20184187803f07ca) (q (ReplayFast.packedGroup 6 0x17c7e68659038626544f7835b127e2856198832493df015450e888b8cb21adc319890d0b7618ac97d930508da17d4105888a932b0b4c31f93048d0b288c03086852165222e0718e488d0b1ad400c89bb00c2180c3068a150c7616c48ff465b9446265416c865b00c2180c00c89bb0c1a285431d860f144e4c143298a1c8cb7288c4ca82d90166030c175888b142e452434289ef144e184c30c86b70b9e1b3c42f88630e361ee432d49ef85b2452432c86dd230d1a1650b8a23132a0b6405980c305d6018432c914a8cb7006416c914900be015412086851ee642c48c983f7255e0fd432d918f223a462406e81b3029a010473146858032452402f85f10d021a1485b8f7b0dca18f41fa80dd06de46340a6838513dd45260309199232217c48a44e7d869e39f21eac6bb07a938d62328e34a86f0524a5c4e7b8ace39eaa18c55728f94fae04d9438a7c318d4a184b778c6a4faa49ac70512692dae5bb8b6aa5a318d49684e1981a638629c1c551291938ee2ab943686ab005c71d93e106a94b8e01b92e289770fcc25d413980b204e2923c6af248d27fe02d89fea55b0164956445980b24e0a22bc4590dea115aa5cc1b328e152de1f4804100dd3aae0a68e3507ce48cc425801500063aaa46bc6af11ad52d63578818a9670b8c17080cca963150438954af80a248fc099476980a20f222ecc5430972046426c87690bb152b615e92e8a95752ac6f6863d1b1d52ae31986371b214dee03e807b26f552a603d808108b9529e03e80810a7152960a1832aa94711b428d9088a8ab512ca2a54a18d361a74088549f8b8a0eec2f449d78a7e152c4eb400581aa0012765c5571d95458629f91609ec702f47b14f35829e052479a549d8d4e1a6419454618aae5182a4dc1f91d612a1e1ab8a869d973b2c29c857b039a0332a4cc4770959525e36486049f1302dc7c45495838a0882a30d33728c200e2a49cdff002d517e264839aa77f1b2c9df490f8466517a3f9c7f3121d52260d681a9024e5222a48c2f71dd5523e1338282a91b15d445c548b8776130c2774fa38d8e3e8aa44c07d0071360e6c18da50a8e35ba6c1c5450a96360a9bdc0b101764deaa3ac08128e9521e1ac8357173152165e385451795520e2a2858e99f315142a38cf8a90302c405e82e4a8ff03ac102547d824e05b40d5543782da50da49ec4c712794f3e05a93cea8f70b3c1314e1d808a3872a3cc21704e951de9c281a9035a01f4a36810100a2005ca3ac391007151ce1218d9ea8e303cc97b4e7b88da39eaa37c62504d551b601b80330dc208840648f9ca8d70e5c20953c9a8c651549e45469860e1c42a33c221034d519617b832ca8c70bdc49e518b882211527bacf7523160f948c754618aae133c0b69461274a14e2a30c5571d9614d420a816d246105ae0b58534a8bf482ca28945ea87b1b24a2586aa988f50f4623545f824e0c22610c3571841517601f806ea8b719141455459905218aa8f4c1e326b547766898357198147568ea91e923b9515e27884f5245551563658fa2a8a7049c01c545185f20bec01c544b85fa512a6f8c04d1be10c6e18d86aaa89f13e427986aaa89b131c765544b85fe00e2a24c4790959311e64d835b188d511e2b38ecaa88b3e1c8c2944384b6455a462c09b118923b602e88eca883068437b543f991a0d6c61c543d86b20d5c619543b8206041435554398ac63a7a765c5570a6507c676592a8812307c40668091130150de2678534828b15e40a284faa86b18f498d52258aba3b8a862d2251d82103491450c1874e48b279cd0c51e720f9c86054338032241aa18c5b50c5150be29f854b1ae950b635a91fca0f31abc83c44a9875212a27e7c81f1f9d50ae32993faa47b48f41435429866e0df2a13c7d10fd55096a12853f0a8235baa12cd9b0a9635e2254c3a71a7d129625484a50199508e2dd862aa0ff4f1483f54218d8e1aac2ccc5c90b31507e92c8038a83b0edc277541780a60f2ca0ac0370469504e2779411873a175a8fec63523f9503e0298e1aa81b0ea487c880ca817194c7835409832a0de2a03c4c70d55500e2648eeaa7ff190c31a8c1ca6bf4d4c24e53318f761ca2863d3310ff93c1e32186af1e0e431a41ac83527d539261528e48a3fb1b3c8fe935ea7fb207c9af48098e7620242b953fb8c6a0b64359935ea7ef0c1c0d64ed381023b4a9fac157034d3c1e9af889d1e0d290e521862aa7e7013c18651ef8d1a47ba9f8c4931d4d4fbe32986809e0f16d4340827b1e0e4faa6b8c2d5069a35c2967d2cf0c6618e431a8c10a7db15145f553eb8b6a18aa916d22d25a14fa62a2853d1b31206e2a2853d1b291d6e3ad881a9263125c49853e78486459a9efc5bb0d7e19449edc2430be94f6663f83caa7ab1abc863501ba036175a9e8c2c302c54f3e06484aca7931324905512f8d6244ba9e3c2d917854e7631f865927394f1623e8dfea7870b4c34353c185a61a02797c6531e5d4efe26486aaa77711dc6ff53b789264ed616988baa767194c98253af87f60e7422a484985aa21223ffc33324ad1fce3ff87f309414eb640b884c9a8b124c2478d449b03152c6c053a9859e1a029d3c6f107011af632986bd0dfd4e9623e84148813170c20453a385860942341c4230d0535c60f1836e9acb35c46b251f1897247c26c9c6530cfd35966b285470a7a) (ReplayFast.packedGroup 6 0x17f47e38fbd08e63c049308fbd1f8e17ac0d7830b027e1d549bb83dd07be01ac0088015056e4ab29d0d3a11f895556aaa814d2ab33eb40e79522aaaf156427755559f620724a91555387ee4d9aaa8c28d05d1553e1858250aa9b0aa415b8fb71f8e03bc23d9204aa9711f47e1554988c60e1c20350d5837e0164188800f259a1e7498180130491003e006800f21a9288615182bb1f66082c188824924fe28827cac67b1f29551e1b687d90ee24ca4189830b063a2a447d68faf029a4ab497980f12a7955162fe8fc4aa8703bc7e0954188ca3ef2a9fc14d028e3eb22d6c4670b5954f60bc816eaa7706d415487d8aa7301dc15792cca5870a9c1568fb725863ed2777cc7f1ddd54de7dc831d1f5954d633b8fc6aa634d5441ec3711f71202ea968fb3042a038c41e92c7101611cc02e95310bd64c447da930b037e3eb412a9533863a3ee2a98c3e72a5f11cc1ee552d84b63c02a93c67b01c61194a9683d9258e1fb42518581082e549aa96c383245214bca93552ba58e0f72a92d5251f621ce4a94c1072a4f06ec7d755258362355c7d755238dfa3f0aa90c2991be1547e2cd84faa08717ec8215519a4ae545e027813298833da46964c2b985630fc1ad8c9298570d641ab8c2a985b31041ac83571859521ea438b9b06b62ebaa66cc3d06b63242979c0d925e510fe21f8e6a82d7155c0b552bf8ac61152855d0ab1ef941de95f9076a107533484184271f815336216841f1f7d485620f9214a583473422c801507ad403e80794cd1e2d14a60e6852925192a1e5438a888daf419478486d72582096ca8c52c1aa2e3fea022c045258154761ab951b86b230a2832d06b1e5a096c8325519a01e3adc85a55179d6e42a2610c359184154561a78347165106260c488f8aa270f9c1f18f92aa2315ac27d84c7136d543e2a6854f1ad1472625f91c8aa1b0d5c4ae53f18a8e4fc2a85c4930b1d275e32389d693d712e408c84d893af157c1e094a892d725ac4b083ff12f927564eb89eb0a822752a84c6f326f5541e37085510ded255e3578956aa0b192c90455038d3a1a9c3005459a91e099ca2c8792aa031cb4a7fd2c721c5391e3239345077e52a24a2c9451c8d53f60be81e6a9f713ac1e654f98ca62652a7bc6470bd13cd631b854f10312cae79a8b2f0a8a2caa79ac5490a9a32e2764c035099a3b2479a8532967f34242a48b3ea9eb2dd42a28b88a44f15242a28b6c9227117c22d839d07f6244a68ad2270a92150c68a54f386a2152440c54f18c761a02a77cae909262b425c8cb9121c553b621e80e908ee12baa75c44b1d8953a606b90e308463afaa73c1bf28e14f6e06e94b6a45b18d491646bf8d7e4f6aa72d157062242fa95ec5bb0ca24af2a71c4912551181e3038532a91f0d24a4754e1866e0b9a942d2851df9387e0108e1ea8ab515401c54ad890252b2a6ec05729b9537e06d80df01c63d52a6ec05900ba3cea0f4c58503d1536e06e80d9223d536602b80db054a1cea7a1c56b1e85535e025929ca9ab3e74a69c391002d534608081050a69533e2b084eea3df10441cd50f380ee01d48794c41992a0d6c62050df836a038439f5049858209da37fc56b23da1fec8f786fe9fdb1ac42a688189fbb3f740bf817b1fd93f767ee818321bd391e7de905502fa412250bca170d0d07b606981831bf2391c0f654cd84b63feaa65c3070701532601883caa98f00f404554c581ee4bdaa61c0f702c953061118276a97f11f42978a44a10b1dd43a28124a10342141f39080a97b17e43554f619ec20acc1888364a9770e2c23583d8a97300f4037548d816a03242575033803e523279ac1cd02dd3c868198f351e413f6603b80751fb1523601a83caa75706cc9d5813a969f2d442b58b4ea8fb087415f8250a873031c0a35363a6c6071c0d353a5861a4be617b8331009e0c2295cc47508d2162295bc67f09c64f82957c65d0ada1bfa12bc2c304ad49262a6931aa42b118c24f501f8d5e4c6c34590c29db704bc92b4df39aae13ea486c6a50a6a14e41cc93a48ff31fe426f489d88fa104a445c6531f9e4da23c7c491074a19fc44e820c8beb333c1ad8c6e8be70bdc1934519846e0c9a210c33124ad10161a5881884d31ab41a5854f2429084632986b50d5a16ec3fe8515260a265442c885f03860b6416582db24de20bc38d8edb121a18ac2f985f525f611b402e838b04861cfc445821104d20cec80f92150a3210842024211868208443c78df2a38f16d441185d2a327194c1bf82c72609464637092489fa33f44314518f80a651d28c6c43d256d3a9e0ed834b1d4d452e2f891aca29307140b7448381c6120a88ec0e30c4a0ac4231807526e24b641a1826ca1c711ac1c583d6a16f03d40d881649c13041c704509b8382050282bc0e908ee10f404f8023082540ce0a7814d206519be2a9866e8fa71fc43e9503d80be438c84d9057029a40f284dc14b029e426a858c54710313dee3258933129e27962a389e491b714f42a488da81f303e407984d89cc7253c2498932944f03640f292f900dd288e1f291c6943b151484b4a17a5721b3a4f7c14b02923d624ddc06100be1a9c34c832a8cb7017c81f431782720c5a311c6230cb524fe163837a8cb7196c51380190a0e26ea342c87b103e4b7a32dc65b14461a1450b86b70d9e215c8f6885f0e3620bc42c926f00c2))) (q (ReplayFast.packedGroup 6 0x3edc780814d0755043e12c8fc7021e3ecc0078fc3004e00b40ad8fb1295a55820adc141001e3f0c0ad8fbd02123a047d642598282003c7e181091f5a043c7d9815b24b228847de4141821e3ecc7de81091f5a49640a082591f8e28862f890d48283032c0878fb31f7a04247d680f1014e4e84aad8fc11f6e4bac15e82b902823f1c7da87530be2557a12cc10f1f6604247d6925901e20b047da81bf06223a32087c25902d23ebc087810d1c521b1c510425984b20afc7da807724b20aec7db955b02123eb40df80f100662c5212cc1691f5e043c01a801f004e00b40198e2904a2094c12c943c94431aac12cc5f91f89056e013802d027e033c9d080cd08f23f02007c00f1f6600cc0ad8a212ab63edc15d82590bd6094a510c0f102123eb40ad909b2562003c7d981c100b249643ce95391f6a0afc137415b801e3ecc18581090ace05a47d7810f0066407412a400f82123eb4188952d1f6e3ef40ad8fc70be228840848fad038249640788259001e1e72510c1091f5a03c415c8fb5062249fc84d415baa5a3edc0848fad0382496407882bd2aea056c137c03300ee55da0b4c26f02d23eda137c26f1f8e04247d680751f7a4964013802d027e0af4aba8a21019a03ac0778f011f623f040a68465206928861378fc702123eb40dc80751f7a016492c846108fe11ec39f8fbf1f824ddc1c592c307ad05a60b48865aa5a3eca137c1691f6655841378fbd02d23ecc2f881091f5a0ae45108fb484df3ef40b48fb30be204247d6826f06220962137c1091f5a05a47d9831104dd0f4e9fc8fbe84df52f47de42599f7a04247d680f1004e00b409f80cf274203347e0847908ee3f0c4328fbe82d300cc0b482592ab60f4c7db425982ae05a412c803304de410a12ccfbd021200cc2398fc70586096417f84cb022105a60848157294200cc0b493a12ab63f047db88770576399c17f83291e020dc406c8fb082d317ac7e285fd02d23ef47e394bd88e6410e0848fad00ea06e407892590f3905a67de8fc708e604247d681b900ea016492c80f1006a00cc18590431f6e556c128947d26e21cfc0658fb525324ddc1a181690a264f947df838b07bd4bae0848fad005a04fc077920506223eca93fd27f1141410e15d80332a9d2c563ce826f86160952084cb1502123f1c085c2c31f660af4ab04109aa522c540838faf00ea49640848fb70576042c7808fbd1f66016c2399371274203647e092eb1f61042e0838faf162a04247db82b91f6a0d0c15d8fb3041654a4065925901e200d496c929904de05a4312851327ca3efa084d52d1f6600cc084810b1c523f147dc831d04aa17fca5e4b15820e3ebc07880332a4655049509043090211fc7e18fbf162a0d0cabb5043aa46042c0848e292aba410c7e2555d8cee548aaa2d3e5082a155429a5541aa4655d40838faf037655147d9805b00ea496439d95412a46041c7d781bb00ea4964aa28fb300b655d439d802d004e04fcaae8fc31f821b4cab05575804e00b409f80cf2742033423d8fc0aa47009c016813f1f8e55d406793a1019a3f0423c9522aaef09dc7da55759f8e041c7d781bb2a8a3ecc02d807524b203c401a803304ee3ed410583432aee09bc3128fbf2aea1cec95081690a2648a4a91557780ea496496c957526e15516a99803304a1496692c82b71f8d4b0e1f38f00a4b3496415180332a8a094a92ccfb3055a3ed4151803304ed481e15a8fc7027e11ec96145ad836e16b217ec2fd240e4962abac4731f7955c60df814d2ae255d438f92a3272d55d69d0957380de0f9c7de5571837e001c001813b0eaa4c3c9bb85eb10823ef2ab7c469056e4b32ab5c1c3036a3f0c7d880eb2ad555b602d8fb500ee1c7c39187d91c4e3f0c7dc956b837e3eb40dd8faf020e06d47d8813f06e20814ab4c5750441559ea988fb0aacb4e842428fbf2106118c24e45738a2615ca98ac2bd26295586a968fb6a5d703bc09f8e291f724bac1b88e0b8536382a940c1c308e60ac403b9565250217c4ab0528180ee0ac4239805d27421cfc9bb9280aacb01749d0873f26ee0f9cab1c5eb07b94b2e1f192ca93f30aec174827908fa27e47df93f90f924b641468fb505621894055835f04d951be158946e93f317ac4fc9561a61e3eca4fcc5eb0be227e47e3445988b20f5aaafd2711141555615990d4a7bb1fbc24e413f827e3ef29d0c0dd1e0121d6037800707b104fe9d08fb310ea3eb415981af03963ebc03a813f1f82071c7d880e100b63c041f38465259a4b1c06480c727b954d61f18e4aa7bb0f7471085eb2a6948669ee8fb490eb04fc7e088751f6211940708e819d563c0243ac13f1f8211949d08fb3038a3c047d780dd07f904fe7808fc527423ecc0d780c9016a031c159813f1f5a072c0e781c71f5e3f0c7d8807501b221d490c8fb72aaa557c3b88e80aabf4e847d9805b035e1f64aaec4711f7955561b38e66a4334e849594e8183d616041fb84b290eb4e847d98fc51c5255547e389fb07ee523406480b50966395432584da827f3f1406480b5027e05341fb93671f6104fe9d08fb3062206bc09f93a11f660c440d780c9018e1d4c919927104b63edc7dc8e8124320a347d88fb501b201dc10588a110ea17ac2d28fc6aab7036c78055598eaa4ddc1ee53a1aab23c04aaa93a11f8d556606393071f8a17f47e395591f8a) (q (ReplayFast.packedGroup 6 0x4a5411c810b2a7e2c547d98fbd036a0acc1f388d88217042c7d98239041e00ec0af80eb1f62033c7808057036a0acc3ec807726d63ed211cc03b2a86057a085d5330472042c7d942399f7a083c94a803b02be03ac7d880ef1f82033c780800f07ce119471090e307ba3f1c7df85eb02ce3ed415688ed036e2882107c7e91f7200ec0af80eb1f6203bc7e080cf017202cc0588f01001e04fc71484f309f213dc18d8fbd24563f0c1f384650756161424e8fbb083a2594ab2415f9f6e2194085c00f027e54cc0a3403b82be21940af955b1e02015c0078e2900c2096405e82a305860afc7e38fb500ee00ec7e084690cf63ef41f38fc5042a202c08585eb0bfe19b437e86251f723f0c7df83ab2a4e4b2c7dd410b9f8a042c43c8fb88217096410a80bd00c2003c7148fc51f723ef4085824b0bfe0eaa085cfbb1e023ee47e2825905863f1c1f0803b1f8211a402b83850472237c18e8fad041e042a11ccf0100ae003c09f8e290bd617e4420831b258e042c7d6403b80760fdc7e2403b9f8a3ef412c803b047202f4125c061001e38a47dc821511be0c7c1d5403b8472237c7808259057e3ed4065803b1f623ee436e85a920d212b211cc25905863f1c15f8fb500ee0a8c06580bd00c2057c2ff85f904960f647df82391f760e141e943d99f8e3ed403b838b07a717ac239955b1e02015c007813f1c523ee41d58fbb07ca0f64963831b259a06fc7d643ab86023bba12cc06102be556c7808057027e0eac7e092b51f7e01e47de846b071609647dc8fc7260e278418e82ab0bd63eb40df908a87573f140af8f01027e38a47de93070bd617f42ff85f91f8e0aac7dc89e1063a0c647d686fd0d5606fc7e180ab1f7e11f42958ed282bf057c7db421f845e186a0afce811f8a38a47de83d302be09647e383ab07ee12bc0b483f3043e10742398f0105723ed4746843b08923efc7dd862507ca101c71583d887e70e2c1c28fbf04723eea1dec4af02d212cc3258ee287571b4c7e2815f07a63ef478083ab1f7e08e47dd83e51f7a3f141e9815f07563efc11c8fbb070a09647e384731d023c0402b83d9258e0ef41758fb105720364252423987e608e21dec15f027e38a470582e687573ef40af82591f8e11cc1e98e811e020e2c1d580d91f620ef41ec87c925b20bac17382b904f23ed4105946e877b0f849b343ab80f2057c12c8fc7056a3ef42398f0100ae0bac1738fb9057209e4ab58fb5265218941058dee82bf0f4c7de8e81027e3f042378fbf02be3ed403f8ee1240a3ecc02f8fad1e0206fc15980aa82bf3ef47408f011f8211bc7df93f90f9e49c40af8fb3055a228428e80ab061654947d6415f9f7a3a047808fc108de3efc9fc87c90fa20f4c7e2813f075648147e3807d056218941de8faf0156057c4be46d3a67a3eca237cfbd1f82119478083e727420f4c740805708de1b4c7da8fb92ad654aca9c46d3827e4134770446f87a604fc04092051f663ef4740846f1f8e0af4066805f1f5a486428ec4651e024e8402b8fb92ad60c44a9c9303114111be2328f0107ce4e847408057001e04fc15a8fb906e23ec40da8e0d1f6a55b4a9c92c726060f644338007061654fc03743d39f7a032c81a82eb0a3a11847408f0113f23ecc41e8fb101b211bc7e086d31f8e120423f83d31f863efc96380791c4d1b4e78082b51f720a347da956b250202ac3d2446f9e0220f47d880d908c2032c06280bf00ae04fc12c86d308ee481c7e38fc31f7e06dc03c92cd258e11ba1e9cf0104b211fc1e98fc093f33a0423080cb1f8a4c3c2fe8fc713f23f049ae95671e02036458a8eaf1f760fcc22384ab0ab2410e2f283c693f3032c78089f91f864a047da947d2a6225347d8503581960ba414d80cb1c5240d2746ce291d1940d61758e8d9cd63ee2740ce811f6617ac7de85f107da3f1a740c5eb261d383615c955090ff0aac96647a5aa963efa3a9c52f0441050623283e31c19042e9d082bf05863ed47e381bf00ee55ba01dcfb900763edc1578077162a0364185831d0ea63eb47e0887f01de04fc2308141240900ee1578077162a06d406c830b00c2015c007813f1f720c74aa382151f5a1e9401d806f1d023eec029810a80770184007803b00823eec085d47502151e961b687a49d030f947de47a5801e04fc38f87250f4a1ddc5488e37a5e654f47d74b15829a54da510ce591f8525367dc875386160c74ab88fac894b3ed40da95388637051c27984f9063509662528f0104b23edc7e2847b256602dc9cf44a584b23edc7e2847b027e21941d5c2c30bfa2532137c0ed08f6554a12ccfc508f638a407782bd07ee12bc0b4821f9f7203bc7338e6b0c960ba20b4c4af0ab612ca0adc1b725f9043e077931482133c04084810f1f6e3ef42358fbf1f72030c05984611c520ba414d8e370b2610e42584109828204fc08482bd0da50506040810a821f018495941099e023edc12d8fb30282165c1858fb106da3c0408480ad08c204fc714857f021e1b2c2638faf272e087c3a98313152255da0a0cf0102122782087c41702173efc2358fbc82130b0c959400f827e00b401380351f7a05a47d7800f08c211cc238846b08ca3f1c7e18fbf1f8214bc209841702161292007c1691f5e04247d6925901e2009c016813f001e3f0c0a082591f8e09bc24080cd021e3f0494881731f62) (ReplayFast.packedGroup 6 0x467ca3a91b10c4a3c040e181bf236a13dc85e4f0181b6015c15292831e0201a40098120a63f01dc15292cca62b03bc2594e2ba11238ac87153118a960ea487c83c2a613073423e925f006a50625f4cbe91b1219146094be98c8619045f45303a7fe304c31c8de2a5fb11fc52245d983b61762979c6af0c761012916c6af24593ed631d8fb48d0f124c34352ed803a5322975c5bb0d7d2c5e0a181108837106c1ab835b162d2cfe59f835716554b9e82c92e393de427259fcb3f0a9a15145a152e19b3a18d46d04f919f22348a597c1e303b22cba965cc7b0c6a320a961cd2b0c6a34c281ad03515de18d457a50358c7618cc57642b385660abc8a04ae5a06a348c5c281d915c94aee5738ab703ba29b2959ca5f16a32cec0f18b50a55b13dc75188b8a53b04340ba50ad836242b2948c63f27513f063208fc093d714fc4f5457d8d7615f2764c4111d914a1631c948ea50701dca6c448388d2120a002c1bb000942262359088a503107caa4527f88ca54d293ec64b23211b4e36386d2a4a30a4c9285275838e4bb2938c55f283949b603d941aa4b3036ca6d525581a252e28c6c477231942de0bd90b69de7154c7794879833a21e27ecc0731fb148660e5926ca42703a4a75520780624b8a25dc2170975091e1f182469d97131c765430f80b20c3a122c149048948162a5940ca3f318fc9da518b8c7e4eda8b0c555231524f6370893c828b1b2c0a24efb8a8e3bea8afc58127d920d631a8834a28714fc9a150d581ca3b122c6c0e50b1943060279254a15b034ca7e509b83725312845c27d298d417e026839108860f2a45bc2c104e51a6e34d88b69e4b3c948d4504d8ab6191c25383bf08a940d681a81db03c62d2281ad0ad1569147e2a383a9250912d625a925a884b21bc8b08803084a147a806c5890a3e12141fd92be9fe7151ca854447888e39aa7e7c1190ff11e8630787a09f8f44ec36e91269f8b193c28a47a58c7a1e92498c54512613f0e95d86ce8a4312e48a1852102264fd27e0c54b22bd1476358851c9f7f04649094fbd8c7e23aa7ddc6591f7316cc35f4fb786a218fc3894fb5869e1c4a7d9c60b242d3ec631993b29bd73ec46f586611bd93ec632986591bd1232619681468afb16ec464416b8afa05aa7d7c3510112153c8fc828a8f9f0b4c3e74fad8b9609da7c7c64529e53e3631d86531f9e4b42780c07726113b4e2d48c269d8f0144a7d4ebfa21a427c0a68f5c9d1b0d0c8a04e8185b24612732c2f727912c162a48b04893f119424f4e378cc2508a714c3f70955389e2328eaa9c4306cc0f34e0d8c6a43022fec7032851095e2fe8256964f2c9c57f834715f92c9e1a68349164d382e1a8834b178117fe23e85fe9bdf1ac4941416f82de05d40e685329b7b3e3c2118f8c986f035c01e8ebf27f1008601080330265308e09581270b312c560288e44950f03940514a218d7a4b8496849fb88be15549f2845693f3194c5bb4425883e109461b496588da49d24a6c04f009606aa3c6c20b0f1a21c218fc267063d23b6082905e91b30bdca48941e8c0f181c99a48c5820205c243fcff3084e44c243cc0e510cf012404f48659af21914601483d8c763b1a405c033003e08d23e7c63f0cb21acc48847a5892619fa1e1c3a904190c561e183148e2f0bdc931822d028600e2369c5c90c0119f68ba8343220519b617b833106f60df438b83268bff0e449f2452b869e0d1c596451d8a9a046480644a5810211f4973446f8de20dea103c4a7040d0fce85e906f02963e0a1ecc64b095d057e030815e87a703bc90d43ab89821ad4277839d23790c7e319938e86370e741fd93ea863353d42a685491b490afe01c91e3076e533a12ccdbd27223692125c64b118908e631f86510b76516210ec46703861f62107c0df10fd04fe543835906b62a5a09dc6f30359042e21e929d0046433a084c0e11cc900ee15d935d08420b92007c0d91d55000e001800f05663eca007c00f1f62000c01d80b11e0204fc154954d1f6e3f044a6935c801f00ec0758fb70552000e0018fbd02163eb401d846508e611c47e092911f8e04247e1400382163eb401d80cf1e02015c0df813b1f6e03bc0758fc11f6205340078fb30622000c7e2400f82763edc007935c8277003c780825b027608547d9413b807602dc780825b04a23eca007c03b0166003c09d8fb3041e01dc03c8fb51f7e087411c918f1f7508e6107800d00020c2c0858fad037e00ec0678f0104723edc07780eb1f823ec41f4814d24fa01ba11cc20f00ea3ebc03c8fbf00ee3ed4006830b02163eb401d8f01001e04fc11c92911f620db4a9e931e847308e494a824b262108e678083e9007602e471487e91f8a4c447dc85fd0bf21b2418c8fc70d56120c298841d28d5083e185810b1f5a06fc01d80cf016e3c0402b87d9259a1dc496392b10472083c7dd930704973ef42f581408473042c7d681bf00763c04007813f1f824a440778fb11f6e308c1b68e36841f00ec05980b1001e38a47dc8319063e057e10a8eee82770c2c0858fad037e00ec0678f0100ae057c12d8fc51f6e03bc7e0800382761f64956871f000655ca09dc03b01de3f040858fad019e3c0403b800d1f6a04ec33e92331f761c94a5b415f82163eb401d8f01029a3ec407589fa821700ec0678f0100ae003c09f815f01de03ac7e08fb1041e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21643f886b907c201541ad851506c20d8c4b188870a8a287492192b903c2437c39d9377272624ac1c6d27f16ce0e3426b492b85ca0d9c030805f060e45c47b08f3a923704cc210469b8d3626eca3148e387ca44ca459c8e311650b964d582e50dba43f21fcc55324f10b9688089ab018602cc03083f905ca0c1c83290b507f224ac16c82cf123528ce02f92e287f344044d5938501860304059806105d60fe418390651466295478481fd0aba381437b4a5580be05240a78f4094973c240c1900e9467440449580c101660184311820503c63c221fcc061018602cc1759101135624ac31886490c960c1c83283f914660b6485a43f993560c1c00c892b22120b644e58a4b0b6a0fe475a8a54a213030c05982eb00c2419488090b580be3de40a590b487f300ac00d850f0a1a0fe2880c9ab1152141c87ec33921570bdc030805f0d960cba328c65125212d9e23283d693b7151489741d583aa2d9a4e9c6b70c6619447e143f9879e0fe2053c0a700dd147e320851e936706dc0f349ab9256018402f832506ae0d6449249a780c2017c34d9264880704bc20194ce9343017c855499393b6274c4d9498b80c2017ca7249598c6a4ff2495c05f1356188c4c585670ad6264c263926512560d6c4ac498b934e262c28389a09357140c4c549a193561ad4367885723da2f9c4d04fc580c23f148594a2386920d2c58947478e8e3e9451191d2a17b1a9c34e86a30d5218149e89502a153014c74847478e8e544c7cd46558caa122c33f43f387e619fa178c63d05e14276211883e801f39ec7d091db23a244e400790d0a0f74b44837d2ab27c140ae898910902f641ea814c79b25093f866e1856b1ba51166960801108b13e5603980791fc1231603e91f3141a23127a4d55925ed056e2c2815a9e031894940487f90fe44e276cc2cf05b2307a757c6af0d6236aa74dc463084612749a9808e9d2f01dc0398079200139668f184ee9c2f0d6c64c4b67870a2d9a6fbd3bf28a92d9e02e84732591283637086ab12ef133c2668038872f0e5ca48478d9e921f22156c4690cf6128a135c6b72579082e10582ad04d51d0e6eb8dd889ab1354193470f88fe1052331c07f1419056e23180e102b63802215c0b5019212ca1f9c42b083e18a21cfd1cb22f218948e1426d836e070484e425780b2016c8544163a1fa15342a58b66821b11a47ca40d3a2fa40a413e9194807741bc1cf803b1d46440407a807524ae0c2499782fb01a6460c96e936b26ba405c8b991530416016c086811da79a051a086c04305f6017c13c822d28a20e0c387872d1c323c0206ac0f502fe37da069c30905f6495c837839f00763a8c88080d302c6405c0bf800522e650e413940d386120bec92b839f00763a8c880906f04ae051c0e391270e863e0a01dc39f20de42f407980d3007601ec07280d52306495c184804b02c6441410c82fb04f20a4c72c917322020a940dc8f8307e6036c3c6834322a6018446f82510bd60b0c8dc810d0e9a4bda086d2d904da18948d8918f2352467c2398eae81ab00ec1cf92dc807741bc80b804301a642f4079839f007609e418482fb229244040bf810d23060354331410d81a60e7c01d830905f64524880925704f242f4146935d07e645cc3c69152807741bc80b804301a642f4079839f12ee460c075803b22a60fcc74b874d24ee043408e4977a0de405c02190bd1db213541399153018e0c4474d910102fe0fcc0798e1712ed3a6e1cf8e9b06113b6680b906f01a60e7c8b98ed9021b05fc8809149021a0c2276cc27d01aa41bc02190bd01e6198e045872d0e8a0fcc08e4163873e012c0b1809c81a741bc85e912702920e7c92b830901a6405c03d804b02c64b7404f91831cb2037c880817b1f0600fc76c40d38292010c0c180d31db106968da81a4873f0e7c893925702f241bc7c1803f029e036476c866321793b660da80f3023a49ec3a0836d2546460c74b935d22a5058e76c80b701ce460c7c1925706121aa434e816304b6454a72cce9b253a03042aa8ec928a139361d99160873f3e0c1cf92570cc7355c815439fa0de3e0c01f925702f242f41f980f3073e04743319100873f41bc01f817901e6047403487250e8a1cb43a080570612495c0cb901700e6034492a808b011a09e472c93352306467c9b5935d073e45cc9a491528cc71d0495180af0cc639348a9947d22e540ae18482fb24ae41bc99e9257265e017c837910101ea01d401f805706120bec10c8179023a1d0481580cf01a2036c80b918300960a6401d936b0072454c8b98383269140ae837803f02f2440407a811d00d21c94184806f04ae40ac99ac21900a608d42f291b6a36b3f2c90c4e5981e60354021811d0e821d14951872d011609f48b984d51d2e454a12bcf8300320c241169257265e51441c182fb07c24cd4113825709a208bc837803f23520f948cf9475078e46c420e824b1d464404780906f01ea05ec72c811d236a1d043dd8964a66b41bc99a8f82a67b053c7804257a0de3e0c12b9335829e0fcc780c147038e449a12bcf83007e095c092812102f203cc07a90bd1d46440212bc2791f0600fc3a2872d1e02449c12b901701a2022c0bc817f2292440212bc27904ae3e0a780c7450e5a09e47c18e19202e095e149829922e6460c00c806500da096c8db915304ae46e48d483e508e6) (ReplayFast.packedGroup 6 0x144200dc0270032019c311809f2866018c06280b30036272c2598029231626bc2af83c108be02740979068813f08bc0138019137e42ac49791eb10b2207c35c89cb0c3618ec8ff92df0b6244ac4e140678032009c855892f0d720b949c287050ab21bdc03191af0c9626fc4e389af0b6a047a031c6310032009c855892f0d7250cc4e582d31f86194c4e34029803600a411a40559152009e0eb90ab00aa14ec2818623004e1b6c3fe885910c21fc440b858b24b6018c2ab81e080c7074406280c10afe40f4274811300c644d449b835b12c5009e35a86ad00aa140c311856b00ce009c45785530aaa155c45688ab11221b3c42c8f8f112a3f0478740678a06188c2b590ab00aa030405981ff0aae018e4bc893a804f140c31190ab00aa1ff4430881710b21fc42b3853b0de602cc02f8027003613fc0318555098e155c04f84fb02661b1c06180f9126e231c0a98067126503e63fe885f24d20b94121825d058e0dfa061c01b0166027c4fb89df11ce076c033c1190b1e187c00140638ad626ac49d405589fe0152030cf231e8e3c2c7be8f8101f63e1202ac0f90a06188c1f080c10166017c120938903fe08f4031805500ce04e40a981d31182224445686b923d6045c42f926900c20fdc12f8f971e7a030c2a49242818706dc23880c280c30184895880f1ecd074e030805f03b605247998f3d04860fdc89588e682a7231c0ed889882733d541fb8f5880cf009c00d813300c2017c0338f571ea63cc47a684670e3203cc0618139118e046449b413980c23d3402f83111e61030e44c82431e91019e030805f0b0a038481e8f991e7e3d94440889908ca06cc079823f2399015603180f90482017c11e8027003604cc18783090a06188c1f0803f0272037402a8585029e161c4608891115a226403781d323d61c7c42c929525461fc4a38838d2199015607c8241047a009c00d8133061e0c2403181390166140c06081ff00c201540a9911480ab03e4120805f047a0b94013801b02660c3c1848063027203740598503018207fc9c493850186096c18b80550296019c8494055807e0f8402a88c1110222444568899101e01bc3fe81170476183438f88590e1222cc40f83a10b6e17520a9c06100be424488881c101e6052c97b92331c6904e60598503018207fc9c4813902a60b949c280c30166096c18b83f700ce447a18bd12b1466203a0a9c06122260fdc88b4139807e4e2402f85030c460f8403080d9029e2304448889900de15240e986b90e3e1c8c9219295254651c409c815321460fc42388e4b214104e644c888100be0154407823f22564b341fb84712195018e07c824100be08f4013801b02660c3c18480b30a0603040ff862300c204e418b836100c6096c363880f207a0d8c2c2903a86c70b949c280c30166019c8274361a0c6412c2c29060862f3c7479585851e5104e61729385018602cc03083f720ca019e9a58e6a80c7140c311805f09f6131c46d84b7004e006c09980b3018207fc9c4831707ea0d8481e806700c60d8c44788f312a6283c0ed823f047615a482a902d20a60e1409c4363898e236c25b87fd10b21fc426c856b13d10d8646090c711590c5e03090590cb61814828430f80be421a120c0f905ca009c00d891b0ace03e4281862303c223dc25a86da83c3231c1ad88ca80570314015864b082903e607c81d10a06188c0eb81e1115a0c3c12086da861f1ad450e41e185ca018402f81e112c60d6c50a893683c3140c31181d705ca03e40e8938500be006c014854503c21ad43fe8a1d10c2159c2b588170b1e090449d84c7117213ec749869d06120dd437b8f5f1cc509062b3823d85ca0cc44d341e18a06188c2a281d701f2074435c8a1d0a06188c0eb80f903a247ac43088170b1e119c42b924f10be20bc93485670d72017c2b5835b06c21bf44b48887098e13ec363897304861afc9ac825f0d2216f42df80e300c60c5a0ebc2e5130a075c198835b12a5075e9c2806100be135c34d895281f342ac07c81d712a60b941bc82c7129e3ec44a441d781f2189c4c5805f00c23afc11d8243047e41040bc85030c460f8402a83f507ee2684804838507b611943e492c725ca387411e81e103ae4b341ad8886847b1ef402f90951e9e3fac033806303360c3c86e415380c2017c8538585214903e6281862321561b6c49288f700be1ff442c885f0fe24cfc4178669110a24dc290893b098e13ec1b186c7128e03e42be894881f315bc2b685450ffa218440b875910b21fc41f0805f00aa090411e86fd02a6163c1c48067259a4b1c1c6909901f21e721c4c0c5018619dc7ad41538a8a017c02a81e10b0a1cec9b892330712054ca1b8a5507ee3cf20a9c4d902a612f44ee43898a8a018c0a7939509b20e2425e870a8a4315142b585208cd31ff4430881710be20bc42c87f10d6a4e2449589ab207a14547e281130cd214f49439243257207844dd913520cd26ee030805f137519a628a86b500c2017c4f48a070a8a28741218669248607844ddd0a722c63aac7b249ab8ad625e61ad89689257017c26384fb0d8e0d6c4b982430afa25e2492c5030c4642ac36d856706c623de4a984d786b626121b1c6b50ffa14541b18861126e249440b8545143a490c26b86311ef64c6c1a488f689af0b949c2805f1cd6253c33d83071e410d8e8f58861102e)) (q (ReplayFast.packedGroup 6 0x31d42a28c6095bf2b7c29e8ae69b3f34449248b4a918f34ac6d488c7171936066888c6106a632fa6becd1b18d60d4c66545d58dc24cdc26385d49af736842a48b709ae30c1ca094d69802e359e2ff84fa9ac712cc22b4d538a7a15245bc4b1b9636153429f8b1c963731642a18b1a9a8b1aa4637d27105f1317662e854518dd34de602854517dd0c568d08d3685f30be4473831507112c9e1ac8b26951b316c5468c391ae22e7a6a0c9df1a82468413389249a8334dc1338d3d996e14f465c4d399036367269bd2ef1b41330e3298845127e1a0264ccc9916f615045b14c998a86153c6ba4b01a5ae2c042a78d7e992b07e42ae949b020206a209cc39d02712cc664a8b3106a22ee264ac34906962c2a644cc8916620d3c6494b37a77a4c5c94b4b11992a2cdc1a48b10992b0d2c1a88bbe99130d1c1a58b4498a717241d984cd23dd314652a93a308112d961ad8cbe946704bca678233146528d62ba8b6485db29347728a3482a30a64176413582a2159c25b813520392e0e2aa92ac96df150c6b14b33966615142a68b829667367c2a48b6e930b2ccca8789849897312c5b8854b16c5312e2a6854f1ad530d60ed858e9847308c5b985491b45308e2a2854d170d25ce4b9834d068e2eea4f4d1ab1ace15046ca497993d225e2610cd1f0a8a342a4a7c4b926e9236646c894f1af52ccea878b6e961b2ccc586834b17752cce1a8834916652fe65fc8b0d069a2d1a5fcc34f06a22f3a5f5c34919212da65b48c530a96316a5bbcc730a8a317a5b4c5470a8a31425b2c16b098e38ec94b4b6180aa0e2418449eb93d6316c2a48b1a964f0d6c6464b1f8612202ca8b4b01a5ae2e1252ac6c71ff9232e91388cb1b3928360448a0c946708ac11f4a15942a2d942a08b7c942b153c2a18d76941f170c4e54a0d8232000a503ca07068e0d345df4a0797a60d2464c49f797560d2461849f59a4a31d41a98cd493d7153458f49e9868e0d345dc49a78bbe269a4efd15f17d614fc5fc49dd877253da4e7d43b026526fe025804f035926de4df89b693970f04a7b45c7927a171c25e49c79a0619145e949c381720272324c6491dc526fe319863f182925de4bb8d7d0a96367a4ddc9bb1b46151c6b649bb8a8a36024dbcde70c72305a4d7c47b049e19d24d5ce6d0b5d269e27086aa934344141504993a5662cec9ad8b009317097c2e2838c930b152c5b04979979a0d2464949778a8a151c6b44973979e0d2464a49698c8242c2495cb2712560d2c1a88bae92c700dc011823492a719bc23e8606929f152c6ce416b898e05aa4a4c6c9128f0bdc19893a5064d24ee17b93568c0f13042a98606926f1b8426086aa92670d345db431780460c5a497d3f30611239e09888e692570d3c59349258a7e1514661491b80aa06b2487cf3529622da2483c6b50a7a15ac92148f786923382479c3311db523b63228fae91cf04a401c48db8a9a14fc5bc424d849a525a46cc5470a8a359a46bc63d27e1235633485bc9197489c2a68b80918f0d3c7f644c989921752462c101026510a621489428187030c69b48c18ca61e9245cc22d007122ce37085511dc522be31a91c6915b0d2446b48ab8e0e4822454c56b13c922663829326912b04bc3fe8859103e12fca0894ce9123193c859488f911e221e44888870ffa216440f835b26d23132448cca30ffa216440f93691949223e627835b195104e62b18138910f0d6c6254885984230d4610835b1911088e111827491031abc6fe4827903a20a45bb4825897e1752410c111062a00e2262c4ef098a130c11685f7844e00e2106d515041a32220f0c5f71281030606081e11a71203e0d6804d14591ef628d8e2a8e331c643de8423083e40423ded19d085a405200dc01b13ea107c2168f108e33405c8d88427233d018e03181aa8e2f0c0485447099aae4d8a36dc03d144d028e07380a28033006472c46638032198a34dc01911891a2e00c8a0c8cd300644bb465b803237da313c0192181129600c84a48c47006438b461f803223b22ccc0190b31175600c94208b7f006461145bd803223622dbc019256915a600c8eee8a4b00648c7410f8032043a15fc019057d148600c943c8a3f006477c44e9803252ca26bc019295912f600c94608953006476543db803251d21d6c01929110e8600c890e871b00647324389803251421b1c0192895024600c809086c3006477043178032481a187c01925d10b9600c8ecc82e700640b9425f8032482a120c0192419033600c80cc8073006401c423f8032478a11ec2d904770d3c0ec836e841b0d1c1a58b3a83c3190431a8d3c83af192c4ba41d38a960ea428f868b0d1a209410641539f823bf209cc09b27d606ac1fd852481f303e49b4413790421a3c2e941178c76471a07cd029104d03161ff907a818735146a040c18c7a19046a940b39a8e12a46aa409f83ba2afa033d3ad0f49018ea4a81ac80bf07140ca81fc80ab00640959452805703ac74c401b9b7a3c3200cc01b0a0a006400d81370ace188c015805f0d865442015c507003500a61c283ac804f191c39e401b804e273c01382e5270a015400c90ab125e1ae400d8e7f23d6216442d87f10052188c38289cb005623542ae86f700c6192c32489c7132646f44df402b85ca1c14356938513d615344db8e950aa23edc37b802b120d00a6013801b0b02) (q (ReplayFast.packedGroup 6 0x37642a48af503b6357412a8de1074e01b43fc42559906357457a83370456182c12a8de700da090c7ae45d9a46e3fd209bc501026d174646f94448a3b074491b8ff5092e3b5c7eb41378a0a0cdc51a893b026e2b545b88da11a86076c24b806d0b1e204c3ab9241022600ec2158cc71e9d04de2828703066e04dc117851d194a0d6c626451d8d6228d474c837d03a21474318863f17ca46446048b0f15022ef42ec8bfe8a3b3f5c639835b19a504de2828703146a17445618d4d16aa354431d813717b2329408c834b0bb237bc6a4927d234d04de31d86b106a23edc09b851c8ba31414381833716b217446e78aed1716125c0ed806d0232520c3ad81548ba328d431d83a716da49f449885d096db12ac1e3919f092e12446bf493196da0d2c5c2893116f52db66698cc9126315ac4984b598d6228d49678e9906fa07442e88fd71b9d1746358885110460e9c2e8868f223524ee19b84210d8a546407f893a967b2cf46994b4b895600ea59ec50716791f4e1d1811907de1f4c26f4b3d8a0a33cc6988d23092e2d2c5ac8d291692348c2a48ae5156a163c03688130eae1f5492083ef022604641ce8d0f07f22cf25acccf31a62348c24b863b0d5e2d246918ab51d4e325a5a5ccf31a62348c24b84ab15ca08047e34b479b32150c5b94b3d93ae0f042af8647291642bc02580190452027405c80e927ca491231bc6e70c6e2dbc5ac4b039606153c2a08b0696072c0c2a18bde920b241467d854316792d0e40f926f25a24ebc9f048db91b636542a18b6c964f3b241b14b239dd616642904afb8dc6443c8b283fb288d2a36485888d0496085c2928e3b20f92a265cf8545174528d66bd85450a9a2e12512ce590a9615146bf49f580fe264e03d9360827344d42508113027124ce31c88ea921f183462846378c6e243a482c54f0a822d0211ec23d068e24ca40dcd39103614fc6db48ef9b6e150c5c048538a962f8232ac54719550bc632982f085f3277412f423d97d62f2a08dc2f90611045608a811b265907566a2830882370d6408a835b192d045608a811b1512077c549411b822a075408d88ef0ffa218c3dc823d059e08ec429423d95f608f45d5411b83aa0454366833911de4c6417389050806264c1a682cf11d6461432a85030236221232ac6cd0caa2a324c9cbab05b23a044e98ba70c1a046c5ce4905a85a30aa477c1d5022a2e6ca7c8c4490a7077c59141d5845e075408a8ecb1e2631ec0efc2d91f61075608a942d045e30fa08ac11503be0d640ea8ab6822b0d6408a46558c1a144208ac6550c6604547a386b90d9e21640ef8853125623bc7f68b2690a71b3419c84fd10a523bea7c8afe90a70b9c31986b90d9e218c3dc885f105e2164356820127be214c47794f91e6923be4c98aff1686125c8fc485390a623bc306918522520b4c480c1db179523be69094f3179d214e57f8b4705a618348c2465586b21952385c5c32391195e5128ee911dd195608a81df106e1ae45a58bd318c2349427e8d9e85df07645a241d5a9f229d208ac115027d046e0368f6e822b0d640ea8f4d1e8e1ae4367885f0e3620bc42c86cd0672077c5e98e1727be140c32b94f90d8e1b3419c86ad12022f1c481890517860e8432a806d006a008c1c18a350e223dfc5e484c907be12e492e82ef0f92046c08a88530b821c2a32bc2e70c322f3c169918483bf08bc7a341d59e9a3d1c35c86cf10c61ee442f871b105e1b3419c8c2d045e0b9c4fa863305b24f7c74086810c9e195c288840907c20fd47ab918107a245fc0ef81d506dd27d650389f4985b3d347a386b90d9e217c41786cd045e3cac9ef8f5518593d5e4b98f558a223d4e306822b18a13cae6888a071e553d367a386cd0672100e2018f4507760e827a4c35b19b53d1e61586b923f915f6121857c9e6b2f2c5e181db1e6701b47a74c75911a0f6c1254c71825e42a42014c618a9223aa546c7fd10be218c38d87b9151a15145d18c750ca231c2546ca8d18c13cc657a8119172539666b585471b41360672c8b8a82a733640a98cb097a718e43198bd293eb1ae44fa8d811dde18e41a98bbe9e572f4c4fa86391ddd3ca65e38d111a1a0c7c6464f23868e0d345d84f11978a0d246454e8787ca3e1a68fc63929e52d165a581e3170d2b8e5a28ae31d0e347a17cc6a905f10ab607182ac9e1f0344845426b8c6609aa0f4c0e103d1389e06c8e26842318cc1084a339e8a28ca204c60d081129563068a549d9315547644f0d8dde51da4eec5c513b93c2e03a8f949d5f1ab475744c3898649c277ec53d20193be631d92b69d4f15247534eef8a8a4c6a086c2ab02193b863198fd0986f108c61b4ecd81be54ea084c1b702111e3e320878e83d306dc0f4488b8c76222a765d2cb0c7618cc63c4eab95ca18d45a28ae31d0e3e425a2cb4514ce078c5c04e999d320d441a48b349d332ef41a58b0e94e70d341a38a729d273a4c5e3834919193a4e1a68347176539fe73f8bd10692325a73fc34d068e2ef2732ce6517a20d445a44e65869a0d3c5874e639cc6325c1a58b489cc70d3c1a38b349cb32d8c0a98b709c0b1b1c353860898df1aa41818c6e92a74a4c91d439b8d4e1a74354839b27c61822303c607082a032429189529bfb1ff408b885e8d2b08b49ec44d38d5a16d48de84d30d292d965b28c609bef31d41ad8cd49b7b) (ReplayFast.packedGroup 6 0x241ca3e806d0ebd241e7d48f4b1ef23cb47d08a41037611b428d8d870552002a3cbc6d1066e0dfc3828019060e41a40298511076e0cc40fd86f10de6484c21b842b044e00e407882a128fa09e4268841d0f2e1b5c1f5d065201e0fac78446d78dae4b9a42ace0d14cd1e5e7a08f2d1e2e3d641888eb6885710ac242851110160c3411a814728ae3bcc74485d51c1a1d7e09189068daf053c0a6903e8bab3ea4796875f1eb107ee00c8307066e0cc45328233045e17942f186950d421a5c37086ef0baa07ec01a8f9d138642ba0fdc7392a3e41a200cc01909fa07ec3cb86d70dda1a7c48c80168daf1e5c115823303f6006442a83010da20cc405288df0b52168c77185e70e8e1b5a3cbc01909fa0f1c0fd83370662351400c85a910a907ee00c885503f644141838a65045e1a545ad86fb0f0e1e5c3c5947902fe001409e469594ca08ac11983010da21a5242acd950031000e00189ef1fa51a560528ea682e33294624414982922e6a091ca4b20c9006619b80190a21035611580a58b86132200cc019066202941ba8b59246e309c4f0812301aa1b5c3a385e729aa139c37b40d582460cc40528b5913c248dc613837500320c1c18083370cce2b2413c8227045a19cc6cc839d2066435434a83db0e72095c27384f50dee3bcc14a8d5523aa4524832900f0386010c06a8fa51f563de47b68f4b223a3e82091c331014a006491b8b5913c219d430140a5897e006418086d1066205c4119822f014a175438588df10aa177c1dd86ab04be03c436b84f902451b5e1f6871d23323eac12d91688bab1bac1bf417180320c1c180833706620d9c2ea88df0cce367c13c8227045a36641ce90330d2a0f6c25584f51de613e46aa91d50dae41947849105016a05c43af8e0d11ce2db236bd1d504da41948078f090dae060c02183111c1a38f26aac71d110e35546a58d5f018a34fa6cfc8df1593505c6cc45d586021b4436388552066387c02984e70ad217545644855860e12fc27786f306fd006619b851114ca08cc2f285db04560c1c18086d1066e006437791c90c3105266cf8f2702922152532c3370c3525164a28e4107ca3f740018def02fa411a264cfa3099200e2091c33111be1344183833706ce13d4255812320ca403c784806d030629b41f58a5b14ca462c5374123a0ca403c78481830086048c3a0874525461dd4a1b8f3f03d23cf2753c3370c313a3e23884671f2d367e0a58d9f1bdd3a161f483e723113966841907720e93836706814b029e424412d90929c1b3834827825b20953836790814d04b640ba483ca6514de241c5314defa0a60f9482a4d9f829e053481b83e52071366630b84ab0e8e221c6278d4f27ce356a3afcf4b1f421d7c7a04d958e0a0dfa6bfc035079935467d2903b22752b162b18a0906ea487a55dcabb158a2b1c55f918b14ed103621584ab006a1044a76840d044240826a7cd611a7e124c6a74d438ac2158c1e342519a862d641284ae793de3d02564d2d3002d229e5628abb09262afa06acebb00da229c06a910a86233d041888f6691cf239c5738491159129865308f5c97373ce45cd8d509af70fb43a38d5d8e3a46ea6acd30f06f535468398f3a9a9b014c1e54d4983ae186a38ecd590e3924c61c4893091cf123c24b8ace89db13b41db934511cd2c3e587888e94cf221c56348778e0642e443b837a94c3453c1f39152907b29b45338a6f14ba298435c883c9a8b1d1c4474381866e1c0c1c04d4390ee0dfa69dc051139d34e621c9498998f013c91586ab0c4e171411a4cab8bca3142652c2431a75325e8c0917f07ca3dba576caf715ea2b0c56a8aed0d6a20f2628d415079931369ae837a987f00d4011813296b302dc06381fe873f18941cf83e516b130b60758beba79607fa5f0c525072208ac1e64bd9a0de4da25e1c03f007a000a5d1cf7107c63dca5cdc3e907ca432a312cfa11eda18947d546d186621b425b9c0ef1d092dbe4538b6da2ce096c8ca4b59a3ae4744312917a914f0f9c4534b3d8f961eb41f187c6961f46dc7c383e923451d6e792875b1e363e0a08dc4eb076e046a540c6471c9d24ee7c391b707ce46b249cc6a70b92172c498c8e7061120562a68119074e43e449c481384ce2fda3fcc54d0a7e2dfa3eac48f1b211d6e94f83e31ef91d5e3578e0c8b9b0c24027922084ab095464243ef86b6321210fc613237504de59e8137043e0cc45ca8ded0b9a1d6c6f184fd15ee357c0368ddb0a92125c0ed858f10261d5c3ea924107de044c1ce83a51ea2363a2e6caf71abe01b46f68db30b9a04642a68de31cae0e9c3e9d01b09bd1d6e27e8d5f15ee376c2a4849703b6163c40988150eae1c6c9208113206208bc99993c3183917366af8af71b66144438285cd1b1e191c39e919119ce42ec34945cd8a9a12443e9421f843e13f42e6421f843e357c5ca8af71bda376c24b81db236e176489445cd843e357c5ca8af71bda36cc358854d0b9a08bc97a8c1d1d32214403682d324d2098a2e6caf7172a36cc08c8d5f1bc60e9c83891a30a3b014476380350265087e2e6821f09fa376c6af8ded092e2e542a48af703b6163c40892f5183a0d44a79851d1d1d17365298255190a108497c82f70d965464010803502861c4432d832b0bb617e42e6425586b6339a09bc3370e0604dc8f28501127636c47988b930a0a)))) (q (q (ReplayFast.packedGroup 6 0xdc400180951a860f1c735812f101d025600c8371000601942ae9225012a526c0d3829d01ce28b45b982e9126a031c00f9568812b0cdc001801900ca186c1b89225066204ac516809505c6223c3a3855d095e11dca46857b13010256326922480cb000c9c381108033000c44c80950032000c0bc86d1066e0cc41b38301060e08cc115822f0bca179c2ef84c911be12ac288944f0ac2269ca4f871509ea00e41ba80f1035a0894067806515761b5c092406589564754092826d0dae4204032927b030d044619b8510812b000c00c8a33066e144444c80028033000c36880191a860f1c8198e1f025e044404a83750dee0c042b48525053e13d409bcef300c50256088880506620cdc447861b000600646a183c7206613f4255812f1c3e05e43688367035a069c04a8d57060215a441284f511be47540c2826d030e1b5c840806524b249ec47380f321a50446a0b801980060cdc9c388990a21000e19b833100320dc41b980030d421a5c37086ef002e01ac05281110bfe10dc1e085af0a210446377869f0d2e1bb42f492dd26ba117c3cf8f36814b186c333406ba0fe00d420c400380320cdc00180a502be05bc0359245022101ae001801906e60cdc09b8019000602940b7815f0d2a0dc416386d1066e0cc4180830725ba4d74029880b046a19c462888250436515c74b944f1de6223c0ba91d50baa39ec36b806b14d229b453789d314d505be220843e82bf112422340a5800600641b98337014a009c5408510814b000c00c8373066e029409bd1f70c96393c28840a5800600641b98371066e029418392dd12c641a422b855b0b5e15d491440a580061a5400c8371058e0cdc198848501de003c37c82e9262a031c27e85971d2a4a34967888f060e202c0a385d50dae20f4576902b014a22ec4458af0814b2bbc1d38ad68037113c2268e6a801f10ec21c8e6a800704dc117801b014604dc34a801906e20b1c3688337066223c4180935d046608ac2f385df014a39aca2784e70a220f2448c84db0b220e0c0af91d51cf6003c03c800300d629a45378e7514b901ae0b79081030e01ac0c18ffb13fe3f4a0b7cf2d1eb2060c78b40039aa2000c36b84231e5a3d9c7ac82451e81028e27594ae803704dc11780190d2a04dc11586d1060208cc052833126ba0c1c051837116e61be43a3816f289e171471f8415003505be3688301045608cc05283070d2a00641b8833107da1c7471f86d71f55006e091801b1cb2053c43f413780320dcc09b83c709ce1bdc14d9416826f1a5419b8331026e351200dcf67003605c209bc01901de121434a82c7066e0cc41b3816f077a12ac23b847b09fa136c3188291111e0e7c625813711d61ad445d8d81069633920b7cb730031057e0af8b53163239d45ab415f82be1ff469f8d47158e28345ed415f90b2217c3ca926904ba057c0b883510112516a0afcbd704862e72091cc4906b63272069c6c70266187c07f84fa803307ec3338019060e0cdc09180d306ea07ec00c83010da20cc40b7821513c2237c161825101961b1c36991f710160c340af914900964e0c9f285a908ad05be19b80d306ea07ec00c830706021b44198816f09fa47dc2d4888f03d2014c3a341e998a21d1a0c2cf791e5a3d9c7d28f4106223ea415480e3037e03cc23395550f3a01e44a58ee712a905be1ba8b59246e1764834851100a6393c2af864b0882202c139874b0e722094104945704ae19cc447914923aa39ec5b78f791f4a18947b68f4b01c60b42069c019060e0cdc0698123a0620446013851081a707ec00c83070da20cdc198836706fe1bc4379870520d2144402983b709a210ac0698227007203c40888d5709ee4bfc44791d5030a116c73d925121e6048c4f088df05860a8c2f5816f00ae49648408187007e053c0da9365024105be7a5816f0a363e82091d1d50246015c92c9081007e061c0a781b5024249ec3a0817b0fb243ec15390e8830f44ec1f39136830b110c83e82a082473de47968fa51eb23d9c7a58e8f00b601d40bd8ecd0ee207a2088c6d1066e0dfc3828019060e41a40298511076e034c113803901e210ac25f84d10de207ec20e830106620444091926113c251f446f82c3251a0a8c15085eb111e5374289905f02de1b5c92c8065210204843a087490fde0614890913b226e17b489f4185a546212c86890d7036a3b3a0b7cf9b0c4a102c7d04123897e0c04368805300320edc1138039060e044407884d1073a0cdc1bf86f303f60cc41b38257024a215436b925902de494482f8093030a0734946840f019a0a8c8328f0900ca048c09081b500ee1d043a292a30fb21dd4a7381eb0912434a0c2ce89035e40d48328f0900ca49ec0c28187245e23ac578416f8dae03c420e83ea824b3d047bc8f2d1f4a3d6418894df13de2a2c54984972755034e215837f0e0a0cdc28884bf09a20064183906900a61bcc0fd841d06620d9c405830d046a19c4a2b922b09f2223ca6e91d504da1d7c36b925920ca3c2403280d320be05bc73d81232a721d14958812529ce05ec8474123a2da096c8a240d39e124194807812303da38f42c280d28ebf3d047bc8f2d1eda3d647b38e8f29be27bc03b89fe88570dfc38283370a2200641839069076e014c37986f103f610743688331090a484c21b842b044e0a8401c80f10f2e355c27b92ff111e) (q (ReplayFast.packedGroup 6 0x1bac62686150dc21a7c34b86a121664ef498981368033000c010801d0d460c2437786e10d2e1bac37686a106fa07bc00c819d002e0dec6b3806b02ea117a00ec03b045e000c00e802100761c0ca8284ab0a020f1c0308085010201ec38c89b0810b0f1c255875a80c3008400e850100761c0ca8283c7000644640698037006a008c30a859910ee517c23f85fd03de13a41bd401d8042018400e80311e8a0f3404a40618006008401d80d300c2021c04240d3844e08b45b04087800600840fa888f007600dc01a8023010e242c63a83bd019609da043c61b02590216001837880c300ec010808506ee0182042c51105361c52030c5110ac204bc9a0403b8006034c381837b0042021c069870302ee12ac0019119010a0e8401186f90246178c2f2815112ea155c2fe81ef033215fc6ff811d007604440304123810e034c042802100060e8412086c30b8a0c1435540d3810e008400184030a21021e00180d3010e44642884087810e000c30d870306f5047638c8122810f0214069935d0042000c0438309024e04ac2888703223218540328e5503ea0df2043d35d0d3a1a9c18281750e2e021a08dcf4918f5044603688e6810f008400180870c36185485c8e5503ea17f2043c0871a89034e010800318e1008600180d30d460c24027802109fa1a5c350870506fa4884a8f40d38042000c06986cb05ee13f406ac5cd0651034e010870500061414069822f189a186ca2280030042034c382829b06fa168c77140d380421c14001837b01a6000c184869d0d520084382837d03e60064a8f40d3809e0c1404280210006034c01380d516e604442f38915295d044628286191af5034e27e8b1e8043000c388800302361b0c280802108424be417b89cf0b9a5272010c00302361c0c010822f02390086001811b00421b0c47240218006046c36180870e061404088860b02de192c93e817106122c54010822d02d2132406985c9245204941c085d9030e17ba0b8c11b00061c0c626816f05f61aa436187031c0a2cdc170837a82df1c0c08ec11d06f5046e08d851082d301ec0b493448237046c0ea82270222192c36582f70842000c25f855f128204a427694a9127205bc2ec817083ab046c97c842102221b2c17b8511097e04a49158cc713ae08d20d3c07b010202c405f8d6282d3020405880bf02d2115a0c3c0e508ad06165118e0b167105d637c9314824b4b741e98456823714440888003024a224c0ea800302220494449861902520be40018111024a237c0ba8619030a046c30c855f288a4b7498a86f908ee3a7a0c2c11b0e8d05d630c88871ab6220c627416fa456331c2b486ab0c4e192c1cc8454824b157c25f86c72456049430d90bd061247240988939046a192c9a24125a0620c1438541118006044421092f905ee1b2c09287030a02485c4e785cd065617e46ac4125895604440b784210c320494001861907da35720b8c327261e0de20b7c1110842000c28882f7280612ac4a0870b1272186c3038125137227244e689b1106626f20afc6fd22a90476616837c82230444381800306f61c0c62686c3010e140408e822f05c20b8c14d822d078e18544ba8565098e057c27d85950bf9057e99785cd07360e2208ec6c3010e1404992815f0c2a08cc12085db0bc61794355897505f60e242b2945f0a4e047427d415f8e06313436180870a02182c58f86a702de182209bc77b09f50496051874682231444001811102be224c30c830905f604dc096888e8223057c0928003025205c41179325022105c60af812526ba028c6cc415f800604949ae815f061242f418484bf0c3608bc2f284ef1c0a1bcc0b7ce5501d60df20afc003095604c40948305104a1c2c976861b161d04b6255893a824b14440018125061204b4117861b217a1742096c00306120bec042812d0c32367c09bc25f293e1bd4a45412d80060c2485e84bf0c36179416284ee824b0c14094813100060494117861b025a20942e8412d80fe02c405d89a103fe4e9a092c003025204c40428825022318642558d9f04be0eec6bd40658d8e1664304406180c200ea00cc77d1bf5003e55e856b157d000e1988003001e1bb4370801900ca07e444c80170f8e044449a87cb04ca13dc2bc8577218a4c2423287a724da1bec1fe87aa82231bbc34b86a10b2e49cc27d8d570351019600c800f00060cdc288812f206238943334019801e1b8434b86a1066201ac00b400f80060cdc198801900ca07e438284fd0e7a009c8fb861b111e0444007893509ea1d1c229838f00370c0c58a400f83f203bc007801b05d23a5464a90d9018e0882088c0031132019600c8003066e019409283c10a21019600c80030ac60cdc03283711cd6025422993d7071d019600180190ac61b4419b80650a224f5c26884bf025a31bc562880b061a0afc10d9457289e04442298441026d04460018019158a0cdc30d817906620d9c9048375071e223c22591d5259e061413686d724b242040c3803f210a079204ad3870a21006600186d100320dc41b9809502be05c491f81110aba46bc5b9893509e213d42bc857502de519a088c00300320dcc04a815f022205c62f3871482bf1b440018019012a0dc41178b7302be24d42ae922509e213d40b7949b137e28b20b7c12702560c0c28f86aa82bf0cdc0018095024b28cc28840958032) (ReplayFast.packedGroup 6 0x216440f86b502ba09ac6fb8eef13ee13b42e4848889db16cc2cc426b8ffa216440f815d0d6a173c967885f0e3620bc20e800307c21a6c83c86931f861a7416984ed17522e9c19d826a8d3b3ee4a16837c8d371514042853f0a2a3f0c33f86b908ce070c15480e31436287c40446938cb2194c1beccdf06923052098c7fd0262194c42c885f0de21c6c1be4609a11a088200ed1291f0e007485f901903661b6a2d6d3bd021e4f8c12544e787ea0fdc446415d8c12139a09ac15d228504c649f8fb0823f0454a16811f02621b44349869b000613fc3fe8859146a1b4c09a869d0d7d04d61ad87fd10c21d6442f882f0d6a33945538fbb096a076c2d68119026a337a369ccd325e6376234dc5cf0d261a6c1a58c2e8d27000c32587fd10b21ad438291f711661a4c28486d302ba2a9c7c58cbc8da737246648d970a9a4bca368cb2106b62cd235fc6af146a380c6d8469b98e63b2c63041318ffa216440f93690d3504a609481308d731ad48de87fd10be1c6c42c926f0ca63ddc9d9867f1df2038c23387bb1c011a6e99586b523fa1a6c3fe88590b9e4b3c1a88fed0d5e53cc00186b90c0e0d6c63946b9997a142466946a9a3fe18ae12e864f0b6218aa34dc6b50d2a50b41ad8b208d2b47f459a45e98bd214f42a18b868bd336ec2a48b7c888344d48a1817b250d047e22086e50b9e047c34a86af0d6a1ff48ff88590b6a17a2220c5cf0d2a1a6c220901e8d37173c40244419e262c0208fc6410d2a1ad43fe811f10c216d440b8b010d3609a46698aa70882339234dc7fd10be1c6c35a8b8517261e9424986fd24851a5608a80030a121a5440286b523fe1a3c2da8d6b16c616b45664695822a1a5435c80030c82047c36785b510b2207c2eb83a90d36407c27e8b710d3b0d2c65e469b8a12312a34ac0030c821ad43fe811f10b216d440f85d70a120ea462f44dd87521372344c6a90d351a1e38289aa8ce7130c410466d8c66464a2d6c54d1f7d0eae2a983aa83a703842d6415383a61ad41ad81528c9b07547a143f38ca60fca31bc35b18f518d616986868c5708dc85946258752175a304c911173e0d6c5d946078a06000a290c6e126de130429045ff82860ca22f7c0d71d3517b631f863d178917a65808b63080a32c22ecc6451aed17561088b0c8ba33dac46045838b0619fa21ac54f0869171e49e85c50b8d17261a48c168b330d6c2cc8ce08b5f2fe47328211106d16662be94010d7d16462a885348af701fc9bd86f5132515e6605854517e915de63f84f48aeb147c34545659cc22e2a105d2db041510fe76c8d351db210fa293cd891b860ffc6f1428585a60a1228ec63f08191466413936889eb48ac73c44f18a8e15145ee433fa67e49bc40c833f23e107a693788190d621a246d981e90c5513b69b48c2e89cf50b46d6415180960542244ccdb138a338222fc50900050cfe19f9200889b13fc0014447880628cc18089a68883124c61a443f85a62f5221dc60d2179074e63c8c5f18e6074c62b415382a632f221cc6411ad910ae1168227126110361698fc28817354c477423985a608e2033c0671fe50ff616c905a826304c441243eb972a15246ed43b7876e2d341a58c9a84af18fc12b43d39eea3a145d143c99cae18d478143bb9b6615345ca41fba35a3a1c8d1414d83f62be2059c14d016509061208de2876f0d3c1a38b388747239c453439b87361adc4c2439b8d5a4c6c3678c4b0f5e216442d8636871f24f48708e94871314641ea42bf83c60afa1c0c357197d0dfe1ab8bb286fb19fc2428b4286e72d1c2a6853f16f90cae195863b0c862efa195cbb90c7e336a188c545199d0c0e66a8545197d0b8e648854519190b462a58cb885874fa46dd853f1b450afe0ec8b08854f5474a664125824a0a9c0f18b88854f2ae40928b4c853b3c9c89683e911c509b6537854915d109966af8d3f07fe352a12dc35706b230c212bc34d10910946275851c848f136c2cb843b0a65091657b865315f1047608e8a6e84871b5c5738f2c83db07d40f6424199ba099c60941119e9e044489141fb8cb22bca0fac349069a326a0f9cab9068e2aaa0f6cbc1068e2f52042c1d50a8a1d0c6eb808483d336cc4098cc083ab36bc7d341698dc24112091c12302d237920c3cf231e2105d6011803701021a2c6ff41698c7619046c8414d829a05a46d541718ff2366c2a18b7482df50fc1ab8359184905a61d183a71b1105361d283a71add04de4918267131104b68ef8d4e824b076c0ec8d26824718f431d8d88823b2ba40ee8ab882230f94892409f813e2ab204ac6af2185021e557856b1561021632c8dd480d71e042a6853f14c501866d491351b8100863798377035100767c39129029a42fa00ccce906b6321a001c0030042480c00c802100063b6c00e8511242e108403086eb024e1b2c17b92f900d6182c6ac832680d701ac13c8227053202149188f9c810b1e2ca6987c70dde1a7c3d6945f048e10343e5406b8dc21be44b18a4680c31bac1bd403b89e60caa00ec0190842044c365802100063b6c17b92f9003a08bc722803b010202c405f93eb077a1d6c4d889c1136a48144e4403b80320bdc01080031db6007411780d32806185490b8510803b008400c86cb00063b6c28887030cd900660108003240600741178018803b000c010801d0d460c2409785112232))) (q (ReplayFast.packedGroup 6 0x15e400188730262084469b90051195160e37186530b062f9a273c3ed2375075e0eb84e711960b4411487030632277c37081771a6e15e4439868510262a22342d3df12b220aa273c22909ce0cdc11441d78452075c278c33709cf1e8400141d785a208a43d383190a76075c117881b0136192c00b83fb062a16d429d82c3010a1aa477042d1845213c429d8d650dc20c641688703235e23644dd8a250dc64cdc19b800301a6330c3d084cd24de25dc3428afa85a3360c1688d65063214ec3719337045e4be421088d9044e049c89e869312ed0b4600e822f11b108a6114823184620d5c16842298452139c48686db02b925361618dfd0629243611484e706ae249436dc6e10c9622ac18c46559b5615146e945ad9982151466b44e78d3a0d5ca424389861604521a9cbf70a8a3032114c229290a0e2454483530d390e2611485ad0dc20c6429d86c526f61ffc199812b0b8a131c70d42298b5a272418c82290a764cdc273822f1b7a31741c485759872151461e4389863208a429d933709ce0b641c48b7689cf026ca1886e10d8a0bdc19982270ad2034c20893ea87131b8c2da85d3103e21149f7423199f2139c67e4229939a0e2446c853b06324cdc17b86c50caa05b411482310ae919563628229129a2434345438993762734362853b266e0c6417b83330db60e22168c65505a232b232ac5450ca91b6e36287ff05ee013c36d49cd96d227261ad835905c5271e0e4947e938736a42a28dd08b5b277c0ae822f10360b0ca15831482c3058415e85ac82c305844854925924a34f24e0c3330e21232e603854517e121ce604854517e51a765d98545176d0c6618c89eb06b62caa18cc8730632270c43983190dc61a7446586b523fe16d451a469d90e60c646118b5d16d614ec72385c313820b4c34e8231164e24f24e1cc231666084451a49c18dc64ecc51a48738666270461188cb01aa2dac3708b5d0a7621cc34e81d7167d21ce3e78b328773191c36286e110e6170c1dc9406938314ec5b586e116ba191c4ba8b3e90271b14199881285df0bbc95d41738ac6092c0b98532937b402c92f44c58ac204bc26249b999c6087c1ab8d2e936b524c37b479d83b61e7210fc21f19020d6c671421f9bd60cc44d88de919c6087c60c826707da45da10fc22f07da087a4d8c2f706621b2c27649ab8a0e000a4d3c4370956142c1e349a181b2385244ec52f1139267e1c3842712ca4cc404643cd89c20f322c7c1db0a92163a4c9c0771ca5261633284068be3392c1ee91a50be245324c0c003022925a64ee83a0929718fc9e0493f927e0d5c653493f800633d2407c6c1101d24ee9c0890a9273190c9e047f98ff234ac1698bcc926b0b3c600492399ee0d5c6544919978601ba48ac35b1555241e001833891e3107c90a83871dfd23be02e807908d64b32473cc7f0c4d0bbe5a281db05de3492472c07b0102116a471cc630a8a31da46ac3a91f1922ee358915a885f1abc322881f0f2a20644a1842f051522b61a38850914f2a141338aaa89c72264a1384e28b27535c14f85928097012c71182349133118c20f886c893f0f8c24f488f911e29d416c82cf1505224e44982d905a62f1a449cbf5059e3442447c2d3059e2ada443c29b05cd21561738e6701de2152441c0cb280921fe50590ce8f3f161455f41ad835a1e7c0d54877a8fe031c9aa485581960f62380c70123ed214e00f8d7e9097282c20948499dee3fd2421c0b71ca120f632391f4906f2d440ed81d919d9209e02b805d1efd20868a7847122a904de09b8a528b8b495c027822b0b8a0e32409c5070c2a1b7a150c19d0541203e30586de8ff30b3c92947f387da1cd23eac47d0afd16ee2dd8ee08f5f53bc57c436386c600e432d8b5b0b9117162e285ff8d960d8c2ff80388f5715ac92691348f4f1b842aa81d68f3b1e74943479f838a51fa3ced24b22691b4e36586d28bdb17b44e345c985fe17223cbc6c50e021b7a3c0c5bb149d1d7e1ce8efc8e973b449544749892e1ae23a1c63f0cb21d0a3a2c63f0e874c849e045898b12267c7e647418cb2210a1e2cbd317a218fc69843b987720f141b1473d8c2610fc17387188e732b640368d468e330fb46f591988e2f153ca7147158d5e25a237ccddd0a8a36d2379cdb30a8a376a375c88d04960e741fd87f28db716fc113868a86373e3418d8ee08daf34942a28d108d3b1a745f6854d16111b4e17f94a48da30ecc9f546bf9a26151469346b98cb239ca354c485122513c6278885317d904b60968ddd0faa358234ec545160905769cd815c8d37343c2a28d228d271b8446a45c989962c5a2d9c07f00f60a8206ac6c905ee03522ccc22724ae30fc31144eda6da0c9a273c54b1a110e261c489768913007408a40978ac6025c78f415d9a0e14f4684401d8c0e00720a9c1f90aba1c1437088b31c460a6ca658fca803b000c27f85cf003a1ff442c881f26d2054a00ec11f02ba000c00e848906ea0ddc485947d09ce5112244d50509ce199a00ec09b0ac6000c1f0836702f228240d48d57060e139c00e426b8136192c001870523ee07e4786820682bb000c281800309fe173c96787fd10b2207c0ae86b516ca37dc2a28eef13ee09ac9b488ad19c909ae1ad8bbe82bb05742e792cf0ffa217c93486b504d6103416986a884d750b4995415d8b9e4b3c3fe885f105e) (q (ReplayFast.packedGroup 6 0x9f48a088b722b215bc086415b816a02dc05c806522a6161488682e51fee3d74075914708ce023c41f872d258e510c93f83dd229a17ac2f283f50c29042603291530b0a44340759147016a02dc05c82e51fee3d7404781092a024272084c0b702e502ae8aa914f01563fdc0ad910d01d604240d9915082133d740759147021201948a98467011e033c0b3849d0fd64b9441f827904fa0b420b3c06522a602e420e842d0621056e7ae81b700ca454c233808f019e02e40ad87ed100e127420e8423085a45448a685731489056e0e8808f00ca454c05a80b11d424b1c39192551d7e053c0b6905d01fe1b2c2798b670706189a084c05d00ca454c233808f019e45640b3914701d6443408491510716108c24e815b0fda1fac0e987d1130904268ac8167228e03ac886805d011e01948a981090cbe21ac3f6866b03a7023c963952e82133d7488681b700e601948a98467011e033c08492cd0e3e1fa4963915724aa12740a7841d20ba08c402884eb07224de20b3c07300ba01948a9808f019e0aac156821d0fd102ae8a7805d22aa023c032915301ce03948a3910d02ce454403c80ab22b20aac33d81d2815745441c580e5221a039c8a38f5d00ba01948a99155011e193c10f80ab2299087e0208899083e1fb43f5815b0f821f44152821e81574544072910d036e039c8a38f5d00ca454c12c9141054a0b740554259809a039c14986710bca51120b3c0e5221a06dc073914700ba01948a98467011e033c05c8259093a0ab420e915722b2059c8a0931f062a4b1c171416792e21c3c0b385fb02e90c5605c838506234cec8a642e3811e01948a980e7228e0ab48ac8f5d10820b762f58e0e84b30394886805d00ca454c233808f0fda1fa49638259117e042212cc0e7228e02e415582a522b2450412c8415006e412212cc0e7228e0a948a082ab22b2024c45b421fa50214641d741b39eba00f48a3806522a6023c05b85ef02e709e413e82e281df015c7ae40ed8dfa4562074c3e91eb9023e5308065819e3a8407780e901da451c7fb910d1eba01cc01e8057043e019403783e10366510c8a788e102e6179425d92e50c3645044d382a522a211ac9b8406580ca45647ae80ed221a03a47fb80ef228e033c38f872125ca096416e905d011e3d7402b807310423b32047cf5d007a165c470805122ae38a420e808f04f209f42f283038ce24502171c27322810b7639092e503063864787827905a322dc8a04259a29e1c7c951821f00ca456412c846b104245442cb84f7213e426c20b90e484b31c7c94a83d71c96438c1c1914d22a210dc387421f81da02d4a32816c80cb3d740748ff7007a03b4067806504b24554470821f00de0b0e27b8ebe84b3019407791470c9e3d7402b80e91fee03b48868475036e1cbc96388e1046317c48a7421f8e3e03bc8a38f5d00ae03a47fb807301da44347668473229d05ce029803d288617940b9896304f2023c70c841d20ba13ac821406581da443403281b3836e06cc8aa81d789ee427a032d14f08e603bc8a382ab0c9e3d7402b80e91fee01cc067937125ca0fc47ae80e91fee03b488680ef228e02c4a2185e500a605cc01a80650c2905ce1e58ec7083a37e482e416da21a3d7475f814f0ef641720b5c6af0c7621a20aec46501ba12743f692c70e4621d2098c5b50136244c242831a810b04c404289c8826304c40b68357026202142ba4131810a04c413c82e702d604c4042815d059e0b0c13c83151a823ec416e825882d705ac0988279010a0b9c0b982e30606075c1678fb10ca616b49fd83110c160fb4199918682e7021410f86d7063205ca10fc13104f2021417382d306ae08c41338fb105ba1afa0b5c13104f20214173821f03ae04c4042816b05c60b3c181853b266e3ec432985ad27f60c441dc83ed2331087e1688319043d0cde1999184863304c4167831902d609e4370808505ce099c16e870702ee0cdc37c942d13850cde09880f91f62195216ec6c505ee0ccc26a916a85a314ec99b816b010a04c418c86d705a608c47d880f90d7e308419989688463021434d421f810a075c10f854504530d5c687421f810a075c1ab8d2282d708c4042c0851376087c09882d31f622892042c085045214ec0b5933706320cc417b92570b7e24f2114c21f003a0d4c0429005000502161148085043e1b8c4e1913d285a379a042c229060614ec18c816b0dc208a40428e47043e0d6c6de85150ace38ec4c54229810a087c4ca8130843f26ac6c186f9000608a409882d1043e401432a80f90de50b46098865912962114937831f0de508a64d585ac83af32f42a28cd282e736c42a28dd882db30942a28c2882d73594098816b0c8e0c54161881b124a03e616980f882d7000c6b2813106321b8c0b5881b200a05b412c86b505860214206416d8e06184416e416b8a76253412c83370e2225d2098c1d7026208bc0b58259129a206a0b5c53b266e0c642bc82290dc20b44098809b0c9608bc0b4833102d61a943538699245613b448582e1004239b40b9816d137e2c8c870416b85a2103c29d8319045204c4168857906624cdc0b0822f03ae1b2c0b584e912164db48598e71010a46ea2bcc1d7045215e400e88e306b616b22bcc131045e0d4e62e835b06230c4465d41318d3a04c41ad8a88826308a419881d706a60b44114853b0dc6) (ReplayFast.packedGroup 6 0x44340cb90e51eba166c8aa85ab0b0201648a8851b09c501667508013221a00540d086f71eba03740ce905d032e439407a8179229e119402e82970b3a4502015c003040100567fb8013221a017c0e290e5039245548a7848514c2022c84f810722a202ac8a68f5d02964174275805101ee033c05d80150192016406b810502f207bc2ce802b228104160998c3f020a5512083c4230f79017e067808b213e01647fb80d7002644340328ea11eba052c82e810703fa51fc02f8179033e166c2d590e50dee455407b8146820f004c88680ab229a033c242808b213e3d740a5905d09d6014475081070b46166c90186870266179c14d880a820f033c009910d06ee022c84f80651eba052c82e81bf00b23fdc06b8ea103fe05e40ca8a1921ca03dc0839155028f119c2ce914105720a44139410781ae01cc032914f08ca16748a082b90cc612948ac9151056e4b54944408b9fee004c88681c7020e033c0a3802d002a035c8a7805d002644340e3877b20ba010c6ab90e502fe051c0788033037616748a082b9011505b615e847f0c39041e3698013221a071c17b88c881f73a841c9839528c5033e07d80cf015645347ae9147020e454404083912886014c2f280d31d21041e06781791fee02ac8a68f5d01ae4a243969445258e0fd42f28615229e17ac9fc40fb81f6427c06781791fee02ac8a68f5d007a121475080ff00a213e4279922b229e29841ed94e922a103ee0678179015645347ae814b20ba51141fa8f5d1fee453c2f28ec70c2a0e442f58c3722a1033e055914d22ae0fd48ab8065015645347ae8013221a1794128905d0296427c0e3800303f902ae0748ff7085a0e7424280ab019e004c88680151eba015c21680d700e605b413c8e8b0e664b943f7886d0b0221dc07d93b1035e4dc414682b281f70b84009910d06ee09e47458729002a3a840f784e9020e0acc15b829122b21bdc50c84d708fe066482e915522a203ec872410781ae01cc009910d00ca1f6410e81bf0376455484f90e508fa041c254949482db004c88680151eba015c06b807300ca05b40bc8e1d0e521eec17493cd05460ae415e87d9043a45048ac81bf03764554780909f21ca4544083875282db004c88680151eba015c21680d700e601940b687eb0fd21f4417482a305720af43ec821d228245640df81bb22aa3c0484f90e51c1245420b6c86d0b022faa067c07d00fe0204872914108ae0d0c4b040ab9eba451c7fb8049085a1cb43f6883f090609e413e82d122b1012696380ce802b11a4233915909ae4552009cf5d002a07441619155029e417475f914f104205cc02480130b9a13ac8a688e10082439403a81b701b2015c05592dd279a4dac7fb8279056605f49dc40ab870a01d40db80d900ae451c15487dc8027031c05d9155036e03fc06c8ea102f213cc27c88e711c245348728821229e015c75084f309f202ac7fb94c1002501260b981d10586208400a9155036e053c82e8ebf01fe036402b8ea102da1b2c279944f03663fdc03d80490a3e01ec8a78ea12456494470d82990ad245048a3914d11c2059c98f41b39d4203fca2784f30d9643948aa80d903a200f40be81b3010643940958edb03a606a401880810ac645448ab899f0bb60f3c8a641d39d4248ac3138569073245344cf9150836706cc2e6915509d613f427f88e1169d06ce33785cc82e707441618821002a053c82e8ebf01fe03640e589f31fee54f42798d5701fe00f4365807d229e3a84915804f131615a470d914d11c209e43c68e4a82cf4b1c725408b80e609c4824827922b2022c15b92d4815700f4039805700ca392c3e492c725ca4b3404582a904f20ba48a34015829e0c1482e4013a29e01d48a082b30b3a54e4994801500264b1c3c8887107ae09e45308df111c1023e216935f1c39019603291550dfa3a748ac406580ca454c047914d01563d740add3db0e3e040e94a80cfa4fe453a055c4f7011e453403291531eba453c93f87c925ca02e405a80b71d7e0b947fb842d03a5023e0329153011e11948a7408f816202e405b8167221a0c3c8a382a902b63fdc7ae805700e602ac04780cf09ee453c84f81bf08b21cfc0a5937720ba438c10c81030a4a45420b3cf5d00ca04248a9415b80ca454c0728f5d221a0426084914e81cf118c8a840ab81ce3fdc8a780ab011e02e405a80b701623a847ae815b221a166c187914702ce510c0d9914d02e645442bf85131c5506ce886806522a6074c0d9872c83a702c405c80b7061e451c0329153019e20fc169849f0fda06ce963927e82e70e441fa859b00a617948cd8ec7079a0f2c20b84f728ae19ca0b3c0b1017202ac05b914f01ce056c886830f228e3d747fb806522a61074211842d02ce45420adcf5d00ca04248a940eba1ca52fc8a840e78156023c06780e51eba0b0c075914d009a039c037803f22ae41741fa84eb2086024c65540e781ce1c7a084c4f71c4e427a073c0ab01ca0b0c075914d221a039c8a3806522a6453c232805d011e455c1fa836d1d9a0de44c640eb9eba453c04780cf008201bc38f806522a64a5493f40ab8156453c05a80b7017201948a991550b0a44341728ff71eba03ac8a3810922a2056c20e842d02cf45341c894430bca0fd46a6415b816a02dc05c806522a6161488682e51fee01cc7ae805701d6451c047815b04f2))))) (q (q (q (ReplayFast.packedGroup 6 0xd847464029836201942db802922b2453c0d8807500ba11cc107402980160af40149146807b144c907402981be1d4200ad3db0f522262003c0071eba16040058ea1229e0054028915314c2119406e8029229a13ac01e841d02ba12742f587ed0e46455c92a8ff708a6156c2f2928f0c2d00f6014914d01ba00f400385810016019476287691fee0e4492a91510e4e108c9ee4051802a01648a6803d24263fdc2758051000e165c8aa85a9221a168400580a3118a04cc21b90e529a245440be851b14c5016600385a9221a165c7ae80d91042453c00583e5008201bc38f92951c9500568a7805f1eba119400a8029807a001c2c0800b00524f6c3d4886c807b01648a6803d1fee0674886819b21ca06c400381790b02002c7ae804101b2079c3ba872311c201ba02cc03d1fee0674886819b21ca06c40bc800700b23d742c0800b01b2079c3bb8df108963a84a9082930b26451c8a088212505016601e8ff7033a44340cd90e5036201d40bc80070b02002c8a980e103ce1de43f7914f00ba119470a8a6100b2128c1658151228d016620e844301ce127201ec00702f2160402c914d1eba00f4886809f22a62984045c0d100164954045872522aa1ddc4d9409f80b245340038ea109d60fc426d84490bce0f1a01ecf5d007a01648a6805102f2001c005819521ca027c84f877d270616a48a980fb14c2003c20e84230832454204fc00b0372027c2cf915521361d3494c94c30a26146c9079150813f03dc0dc800b1c5e454c7ae803d01a21ca4944808d22a210741c88a3c80b301640688f5c80b3001c04f909f073a05e42c0800b1eba38448a985a9221a0164710409f873a001c0bc8581001613dc8aa8f5d1c22454c2d4910d036e079c02cc7750e46238492a400fa4aa034472d4007801e0164003408b81c2002c01e92550e421c949728777011a4a24856841d01d500ae9ed8f5c8053019420e842d10ce3fda007d153000e003c00ad14d00270fd48ab400f9eba002c0ad40078016001c8a68f5d001e056c8a9400f801e004c8868007229a3d74020914f002a1c7c94a8e4b0fbe208200ac00b1d4200aa009c00f0016004c001809f14bd004e7ae8007229a002c0bc801322a600547088ff6802b03a40bc819b21ca01d40d8893f01c2002c0328f5d00ae01049ed8a270e3e1c941b3877703ce12343ec82a3059a0bac8a3401380ca3d7406c801521ca004c014871f0f76486c255918d22aa45448a7841d294500a6003914d1eba0104005800f00dd004e003914d1eba01040bc800b00250056003914d1eba01040bc800b0336004e7fb8013011a1cb4391800f24a9004e032841d084e4f3c42185b722a1003e4708007800e002c25583a322a5001e00a800f1d423d7400391530892455c28880510db24c72003d14f00160f9c003910d02121e7c8aa40078016453c71a923301ba0f9c232801500a2003c003813326ee067439392551fed001e20e914f00a2003c005806521c60f5c8a88007253601bc7fb872100264b94872808d213605e4910909e802b003c42985111d421b0c2ef943a802706540018202801f003c8a98013083a0052009c00f22a613ac8a680e909a2002c7ae804100264f6a00ac4eb229a01942168ff7025e219a007c00b00ca0054275802909fe51248aa8ef311c2003a014c01500ca11dc2584015883a13440058ea109d63d748a68041002a453c47080290f8a1c9c015d25500de3fdc06d81a3228d00568a68f5d221a238406c8041001601bc009d14f0e421efc014400b802a454c02c8013221a00548a985a90056004c886801522a616a40058ff71eba00f406880651d4205e40458849096612ac065846108ee11ec20e8563229e4544046838b0e521eec2039157117a09cc1178d488117005402fd15300b30fdc8ab400b9eba00548a9805f087a4544227841d0026443402c819721ca067482e80f5034205e4750814b213e49d404584f71cda45548a3846d0a360aa406d800a80bf017c00a91530956004c8868059033a41747ae814b213e00548a984f722aa071c03d80ab021e03b2055c01522a60fdca22405f8026443400a85a922a5016600a91530026443403280590b5207fa02ccf5d00ae00548a99213229a004c8868ea1035e07140e481c721ca455484f8075029641740d18879228e107421e80db055245441c3846d193e259200acf5d00be0164009910d00ca00542d181fe802b017c02c8015002644340e380bb213e08040a582c51cee417202fc06500b2004c886805f017602ac0fe40bb802644340e3909f002a3a847ae814b0b56417443c91f7254902ae02f858100b2453c2328015090a004c8868f5d14c203740558a8722ba1074026849d229a059c3f640ab9d42005402f87051c45017e8a78013221a019402c81ff038e427c0e290e500ea06bc91b8b5908ca017400a84851eba298406e814b20ba21e473b841d228e04341549159259a19dc963956280b3453c232805d002a1214009910d00ca05e40ce81970342417487280f51eba298406e814b213e071c02c82050116017c8a6838509ee45541eb80750f924b1c94c92cd2ade059415191590a360b9423f9150811706f427b915480bf3d7406e8ea100be39b42ce9141288a1794928405f80ca310a02cc015002644340d080651d4216ac37b80591886453202cc0150026) (q (ReplayFast.packedGroup 6 0xbdc4e09257007e089c02494030c45012692b8227045a0bdc4e0822f0d8a2c542cc85ff14164fac1f681d50956237406191b8807f15ec9b9403d807e26ac01e8d08807f00fc6ce8da50056122201fc03f045e2fb2015ccb9005634246d2803f17da02141a3822f25c223aa015cda5005636843728367061600fc5f689ed13e2368c3fe8fb10ca6216442f851524de1c6c0e182a90cfe119c071873b27260d9419d89f9009100ae6d1803f17da3694015863b009308bc6ce403f80923694042803f1f7a368a024c03d1a1200fc02483351b42368c04286531e0e36747d983ed1dba1d12024cc5b1b42368c01e8d09010a194c27883ed28e6237c7568744807f0d2465c403d86ae32e2015c08511d500569868c090c7e3762009c7110b8a005452a802b000e004c05f80bd002a295433c402b810202fc03f8a3f288a1694444401587c200542f58827005601f403f807b010240647c39175236646b488180d1297611ac96381bb2a7100ae00a85c3042a243c014c7110719005646f9307017a1c442e24013a29646ea007c6b10e89002e6e4856b1bb100263e180690241001e0038009221a003c8ab826f22b213dc0af400794c2454c00a801322a2453c87193770e4e001c82e800b28ba3d72007d09f229e004c8a8800720ba002c7ae803f001e00a4871400f800e41747ae803f001e427c079801322a2453c1c5846b00ba0024886807900160f84530915704de4564024915503821264716874d0eaa08243e89377080e0f7c45e8665239a036c06891471fee0a3c9a3400f800e417484f801322a2453c235800b001e45347ae88e1008e392c014c7cd26ee48cc39380a728e1003e84f800f22a61074004910d07e239ba007c41d00264544004910d00ca108c20f8ff7229a013486a82250b1a05e4872800f002b03747ae400f8372001c82e80f3229e0024886801322a2003c3a692b1253223bc0b282a30a3645540e482e50902456415582b1228e0a3c8a0400f8372001c82e800b28e100260058065005206dc0079153001203842c28ff7002a4534015841d1d8a05e40f3803d0ee900ae0778029001e454c2c280e10026454423681b700f2001c82e800b005638540bc817b21ca003c8a980e100264544014846d036e01e4003905d00163a8c028909e805700ac01ec00f229e2984009915107164b1c0078b6722a500ae00780091fee00548a6804d0052454c2c280e1036e004c8a8800b00ca1dd43f681e703d6488c0bc82cd013a0a648a34015801e00a48a985850026454400580151eb9003e015914f11c2003c01481b70026454401e94ff11dd014607991cc801f02a4003905d00564534023801322a2002c7ae914f11c2003a015c029036e001c82e800b0056014484f943725621dd402f82a30152016202fc02900a2427c003905d01e6004c8a8846d036e01e4005803d2399014602f90e500a2144c90c4051a29e017c872806f002645440288f5d01b2015c1f0802b005211b40db8079001626849b885810fa2422420e84aa80df072c03e80650546033423d82b722b1017e7ae80d9000e417402b802b00264544014846d036e01e4005851b216e4a84057873b0ee20a8c02cc1e506ce0b24733914680a33d740099151000e4174005803f01b201bc38f929521c6453a015c00720ba05e40c192131fed00a60148a6122aa00ac024c06508f23c62014c02922a90026003905d0306002201ec0d91eb900a68a7801322a2001c014905c8057453c0099151000e41741f0802989ee438c015909e8027004c0248ff6802700a421e8012805748d4a1b4029802600ac014910c805701940248ff7002611dc21e803c8027454c009914d0016014438f802a80a3004c081914c8093020c7ae80d11eba004c8a6800720ba002c8a788e112321c7c94a92a31c9602b4410947103ad004e02880131fed010e0118414801f2e4403740098012511400491471eba0124029800b0bca298442e827904fa0c0a004ca611eba0124029800720ba016407a90e500fa03cc84f800901e2454c06b8043001601940079255083a108c391915107220f6c44e821722aa4504233808b221a05b48ac81c3132501668a980d7000e4174021800b1eba01648a88df5251101660098049a2a6453470e80490e59014603284431d8a02041c880d30449004e009805122a611dc21b80291da64432028cf5d01ae01448a7800720ba010c0058e3500de4a8439092e500b2427c27b915500be43940de817f0eca0234289841d25a5022e003905d03061614045405fa29e014406b800b000e4174021806f0e3e016484f81cb09ee455402e80730102019402f847f019a0a8c10e405fa29e002c003905d0086035c037871f00ba01cc8ac82b7043901660058e352466001ca73905c80a31214530403d8b5212c2014cf5d0052453c003905d01b200f438f8725252a1ddc028817903063fdc82b92130a5e453447088211c95014623b80650962002c2c0859703ce06dc8aa403d81b2001c82e803f08ee002c032806f07c212ba014c00720ba002c87280f502f606c47ae803f01b200a43ba87730e464a640378165007a2382014d14f1eba0364003905d007e43940d8817b08ee002c03281e70b0212b41f083f100de453438f8723252a4a8c014909b1c96427c0e788208053019423b800720ba1d843b18029228e) (ReplayFast.packedGroup 6 0xcc092415f82ba1082092c5df06c50476092811c82bb0bfc183814324c5056e03d807f00fa19f431088fe82ab020403f807d0cfa25ac8d9414ba89e498a0a3c3c9045e4bd209cc0b726fd03d61e1868f01e904c62f292c4824324fc16993c6821f0bdc92b8317085504361a78e070475042617782d3020f041c52d8a7503ba29ea083c2bf12022bfa082cba5003a2eb2043cf450989019e1a686430f2a0624a5a406595522a9c0338a9700ca50ac551406780ce13c4023406580ce021c05380651536151c55484930c7a2aa4023860b09e208bc173888f152e29cc3a5406580ce011c30588a50b86277433382f900ca3e8a033caa51552021c05380470cb2141c28080cf153a02143588105153618f4033874903a20dac2fe8a96820b021c0538047020a141c06784970ad62a7c26385670cb215542998aa707f616ea082c087014e011c0828507019d041635d84970e821b8c2c440f38d5e380a043c505008f011c54d80f310be1c6c04380cf15520bc45534087955203cc42f871b008e2a6c0438aa3020a029c3d2864f0cb210245524105808e2a6c31e80f310b22aac35684ff153a152c40c8107155603cc42b91ed10be1c6c42c926f008e2a6c44f8e95153e2a9c1ff8104820f2aac079885723da217c38d885924de011c54d889f07f62a9c082c63d0ca62f9c31492110cfe1a040e185c104f612542438e4881e71ff45554047810e2a8c5558aa7008e029c554863301e640148268aa507f63b9a079caa7010e2a8c5558047014e2aa431980f3153a1ab4451889f019e1ff402c8f771f62216424d848b03860aa43f888090a7e128440c83e306d22a5c3e3802681e72aac27e80a7008e2a9a043caab0ffa216440f9369154d011e043921d103e011c9b48aee808f487440f8047010e03cc3298211206a1ff40ef851510be159c2b5871b118241b40678105020e12245758acb15b61b1c97f84c71be5041e1088331044e37f445a8aeb15962b6c6298622820b50b455940f3a6d229f2043d21d008e021c117889714e22a0c119822b04220bdc3298a7f0a2a1b242e1856b0d1629e2043c7fd10be20bc1858115243a011c1178003045615f44878a7e808f1ab431c80870692206468f87fd10be215c38d91ed0b0629b43fe885f0e361ab431c80870692206442b91ed0b06151c2c0808504f21b3402380f315de2b3c097810481e704bc1d54087a9f22aa2023c639010e1ad4356881f0fe24cfc0838a9f0a7a20641a68a9700060f849b484ff153a46fc4748f77212e128407980e1008e23c2083c6390d5a0d2440c8f7715bd021e35a856b14f22a7c31c83491dde2b4c1ad8a8f06ae23cc04340cf958638fc067893f021229dc16981071296211440f936901a20434560860b1f660b9c19b410d821229dc49f894b108a49bc18f8a988213000c49f8aad045e50ac0684107958e000c55681df127d00fe199803e820b0f0427f9068820715044a740fb8dc226f207bc1190f3903d62a584dc81d30d3407440f38a7e39a2078c5cb049903be31983f281db156c12340eb8c7a18d2074c63f1de1039e0298caa81bf014c5f040db8d8a0bdc19987ff02560c34388803b8076386a068c0db01a1037606a881281b70d5c65140d1800633ba067c653127d01463f8933f00a103361da82f28167255c739841f110102ae2d4884881530f1c0598deb2395029e0548cd7014e333c3fe8859103e4da466940a799aa02a466b822f176e02ac35a80a705a61474051864f08123342061c8eb017713fc04240ab8c7e3352054c507014f02ac66b8cd5014e02140548003045e2edc11e8fbc8157328466a80ab176e0b4c0618cd1154201b41318789109e02ec3288cd28187328466a8aa100da02a430580ab176e0b4c7bc94e11f0d02ae11780a8814f140466b8ca10156334435b86cf10be49a40548003045e32445db82cf014e098a055c0ab0a02335c054896d0ffa217c9348003045e0bdc119822b19222edc11f82cf1492009413140ab8a02000c05540bb80063242057cf6f0dba3de2054c003017602bc05440bb99422a8403680031922333c66b87fd10b2218405d875901860e741d28cad20d2044c0978b2f02a9030e66b86b5237a334a05dcccf007a0214494804d19a902be0018c9119420ccc0578edb154208045978f32815f0ccc6508ccf007a0e9c550806d1efa02b619986c505ee1c4496240ab822a335a054d51b1921029e0368aa081471964982409f86ae34d2047c0d7011d027689b913107ca3d62045c5b51101020e37386e3073501be5e0835717a901a632985630c9604c2032c2fb04bd01663198f2e809b4b3c319863d0c763614319863b1b4e013437187fd10b21fc499f80510c6618ec6df88590fe2158c37180590226136426f84b7073a529c9f5805f88220c1c06940599412074443187b90c6618ec3728cd914560d6c69484211d95014625c8138809b013402890350c7618cc35a8b8b1f1636fa028c63b0c66369a026c63b0c6640d46d386e300a21ff442c87f109b21a3402640518c760142026c6cf10b21fc431d86e3009a0e7402884de809b18ec026805182321592026c6cf0aaa1b84319863b0c621b945c5840f009a3b8c69481d907f90136319863b1716218440b88590ece1b8c31886e51b9e163c0ed848503263b2404189fa8093156c947403f8a0e))) (q (ReplayFast.packedGroup 6 0x603c80770012484441d883910621dbc3f3800d002200040644011806602ec466835711a1003600680430066059405d89910e02265a006c043006605941ab80a70e02257a004c0bb02e900063198011001a000403a807900e601dc1a7854f086a22ec219862f0322063c24881d900120ec2064c0bb0086057c2828996806700cc021c0bb135a0d5c4c34033817614140218333008600cc03a807900e6405407290fe8087010c06440e98ace5132019c033019200cc021c35702b900ce0198043082e1b14502807100ea01cc3ff812706660bdc7ed8a0b04be4942019c043082e01d403b803301920ccc87640c98192256a019c043082e00cc0c1835711fa01d403b806503c60b3c86d89c721d503261ad892c818f0d5c47e40b580e601dc52680e91345017e90889a28087017c02180c9016a031c072c19b0ffd02d606480b5018d03261ac938a818f24b41ab8926816b01cc03b83331ffd017e02180332646059c29886c30445010e019804304e609d406580372601010e021807700ea43d47ec8033231a0b9c87790eb0cf6247416789a8808701d403b90f100861b648794043806611fc7ec8a0500ea01dc08590ef0306161486d80e52882111402180a08067031c02f8189016a3c2c90c803300f201cc81286c309f6141c2658221292a4f3c7f890230b0a060a063c079016a01cc0c4805f1e16486401980772002158c117864b08b64fac063902705823a94360807900e638e4280908707e24b12063c18900f201cc05a803302e502d602f80c708fe02d40c940c78066017c0c481611fb2031c064890b271a0402064c07700e63f6471880c88203088401a810126aa282420940c7818e18220c9c1890066064a0b0c05f202602d60b38033031201d40398fe50dfa3f9a019c18900ea01cc01980b5039a07240e78f0b03523f547e48fdf0a0e34e47828e271fc500ce02f81890faa1b0c03c80731c723c2c11091d90a5a00cc355857f00e601e403b9001019612047d6816107a1064e0398077200e1bf480141738dfa40920b0cea904a63fe202fc173031205842ab80710356017c785416180e21b840b094312a0a064c298841101a61b5491588b8832701e4039902702ea194c0bf4189813605ce0b9818281934864361908709f6212c06484508307265c0bdc357014d05ce0b9817b02ff26a40bec35712fd05ee0af817592f60d5c4d1417393220d5c4af416da776433c266859082cf402c83e822081f701e403980770dc228140b38e3101f638e20b3ca0528da1b8404d816704ee005c0658dfe82cf2814935807900ee397c75c857126123af20aec95b06b2249a05dc0bb0a0a057207dd07d01f505965ad8a0482bb01e403b8a5102ba295c0b38a0302ca20e4908416788be02ea0aec6f50dda18c4528815d11ea02ec03c807300ee059c51c86491242295c1a8921105a648f20b3c0030c6229440ae88f5017601e40398ee5107620e43cd87e702ce248432589e7086a0ea42848a0282cf01cc03b83510511059605d870500ea01e440181f72a0e28420aec0bb24060cc44aa835b130d02ee4d58a29017605720afc07900e601dc77d91e7242102ee05d88f500f201dc2268a03010a295c3588a51028e4844418885102be28e411789210692261a0afd40b00d2248205dca290a9202ec4908a51045e28e403c80770c5e0d2c4c3415d80f201cc03b89e714ae3bec3f088292422294205dc0bb0c7e295a05dc3510a9201d4039844d14061ac4374876f03220464461402d805a00d4215880a80cf019c22680ba80cf02ec32188950d6a019c0ae91fd1691057635a806706ae1a5205dc2790b9e12243658947017650b413c8e7e8177021432188ea80cf05e41a8864304f2173c80f80670176000a033c3510c86047c80f913d12c61ff42a480850c862164431881f0f72174c2d880671a2a0574690406780ce4d6a0aed1c50a4104a627f8003010e1404058c115188d021e27f80b1045e140417b86cb097e021c0928576810f021c0944155873224ec0ba4129816208bc28082f7000604944a085b109fa04a4100861702be44a2094c003097e1b2c17b822f01621404092857709fa08044a084f5245643842d8830709860fe430b815f013a44e406880c11d6a0992092c6170ccd02c611682f70d9602c4094815c816304940aa864b0abe12fc17b8eeb0d9648ac4129231016223941de89f482ab04a425f82f7024a3bac365822f079605549a784ee82bf04745718eab1d69055617b81290d964d3c09282f70aa6158429d84bf1dd608bc1e584fd025225042d88003040205540af882500fa05944a288d306ae233a0b2c0d10182083404a415f8d9605760a1832e82ab01ec88285bd24723e7a094c4bf05ee0494775822f0252157c6a684bf0d96049417b8eeb128217e4094855f0ac2154c0aa85590bf20c24001831d0402280491c94490e8e090c0674155a456013c1838155126104a617b8125128217e425f815d09de04a4183807b01024dbc74f815482bb049425f822f2382000c17b8eeb0796487c28084fd0e0d0496280822f097e0494370869f0d961c440ae831d1ad1057630d8604824b1bbc25f946909dd007e00f815f024a05742e486cb09962d6c70d415f828605742e486cb099613ec0af8503024a13fc28b850716b6192c294875c824b057401a801f005a) (q (ReplayFast.packedGroup 6 0x1e410a821b289e0cba03cc02f00a600b419986170e8e16842d48083046a26fc4b1809d0006011426d88550c6213f436582f701520e3c27a84f31256090c03c40a98176015a041c045005e014c01683330c2e1d1c26d86310b5213f436582f70006089c3258295053e0fb443f838f1d6202a41cf80831cc623aa05dc003087e02b6835814f1ef102963018601063a2802022c053005e00b459e87ad0b2e16a416b87c70fb611c402e86970d4205147cf84fb24be005c18e86fb24e605b43c5841d06aa0112029c02f066600b402986a10dde144418384ee80a700bc199802d05ee14440438941000614449c38201060e41a42558747053a176c05f402f805a000c3ad802f01560442017c053014a014c0168505005d014e92b80ad00a6013c016875b0e220bdc36580bb0076000c73384ab034e4fac069847702a900ee36582f7061a00ea05dc5c5034e12aa056c053005a1d6c00180ad017608bc8838109192d02ee00180ad005a1d6c38881fb1cce325c0018e29021218540d3810f01a902b6052802d0eb6169c017850b01b90296388802d0eb6136c2f181fa80a700b43ad8711016e032c029813909b60f64257802d0eb6169c38882f7107a2c7c285802e80a7032c05b802d0eb612cc06580b7005a1d6c38884db07b212bc016875b0b4e1c440bb80db005f186c0fd402d8176000c06386c9005a00bc18e85e51ff900be2e186c905ee1c44524925705ee31fc11784e51a760e842f2948102b500b606380a5005a0ccc30d402d80a61b2417b871118fe04c40f0802d05fa00bc01c40a5818e02ec17b80ad0d92029463f80c9063a525c06286a5281d03267638308815b140405640c785ee031c30a86670176037c19092c5010e014c30a86670191037e92b80c70c2a199c05d82f701ca0c8c06f40e585ee0cb405d80c70c2a199c17b832101bf31fc76340c78bca02ec33382f70bbe513a05fc11d020e019c57140bd9ec6094a05dc6cb017e02ec2ef82f7065e4c1c05e80cb29aa0e3205dc2f7017e02ec1998125258a014c06380c9897e386a063c2f7024a031604392c4817f014c05d833305ee02fc06280a51c89031605f80bb010e014c19982350c3603c2017c053000600bc97682350c9627d205fc2f70bbe179430080bf126e283c97e80170e1502fe2ef85e5292e093c30080c5017e19d2062c5df0bca180411582f7018a15a406f8016818b00d4062801708fe3e72062c5df071902ee17b9262816b1c4432d407980d623aa03bc4c90b8608d203ac9351a3501ce16982d91791019631f81dd29e61ec47f7405780ca015c03a40718d62390a02bc05715a201c457886410006019448a8a95066201cc284920315b229bc0b183a9069648ba039c07115e22be402b87af11162bda038c003045e2a1457c82d300ae2b4432284ff15b21ac42a5807115ed015e02b8af100e608bc542407395f2000c02b8af1200a26e40a6806512962114937831f15ed015e57c80650176019402b8a6f069601dc05a807280ef192c032805714de0d2c0018509116605c4039d3d515ed015e03b8ad90d622be4001806500e62b843708057004e401411780b5029a01e202bcaf900ca2bc402b80bb950a03e457b407380ee2b6429f8072816b09b403b808480a3014437588111de901de57c8af7016a2bc403b8ad100d22a1407c8064816b13fc2018a33045e0c0400189070bca138421f82e70cce292438c4077848a2bdc57c8af10b6a1e3c563807709fe2b6203bc54b00e7051c1228af715f21ac403b8ad100e608bc57883a911aa031491687af15c2054c0f9407780ca01dc578822f00f32a141a4874480ef502c0348a8480eb0d5c55c40738a961ac40328a85114e0b4c1a489d9117618b438d868280e32a1403288a7069247ea02dc8511046203202bcaf900d22bda021c3751235009635780d1045e000c67b86af01a21ac439c802505ee2f6c16782e70e161864768403380b6015c13040118c7238da006c5ab040100060218001002200340194043800200cc1b38043145e1ff442c8795016a08bc48b4043808605f4019405f8c662062019c00100661b3c35a800080672164937803305da25fc42c879500e601dc117891d06920a2431c8a4c806700cc038885900ea000400e8a2f045e017a03ad26f00f201dc908405f90b249bc03c8077242221643ca805f122d01c642c879500be00cc42c881f017618ec9378ee5122e0324038807500f201cc97c833105ee108411389c50ba60f442d886c90d56031c87f901503361a22064c0fb02c9031e364943b072e00e205dc8590f2a02ec117805f0086245a02fc63f00bd02ee0218a2e80bf01cc03b82848087000403c80771d061ff2019c9a900f201dc019885924de017a019c7fd000100463fe8eed1dc9000601980bb00f201dc4d480010f2620a402f4001817600cc008800112060d4403980770c7e0b4c14340338002031c008834f00ea01cc03b82cf0066010c14386e3031e1db43db935a806700cc00881d906b2226a021c74f0f6a4d6a019c001008600cc05d80750d8a032416a82e706660bdc87b8ea306510326008834f008600cc0398077059e0a043cc876d0a0a195a004c6af1e29000600080bb02fd0006000801100f201dc2a480091dd21dac4189211001b0d5c4bd4009817601e403b895b13460d2c317822f1335) (ReplayFast.packedGroup 6 0x12400182e7018a037c0398079179217b45a08cfb0112124438b81f1116238ca03cc00d00cb0d649cc404980060b9c02280491a3634740398003018a2abc03680ae8093000c00680450092499c0068501219101263238003001a0114358926725e20d646358b1d174201940248c64808b011406f8079267223aa03cc079008a035c07880c1200a03942f4850906e503c646d80ed89fe030206bc6e30d6a047c3fe800d10b247f427f810080f3011406b8b0300f2285206bc0d701be23aa06bc04501be1b8c35a80d7286a18fc5ef40d78bb23002022c0f1008a035c31d8ccb06ae03b2022c0f101be23ac06b87fd10b2011407f83731bfa040606f8b7b1fda365a07fc5090019035e078800d045e037c06b88eb09fe236a06bc22f198a035c078c22f01e103ee1ad8c66808b08bc02280f1823e319c1ad8cc4808b08bc35687fd10b201146628b790816101406bc35701aa345a022c08701e21ff442c86cd01be021447580f30c82035c1ab80a7008e32dc08c804481af0d5c59640458ffa218c3dc8861102e21643b3800d07c21ad41ab81dd1cfa3fa44b38cb706de2874a4181bb01ae0b2402240f1801a037c06180ed8c76035468d40e5a672036c16994f901463712071cc6929f22e8206fc52b01ca0d2c64780df1356333206fc0e50696038c06f8cc881cb14ac0728b4116f226ac5bf87fd10b2207c9b48b7a81cb08bc0718b0706962ed2071c34906a22cb206fc7fd10b2207c9b48cc5045e2ed206ec3491265036e5ff821117f90356117934d08424be406a800d09fe04ca06ac2270662108497c82f701fe1c44a4e865a81a313fc00640cf99d2194c67340cb84d6026c32584a7049643147608883151903262ab864b013610441d9845c818f003462340518ad60142022c56d00890316001800d110902ce2da80b28183000c0068114817f12e42b5875f0941024605f863f012102fe5df8633177902f659a863915f902ee2b580a6816f082c450403f807e344c3fe8859103e4da468740ad807e029668987fd10be0294688822f1a16045c687403f814a05bc054850f007d02a6006816e814b02a45e380a51a1a05bc68882e705a60ccc006860f230902a65e38d0f1a2653e468840a59a2219640528d0b045e17ac6888bc71a1e3ca49378845129500be0718467005d0296688809d1a260f540b786c5046e0ccc2f9409d8c7644f2048c63919c901fe356881880f353e464c400180020872029c0011011012e00090de808b0004709403180021f62017c0012651009600082de80271834009400d804a0ccc006861b0062170c0168003045e0b9c0908787005e0e32018c025066618640064025a8ca0094006802d05ee000c365804b1db6495c0958711042a04c40298031010225744c789d1008a08bc9f583470d6a12f406089d52635014ea3282f7009608543889257024e04ac012800d0cb6262c2fc861680971b2ca328025001a495c025822f010e185c11685f90e22273a025c02d008a495ca3282f724c6050c388804f13160c32022c00300fa01fc4ae898f121252041678044804b0bdc3628327004a1c4417b822f001a052c2fc8614804b009436282f7125e0c9a022d0f7068645aa012c02d00060094017d50d131d0096016800302420b9c76185c4801b00b449f82f70006199c012802f001a014c117830901a218ec89e820d203e0114740898f167633c42a6810f19d5011602992dd271a0a3480c8523220619f40c08b28801b00b449f800d05b2009401780cf0ffa077c43187b904762d52006c025005a24fc006822f01a218ec0018078801b0c1c01780250cce00b449f80cf00060b9c09080ad224208042d1859b001a465c37b86310dfa4c12017c025005a24fc001802f008a04847d88cf2808b0094001802d005e24fc11780d10c7601e2017c0250d9a00bc016893f00060b640229257230a014c027812726a2220c9c6822728ca4c3c15d86930121011601286cd005e15743338003060e0114183802d127e0b6401286cd005e157433380cf015a44843fe885f0b56166c38d86f7232e18c49be404585ce221c14c86f70b563ac2012c025008a00b40018922808b199c01680030d8a0ccc3cb87ff0dbe014c02781272a12089c30f85bd008a139a012c025005a012c5ab4025805a24fc067800302f2012c67b82d9069e07641b7809d0f621ecc3dc80d10f2a1e14117825d04c60b9c0298bdb046e0094183863f05161ba40c59064813b00b449f863b019e000c0bc804b19ee07641a782d913a2199c041854d06de14ec2a18d470f62352c260881f25be35c44dc810f00a5012e19987970095020e31d86af05b2043203ccf1319e5014e17381212309012e01680030666033c100883722510116016871c805f199c28886cb097e021c9c38447281d00b60178307008a014c017802d05ee000c03c804b09b61d1c712822f0b860b9c1e9888f013a1bdc2d58082813b168c041d44f0291012e03c802f066600b4041861b005a014c03c80830dea1bc4318802f06661b2c02280030e8e03c42cb85a910aa012c052809d1d6211ec4d794970cea1a942d880b72aae12bc1ec80ed015224ac75a88db11d5020e2e185e3292e1d1c4d7870c80f300b4017833300a61b2c02282f700f208cc11586190e8e165c26d8f9f0bba4efca2780bd065d01e6365804505ee)))) (q (q (ReplayFast.packedGroup 6 0x4e944058325279a2322018c03100ce00ce28180c08063040c2e786ad018200c42c087fd10b213fc0428108806303040188503179500c61ab80c107c2040c2e78bbf065623ec5d782d90d6a1ff450b8fc311d6218c32e865f0f7228ac2c380e10096029c3f793d300fe04043fe88630f72217c38d926910b21e5440f804102f2040c06083e1006202b47e08bc51a060b4c49c865d128601d48fc403180621dfc7e08380806303041f0808d01b20b5494891e11fde11a4070849d056e06d43f48033006103661ab8bb0811b207c08186ad1f8220641bf842923c101fe2e792ce8083041c06085090ffa216440f807f00824da45a4404180fe0e24081804106ae2bf2020c7fd10c61ee442f926910b21e5440f8643128624449ad82cf28f623e42e9842f0506097402080d9011a16e41578731049104269678818820f019c0bd8bca80ff040c3fe88590b9e4b3c03f881f0a9a041c9b48ad4820f040c3fe88590b9e4b3c03f854d015a218c3dc81d911260dba081c7fd10b2207c9b48e7e8203142406040f58c82189202ec34929f2336a012c71106ce005c01286ef06e20a649fb40258f8e017437082790f0e0aa495380f5277637fc9e287cb08c211fc1ae80250cf61cd207ac6ef0dc2026c485907d00c70c1c03140f19ed234b400180570a06040400480f1171e3da469680031ba603dc27f8daa81e304047b48d2d01e2181c7f040f1820200247b48d2d000613fc6d5853f0a06374c078805101e9040608086e11ed234b40018a3b098e040c63e86cb06624be427f85991c35040e1ad8cdc82033104001810109fe140c6e980f115e104063038dd302023624091844d1b56378c66e810308420d6c63e41039bca151c32981130f4a211442687f124de205c26c89e50d1e254407441018aae28ec04d800301920404113891a82031b84a828a3b06ea03fe00180c901a503ee35184d51d6503d66d580091bc63624293810310023792078cc1301ea03ec5c793031b5604640ed83510a8a3abc07b80f10dd200242b3876f031a4bfa07dccdd260636ac2a28eaf18260d244288869106247b49818de50b02378c12086532422290c1fd8567289a3f8207acde517d233746d58c1306b631f43658d890926276c4a38d2c81e30d4417a40ef897215142124097812e1744657409786b6174462a40598d5a18cc3fe885910be215c38d91ed007e32bc7d8858306ae0b1c02f8405067a0cec67f8b5f066210844d8940921d900fe3fe88590d961ab42c0803f00b2017c068808480b3251c4bc403f8ffa217c38d885906161ab42c08633010e021402f805912de194c6c98fb10a2a15bc1b482a9007d01662c08087010a1ab43fe885900be0164644833108424be44d8833d06762314876405980b20b1c7d84059812e121402c40978136192c1138563012e116c4468a8d18ea0e44a18922881cb021c6d440e38d5e3ed206fc003001a0ce2016c3e10059036e15582b504b9035e937881f0b6a03bc96840a983f60312047c5550011019631d843880130024032808f1875002600185070011023e039800880cb002403280738a0e0032004c073045e002201fc365062600ba004c03f0012023c68b8dc103be36fa047c009007e1ff442c881f26d202a2039c08f001200fc0398fb1015334641ab8cc8811f00fc68d8357199501d6047828a807f002403a87fd10b2207c01f93691b9100fe03a863b001200743fe88590fe2207c35a803f11e61084198811324064da48ff868f010a13646cb407580ea02a406b80090ffa2164937822f18023724133835b0006004463580c71b8d035e00487fd10b608bc01f86ad2672035c38281f90cda2ffc4ca83490cb21c4c6e2800308be4014a178d9681af00243fe885f0e3608bc06b8bff1b7203ac00180e5200a35d206bc65306b600243fe885f0e3608bc4a580e301b60034063c331002502a603a822f0012332c66494f9176901d6004803f00ea1c140fc8dbf0cda370203ac0751989022616384850ace2a3203acdc100ea36dc00486b5007e1b3c42f871b1b7e23047d88d73058e03ec4d8890a80eb00245fd8dc129f236fa004c07500124a2c27e9424801302246018ccd069202a46e180751af219043578dcd05a6002491792a90f3610b414540899b96022403a8129284a366c6668d790152370c32086af101a16d441188ad1a3a108408993108113022466640a9845e02a46018ccd1b96099c6e68653069201d44328d7905a6031ca1281e90c5a27644228682818f13fc0688003188d02a666686b11b360d6c0688c6c80eb3734666807501130d6c6364075999a003403a8dc31b9608bc6019005047226e203ac03f00ea300c66680f91b9501d60348dca80d712440624045874e031201fc0450a0e00fa024c07500ad0116022803f009201ac27f8170809301140248dc30c763732035c0df008a01246e186af1b9a01ac4284075823203d2035c1171b9500fe0228003018e000c0068049007e319c1ac8d16807f140406280df007e01ac569875715b900fe2808003018a01d45a0803f102a346203ac0c50a0201b40068359163a2c6c62c81d9074e3f3a039c07300e90126117804880f3000c0544049808a037c024807918062dfc6e684ff05a605c46cd86b10e8626e480288ed1af101e6283804980060124044807912090226001800d1afa) (q (ReplayFast.packedGroup 6 0xfec005881910c61ee401083c50d9a0d5c0538bbd23d2011a010c0c1200a08bc366863900422f3c1ab8bba8043401433087f31155002e3728e7f221e25ca003c22f000303b4003800b00022cc40168001005623ac0058001000e1534010402b800e00aa016c001259d00ae5f78da729f236a2010cb8b161653e45c640018016001c35687fd10b200045c58de10042369c2a6804d080a3362010c08709fe2602000c0330ffa217c38d800b000e0004010802b0016000401087fd10b2001c3668b8d005e134400e8009005a1c1c463927d100900b60038b8d0a921ff442c86ad01aa00b2017c0010016001c07280218ffa215c8f68007004200247a1856b0ca62e3425a8aee8043001c010811a805b101466d4021800e1ff442b91ed10be1c6c42c926f0d6a1ab49578be71f6218cc6c98583006a159c2b782db090a017c329863304f200841fd92110c520cec109896f1c910086325855511ca439c2998099044e19a2000c00b000e374472e8b810bea1ff442b91ed17ce3ec416580071426070c42f871b1b2600bc18982db00021fa423381df06160d94134802d0939007e2ab80250136541407f80c9044e010a005c00b003e009400386cd0ffa21643f880211bc228dc66d803108424be419888f31362089c089812700c219a4349946307da184c87088888063001c31b4021800e008466c800b003e181c01080310ffa215c8f6885f0e363ec43198d9317ce0b1c2428567151a029c01ac007012d00c63fe885f0e36001c0538cd90057230402c40218ffa217c38d86b50016007c30380c1000e00845188dcf0056108497c88f3044e044c09380551b4e013492e802300123614349849325f6377a015c00706b631e2010c7fd10ae47b442f871b0c0e001c7d886331b262f9c163848506b6159c54680210bea230462a4021884226c4198837908de0a8200fc0070d9a1ff442f871b003e00cc010802b05a6301460788c106b62f8c01f81048057001c6f08c1106b600aa010c35b259e001c0108de1182200ae63d80dd11e60212010c0071f62028c63c89491bbd007e076800717721ff442d92cf000e1ab400f808519b20174389401f800e336c38281f9000e19b466c400b800e002c3fc800700423ec400f8d288043001c015400b800e0084005802b803e34aa005c0c109fe1ff442b91ed10be1c6c003804d0016007e1ab801e8017002c6944021900a1ff442b91ed10be1c6c00380210a26007c1ab8d29133234ac67f8fb11182364c5f382cb05b6119c1af8052804320143fe885b000e1ab4004802b12a61c4c09480208057002406088050ffa216c00386ad0a1227a43898021900a1ff442c80070d5a007c1a38d291a5633fc0568653067d007e0038cd919b6077c649401d8ffa218440b8859267e1fc4220400b9b263ec40448be6800f002c094800680171224005801d0056007c0108cb11966077c645402b803a1ff442c926f10b6002c2e786ad100a007c010802b00621c4c1a38d03067627e2018c7fd10b21ad442b926f0016134c1ab8d03068227e2015c3571a0100863fe8fc110b1007e005801d0ffa216440f942d01ea10840898007044e4be417b85cf100a1ff442c881f0ba616c43f88d8d13c602746c586c90d1644d4004401d8ffa216440f800b003a4da46b5401d803a002c00f82f7000e08b403287fd10be1c6c42c881f0042009411393690ba616c44fe865a804302b41a38cbf01ae32f200fc6cd0ffa216440f87150056181c056936906ae32f200ec00b00ca1ff442c881f0d5a4da400e8c4b103100763fe8859103e4da4373801e8017122400580c109fe001c0108023187e10843fe8859103e4da442d864b0062129c7268009003a01d2018c00709121ff442c881f018213fc00593690042008c61f84210d5a02140184023876600d42b1809b01924fac0318399004600dc17b80b480171ff442c881f26d2002a00ec5430d6a00747c58d0f010636c200ecab501c62bd2005c00709121ff442c80c10042010427f864b0d5a002c00e88b31cc600c437180751fda019a03acb3506ae2d22018ce6310b621642e7871301e64b0c1ab8ce4803b030400584a70ab6001c24480210082089c01880990072192c00e845524523e7a00ec0c1003a001a005c007018212240108041044e00c404c8039000e024c06084ff0c961b3400586e124fa1554383842106624b74a68859506f1002e04287fd10c2205c00588588063001c06084ff0d9a12243fe8859004201041138861102e192c03a8207010a01f42aa800b8062398c57280f31bb2002c2c54031801202143fe88590062108203ec64b040e42bc93e87070662188a03ac007045a00740604067845232f2020c09b01a608b402080cb286217da020c331045a026c2b18227060e0eb40d68f891275008606084ff000e1ff442c881f0c9601f403d80810b66005c9b4897d06ae2694210937300424822018c1130fe244d400fccbd16e24bcc6d8401d803e17da003c7fd10b2207c9b480670c760104018801d0ffa216440f830b0b9e1b3497c8331274a08d433892df0bae001c104821b016e45d430980750f064ddc44887fd10be1c6c2f0814122dd01d63fe8859103e4b7c42f871b24d20c2c12482cb01b653c2033c0410ffa216440f93691835012e29980088083019c018801d0b9e1c1419882f706f6) (ReplayFast.packedGroup 6 0x194c1339201149e18b4521869107f6159c04b8344810f00cc2a5803e80fb027c00680070ca60d5c019803f0d62152c12b400d8116027c05880bd001a001c04e80b7010e0fb4034808d05ce028c76a807d07f62672034c22f00d2000204ec007001a40140008069000e03e4037408b813e02c405e800d00fe0b6400380c10d022114937808b200a50ac000408b800e02dc88783fb002e01f40008069014501f6323904d115501de325808f08b5013e0458006800b04a400284ff0a020344001861b011a0b9c4839184800b140427f80d1120e13fc280800509fa40c404e8b4a800b140427f80d100fa0f040028907015100162ed830500fa275c280804f060e08bc115871100ee001203ec501089a04bc27f80d109fa12ac04e8339040202e48934075816e029400340218ac6008402985630aba158403a80c301920d5c0568067018a01f2064c0c300ea157402985610ac600fc0538033018b1ac407740c38aba014c2b5817b00f901d62ae80c30ac6014c03a803f018a00da03ac55d0186158c029834700ce01d4062c833000d030e03e8347014d02960438780813f027c01b409782ae025a036c06d0189026624b80c4801314d400440978a6e0022044c53900110176208800880b3133c00440538aae0022021c4c7001100a63708008804f0cf437f401d808613f402180530002022402c9005012e1b8400e854d004e0034052835900a9007602180530002022402c9005012e1b84013800d00520d6400e4053800e026404b86e10112010c329936927f6207c422894b00a61534014873700b9014e029873701590266005854d00c1016602185030c32021c1f680df2375010e04284ff0006003404c83590086152400e4041891e0312003c041000e0d5c02c4001800203c2060c001019d015e0008056817b00040a3409f8002027a05cc001023901be000806e816f00044dc40b5800204da051c0010e79028600083b6813b000409640998002473a04bc00102e100660008018812b00040f64093800207d2048c00103090236000843e811300040b14087800237aa041c00123b902060008a5880ff000464d407d8002349a03ac0011a69019e0008d0480cb00046c8406380022e22030c001172d01760008b1280b3000469940558002318a029c00117ed01360008c1e809300045ea404780023772021c00118ed01060008ce6807f000465a403d80022f0201bc00119d100d60008c3280670004660403180022622017c001130500b60008bac80570004643402980022d3200fc001167100760008b24801700046da40078002001c3038dda800f00040058ce70b02001a005c0011bda000c00e80090016181c0128ddb0a7a015c00f8d8f092600a421088f302261eac6d9402980020952010c0012955007e000801d0012002c39b84ff1bb602146d9805101ee2e5200ec00119ce00745ca834b089a0eec6d986b10dc2002c00f885110de208c3fb80070e0a1cdc2a88d8f235e01240784007800e007e000800b01aa0fba003c0011bda000c005822f000d0076000800b14a6007400f8002803b00040058ded0c0e363c22680851b66005400e84df0226108412a401d8002376c3fa87f10fca204421889e507f603a200ac001075208bc078400b8002181c001800b09fe021400e933300290076000800309fe36cc3588c1d19ce0d248028ded0e8626e200ac001000613fc6d986b10c0e376c60e8ce706920214428871b1b1e03ac6f6400b8002181c6f68001183a03c435793030006339c1a482d30f9e26e427f808510a202543a292690c55001e000800709fe36ca003c00107d62e541a580f102d61fec3578ddb026a002400586c7000e076c02b400b80020fac5ca834b1bb603c4079887b02d61fec09a80090d5e26e41ad8fcd0d7232142c286cb000f0004263924711ae159c6c78b8309f5001627f8619139500060768007000a00047a980c0800f001401980850016001c4db88eb06fa005447b8c16802b53e45dd835b174d002e0028033000208bc3fe885f105e002c9958211002a0d6c5d5400b8d6a0214005801d06924c6c31f835b190500769ce8ce480171ff442f882f010a18e4108800b11d500562be8b98801715f44fb400580660014000823305ee0cc421081130016005400e85c70011007606080130ffa215c8f688590fe244d4326803c802b0014210800b024e000419882330066158c723851f0051002e00280c100020cc40098421022608ac119822f00661ff442c87f1010a1ab4005881917ca247c3eb913500123b242ff400b9d321754588400580660014318800b01860302005c001000a191c11787fd10be1c6c019823d1cfe061c4608a06800b00140008033001614ec1178be511d60004019800b045e1ff44308817002a155c11e8187140e22a40044015800208bc495400b8a7608bc06087fd10b21ab480284ff0ac61554004800b0b5e2062005c015078a1f5c1ab801d01790016000822f01821ff442c80330d5a001427f8085125620641e2835701210016019800b0d9a001405c870702d226d2002c00b000203b4117947904660284019808502f21ff442c933f0d9a1ab438382e717ca05a437b881900121e1c09e878b047a3a4c00291428017000406080330d9a002c45583f70ccd002e3fe8859045e1ab4076808524de030480283bf257e))) (q (ReplayFast.packedGroup 5 0x194c00086cb128e00344d883310006004400983ed22ee3b7c05a85c48003002400386530002002400a801106b600b402a8349001d00060008049014d000600480070ca600cc3588015002202f400b88451032024400480070ca6160400b884d102e005401986b1017a211440c926f0fc6004401e8001007e002c41989e500a6010c2b3804b07f610cc13f9210800300cc008803d00120054003940b0002194c00b884d102e211c4168845267e1fc4018800d0006401432380b7017e4bac01480350662171200bc011007a002416980bd0d0100560068607010900460038009045e000400886530a32222c024808500160cec9ea4011803201ec0068011044e08b400b808f0012001c329801507f6007400180bd045e000400f872b073a0ecc027803900b202240258519118a159c2108a21067600d200fc22f0002001c00484851115006600b8007002a0fec0048077045e12144458000802f00541fd800d0032005c39b4019800e08bc0008015080200243298011003a00341b380bd022e4da49ea851910fa207440f8019108a1a0416d8021004e1bfc00f802f02b22a44189930a8043029c1a5806280330d6c05d86bc802b001c0048653045e2f640004011801201a4003400b814e124c01f40098012002c030834b006d002e00680090dce002c04080bd006e0d240268607008e0044032822f0002005400c842102261f4a008c0250006541404d805100420044069402180ba1b42008c375060e04ea004c049008e0214010800b0d62003405e80370022018440c886910221fec09a808f00120d6c015842125f22312004c047008600242b3925b00ad004601b8021001a0044011835b0055008e04080030662008c06940118092004401b808500161ac400680bd009a001c00c826700ea1b2419892f901f600ea008c22f0092021400586b1017a21444188021001a000c80280108093181c006402180ca001c0058021000202f4358854b00b5008605e800b0d6201942a5885110620034001822f002200dc1ad80c7005500460268007016e00441338036801b027c003800d01061ac405e8653003a028402f8851108a1a0404688af00f90036006809f017a01240108095068e00cc01f82d9045e000400380c10d662032010c049001a00841ab808680430084024800d013e02f4041806706ae00fa033c6b100fd0086010806e809302b40068067017a01c42a5802100921ac404f807f800e194c059807c80e3008403f800d00ce0124056809f000e01c403ec22f000101c632983a9067620d2010c07d015a0034033854b0d62027c01080bd012601fc03888bb10321e8c418887b000e) (q (ReplayFast.packedGroup 4 0x2640008113001e00e41214007800e158c004801b0956005a003c01f05b2001c00e8f78800f001c008800b0002001408c8030802300040898021141205440d28242800f000c01b4005800a0052000c00100160024014822f000a01b40088667000e004c7c94001803e002c010800900020b4c015401f8016003612d800c800301b4000401b804a009c035801e801b003401140078036001a012c09900820092009c013008a00ba000c0af000100360068e16807300340554037801a21da01ac00d054d00ce00687088063003420d402f801a30aa016c00d027d00ae006948680531b0c0004027801a33f2012c00d1a05008e0068c4480430034173401f801a349200bc00d001604fc00b801d801201b200cc0010dba001a00bc001000e1b747d240158002141c03c4013801a05ba008c06d1e59003e0368fa4800f00044d58006801b26ac0004007800e002e0398000800f000409f800b0e22001c036822f0c221434173815b288a237c360880f0876170c11986f1042a0c244e780cd16c1001e005822f05ce521c0038f6e80170024005800118560024002816f008a000c3888f871efa1b641e3800d2a0a039a006c13f054e106c128820103b6046478e400b80da04fa004c5070001001e16982cf01f9000e2828001800a00240068011000e) (ReplayFast.packedGroup 1 0x320004005802c8003000400281190016044c0068031000600d400380330012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40410 : (runProg 6 (evenMask 217) (s40410,get4 s40410 0) p40410).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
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
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h31 h52 h63 h64 h68 h76 h82 h84 h90 h93 h94 h99 h107 h108 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s40410 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3738,Z6976,(R u1 Z4 1)⟩,⟨(R Z807 u76 76),Z4582,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1885,(R Z5289 u120 120),Z1885,Z1885⟩,⟨(R Z2660 u99 99),Z5950,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3895 u76 76),(R (R Z7156 u52 52) u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1097 u18 18),(R (R Z4780 u76 76) u117 117),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u71 Z2023 71),Z5501,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2900 u52 52) u64 64),Z6276,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4201,(R Z7357 u28 28),(R u65 Z418 65)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z4925,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z5604 u117 117),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u126 Z3302 126),(R Z6713 u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z661,(R (R Z4412 u93 93) u120 120),(R (R Z7690 u28 28) u99 99),Z661⟩,⟨(R Z1658 u94 94),Z5036,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2454,(R Z5735 u120 120),Z2454,Z2454⟩,⟨Z3505,(R (R Z6842 u28 28) u68 68),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3778,(R (R Z7020 u52 52) u99 99),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R Z4660 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1926,(R Z5419 u93 93),Z1926,Z1926⟩,⟨Z2726,(R Z6012 u68 68),Z2726,Z2726⟩⟩,⟨⟨Z296,(R (R Z3994 u76 76) u93 93),Z7219,Z296⟩,⟨(R Z1126 u94 94),(R (R Z4819 u76 76) u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2054,(R Z5525 u93 93),Z2054,Z2054⟩,⟨(R u121 Z2959 121),(R Z6412 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z464 u26 26),Z4247,(R Z7442 u52 52),(R Z464 u26 26)⟩,⟨Z1377,(R Z4962 u117 117),Z1377,Z1377⟩,⟨(R Z2318 u61 61),Z5633,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3352,(R Z6737 u68 68),Z3352,Z3352⟩⟩,⟨⟨Z693,(R Z4454 u117 117),(R Z7745 u28 28),Z693⟩,⟨Z1720,Z5214,Z1720,Z1720⟩,⟨(R u108 Z2491 108),(R Z5770 u117 117),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3589,(R (R Z6872 u52 52) u68 68),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3824,Z7053,(R u1 Z39 1)⟩,⟨(R u20 Z924 20),(R Z4698 u120 120),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1956,Z5438,Z1956,Z1956⟩,⟨(R u62 Z2789 62),Z6104,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4042 u76 76),(R Z7265 u99 99),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R Z4844 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2115 121),(R Z5549 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3046 121),Z6492,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4344,(R Z7568 u28 28),(R Z519 u43 43)⟩,⟨(R u31 Z1458 31),Z4983,(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R u62 Z2356 62),Z5665,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3412,(R (R Z6762 u52 52) u68 68),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z723 7),Z4492,Z7803,(R u7 Z723 7)⟩,⟨Z1755,(R Z5233 u93 93),Z1755,Z1755⟩,⟨(R u57 Z2525 57),(R Z5825 u120 120),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3635,Z6896,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3863,Z7102,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R Z4741 u76 76),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨Z1977,(R Z5470 u120 120),Z1977,Z1977⟩,⟨(R u63 Z2836 63),Z6192,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z343 7),Z4096,(R Z7300 u99 99),(R u7 Z343 7)⟩,⟨Z1210,(R Z4881 u76 76),Z1210,Z1210⟩,⟨(R u108 Z2164 108),(R (R Z5578 u93 93) u120 120),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6604 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z618,(R Z4380 u93 93),(R Z7613 u99 99),Z618⟩,⟨(R u63 (R u31 Z1571 31) 63),Z5007,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨(R u126 Z2393 126),(R Z5705 u120 120),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3445,(R (R Z6811 u68 68) u99 99),Z3445,Z3445⟩⟩,⟨⟨Z776,Z4535,Z776,Z776⟩,⟨Z1818,Z5261,Z1818,Z1818⟩,⟨Z2598,(R (R Z5857 u117 117) u120 120),Z2598,Z2598⟩,⟨Z3671,Z6926,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3754,(R Z6982 u28 28),(R u1 Z9 1)⟩,⟨Z811,Z4631,Z811,Z811⟩,⟨Z1895,(R Z5294 u117 117),Z1895,Z1895⟩,⟨(R Z2665 u99 99),(R Z5961 u68 68),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨Z267,Z3927,Z7173,Z267⟩,⟨(R Z1101 u18 18),(R Z4800 u76 76),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2035,(R Z5509 u93 93),Z2035,Z2035⟩,⟨(R u57 Z2935 57),Z6300,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4208,(R Z7375 u52 52),(R u65 Z427 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z4930,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u108 Z2279 108),Z5610,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3317,(R Z6719 u68 68),Z3317,Z3317⟩⟩,⟨⟨Z667,(R Z4416 u93 93),(R Z7705 u99 99),Z667⟩,⟨(R u1 Z1668 1),Z5040,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2475 u44 44) u64 64),Z5741,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3515,(R (R Z6847 u28 28) u68 68),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3784,(R Z7029 u52 52),(R u65 Z26 65)⟩,⟨(R u82 Z897 82),Z4667,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1935,(R Z5424 u93 93),Z1935,Z1935⟩,⟨(R Z2740 u61 61),Z6032,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4002 u76 76),(R Z7225 u52 52),(R u7 Z305 7)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R (R (R Z4823 u76 76) u93 93) u120 120),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2071,(R Z5530 u93 93),Z2071,Z2071⟩,⟨(R u121 Z2963 121),Z6432,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4316 u93 93),(R (R Z7451 u28 28) u52 52),(R u90 Z476 90)⟩,⟨(R Z1390 u95 95),(R Z4967 u93 93),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2325,(R Z5639 u117 117),Z2325,Z2325⟩,⟨Z3372,(R Z6743 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R Z702 u94 94),(R Z4459 u120 120),(R (R Z7749 u28 28) u99 99),(R Z702 u94 94)⟩,⟨Z1729,(R Z5218 u117 117),Z1729,Z1729⟩,⟨(R u108 Z2498 108),(R Z5776 u120 120),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3609,(R (R Z6881 u52 52) u68 68),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3829,(R Z7061 u99 99),(R u65 Z66 65)⟩,⟨Z943,Z4703,Z943,Z943⟩,⟨Z1962,Z5443,Z1962,Z1962⟩,⟨(R u126 Z2816 126),Z6124,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4064,(R Z7270 u52 52),(R u71 Z331 71)⟩,⟨(R u20 Z1187 20),(R Z4852 u76 76),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5562 u93 93) u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3059 121),Z6512,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z547,(R Z4354 u117 117),(R Z7586 u52 52),Z547⟩,⟨(R u62 Z1509 62),(R Z4987 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2364 62),(R Z5683 u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3420,(R (R Z6772 u68 68) u99 99),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z740 71),(R Z4500 u117 117),(R Z7815 u52 52),(R u71 Z740 71)⟩,⟨Z1760,Z5239,Z1760,Z1760⟩,⟨(R u121 Z2547 121),(R (R Z5832 u117 117) u120 120),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,Z6901,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z159,Z3873,Z7123,Z159⟩,⟨Z1044,(R Z4746 u76 76),Z1044,Z1044⟩,⟨(R u7 Z1987 7),(R Z5484 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z2842 63),Z6216,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z364 71),Z4103,(R Z7330 u52 52),(R u71 Z364 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4887 u76 76),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u108 Z2175 108),(R (R Z5584 u93 93) u120 120),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6632 u99 99),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z625,(R Z4390 u93 93),(R Z7632 u52 52),Z625⟩,⟨(R u31 Z1608 31),Z5013,(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨Z2403,Z5712,Z2403,Z2403⟩,⟨Z3454,(R (R Z6822 u68 68) u99 99),Z3454,Z3454⟩⟩,⟨⟨Z782,Z4558,Z782,Z782⟩,⟨Z1831,Z5266,Z1831,Z1831⟩,⟨(R Z2607 u122 122),(R Z5864 u117 117),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3689,Z6934,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3759,(R Z6993 u28 28),(R u1 Z14 1)⟩,⟨(R u1 Z828 1),Z4643,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1902,(R Z5300 u120 120),Z1902,Z1902⟩,⟨Z2706,(R Z5980 u68 68),Z2706,Z2706⟩⟩,⟨⟨Z287,(R Z3974 u76 76),Z7189,Z287⟩,⟨Z1106,(R (R Z4809 u76 76) u117 117),Z1106,Z1106⟩,⟨Z2042,(R Z5514 u93 93),Z2042,Z2042⟩,⟨(R u57 Z2946 57),Z6320,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z436,Z4226,(R Z7416 u99 99),Z436⟩,⟨(R u31 Z1358 31),(R Z4934 u120 120),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z5614 u120 120),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3322,(R Z6725 u68 68),Z3322,Z3322⟩⟩,⟨⟨Z677,Z4427,(R (R Z7716 u52 52) u99 99),Z677⟩,⟨(R u65 Z1692 65),(R Z5047 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2481 108),(R Z5750 u120 120),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3524,(R Z6860 u68 68),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3801,Z7041,(R u65 Z30 65)⟩,⟨(R u82 Z909 82),(R Z4680 u117 117),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1945,(R (R Z5428 u93 93) u120 120),Z1945,Z1945⟩,⟨Z2772,Z6056,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z318 71),(R Z4022 u76 76),(R Z7241 u99 99),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R Z4831 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2080 u120 120),(R (R Z5538 u93 93) u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6452,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u90 Z486 90),Z4324,(R Z7466 u52 52),(R u90 Z486 90)⟩,⟨(R u90 Z1421 90),(R Z4973 u93 93),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2339,(R (R Z5647 u117 117) u120 120),Z2339,Z2339⟩,⟨Z3378,(R Z6749 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z707 7),Z4472,(R Z7754 u28 28),(R u7 Z707 7)⟩,⟨Z1736,(R Z5224 u93 93),Z1736,Z1736⟩,⟨Z2507,(R (R Z5783 u117 117) u120 120),Z2507,Z2507⟩,⟨Z3615,Z6886,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3833,(R Z7072 u28 28),(R u65 Z70 65)⟩,⟨(R Z964 u84 84),(R Z4715 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1968,Z5454,Z1968,Z1968⟩,⟨Z2826,Z6148,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z335 7),Z4071,(R Z7281 u52 52),(R u7 Z335 7)⟩,⟨(R u20 Z1194 20),(R Z4857 u76 76),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2136,(R Z5567 u93 93),Z2136,Z2136⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6525 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4360 u120 120),(R Z7591 u28 28),(R (R Z569 u28 28) u44 44)⟩,⟨(R u62 Z1520 62),Z4995,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2377 126),(R Z5694 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3427,(R Z6785 u68 68),Z3427,Z3427⟩⟩,⟨⟨Z758,Z4508,(R (R Z7821 u52 52) u99 99),Z758⟩,⟨Z1764,(R Z5243 u117 117),Z1764,Z1764⟩,⟨(R Z2581 u52 52),(R Z5840 u120 120),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3651,Z6911,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z194,Z3877,(R (R Z7135 u28 28) u52 52),Z194⟩,⟨(R Z1072 u117 117),(R Z4769 u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1995 7),Z5489,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6244,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z387,(R Z4112 u120 120),Z7340,Z387⟩,⟨(R u57 Z1248 57),(R Z4892 u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5593,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u126 Z3201 126),Z6656,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z647,(R Z4400 u93 93),(R Z7646 u28 28),Z647⟩,⟨Z1649,(R Z5017 u117 117),Z1649,Z1649⟩,⟨(R u63 Z2415 63),Z5725,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3469,(R Z6831 u68 68),Z3469,Z3469⟩⟩,⟨⟨Z788,Z4563,Z788,Z788⟩,⟨(R u108 Z1855 108),Z5272,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2632,Z5878,Z2632,Z2632⟩,⟨Z3708,Z6940,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R (R Z6999 u28 28) u52 52),(R u1 Z18 1)⟩,⟨(R u82 (R u65 Z845 65) 82),Z4655,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R Z1922 u117 117),Z5305,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6000 u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z292,(R Z3990 u76 76),(R Z7195 u99 99),Z292⟩,⟨(R u82 Z1114 82),(R (R Z4814 u76 76) u93 93),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2048,(R (R Z5518 u93 93) u120 120),Z2048,Z2048⟩,⟨(R u121 Z2955 121),Z6340,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z453,(R Z4240 u117 117),Z7423,Z453⟩,⟨Z1369,Z4954,Z1369,Z1369⟩,⟨Z2306,(R Z5628 u117 117),Z2306,Z2306⟩,⟨Z3328,(R Z6731 u68 68),Z3328,Z3328⟩⟩,⟨⟨Z682,Z4445,(R Z7732 u52 52),Z682⟩,⟨(R u65 Z1704 65),(R Z5208 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u108 Z2486 108),(R Z5765 u120 120),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3533,(R (R Z6866 u68 68) u99 99),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3808,(R Z7046 u99 99),(R u65 Z34 65)⟩,⟨(R u20 Z918 20),Z4687,(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z1952,Z5433,Z1952,Z1952⟩,⟨(R u62 Z2781 62),Z6080,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4031 u76 76),(R Z7249 u28 28),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R Z4836 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),(R Z5544 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3022 57),Z6472,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z499,Z4332,(R Z7477 u52 52),Z499⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z4977 u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2346,Z5657,Z2346,Z2346⟩,⟨Z3385,(R Z6756 u68 68),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z716 7),Z4484,(R Z7762 u28 28),(R u7 Z716 7)⟩,⟨Z1744,(R Z5229 u93 93),Z1744,Z1744⟩,⟨(R u57 Z2516 57),(R Z5819 u117 117),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3619,(R Z6891 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3859,(R Z7080 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,(R Z4724 u120 120),Z969,Z969⟩,⟨Z1973,Z5465,Z1973,Z1973⟩,⟨(R u63 Z2830 63),Z6172,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z339 7),Z4082,Z7294,(R u7 Z339 7)⟩,⟨(R u20 Z1200 20),(R Z4866 u76 76),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R Z2159 u44 44),(R (R Z5573 u93 93) u117 117),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u108 Z3114 108),(R Z6552 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z603,(R Z4370 u93 93),(R Z7596 u28 28),Z603⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5002,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R u126 Z2386 126),(R Z5699 u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3437,(R (R Z6791 u52 52) u68 68),Z3437,Z3437⟩⟩,⟨⟨Z770,Z4528,Z7834,Z770⟩,⟨Z1788,(R Z5254 u117 117),Z1788,Z1788⟩,⟨Z2587,(R (R Z5847 u117 117) u120 120),Z2587,Z2587⟩,⟨Z3661,Z6920,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3881,Z7149,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R Z4776 u76 76),Z1076,Z1076⟩,⟨(R u71 Z2012 71),(R Z5495 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6256 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z402 1),Z4196,(R Z7346 u99 99),(R u1 Z402 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z4901 u76 76) u120 120),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z5598,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u63 (R u31 Z3229 31) 63),(R Z6684 u52 52),(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨Z652,(R (R Z4406 u93 93) u117 117),(R Z7665 u52 52),Z652⟩,⟨(R (R Z1653 u94 94) u95 95),Z5030,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u107 Z2434 107),Z5730,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3475,(R (R Z6837 u52 52) u68 68),Z3475,Z3475⟩⟩,⟨⟨Z800,Z4571,Z800,Z800⟩,⟨(R (R Z1867 u68 68) u99 99),Z5285,(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨Z2643,(R Z5926 u99 99),Z2643,Z2643⟩,⟨Z3715,Z6965,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,Z6979,(R u1 Z5 1)⟩,⟨Z808,Z4583,Z808,Z808⟩,⟨Z1888,Z5290,Z1888,Z1888⟩,⟨(R Z2662 u99 99),(R Z5956 u68 68),(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨Z247,Z3914,Z7158,Z247⟩,⟨(R Z1098 u18 18),(R (R Z4781 u76 76) u120 120),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R Z2024 u99 99),(R (R Z5503 u117 117) u120 120),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R Z2902 u64 64),Z6284,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4203,(R (R Z7360 u28 28) u52 52),(R u65 Z421 65)⟩,⟨(R u90 Z1317 90),Z4926,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z5605 u120 120),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u126 Z3303 126),(R Z6714 u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z663,(R Z4413 u93 93),(R Z7692 u28 28),Z663⟩,⟨Z1659,Z5037,Z1659,Z1659⟩,⟨Z2456,Z5736,Z2456,Z2456⟩,⟨Z3506,(R (R Z6843 u28 28) u68 68),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3780,Z7022,(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R Z4662 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1928,(R Z5420 u93 93),Z1928,Z1928⟩,⟨Z2729,(R Z6020 u68 68),Z2729,Z2729⟩⟩,⟨⟨Z297,(R (R Z3995 u76 76) u93 93),(R Z7220 u99 99),Z297⟩,⟨Z1129,(R (R Z4820 u76 76) u93 93),Z1129,Z1129⟩,⟨Z2055,(R Z5526 u93 93),Z2055,Z2055⟩,⟨(R u121 Z2960 121),Z6420,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z465 u26 26),Z4248,(R Z7445 u28 28),(R Z465 u26 26)⟩,⟨Z1387,(R Z4963 u120 120),Z1387,Z1387⟩,⟨(R Z2319 u61 61),(R Z5634 u117 117),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3353,(R (R Z6738 u28 28) u68 68),Z3353,Z3353⟩⟩,⟨⟨Z696,(R Z4455 u117 117),(R (R Z7746 u28 28) u52 52),Z696⟩,⟨Z1723,Z5215,Z1723,Z1723⟩,⟨(R u108 Z2493 108),(R Z5771 u120 120),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3596,(R Z6875 u68 68),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3826,Z7055,(R u1 Z40 1)⟩,⟨(R u20 Z926 20),(R Z4699 u120 120),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1957,(R Z5439 u117 117),Z1957,Z1957⟩,⟨(R u62 Z2790 62),Z6108,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4043 u76 76),Z7266,(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R (R Z4845 u76 76) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),(R Z5559 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6496 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4346,Z7572,(R u107 Z535 107)⟩,⟨(R u31 Z1461 31),Z4984,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u62 Z2358 62),(R Z5668 u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3413,(R Z6764 u68 68),Z3413,Z3413⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4494,(R Z7806 u52 52),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1756,Z5235,Z1756,Z1756⟩,⟨(R u121 Z2535 121),Z5826,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3637,Z6898,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3864,Z7104,(R u20 Z155 20)⟩,⟨(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52),(R Z4743 u76 76),(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52)⟩,⟨(R u7 Z1981 7),Z5471,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2837,(R Z6196 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z344 7),Z4098,Z7320,(R u7 Z344 7)⟩,⟨Z1222,(R Z4883 u76 76),Z1222,Z1222⟩,⟨(R u108 Z2166 108),(R Z5579 u93 93),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u62 Z3191 62),Z6612,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z620,(R Z4382 u93 93),(R Z7615 u99 99),Z620⟩,⟨(R u63 (R u31 Z1572 31) 63),(R Z5008 u117 117),(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨(R u126 Z2394 126),Z5709,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3446,(R Z6813 u68 68),Z3446,Z3446⟩⟩,⟨⟨Z777,(R Z4540 u117 117),Z777,Z777⟩,⟨Z1819,Z5262,Z1819,Z1819⟩,⟨(R u82 Z2599 82),(R Z5858 u117 117),(R u82 Z2599 82),(R u82 Z2599 82)⟩,⟨Z3672,Z6927,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3756,Z6984,(R u1 Z11 1)⟩,⟨(R u1 Z823 1),(R Z4636 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1897,(R Z5295 u120 120),Z1897,Z1897⟩,⟨Z2694,(R Z5964 u68 68),Z2694,Z2694⟩⟩,⟨⟨Z268,Z3947,Z7176,Z268⟩,⟨(R Z1102 u18 18),(R Z4801 u76 76),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2036,(R Z5510 u93 93),Z2036,Z2036⟩,⟨(R u57 Z2939 57),Z6304,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4212,(R Z7390 u52 52),(R u65 Z428 65)⟩,⟨Z1341,Z4931,Z1341,Z1341⟩,⟨(R u108 Z2280 108),Z5611,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3319,(R (R Z6721 u28 28) u68 68),Z3319,Z3319⟩⟩,⟨⟨Z670,Z4422,Z7707,Z670⟩,⟨(R u1 Z1672 1),(R Z5043 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z5743 u117 117),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3519,(R (R Z6856 u68 68) u99 99),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3786,Z7037,(R u65 Z27 65)⟩,⟨(R u90 (R u82 Z899 82) 90),Z4674,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1936,(R Z5425 u93 93),Z1936,Z1936⟩,⟨(R Z2741 u61 61),Z6040,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4006 u76 76),Z7232,(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),(R (R Z4824 u76 76) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2077 u120 120),(R Z5532 u93 93),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6440,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u90 Z483 90),Z4318,(R Z7461 u99 99),(R u90 Z483 90)⟩,⟨Z1391,(R Z4969 u93 93),Z1391,Z1391⟩,⟨Z2332,(R Z5640 u120 120),Z2332,Z2332⟩,⟨Z3373,(R Z6745 u68 68),Z3373,Z3373⟩⟩,⟨⟨(R Z703 u94 94),Z4462,(R (R Z7751 u28 28) u99 99),(R Z703 u94 94)⟩,⟨Z1732,(R Z5219 u120 120),Z1732,Z1732⟩,⟨(R u108 Z2499 108),Z5777,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3610,(R (R Z6883 u52 52) u68 68),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3830,Z7069,(R u82 (R u65 Z67 65) 82)⟩,⟨Z956,(R (R Z4710 u117 117) u120 120),Z956,Z956⟩,⟨Z1963,Z5448,Z1963,Z1963⟩,⟨(R u126 Z2818 126),Z6128,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4066 u93 93),(R Z7273 u99 99),(R u71 Z332 71)⟩,⟨(R u20 Z1189 20),(R Z4853 u76 76),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5563 u93 93) u120 120),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6513,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z548,(R Z4355 u117 117),Z7587,Z548⟩,⟨(R u62 Z1510 62),(R Z4988 u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2365 62),Z5685,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3422,(R (R Z6777 u52 52) u68 68),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z742 71),(R Z4502 u120 120),(R Z7817 u52 52),(R u71 Z742 71)⟩,⟨Z1761,Z5240,Z1761,Z1761⟩,⟨(R u121 Z2548 121),(R Z5833 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,Z6902,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3874,(R Z7126 u52 52),(R u20 Z160 20)⟩,⟨Z1046,(R (R Z4747 u76 76) u117 117),Z1046,Z1046⟩,⟨(R u7 Z1990 7),(R Z5485 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z2843 63),Z6224,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4108 u117 117),Z7332,(R u71 Z368 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4889 u76 76),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u108 Z2177 108),Z5588,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3195 126),(R Z6636 u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z629,(R Z4392 u93 93),(R Z7633 u28 28),Z629⟩,⟨(R u31 Z1609 31),Z5014,(R u31 Z1609 31),(R u31 Z1609 31)⟩,⟨(R u63 Z2404 63),(R Z5713 u117 117),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3455,(R Z6826 u68 68),Z3455,Z3455⟩⟩,⟨⟨Z783,Z4560,Z783,Z783⟩,⟨(R (R Z1839 u44 44) u52 52),Z5269,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2613,(R Z5866 u120 120),Z2613,Z2613⟩,⟨Z3690,(R Z6936 u28 28),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3760,(R (R Z6994 u28 28) u99 99),(R u1 Z15 1)⟩,⟨(R u1 Z830 1),Z4649,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1919,Z5301,Z1919,Z1919⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z5984 u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z289,(R Z3976 u76 76),Z7191,Z289⟩,⟨(R u82 Z1108 82),(R (R Z4810 u76 76) u120 120),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2044,(R Z5515 u93 93),Z2044,Z2044⟩,⟨(R u57 Z2947 57),(R Z6324 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z440,Z4228,Z7418,Z440⟩,⟨(R u31 Z1359 31),Z4935,(R u31 Z1359 31),(R u31 Z1359 31)⟩,⟨Z2295,Z5615,Z2295,Z2295⟩,⟨Z3323,(R Z6726 u68 68),Z3323,Z3323⟩⟩,⟨⟨Z678,Z4438,(R Z7717 u99 99),Z678⟩,⟨(R u65 Z1694 65),(R (R Z5051 u117 117) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2482,Z5761,Z2482,Z2482⟩,⟨Z3527,(R (R Z6861 u52 52) u68 68),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3803,Z7042,(R u65 Z31 65)⟩,⟨(R u90 (R u82 Z910 82) 90),(R Z4682 u120 120),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1948,(R Z5429 u93 93),Z1948,Z1948⟩,⟨(R u62 Z2774 62),Z6057,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4026 u76 76),Z7243,(R u71 Z319 71)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z4832 u76 76),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R Z2081 u120 120),(R (R Z5539 u93 93) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3018,(R Z6456 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z488 u76 76),Z4326,(R Z7469 u99 99),(R Z488 u76 76)⟩,⟨(R u90 Z1424 90),(R Z4974 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2342,(R Z5648 u117 117),Z2342,Z2342⟩,⟨Z3380,(R Z6751 u68 68),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z710 7),Z4474,(R (R Z7757 u28 28) u52 52),(R u7 Z710 7)⟩,⟨Z1739,(R Z5225 u93 93),Z1739,Z1739⟩,⟨(R u57 Z2509 57),(R Z5784 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3616,Z6888,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3835,Z7074,(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z966 u84 84),(R Z4716 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1969,Z5457,Z1969,Z1969⟩,⟨(R u63 Z2827 63),Z6152,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z336 7),Z4072,(R Z7285 u52 52),(R u7 Z336 7)⟩,⟨(R u20 Z1195 20),(R Z4860 u76 76),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2141,(R (R Z5568 u93 93) u117 117),Z2141,Z2141⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6528 u52 52),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4362,(R Z7592 u28 28),(R (R Z570 u28 28) u44 44)⟩,⟨(R u31 Z1554 31),Z4997,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u126 Z2380 126),(R Z5695 u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3428,(R (R Z6786 u68 68) u99 99),Z3428,Z3428⟩⟩,⟨⟨Z762,Z4514,(R (R Z7825 u52 52) u99 99),Z762⟩,⟨Z1768,(R Z5244 u120 120),Z1768,Z1768⟩,⟨(R (R Z2582 u18 18) u52 52),Z5841,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3653,(R Z6915 u52 52),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3878,(R Z7145 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z4770 u76 76) u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1996 7),(R Z5490 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6245,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4114,(R Z7341 u52 52),(R u1 Z389 1)⟩,⟨(R u57 Z1253 57),(R Z4896 u76 76),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z5594 u117 117),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 Z3202 126),Z6664,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4402 u93 93),(R Z7647 u28 28),(R Z649 u93 93)⟩,⟨Z1650,(R Z5018 u120 120),Z1650,Z1650⟩,⟨(R Z2423 u43 43),Z5726,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3470,(R (R Z6832 u68 68) u99 99),Z3470,Z3470⟩⟩,⟨⟨Z794,Z4564,Z794,Z794⟩,⟨Z1856,(R Z5273 u117 117),Z1856,Z1856⟩,⟨(R Z2634 u52 52),Z5886,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3710,(R Z6944 u52 52),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3764,Z7011,(R u65 Z19 65)⟩,⟨(R u82 (R u65 Z847 65) 82),(R Z4657 u117 117),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R Z1923 u117 117),(R (R Z5307 u117 117) u120 120),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6004 u68 68) u99 99),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z293,(R Z3991 u76 76),Z7199,Z293⟩,⟨(R u82 Z1115 82),(R (R Z4815 u76 76) u93 93),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2049,(R Z5519 u93 93),Z2049,Z2049⟩,⟨(R u121 Z2956 121),Z6348,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z455,(R Z4242 u120 120),Z7436,Z455⟩,⟨Z1370,Z4956,Z1370,Z1370⟩,⟨Z2310,(R Z5629 u120 120),Z2310,Z2310⟩,⟨Z3335,(R Z6732 u68 68),Z3335,Z3335⟩⟩,⟨⟨Z683,Z4447,(R (R Z7741 u28 28) u99 99),Z683⟩,⟨(R Z1706 u99 99),Z5209,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u108 Z2487 108),Z5766,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3534,(R (R (R Z6867 u52 52) u68 68) u99 99),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z35,Z3809,Z7048,Z35⟩,⟨(R u20 Z919 20),Z4688,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1953,Z5435,Z1953,Z1953⟩,⟨(R u62 Z2783 62),Z6084,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4034 u76 76) u117 117),(R (R Z7250 u28 28) u99 99),(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),(R Z4838 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2091 57),(R Z5545 u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6476,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z514,Z4338,(R Z7481 u52 52),Z514⟩,⟨(R u31 Z1449 31),Z4979,(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨Z2348,Z5658,Z2348,Z2348⟩,⟨Z3386,(R (R Z6757 u68 68) u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4486,(R (R Z7768 u28 28) u52 52),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1746,(R Z5230 u93 93),Z1746,Z1746⟩,⟨(R u57 Z2518 57),(R Z5820 u120 120),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3620,Z6893,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3860,Z7095,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z976 20),(R Z4734 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1974,Z5466,Z1974,Z1974⟩,⟨Z2831,Z6176,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z340 7),Z4090,Z7295,(R u7 Z340 7)⟩,⟨(R u20 Z1201 20),(R Z4877 u76 76),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R Z2160 u44 44),(R (R Z5574 u93 93) u120 120),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u108 Z3116 108),(R Z6560 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z606,(R Z4371 u93 93),(R Z7605 u99 99),Z606⟩,⟨(R u63 (R u31 Z1566 31) 63),Z5004,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R u126 Z2388 126),Z5700,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3439,(R Z6792 u68 68),Z3439,Z3439⟩⟩,⟨⟨Z771,Z4530,(R Z7835 u52 52),Z771⟩,⟨(R Z1789 u43 43),Z5256,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u82 Z2590 82),(R Z5848 u117 117),(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3663,(R Z6922 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3882,(R Z7150 u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1078,(R Z4777 u76 76),Z1078,Z1078⟩,⟨(R u71 Z2013 71),(R Z5496 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2888,Z6264,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z404 1),(R Z4197 u93 93),(R Z7351 u52 52),(R u1 Z404 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4922,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z5600,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨(R u63 (R u31 Z3230 31) 63),Z6688,(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨Z653,(R (R Z4407 u93 93) u117 117),(R (R Z7671 u52 52) u99 99),Z653⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z5032 u117 117),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R u107 Z2438 107),Z5732,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3500,(R Z6838 u68 68),Z3500,Z3500⟩⟩,⟨⟨Z804,(R Z4574 u117 117),Z804,Z804⟩,⟨Z1871,Z5286,Z1871,Z1871⟩,⟨Z2644,Z5930,Z2644,Z2644⟩,⟨Z3733,(R Z6969 u52 52),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3752,(R Z6980 u52 52),(R u1 Z6 1)⟩,⟨(R Z809 u76 76),Z4624,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1893,Z5292,Z1893,Z1893⟩,⟨(R Z2663 u99 99),(R Z5957 u68 68),(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨Z261,Z3915,(R Z7165 u52 52),Z261⟩,⟨(R Z1099 u18 18),(R Z4782 u76 76),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨Z2030,(R Z5504 u117 117),Z2030,Z2030⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z6288 u52 52),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4204,(R Z7370 u99 99),(R u65 Z422 65)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z4927,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5606,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u126 Z3306 126),(R Z6715 u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z664,(R Z4414 u93 93),(R (R Z7695 u28 28) u52 52),Z664⟩,⟨(R u1 Z1663 1),(R Z5038 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,(R Z5739 u117 117),Z2463,Z2463⟩,⟨Z3510,(R (R Z6845 u28 28) u68 68),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3782,Z7024,(R u65 Z24 65)⟩,⟨(R u65 Z856 65),(R Z4663 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1930,(R Z5421 u93 93),Z1930,Z1930⟩,⟨Z2735,(R (R Z6024 u52 52) u68 68),Z2735,Z2735⟩⟩,⟨⟨Z298,(R (R Z3996 u76 76) u93 93),Z7222,Z298⟩,⟨(R u7 Z1132 7),(R (R Z4821 u76 76) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2058,(R (R Z5528 u93 93) u117 117),Z2058,Z2058⟩,⟨(R u121 Z2961 121),(R Z6424 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z466 u26 26),(R Z4314 u93 93),(R (R Z7446 u28 28) u99 99),(R Z466 u26 26)⟩,⟨(R Z1388 u95 95),Z4964,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2320 u61 61),(R Z5635 u120 120),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3355,(R Z6740 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R Z699 u94 94),(R Z4456 u117 117),(R Z7747 u28 28),(R Z699 u94 94)⟩,⟨Z1724,Z5216,Z1724,Z1724⟩,⟨Z2495,Z5772,Z2495,Z2495⟩,⟨Z3606,(R (R Z6876 u52 52) u68 68),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3827,Z7056,(R u1 Z42 1)⟩,⟨Z928,(R Z4700 u120 120),Z928,Z928⟩,⟨Z1960,(R Z5440 u120 120),Z1960,Z1960⟩,⟨(R u62 Z2792 62),Z6112,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4056,Z7267,(R u71 Z329 71)⟩,⟨(R Z1177 u95 95),(R (R Z4846 u76 76) u120 120),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 Z2119 121),(R Z5560 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3048 121),Z6504,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u107 Z538 107),Z4348,(R Z7576 u52 52),(R u107 Z538 107)⟩,⟨(R Z1472 u61 61),Z4985,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u62 Z2360 62),(R Z5669 u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3415,(R Z6767 u68 68),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z733 71),Z4495,Z7809,(R u71 Z733 71)⟩,⟨Z1757,Z5236,Z1757,Z1757⟩,⟨(R u121 Z2541 121),(R Z5828 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3641,(R Z6899 u52 52),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3866,(R Z7105 u52 52),(R u20 Z157 20)⟩,⟨Z1023,(R Z4744 u76 76),Z1023,Z1023⟩,⟨(R u7 Z1984 7),Z5481,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2838,(R Z6208 u99 99),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z362 71),Z4100,(R Z7322 u28 28),(R u71 Z362 71)⟩,⟨(R Z1229 u84 84),(R (R Z4885 u76 76) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2171,(R (R (R Z5581 u93 93) u117 117) u120 120),Z2171,Z2171⟩,⟨(R u62 Z3192 62),Z6620,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z621,(R Z4384 u93 93),(R (R Z7616 u52 52) u99 99),Z621⟩,⟨(R u31 Z1574 31),(R Z5009 u120 120),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨Z2396,Z5710,Z2396,Z2396⟩,⟨Z3447,(R Z6815 u68 68),Z3447,Z3447⟩⟩,⟨⟨Z779,(R Z4542 u120 120),Z779,Z779⟩,⟨Z1822,(R Z5264 u117 117),Z1822,Z1822⟩,⟨(R u82 Z2602 82),(R Z5860 u120 120),(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3675,Z6929,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3757,Z6987,(R u1 Z12 1)⟩,⟨(R u1 Z825 1),(R Z4638 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1898,Z5296,Z1898,Z1898⟩,⟨Z2695,(R Z5968 u68 68),Z2695,Z2695⟩⟩,⟨⟨Z269,(R Z3963 u120 120),Z7180,Z269⟩,⟨(R u82 Z1103 82),(R Z4803 u76 76),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2038,(R Z5511 u93 93),Z2038,Z2038⟩,⟨(R u57 Z2940 57),Z6308,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4216,(R Z7413 u28 28),(R u65 Z430 65)⟩,⟨(R u31 Z1352 31),Z4932,(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R u108 Z2282 108),Z5612,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3320,(R Z6723 u68 68),Z3320,Z3320⟩⟩,⟨⟨Z675,Z4423,Z7711,Z675⟩,⟨(R u1 Z1674 1),(R Z5044 u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z5747 u117 117) u120 120),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3521,(R Z6857 u68 68),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3787,Z7038,(R u65 Z28 65)⟩,⟨(R u90 (R u82 Z907 82) 90),Z4675,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1937,(R Z5426 u93 93),Z1937,Z1937⟩,⟨(R Z2743 u61 61),Z6044,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4010 u76 76),(R Z7238 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),(R Z4826 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2078,(R Z5535 u93 93),Z2078,Z2078⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6445,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z484,Z4319,Z7463,Z484⟩,⟨(R Z1392 u95 95),(R Z4971 u93 93),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2334,Z5641,Z2334,Z2334⟩,⟨Z3375,(R (R Z6746 u52 52) u68 68),Z3375,Z3375⟩⟩,⟨⟨(R Z704 u94 94),Z4463,(R (R (R Z7752 u28 28) u52 52) u99 99),(R Z704 u94 94)⟩,⟨Z1734,Z5220,Z1734,Z1734⟩,⟨Z2500,(R Z5779 u117 117),Z2500,Z2500⟩,⟨Z3611,Z6884,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3831,Z7070,(R u65 Z68 65)⟩,⟨Z958,(R (R Z4711 u117 117) u120 120),Z958,Z958⟩,⟨Z1965,(R Z5450 u117 117),Z1965,Z1965⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6132 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4067 u93 93),(R Z7275 u99 99),(R u71 Z333 71)⟩,⟨Z1191,(R (R Z4855 u76 76) u117 117),Z1191,Z1191⟩,⟨(R u121 Z2126 121),(R Z5564 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,Z6516,Z3071,Z3071⟩⟩,⟨⟨Z551,(R Z4356 u117 117),(R Z7589 u28 28),Z551⟩,⟨(R u62 Z1515 62),Z4989,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2367 62),(R Z5689 u117 117),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3424,(R Z6780 u68 68),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z746 71),(R Z4504 u120 120),(R Z7818 u99 99),(R u71 Z746 71)⟩,⟨Z1762,Z5241,Z1762,Z1762⟩,⟨(R Z2556 u117 117),(R Z5835 u120 120),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3647,(R Z6907 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3875,(R (R Z7130 u28 28) u99 99),(R u20 Z161 20)⟩,⟨Z1047,(R (R Z4748 u76 76) u120 120),Z1047,Z1047⟩,⟨(R u7 Z1992 7),Z5486,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2848,Z6232,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z369 71),(R Z4110 u120 120),(R Z7333 u28 28),(R u71 Z369 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z4890 u76 76) u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2180,Z5591,Z2180,Z2180⟩,⟨(R u126 Z3197 126),(R Z6644 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z632,(R Z4396 u93 93),(R Z7641 u52 52),Z632⟩,⟨(R u31 Z1614 31),Z5015,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R u63 Z2409 63),(R Z5714 u120 120),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3456,(R (R Z6827 u52 52) u68 68),Z3456,Z3456⟩⟩,⟨⟨Z784,Z4561,Z784,Z784⟩,⟨(R (R Z1842 u44 44) u52 52),Z5270,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2629,(R (R Z5869 u117 117) u120 120),Z2629,Z2629⟩,⟨Z3691,Z6938,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3761,(R Z6995 u28 28),(R u1 Z16 1)⟩,⟨(R u82 (R u65 Z840 65) 82),Z4650,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R Z1920 u117 117),(R Z5303 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z5988 u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z290,(R Z3982 u76 76),(R Z7192 u28 28),Z290⟩,⟨(R u82 Z1109 82),(R Z4811 u76 76),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2046,(R Z5516 u93 93),Z2046,Z2046⟩,⟨(R (R u57 Z2948 57) u61 61),Z6328,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z444,Z4235,Z7420,Z444⟩,⟨Z1361,(R Z4952 u93 93),Z1361,Z1361⟩,⟨Z2297,Z5625,Z2297,Z2297⟩,⟨Z3324,(R Z6728 u68 68),Z3324,Z3324⟩⟩,⟨⟨Z679,Z4442,(R Z7725 u52 52),Z679⟩,⟨(R u65 Z1695 65),(R Z5052 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2484,Z5762,Z2484,Z2484⟩,⟨Z3528,(R Z6862 u68 68),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3805,(R Z7043 u28 28),(R u65 Z32 65)⟩,⟨(R (R u82 Z913 82) u84 84),(R Z4683 u120 120),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1949,Z5431,Z1949,Z1949⟩,⟨(R u62 Z2777 62),Z6060,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4028 u76 76),(R Z7246 u52 52),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R (R Z4834 u76 76) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2082 u120 120),(R Z5540 u93 93),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6464,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z493,Z4328,(R Z7471 u99 99),Z493⟩,⟨Z1427,(R (R Z4975 u93 93) u117 117),Z1427,Z1427⟩,⟨Z2344,(R Z5650 u120 120),Z2344,Z2344⟩,⟨Z3382,(R Z6753 u68 68),Z3382,Z3382⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4476,(R Z7760 u28 28),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1741,(R Z5227 u93 93),Z1741,Z1741⟩,⟨(R u57 Z2512 57),(R Z5786 u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3617,Z6889,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z88,Z3854,(R Z7075 u99 99),Z88⟩,⟨(R Z967 u84 84),(R Z4722 u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1971,Z5458,Z1971,Z1971⟩,⟨Z2828,Z6160,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z337 7),Z4074,(R Z7290 u52 52),(R u7 Z337 7)⟩,⟨Z1197,(R (R Z4864 u76 76) u117 117),Z1197,Z1197⟩,⟨Z2145,(R (R Z5569 u93 93) u120 120),Z2145,Z2145⟩,⟨Z3104,Z6532,Z3104,Z3104⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4363,(R Z7594 u28 28),(R (R Z572 u28 28) u44 44)⟩,⟨(R u31 Z1555 31),(R Z4998 u117 117),(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨(R u126 Z2382 126),Z5696,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3430,(R Z6788 u68 68),Z3430,Z3430⟩⟩,⟨⟨Z764,Z4516,(R (R Z7830 u52 52) u99 99),Z764⟩,⟨Z1771,Z5245,Z1771,Z1771⟩,⟨(R (R Z2584 u18 18) u52 52),(R Z5843 u117 117),(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,⟨Z3654,Z6917,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3879,Z7146,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4771 u76 76),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1997 7),(R Z5491 u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6248,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4115,Z7342,(R u1 Z392 1)⟩,⟨(R u57 Z1254 57),(R (R (R Z4898 u76 76) u117 117) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z5595 u120 120),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u126 Z3207 126),Z6672,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4403 u93 93),(R (R Z7650 u28 28) u52 52),(R Z650 u93 93)⟩,⟨Z1651,Z5019,Z1651,Z1651⟩,⟨(R u107 Z2428 107),(R Z5728 u117 117),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3471,(R Z6834 u68 68),Z3471,Z3471⟩⟩,⟨⟨Z798,Z4566,Z798,Z798⟩,⟨(R u108 Z1858 108),(R Z5274 u120 120),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2635 u52 52),Z5890,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3712,Z6959,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3775,(R Z7016 u99 99),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R Z4658 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,(R Z5308 u117 117),Z1924,Z1924⟩,⟨Z2723,(R Z6005 u68 68),Z2723,Z2723⟩⟩,⟨⟨Z294,(R Z3992 u76 76),(R Z7200 u52 52),Z294⟩,⟨Z1118,(R (R Z4816 u76 76) u93 93),Z1118,Z1118⟩,⟨Z2052,(R Z5521 u93 93),Z2052,Z2052⟩,⟨(R u121 Z2957 121),Z6404,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4243 u120 120),(R Z7437 u99 99),(R Z461 u26 26)⟩,⟨Z1375,Z4958,Z1375,Z1375⟩,⟨Z2313,Z5630,Z2313,Z2313⟩,⟨Z3337,(R Z6733 u68 68),Z3337,Z3337⟩⟩,⟨⟨Z689,Z4450,(R Z7742 u28 28),Z689⟩,⟨Z1712,Z5210,Z1712,Z1712⟩,⟨Z2488,Z5768,Z2488,Z2488⟩,⟨Z3550,(R Z6869 u68 68),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3821,Z7050,(R u1 Z36 1)⟩,⟨(R u20 Z921 20),(R Z4695 u117 117),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1954,Z5436,Z1954,Z1954⟩,⟨(R u62 Z2786 62),Z6092,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4036 u76 76) u117 117),(R Z7252 u28 28),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R Z4841 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2093 57),(R (R Z5547 u93 93) u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6484,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z515 u43 43),Z4340,(R Z7486 u52 52),(R Z515 u43 43)⟩,⟨(R u31 Z1450 31),Z4980,(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R u62 Z2351 62),(R Z5659 u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3388,(R Z6759 u68 68),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z720 7),Z4488,(R Z7798 u99 99),(R u7 Z720 7)⟩,⟨Z1749,(R (R Z5231 u93 93) u117 117),Z1749,Z1749⟩,⟨(R u57 Z2521 57),Z5821,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3632,(R Z6894 u99 99),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3861,(R Z7097 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52),(R Z4736 u76 76),(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52)⟩,⟨Z1975,Z5467,Z1975,Z1975⟩,⟨(R u63 Z2833 63),Z6184,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z341 7),Z4092,(R Z7297 u28 28),(R u7 Z341 7)⟩,⟨Z1202,(R (R Z4879 u76 76) u117 117),Z1202,Z1202⟩,⟨Z2161,(R Z5575 u93 93),Z2161,Z2161⟩,⟨(R u108 Z3117 108),(R Z6565 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z609,(R Z4376 u93 93),Z7607,Z609⟩,⟨(R u63 (R u31 Z1568 31) 63),Z5005,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨(R u126 Z2390 126),(R (R Z5702 u117 117) u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3441,(R (R Z6808 u28 28) u68 68),Z3441,Z3441⟩⟩,⟨⟨Z774,Z4532,(R Z7846 u52 52),Z774⟩,⟨(R Z1790 u43 43),Z5258,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u82 Z2593 82),(R Z5850 u120 120),(R u82 Z2593 82),(R u82 Z2593 82)⟩,⟨Z3666,Z6924,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3884,(R Z7153 u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R Z4778 u76 76),Z1079,Z1079⟩,⟨(R u71 Z2018 71),Z5497,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2894,(R Z6268 u99 99),Z2894,Z2894⟩⟩,⟨⟨(R u1 Z405 1),(R Z4199 u93 93),(R (R Z7355 u28 28) u99 99),(R u1 Z405 1)⟩,⟨(R u121 Z1276 121),(R Z4923 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5601,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z6704 u52 52),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨Z654,(R (R Z4408 u93 93) u117 117),(R Z7680 u52 52),Z654⟩,⟨(R (R Z1655 u94 94) u95 95),(R Z5033 u120 120),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R u107 Z2440 107),Z5733,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3501,(R (R Z6840 u28 28) u68 68),Z3501,Z3501⟩⟩,⟨⟨(R Z805 u76 76),(R Z4576 u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1876,Z5287,Z1876,Z1876⟩,⟨Z2646,Z5934,Z2646,Z2646⟩,⟨Z3735,Z6971,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3753,Z6981,(R u1 Z7 1)⟩,⟨(R Z810 u76 76),Z4630,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1894,Z5293,Z1894,Z1894⟩,⟨(R Z2664 u99 99),(R Z5960 u68 68),(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨Z264,(R Z3919 u93 93),(R Z7170 u52 52),Z264⟩,⟨Z1100,(R (R Z4799 u76 76) u93 93),Z1100,Z1100⟩,⟨Z2033,(R Z5506 u120 120),Z2033,Z2033⟩,⟨(R (R Z2904 u52 52) u64 64),Z6292,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4206,Z7372,(R u65 Z424 65)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z4929,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5609,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6716 u68 68),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z665,(R Z4415 u93 93),(R Z7696 u28 28),Z665⟩,⟨(R u1 Z1666 1),(R Z5039 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2469,(R Z5740 u120 120),Z2469,Z2469⟩,⟨Z3512,(R (R (R Z6846 u28 28) u52 52) u68 68),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3783,Z7026,(R u65 Z25 65)⟩,⟨(R u90 (R u82 Z895 82) 90),Z4666,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1931,(R Z5423 u93 93),Z1931,Z1931⟩,⟨Z2738,(R Z6028 u68 68),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z304 7),(R Z3998 u76 76),Z7224,(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2067,(R (R Z5529 u93 93) u120 120),Z2067,Z2067⟩,⟨(R u121 Z2962 121),Z6428,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4315 u93 93),(R Z7448 u28 28),(R u90 Z472 90)⟩,⟨(R Z1389 u95 95),(R Z4966 u93 93),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2323,Z5636,Z2323,Z2323⟩,⟨Z3359,(R (R Z6741 u68 68) u99 99),Z3359,Z3359⟩⟩,⟨⟨(R Z701 u94 94),(R Z4458 u120 120),(R (R Z7748 u28 28) u99 99),(R Z701 u94 94)⟩,⟨Z1726,Z5217,Z1726,Z1726⟩,⟨(R u108 Z2497 108),(R Z5775 u117 117),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3608,(R Z6877 u68 68),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3828,Z7060,(R u1 Z44 1)⟩,⟨Z930,Z4702,Z930,Z930⟩,⟨Z1961,Z5441,Z1961,Z1961⟩,⟨(R u126 Z2815 126),Z6120,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4062,Z7269,(R u71 Z330 71)⟩,⟨Z1182,(R Z4847 u76 76),Z1182,Z1182⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5561 u93 93),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6508 u99 99),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z540 u76 76),Z4350,(R Z7578 u28 28),(R Z540 u76 76)⟩,⟨(R u62 Z1504 62),Z4986,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2362 62),Z5670,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3417,(R (R Z6769 u28 28) u68 68),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z736 71),(R Z4498 u117 117),(R Z7810 u52 52),(R u71 Z736 71)⟩,⟨Z1759,Z5237,Z1759,Z1759⟩,⟨(R u121 Z2542 121),(R Z5829 u120 120),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3642,Z6900,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3868,Z7107,(R u20 Z158 20)⟩,⟨Z1032,(R Z4745 u76 76),Z1032,Z1032⟩,⟨(R u7 Z1986 7),Z5482,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 Z2839 63),Z6212,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z363 71),Z4102,(R Z7325 u99 99),(R u71 Z363 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z4886 u76 76) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u108 Z2173 108),(R (R Z5582 u93 93) u117 117),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u62 Z3193 62),Z6628,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z623,(R Z4389 u93 93),(R Z7625 u52 52),Z623⟩,⟨Z1606,Z5010,Z1606,Z1606⟩,⟨Z2401,Z5711,Z2401,Z2401⟩,⟨Z3452,(R (R Z6816 u52 52) u68 68),Z3452,Z3452⟩⟩,⟨⟨Z780,Z4547,Z780,Z780⟩,⟨Z1825,(R Z5265 u120 120),Z1825,Z1825⟩,⟨(R u82 Z2605 82),(R (R Z5863 u117 117) u120 120),(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3677,Z6931,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3758,(R Z6990 u52 52),(R u1 Z13 1)⟩,⟨(R u1 Z827 1),Z4642,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1899,(R Z5299 u117 117),Z1899,Z1899⟩,⟨Z2700,(R Z5972 u68 68),Z2700,Z2700⟩⟩,⟨⟨Z270,Z3967,(R Z7186 u52 52),Z270⟩,⟨Z1105,(R Z4805 u76 76),Z1105,Z1105⟩,⟨Z2041,(R Z5513 u93 93),Z2041,Z2041⟩,⟨(R u57 Z2945 57),(R Z6309 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4224,Z7415,(R u65 Z431 65)⟩,⟨Z1355,(R Z4933 u117 117),Z1355,Z1355⟩,⟨(R u108 Z2285 108),(R Z5613 u117 117),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3321,(R (R Z6724 u68 68) u99 99),Z3321,Z3321⟩⟩,⟨⟨Z676,Z4424,(R Z7713 u99 99),Z676⟩,⟨(R u1 Z1675 1),Z5045,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z5748 u117 117),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3522,(R Z6858 u68 68),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3789,Z7040,(R u65 Z29 65)⟩,⟨(R u90 (R u82 Z908 82) 90),(R Z4679 u117 117),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1942,(R (R Z5427 u93 93) u117 117),Z1942,Z1942⟩,⟨(R Z2744 u61 61),Z6052,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4018 u76 76),Z7240,(R u7 Z317 7)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z4830 u76 76),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R Z2079 u120 120),(R Z5536 u93 93),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6448,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u90 Z485 90),Z4322,Z7465,(R u90 Z485 90)⟩,⟨(R Z1393 u95 95),(R Z4972 u93 93),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2336,Z5645,Z2336,Z2336⟩,⟨Z3376,(R Z6747 u68 68),Z3376,Z3376⟩⟩,⟨⟨Z705,Z4470,(R (R Z7753 u28 28) u99 99),Z705⟩,⟨Z1735,(R Z5222 u93 93),Z1735,Z1735⟩,⟨Z2504,(R Z5780 u120 120),Z2504,Z2504⟩,⟨Z3613,Z6885,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3832,Z7071,(R u82 (R u65 Z69 65) 82)⟩,⟨Z961,(R (R Z4712 u117 117) u120 120),Z961,Z961⟩,⟨Z1966,Z5452,Z1966,Z1966⟩,⟨Z2825,(R Z6144 u99 99),Z2825,Z2825⟩⟩,⟨⟨Z334,(R Z4068 u93 93),(R (R Z7276 u52 52) u99 99),Z334⟩,⟨(R u20 Z1193 20),(R (R Z4856 u76 76) u120 120),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 Z2128 121),(R Z5566 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z6524,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z557,(R Z4358 u120 120),(R (R Z7590 u28 28) u99 99),Z557⟩,⟨(R u62 Z1516 62),Z4994,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2368 62),Z5691,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3425,(R (R Z6783 u28 28) u68 68),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z749 71),Z4506,(R Z7820 u99 99),(R u71 Z749 71)⟩,⟨Z1763,Z5242,Z1763,Z1763⟩,⟨Z2560,(R Z5839 u117 117),Z2560,Z2560⟩,⟨Z3649,Z6909,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z163,Z3876,(R Z7132 u28 28),Z163⟩,⟨Z1049,(R Z4749 u76 76),Z1049,Z1049⟩,⟨(R u7 Z1993 7),Z5488,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6236,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4111 u120 120),Z7338,(R u71 Z370 71)⟩,⟨Z1235,(R (R Z4891 u76 76) u120 120),Z1235,Z1235⟩,⟨(R Z2187 u122 122),Z5592,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 Z3198 126),(R Z6652 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4397 u93 93),(R (R Z7645 u28 28) u99 99),(R Z646 u93 93)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5016,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u63 Z2411 63),Z5715,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3458,(R (R Z6829 u28 28) u68 68),Z3458,Z3458⟩⟩,⟨⟨Z787,Z4562,Z787,Z787⟩,⟨(R (R Z1844 u44 44) u52 52),Z5271,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2630,(R Z5874 u68 68),Z2630,Z2630⟩,⟨Z3696,(R Z6939 u99 99),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3762,(R Z6996 u28 28),(R u1 Z17 1)⟩,⟨(R u82 (R u65 Z843 65) 82),Z4654,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R Z1921 u117 117),(R Z5304 u120 120),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2716 u84 84),(R (R Z5992 u28 28) u68 68),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z291,(R Z3984 u76 76),Z7194,Z291⟩,⟨Z1112,(R (R Z4813 u76 76) u93 93),Z1112,Z1112⟩,⟨Z2047,(R (R Z5517 u93 93) u117 117),Z2047,Z2047⟩,⟨(R u121 Z2954 121),Z6332,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z447,(R Z4239 u117 117),(R Z7421 u52 52),Z447⟩,⟨(R Z1365 u28 28),Z4953,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2304,Z5626,Z2304,Z2304⟩,⟨Z3326,(R (R Z6729 u52 52) u68 68),Z3326,Z3326⟩⟩,⟨⟨Z680,Z4443,(R Z7730 u52 52),Z680⟩,⟨(R u65 Z1703 65),(R Z5054 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u108 Z2485 108),(R Z5764 u117 117),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3531,(R (R Z6864 u68 68) u99 99),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,Z7045,(R u65 Z33 65)⟩,⟨Z917,(R Z4684 u120 120),Z917,Z917⟩,⟨Z1951,Z5432,Z1951,Z1951⟩,⟨(R u62 Z2780 62),(R Z6076 u99 99),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4030 u76 76),Z7247,(R u71 Z321 71)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R (R Z4835 u76 76) u120 120),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2083,(R Z5543 u93 93),Z2083,Z2083⟩,⟨(R u57 Z3020 57),(R Z6468 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z496,Z4330,(R (R Z7472 u52 52) u99 99),Z496⟩,⟨(R u90 Z1433 90),(R (R Z4976 u93 93) u120 120),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2345,Z5653,Z2345,Z2345⟩,⟨Z3384,(R (R Z6754 u28 28) u68 68),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z714 7),Z4482,(R (R Z7761 u28 28) u52 52),(R u7 Z714 7)⟩,⟨Z1743,(R Z5228 u93 93),Z1743,Z1743⟩,⟨(R u57 Z2515 57),Z5817,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3618,Z6890,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3858,Z7079,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z968 u84 84),(R Z4723 u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1972,(R Z5460 u117 117),Z1972,Z1972⟩,⟨Z2829,Z6168,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z338 7),Z4080,(R Z7292 u52 52),(R u7 Z338 7)⟩,⟨(R u20 Z1199 20),(R (R Z4865 u76 76) u120 120),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R Z2157 u44 44),(R Z5570 u93 93),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u108 Z3107 108),(R Z6549 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z599,Z4364,(R (R Z7595 u28 28) u52 52),Z599⟩,⟨(R u63 (R u31 Z1557 31) 63),Z5000,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R u126 Z2384 126),(R Z5698 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3434,(R Z6790 u68 68),Z3434,Z3434⟩⟩,⟨⟨Z765,Z4524,(R (R Z7832 u52 52) u99 99),Z765⟩,⟨(R Z1787 u43 43),Z5253,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z5844 u120 120),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3656,Z6919,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3880,Z7147,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4772 u76 76),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2007 71),Z5492,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6252,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4194,(R Z7343 u28 28),(R u1 Z398 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z4899 u76 76) u117 117),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5596,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6680,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4405 u93 93) u117 117),(R Z7651 u28 28),(R Z651 u93 93)⟩,⟨Z1652,Z5029,Z1652,Z1652⟩,⟨(R u107 Z2432 107),(R Z5729 u120 120),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3472,(R Z6836 u68 68),Z3472,Z3472⟩⟩,⟨⟨Z799,Z4570,Z799,Z799⟩,⟨(R u108 Z1861 108),Z5275,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2640,Z5902,Z2640,Z2640⟩,⟨Z3713,(R Z6961 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R Z7017 u99 99),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R Z4659 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,(R Z5310 u120 120),Z1925,Z1925⟩,⟨Z2725,(R Z6008 u68 68),Z2725,Z2725⟩⟩,⟨⟨Z295,(R (R Z3993 u76 76) u93 93),(R Z7217 u28 28),Z295⟩,⟨(R u82 Z1121 82),(R (R Z4818 u76 76) u93 93),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2053,(R Z5524 u93 93),Z2053,Z2053⟩,⟨(R u121 Z2958 121),Z6408,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z462,(R Z4244 u120 120),Z7439,Z462⟩,⟨Z1376,Z4959,Z1376,Z1376⟩,⟨(R Z2316 u61 61),Z5632,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3351,(R Z6735 u68 68),Z3351,Z3351⟩⟩,⟨⟨Z691,Z4451,(R Z7743 u28 28),Z691⟩,⟨Z1713,Z5212,Z1713,Z1713⟩,⟨Z2489,Z5769,Z2489,Z2489⟩,⟨Z3572,(R Z6871 u68 68),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R Z7051 u52 52),(R u1 Z37 1)⟩,⟨(R u20 Z922 20),(R Z4696 u117 117),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1955,Z5437,Z1955,Z1955⟩,⟨(R u62 Z2787 62),Z6100,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4038 u76 76) u120 120),(R (R Z7255 u28 28) u52 52),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R Z4842 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5548 u93 93) u120 120),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3033 57),(R Z6488 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z518 u43 43),Z4342,(R Z7488 u52 52),(R Z518 u43 43)⟩,⟨Z1455,Z4981,Z1455,Z1455⟩,⟨(R u62 Z2354 62),Z5661,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3390,(R Z6761 u68 68),Z3390,Z3390⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4490,(R (R Z7801 u52 52) u99 99),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1750,(R (R Z5232 u93 93) u120 120),Z1750,Z1750⟩,⟨(R u57 Z2522 57),(R Z5824 u117 117),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3633,Z6895,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3862,(R Z7100 u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R u20 (R Z994 u18 18) 20) u28 28) u52 52),(R Z4739 u76 76),(R (R (R u20 (R Z994 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z994 u18 18) 20) u28 28) u52 52)⟩,⟨Z1976,(R Z5469 u117 117),Z1976,Z1976⟩,⟨(R u63 Z2834 63),Z6188,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u7 Z342 7),Z4094,Z7299,(R u7 Z342 7)⟩,⟨Z1206,(R (R Z4880 u76 76) u120 120),Z1206,Z1206⟩,⟨(R Z2162 u44 44),(R (R Z5577 u93 93) u117 117),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3119 u122 122),(R Z6568 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z615,(R Z4379 u93 93),Z7609,Z615⟩,⟨(R u63 (R u31 Z1569 31) 63),Z5006,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R u126 Z2391 126),(R Z5703 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3443,(R Z6810 u68 68),Z3443,Z3443⟩⟩,⟨⟨Z775,Z4534,Z775,Z775⟩,⟨(R Z1791 u43 43),Z5260,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u82 Z2596 82),(R Z5853 u117 117),(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3670,(R Z6925 u99 99),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3885,(R Z7155 u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1084,(R Z4779 u76 76),Z1084,Z1084⟩,⟨(R u71 Z2019 71),(R Z5500 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2899 u52 52) u64 64),Z6272,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4200 u93 93),(R Z7356 u28 28),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),Z4924,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5602,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6708,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z657,(R (R Z4411 u93 93) u120 120),(R Z7689 u28 28),Z657⟩,⟨(R (R Z1656 u94 94) u95 95),Z5034,(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R Z2451 u127 127),(R Z5734 u117 117),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3503,(R (R (R Z6841 u28 28) u68 68) u99 99),Z3503,Z3503⟩⟩,⟨⟨(R Z806 u76 76),(R Z4578 u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1879,(R Z5288 u117 117),Z1879,Z1879⟩,⟨Z2648,Z5942,Z2648,Z2648⟩,⟨Z3737,(R Z6972 u28 28),Z3737,Z3737⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40410 ok40410)
