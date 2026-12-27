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
private def s21955 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 774704905331245084) (lf 90117) (lf 90117)) (node (lf 3288719403) (lf 105560633327680) (lf 3288719403) (lf 3288719403)) (node (lf 6241820701) (lf 8781415867995595816972) (lf 6241820701) (lf 6241820701)) (lf 3244369)) (node (node (lf 7526974222789667537028) (lf 8264961094718503436332) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4362575917) (lf 9150593986731289870426) (lf 4362575917) (lf 4362575917)) (node (lf 16040911075) (lf 765696605356900378) (lf 16040911075) (lf 16040911075)) (lf 3408255)) (node (node (lf 1269787) (lf 981884780365168694) (lf 1269787) (lf 1269787)) (node (lf 1477224663142137864) (lf 138000118136854) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 811059) (lf 7114014731)) (node (node (lf 123708011454609) (lf 109958679560250) (lf 123708011454609) (lf 123708011454609)) (node (lf 16040714443) (lf 882782497342062600) (lf 16040714443) (lf 16040714443)) (lf 3178773) (lf 94565113888792))) (node (node (node (lf 1335435) (lf 85769020981276) (lf 1335435) (lf 1335435)) (node (lf 4362477615) (lf 1026930673720262728) (lf 4362477615) (lf 4362477615)) (node (lf 6376087631) (lf 792714901499068436) (lf 6376087631) (lf 6376087631)) (lf 3473761)) (node (node (lf 1695919) (lf 7379562415175108132908) (lf 1695919) (lf 1695919)) (node (lf 141300197695649) (lf 1117015860944175200) (lf 141300197695649) (lf 141300197695649)) (node (lf 61030076604459) (lf 1044949473497317408) (lf 61030076604459) (lf 61030076604459)) (lf 85771235573788)) (node (node (lf 18143888236565) (lf 9150449851752004452406) (lf 18143888236565) (lf 18143888236565)) (node (lf 99740291233317385788735498) (lf 137999044821018) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 206716307161204) (lf 954875280517398604)) (node (node (lf 15235080355) (lf 119853881704506) (lf 15235080355) (lf 15235080355)) (node (lf 101553901350691461298454544) (lf 936836688792256520) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3293467) (lf 123151745237016))) (node (node (node (lf 13221666949) (lf 8265060165114212745244) (lf 13221666949) (lf 13221666949)) (node (lf 3959840803) (lf 9150566957436944203852) (lf 3959840803) (lf 3959840803)) (node (lf 1153045214430625952) (lf 127555698065428) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3441003)) (node (node (lf 11879587985) (lf 918828889097732140) (lf 11879587985) (lf 11879587985)) (node (lf 42336097181763) (lf 137999446966280) (lf 42336097181763) (lf 42336097181763)) (node (lf 7315497005) (lf 1071957877793341482) (lf 7315497005) (lf 7315497005)) (lf 954857688331354156)) (node (node (lf 86322065875085) (lf 8265123229802647207990) (lf 86322065875085) (lf 86322065875085)) (node (lf 100344827939107644646129676) (lf 137999850127398) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1941725) (lf 123152416636939)) (node (node (lf 126456052433063) (lf 136347495825466) (lf 126456052433063) (lf 126456052433063)) (node (lf 121510330671253) (lf 127556905418760) (lf 121510330671253) (lf 121510330671253)) (lf 3195179) (lf 1035937872303685656))) (node (node (node (lf 1155211) (lf 9150566931048665137180) (lf 1155211) (lf 1155211)) (node (lf 101167352135846) (lf 8412724220483030745172) (lf 101167352135846) (lf 101167352135846)) (node (lf 1603345246266892356) (lf 909820588183601174) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3424633)) (node (node (lf 10537312403) (lf 8412724198492798189612) (lf 10537312403) (lf 10537312403)) (node (lf 125907840311429) (lf 1130514566540247052) (lf 125907840311429) (lf 125907840311429)) (lf 7449927759) (lf 1008906381418037302)) (node (node (lf 253975) (lf 1116992771199991862) (lf 253975) (lf 253975)) (node (lf 8117504253868195217548) (lf 1130534360165761072) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3211529) (lf 819740897712504856)) (node (node (lf 26941055131661) (lf 954868681635692608) (lf 26941055131661) (lf 26941055131661)) (node (lf 12765570287955625001034) (lf 6272586616372495335436) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3506497) (lf 125351439925272)))) (node (node (node (node (lf 155659) (lf 7822239228152575868956) (lf 155659) (lf 155659)) (node (lf 385067) (lf 8486421118188385828936) (lf 385067) (lf 385067)) (node (lf 14832853197) (lf 882806691430170636) (lf 14832853197) (lf 14832853197)) (lf 3490133)) (node (node (lf 385041) (lf 819749697698054188) (lf 385041) (lf 385041)) (node (lf 4362559535) (lf 1035947768177016922) (lf 4362559535) (lf 4362559535)) (node (lf 136904835916005) (lf 936849887898239002) (lf 136904835916005) (lf 136904835916005)) (lf 85771235328024)) (node (node (lf 85231410240267290920763402) (lf 100062672142390) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15638077641) (lf 138002668584982) (lf 15638077641) (lf 15638077641)) (lf 1859763) (lf 136347495383047)) (node (node (lf 1008911880453079184) (lf 1026932871938015290) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 62127843434569) (lf 720657306387382280) (lf 62127843434569) (lf 62127843434569)) (lf 3162391) (lf 900819985864507416))) (node (node (node (lf 1597603) (lf 7527136358968959959068) (lf 1597603) (lf 1597603)) (node (lf 7583703085) (lf 1117002666804641864) (lf 7583703085) (lf 7583703085)) (node (lf 53332689952801) (lf 6125012668180596998164) (lf 53332689952801) (lf 53332689952801)) (lf 3375461)) (node (node (lf 2214731789) (lf 8265006130714777223212) (lf 2214731789) (lf 2214731789)) (node (lf 140750441873568) (lf 1117018059967430756) (lf 140750441873568) (lf 140750441873568)) (node (lf 13355938164705535279146) (lf 882806693175001126) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 1008892087766876188)) (node (node (lf 33537319477269) (lf 900819988549009462) (lf 33537319477269) (lf 33537319477269)) (node (lf 927853687049044106) (lf 1130496975696117792) (lf 927853687049044106) (lf 927853687049044106)) (lf 16712016057) (lf 112159515033676)) (node (node (lf 1876131) (lf 1035951066443415610) (lf 1876131) (lf 1876131)) (node (lf 941365585509941392) (lf 101166881308680) (lf 941365585509941392) (lf 941365585509941392)) (lf 3490077) (lf 7516667928))) (node (node (node (lf 319495) (lf 9150503880653881835548) (lf 319495) (lf 319495)) (node (lf 1466515) (lf 1008918474234003532) (lf 1466515) (lf 1466515)) (node (lf 6778806307) (lf 1044942875622146068) (lf 6778806307) (lf 6778806307)) (lf 3285391)) (node (node (lf 1543675923) (lf 8265096202707324796972) (lf 1543675923) (lf 1543675923)) (node (lf 55531042086981) (lf 16845832200) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307430383788) (lf 1071984266475061296) (lf 130307430383788) (lf 130307430383788)) (lf 94567328989228)) (node (node (lf 720662262378037388) (lf 9150566945342316298294) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 114912724082829) (lf 1130500274902138922) (lf 114912724082829) (lf 114912724082829)) (lf 909407) (lf 125353654567012)) (node (node (lf 19864616968) (lf 7822338327135587500096) (lf 19864616968) (lf 19864616968)) (node (lf 2040021) (lf 666609712141336588) (lf 2040021) (lf 2040021)) (lf 3391789) (lf 1008918473160097816))) (node (node (node (lf 1155085) (lf 1008892085954936860) (lf 1155085) (lf 1155085)) (node (lf 136902151184567) (lf 9150593983432754987092) (lf 136902151184567) (lf 136902151184567)) (node (lf 15906709733) (lf 127556502716438) (lf 15906709733) (lf 15906709733)) (lf 3539321)) (node (node (lf 14295474325) (lf 9150593961442522431532) (lf 14295474325) (lf 14295474325)) (node (lf 8412670170696942895236) (lf 137998641578004) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040706222) (lf 100064887177270)) (node (node (lf 1318945) (lf 981890277923356730) (lf 1318945) (lf 1318945)) (node (lf 8707854109071898083468) (lf 130854232694894) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3178765) (lf 981870486713761816)) (node (node (lf 90673421238059478307651596) (lf 981890278997311552) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 137453719216282) (lf 6125039685380314759180) (lf 137453719216282) (lf 137453719216282)) (lf 3260741) (lf 136347495776280)))) (node (node (node (node (lf 548883) (lf 819740901605031964) (lf 548883) (lf 548883)) (node (lf 11879702695) (lf 8265096218100487585864) (lf 11879702695) (lf 11879702695)) (node (lf 15101304989) (lf 1044942875085275148) (lf 15101304989) (lf 15101304989)) (lf 3440987)) (node (node (lf 1302673) (lf 954857684640153644) (lf 1302673) (lf 1302673)) (node (lf 483359) (lf 1117012562409291866) (lf 483359) (lf 483359)) (node (lf 136355080093924) (lf 1044926383752790048) (lf 136355080093924) (lf 136355080093924)) (lf 3892510727)) (node (node (lf 120407194837147) (lf 7527136373262611120182) (lf 120407194837147) (lf 120407194837147)) (node (lf 1663051) (lf 1130491477735243802) (lf 1663051) (lf 1663051)) (lf 958549) (lf 1008911876090232843)) (node (node (lf 3422904355) (lf 981901273039798330) (lf 3422904355) (lf 3422904355)) (node (lf 62128917192781) (lf 96760244649992) (lf 62128917192781) (lf 62128917192781)) (lf 3326231) (lf 100062672109592))) (node (node (node (lf 4630585349) (lf 8486367050803601473564) (lf 4630585349) (lf 4630585349)) (node (lf 106114751783085) (lf 8486457149184428113996) (lf 106114751783085) (lf 106114751783085)) (node (lf 1585320401323032608) (lf 6493974571253223391252) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3506533)) (node (node (lf 3288473609) (lf 864785693971841068) (lf 3288473609) (lf 3288473609)) (node (lf 5033730115) (lf 136347495825514) (lf 5033730115) (lf 5033730115)) (node (lf 7315742821) (lf 127555698212902) (lf 7315742821) (lf 7315742821)) (lf 1116978477548142603)) (node (node (lf 51129237020685) (lf 8412634131997808754742) (lf 51129237020685) (lf 51129237020685)) (node (lf 44535388921925) (lf 1130514567882424352) (lf 44535388921925) (lf 44535388921925)) (lf 892989) (lf 1008922874092453972)) (node (node (lf 1876101) (lf 125351439925306) (lf 1876101) (lf 1876101)) (node (lf 6107603027) (lf 111063023042568) (lf 6107603027) (lf 6107603027)) (lf 3244321) (lf 1008911876090232856))) (node (node (node (lf 4899086345) (lf 8486457122796149047324) (lf 4899086345) (lf 4899086345)) (node (lf 12416606357) (lf 112157703094348) (lf 12416606357) (lf 12416606357)) (node (lf 15369789635) (lf 720660604922314774) (lf 15369789635) (lf 15369789635)) (lf 3482023)) (node (node (lf 12013707411) (lf 954857686519414828) (lf 12013707411) (lf 12013707411)) (node (lf 112713432342723) (lf 16846225416) (lf 112713432342723) (lf 112713432342723)) (node (lf 62129856929871) (lf 127556503666756) (lf 62129856929871) (lf 62129856929871)) (lf 1116987274916986924)) (node (node (lf 1302559) (lf 1008906379606097974) (lf 1302559) (lf 1302559)) (node (lf 121509793849485) (lf 138000118562858) (lf 121509793849485) (lf 121509793849485)) (lf 17248821441) (lf 126453166194790)) (node (node (lf 90068884532267570048622602) (lf 918839884214009920) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15101239497) (lf 7231790286609372577804) (lf 15101239497) (lf 15101239497)) (lf 3522875) (lf 116555346771992))) (node (node (node (lf 80999653353768227677749252) (lf 85769424027676) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4094124059) (lf 1035944469642133588) (lf 4094124059) (lf 4094124059)) (node (lf 1892455) (lf 6125039693076896153626) (lf 1892455) (lf 1892455)) (lf 3391869)) (node (node (lf 10256524826167014998022) (lf 1035922479812231212) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1695939) (lf 1130496974890811412) (lf 1695939) (lf 1695939)) (lf 1657386792662171728) (lf 112155286781963)) (node (node (lf 53330676293657) (lf 105560230330426) (lf 53330676293657) (lf 53330676293657)) (node (lf 7449747535) (lf 1130534361910591562) (lf 7449747535) (lf 7449747535)) (lf 3293453) (lf 85769423388696)) (node (node (lf 97318390292621) (lf 8486511185782886891584) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510321755) (lf 828753600296828940) (lf 6510321755) (lf 6510321755)) (lf 3162443) (lf 7379472334386467536924)))) (node (node (node (node (lf 1204357) (lf 981870486714007580) (lf 1204357) (lf 1204357)) (node (lf 16040452263) (lf 8412724213885960978504) (lf 16040452263) (lf 16040452263)) (node (lf 8265136760400524181660) (lf 693635708220522516) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3318163)) (node (node (lf 1433739) (lf 1035922479140782124) (lf 1433739) (lf 1433739)) (node (lf 4362477601) (lf 1035951066711900256) (lf 4362477601) (lf 4362477601)) (node (lf 136355080077512) (lf 936849888300892192) (lf 136355080077512) (lf 136355080077512)) (lf 136347495104523)) (node (node (lf 981871590655615114) (lf 8412580088802280210486) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 58829979607107) (lf 1130500273828397082) (lf 58829979607107) (lf 58829979607107)) (lf 974951) (lf 105562445267008)) (node (node (lf 1466531) (lf 116555749425210) (lf 1466531) (lf 1466531)) (node (lf 62127843385361) (lf 765696601867108360) (lf 62127843385361) (lf 62127843385361)) (lf 3162395) (lf 109955995090968))) (node (node (node (lf 10000375941) (lf 8265042150715703230492) (lf 10000375941) (lf 10000375941)) (node (lf 97318457409680) (lf 8265123241897275113548) (lf 97318457409680) (lf 97318457409680)) (node (lf 17248821457) (lf 1044926382947483668) (lf 17248821457) (lf 17248821457)) (lf 3424615)) (node (node (lf 5436219409) (lf 7822338316140471222316) (lf 5436219409) (lf 5436219409)) (node (lf 1663171) (lf 137998104625160) (lf 1663171) (lf 1663171)) (node (lf 7584194637) (lf 1044931881982099498) (lf 7584194637) (lf 7584194637)) (lf 94567328596012)) (node (node (lf 85837127663781805736230924) (lf 8412670160794827784246) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 51132727140421) (lf 1130496976098770982) (lf 51132727140421) (lf 51132727140421)) (lf 2056429) (lf 119856096428122)) (node (node (lf 88859811120685952352403462) (lf 126451354222650) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12544308438262509879316) (lf 909834881834975240) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3309863) (lf 1116998268757737496))) (node (node (node (lf 106507) (lf 8265123215508996046876) (lf 106507) (lf 106507)) (node (lf 1499191) (lf 8412697198885266473044) (lf 1499191) (lf 1499191)) (node (lf 1035953273856082082) (lf 792721498568917014) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3391859)) (node (node (lf 46731190542357) (lf 8486484153190006341676) (lf 46731190542357) (lf 46731190542357)) (node (lf 125908377182403) (lf 1130494775330652172) (lf 125908377182403) (lf 125908377182403)) (node (lf 7584210991) (lf 114361558089808) (lf 7584210991) (lf 7584210991)) (lf 900819990360948790)) (node (node (lf 6375612447) (lf 9150611981338590085174) (lf 6375612447) (lf 6375612447)) (node (lf 114912724033677) (lf 936845487368699952) (lf 114912724033677) (lf 114912724033677)) (lf 3252619) (lf 136347495776267)) (node (node (lf 94569476931722) (lf 8265096213702441074752) (lf 94569476931722) (lf 94569476931722)) (node (lf 52233044189259) (lf 720652908340887564) (lf 52233044189259) (lf 52233044189259)) (lf 3350935) (lf 123152416636952))) (node (node (node (lf 112710479093893) (lf 7084369473998944649260) (lf 112710479093893) (lf 112710479093893)) (node (lf 11584825526706189451290) (lf 1117009263874408532) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 128108608643239) (lf 828753601236353050) (lf 128108608643239) (lf 128108608643239)) (lf 3506557)) (node (node (lf 13745439023113) (lf 1116987273641852972) (lf 13745439023113) (lf 13745439023113)) (node (lf 1646665) (lf 1130534358286712852) (lf 1646665) (lf 1646665)) (lf 958563) (lf 119856096297018)) (node (node (lf 106113677910173) (lf 981894675969933370) (lf 106113677910173) (lf 106113677910173)) (node (lf 14027448523) (lf 138004682096734) (lf 14027448523) (lf 14027448523)) (lf 3244303) (lf 900814488306286616)) (node (node (lf 15906250925) (lf 1026926275271098432) (lf 15906250925) (lf 15906250925)) (node (lf 6510321749) (lf 828755799320117260) (lf 6510321749) (lf 6510321749)) (lf 3391821) (lf 8264916049926136627228))))) (node (node (node (node (node (lf 155653) (lf 9150359765465805717532) (lf 155653) (lf 155653)) (node (lf 401455) (lf 1116998268758081600) (lf 401455) (lf 401455)) (node (lf 6241755165) (lf 828759097855049740) (lf 6241755165) (lf 6241755165)) (lf 3342673)) (node (node (lf 7527046280383705464964) (lf 8412535047308448284716) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362575901) (lf 1026940568922259546) (lf 4362575901) (lf 4362575901)) (node (lf 15504007335) (lf 1044928582373425178) (lf 15504007335) (lf 15504007335)) (lf 3473791)) (node (node (lf 50029859676187) (lf 1008906378532044854) (lf 50029859676187) (lf 50029859676187)) (node (lf 1646789) (lf 138000520839190) (lf 1646789) (lf 1646789)) (lf 13651122103079349665842) (lf 9329000506)) (node (node (lf 864779649745649808) (lf 1117002666804314170) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1958095) (lf 909804095508938760) (lf 1958095) (lf 1958095)) (lf 3195157) (lf 94565516541976))) (node (node (node (lf 1597579) (lf 85769423634460) (lf 1597579) (lf 1597579)) (node (lf 7583703087) (lf 9150611991234194735176) (lf 7583703087) (lf 7583703087)) (node (lf 12913153249393756454942) (lf 936830091722407956) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3490145)) (node (node (lf 927837191354318986) (lf 7527136367765052981292) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 141300197630113) (lf 1035953265735155812) (lf 141300197630113) (lf 141300197630113)) (node (lf 58830516477995) (lf 828755801064947750) (lf 58830516477995) (lf 58830516477995)) (lf 864776894657298443)) (node (node (lf 18143888236557) (lf 7527172402059630149686) (lf 18143888236557) (lf 18143888236557)) (node (lf 120410416455883) (lf 138004279803930) (lf 120410416455883) (lf 120410416455883)) (lf 206716307161204) (lf 981896878281670732)) (node (node (lf 12013887651) (lf 119854284357690) (lf 12013887651) (lf 12013887651)) (node (lf 123709085556937) (lf 127554086502408) (lf 123709085556937) (lf 123709085556937)) (lf 3391773) (lf 125351036928024))) (node (node (node (lf 1613957) (lf 8412634117704157593628) (lf 1613957) (lf 1613957)) (node (lf 3959840787) (lf 8412724216084984234060) (lf 3959840787) (lf 3959840787)) (node (lf 1859683) (lf 1071957876316946452) (lf 1859683) (lf 1859683)) (lf 3457387)) (node (node (lf 14027071633) (lf 918828889500385324) (lf 14027071633) (lf 14027071633)) (node (lf 46734412161093) (lf 137999849668616) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676941) (lf 936849889374634032) (lf 15906676941) (lf 15906676941)) (lf 981879286095626284)) (node (node (lf 88521223348365) (lf 8412697182392592056374) (lf 88521223348365) (lf 88521223348365)) (node (lf 114912724082885) (lf 138004279902246) (lf 114912724082885) (lf 114912724082885)) (lf 140754267504860) (lf 123154631311456)) (node (node (lf 3288653833) (lf 8412616123096857378880) (lf 3288653833) (lf 3288653833)) (node (lf 120960574849172) (lf 127557308121096) (lf 120960574849172) (lf 120960574849172)) (lf 3244331) (lf 109958276907032))) (node (node (node (lf 1269899) (lf 8412724189696705167388) (lf 1269899) (lf 1269899)) (node (lf 12282380454) (lf 8486511196778003169364) (lf 12282380454) (lf 12282380454)) (node (lf 15638241507) (lf 107764488110102) (lf 15638241507) (lf 15638241507)) (lf 3449251)) (node (node (lf 14295408787) (lf 8486511174787770613804) (lf 14295408787) (lf 14295408787)) (node (lf 8412670172896167502018) (lf 1130517865075179532) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040902862) (lf 1026920779927552054)) (node (node (lf 6375596055) (lf 900825483422728250) (lf 6375596055) (lf 6375596055)) (node (lf 8707800064226900869260) (lf 114361558278224) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3227913) (lf 900805692213133336)) (node (node (lf 33538124898317) (lf 9150539929242110165056) (lf 33538124898317) (lf 33538124898317)) (node (lf 12765570287955625000986) (lf 7453178237092054122508) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3522881) (lf 125351842578456)))) (node (node (node (node (lf 286731) (lf 8043600157037493141532) (lf 286731) (lf 286731)) (node (lf 385063) (lf 918844282260521032) (lf 385063) (lf 385063)) (node (lf 14832853149) (lf 909828289194442764) (lf 14832853149) (lf 14832853149)) (lf 3539285)) (node (node (lf 647179) (lf 9150404810258172526636) (lf 647179) (lf 647179)) (node (lf 532539) (lf 1035947768579670106) (lf 532539) (lf 532539)) (node (lf 128108608659657) (lf 127555698114586) (lf 128108608659657) (lf 128108608659657)) (lf 94567328481304)) (node (node (lf 85232590831888008332066826) (lf 100063074795574) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1908937) (lf 16845094934) (lf 1908937) (lf 1908937)) (lf 16779067570) (lf 136347495383051)) (node (node (lf 1008911880453062800) (lf 112157300195386) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 62128917192783) (lf 792714901499052040) (lf 62128917192783) (lf 62128917192783)) (lf 3211543) (lf 954863182198259736))) (node (node (node (lf 873787397950750852) (lf 8043645193033766928412) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 62126769446957) (lf 8043735291414593568844) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332555735073) (lf 6272586620770541846548) (lf 53332555735073) (lf 53332555735073)) (lf 3391845)) (node (node (lf 3288473613) (lf 8412580083304722071596) (lf 3288473613) (lf 3288473613)) (node (lf 140750441808032) (lf 126451354255462) (lf 140750441808032) (lf 140750441808032)) (node (lf 13355929156955920744490) (lf 909828290939273254) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 1026906486276390940)) (node (node (lf 51129505521685) (lf 9150485880549023481910) (lf 51129505521685) (lf 51129505521685)) (node (lf 981897982156300426) (lf 1130500274231050272) (lf 981897982156300426) (lf 981897982156300426)) (lf 140754200363192) (lf 1117004865827602443)) (node (node (lf 1417349) (lf 123152416636986) (lf 1417349) (lf 1417349)) (node (lf 1008921229322190992) (lf 127555160375304) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3522845) (lf 136347495383064))) (node (node (node (lf 4899020805) (lf 8043735265026314502172) (lf 4899020805) (lf 4899020805)) (node (lf 12282388643) (lf 9150593979034708475980) (lf 12282388643) (lf 12282388643)) (node (lf 7181492323) (lf 7674755343157132083220) (lf 7181492323) (lf 7181492323)) (lf 3408241)) (node (node (lf 1812111379) (lf 8412670155297269645356) (lf 1812111379) (lf 1812111379)) (node (lf 97926090784102505085681668) (lf 138002265882632) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1957999) (lf 909834889216999492) (lf 1957999) (lf 1957999)) (lf 94565516541963)) (node (node (lf 990879889489084556) (lf 8412724203990356328502) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 121509793849541) (lf 138001058709546) (lf 121509793849541) (lf 121509793849541)) (lf 210014640652382) (lf 125351842578443)) (node (node (lf 1400875) (lf 8043699256020504772672) (lf 1400875) (lf 1400875)) (node (lf 1843401) (lf 5682263784414951669772) (lf 1843401) (lf 1843401)) (lf 3457325) (lf 112157300195352))) (node (node (node (lf 24740957921293) (lf 9150593952646429409308) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711688377) (lf 1026937270387376212) (lf 16711688377) (lf 16711688377)) (node (lf 15638241477) (lf 127556905418774) (lf 15638241477) (lf 15638241477)) (lf 3187075)) (node (node (lf 14295408773) (lf 1026915280154820652) (lf 14295408773) (lf 14295408773)) (node (lf 8412670172896167501956) (lf 1130488178797658132) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 131407076245678) (lf 1116992771199516683)) (node (node (lf 35736342732825) (lf 1008911876090232890) (lf 35736342732825) (lf 35736342732825)) (node (lf 1695823) (lf 138004682702958) (lf 1695823) (lf 1695823)) (lf 3195149) (lf 1008892084880637976)) (node (node (lf 11068532865973856059404) (lf 981890279399964736) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1126020867820175514) (lf 6272613637970259607564) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3408201) (lf 6715389547731715719196)))) (node (node (node (node (lf 548899) (lf 9150404801462079504412) (lf 548899) (lf 548899)) (node (lf 16040468655) (lf 954873079279550536) (lf 16040468655) (lf 16040468655)) (node (lf 14832804045) (lf 909804096851623948) (lf 14832804045) (lf 14832804045)) (lf 3473755)) (node (node (lf 1433745) (lf 981879282807029804) (lf 1433745) (lf 1433745)) (node (lf 11732417493144888000542) (lf 1026943867457142880) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 128108541542600) (lf 6494019613846566944800) (lf 128108541542600) (lf 128108541542600)) (lf 3892510731)) (node (node (lf 120407060603027) (lf 7822284278442500816950) (lf 120407060603027) (lf 120407060603027)) (node (lf 50032947060803) (lf 1130494776270176282) (lf 50032947060803) (lf 50032947060803)) (lf 991351) (lf 1026926274868150279)) (node (node (lf 6644129827) (lf 1008922871206674490) (lf 6644129827) (lf 6644129827)) (node (lf 62127843418129) (lf 12348211208) (lf 62127843418129) (lf 62127843418129)) (lf 3424537) (lf 100063074762776))) (node (node (node (lf 1409392645) (lf 864776897476165660) (lf 1409392645) (lf 1409392645)) (node (lf 106114751766673) (lf 954875278302806092) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101305041) (lf 1044923084412551188) (lf 15101305041) (lf 15101305041)) (lf 3539301)) (node (node (lf 5435957257) (lf 9150449846254446313516) (lf 5435957257) (lf 5435957257)) (node (lf 1614019) (lf 16845283336) (lf 1614019) (lf 1614019)) (node (lf 7315742797) (lf 1071957877524906022) (lf 7315742797) (lf 7315742797)) (lf 819749699509993516)) (node (node (lf 85837127663781805736280084) (lf 918834386655871030) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 44535388921869) (lf 1130517866417356832) (lf 44535388921869) (lf 44535388921869)) (lf 761917) (lf 116557561544788)) (node (node (lf 125355869618308) (lf 125351842578490) (lf 125355869618308) (lf 125355869618308)) (node (lf 1744981) (lf 114361557975048) (lf 1744981) (lf 1744981)) (lf 3277089) (lf 1026926274868150296))) (node (node (node (lf 4899151881) (lf 954848890023739420) (lf 4899151881) (lf 4899151881)) (node (lf 1466517) (lf 1117004865827848268) (lf 1466517) (lf 1466517)) (node (lf 15369789603) (lf 765696601867108374) (lf 15369789603) (lf 15369789603)) (lf 3506545)) (node (node (lf 12013756563) (lf 9150539918246993887276) (lf 12013756563) (lf 12013756563)) (node (lf 125907571876035) (lf 138004682096648) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129856929839) (lf 1071964475802632260) (lf 62129856929839) (lf 62129856929839)) (lf 100059450884107)) (node (node (lf 2214846491) (lf 9150593966940080570422) (lf 2214846491) (lf 2214846491)) (node (lf 130305886871693) (lf 138004279935018) (lf 130305886871693) (lf 130305886871693)) (lf 141303889002688) (lf 126453166243942)) (node (node (lf 90068884532267569981440010) (lf 918839884616663104) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16711852233) (lf 7453151215494289850380) (lf 16711852233) (lf 16711852233)) (lf 3244351) (lf 116555749425176))) (node (node (node (lf 81000833945388945089052676) (lf 1116978477548781596) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33539064422427) (lf 1035944470044786772) (lf 33539064422427) (lf 33539064422427)) (node (lf 1612353545167495266) (lf 6272613645666841002010) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3416479)) (node (node (lf 10256632915856673923078) (lf 9150620983040286703660) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1892547) (lf 1130500273425743892) (lf 1892547) (lf 1892547)) (lf 1657386792662171696) (lf 112159514787898)) (node (node (lf 87045020344130017658339344) (lf 105560632983610) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 6375989323) (lf 138002668699728) (lf 6375989323) (lf 6375989323)) (lf 3326221) (lf 1116978477548142616)) (node (node (lf 130304007577771) (lf 1008911876761583680) (lf 130304007577771) (lf 130304007577771)) (node (lf 6241869909) (lf 7453232280287582666764) (lf 6241869909) (lf 6241869909)) (lf 3195211) (lf 7527046286976412385308)))) (node (node (node (node (lf 1335429) (lf 1008892084880883740) (lf 1335429) (lf 1335429)) (node (lf 1071953480082866342) (lf 1008916274808094792) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 6510338139) (lf 720657306387398676) (lf 6510338139) (lf 6510338139)) (lf 3342687)) (node (node (lf 1695883) (lf 94565114003500) (lf 1695883) (lf 1695883)) (node (lf 1441187618913386528) (lf 1035951067114553440) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 59930565173323) (lf 127555698163744) (lf 59930565173323) (lf 59930565173323)) (lf 774704907143184412)) (node (node (lf 981870491076804746) (lf 8486367065097252634678) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 99739700883462732043010058) (lf 138001058578458) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 974903) (lf 105560632983563)) (node (node (lf 1859747) (lf 1117009263874179130) (lf 1859747) (lf 1859747)) (node (lf 101553310987325458780586000) (lf 101165404733448) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3195163) (lf 112155286781976))) (node (node (node (lf 1155205) (lf 900805694495195164) (lf 1155205) (lf 1155205)) (node (lf 105564995960976) (lf 8412697194487219961932) (lf 105564995960976) (lf 105564995960976)) (node (lf 15101206689) (lf 6494019607249497178132) (lf 15101206689) (lf 15101206689)) (lf 3457383)) (node (node (lf 10805715085) (lf 8043699245025388494892) (lf 10805715085) (lf 10805715085)) (node (lf 1859779) (lf 137998641561608) (lf 1859779) (lf 1859779)) (node (lf 7584194605) (lf 909828291207708714) (lf 7584194605) (lf 7584194605)) (lf 864785690750451723)) (node (node (lf 88521223397525) (lf 954863183674900534) (lf 88521223397525) (lf 88521223397525)) (node (lf 44535388872717) (lf 1130500274633703462) (lf 44535388872717) (lf 44535388872717)) (lf 2056413) (lf 1117012562409111563)) (node (node (lf 100067236438178) (lf 1117019159478976570) (lf 100067236438178) (lf 100067236438178)) (node (lf 12544308438262509764628) (lf 936856480001851400) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3424553) (lf 954873077803057176))) (node (node (node (lf 221195) (lf 8412697168098940895260) (lf 221195) (lf 221195)) (node (lf 3691307031) (lf 981901274113589332) (lf 3691307031) (lf 3691307031)) (node (lf 1876069) (lf 127554086502422) (lf 1876069) (lf 1876069)) (lf 3252619)) (node (node (lf 10182728842672787832836) (lf 981879283881033772) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 125907840344261) (lf 1130496974353940492) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449960551) (lf 127557308973136) (lf 7449960551) (lf 7449960551)) (lf 918834388870463542)) (node (node (lf 2080595991) (lf 9150620988537844842550) (lf 2080595991) (lf 2080595991)) (node (lf 121510062301325) (lf 1130517867491098672) (lf 121510062301325) (lf 121510062301325)) (lf 3482023) (lf 136348770959466)) (node (node (lf 95668988559498) (lf 8412670166292385923136) (lf 95668988559498) (lf 95668988559498)) (node (lf 52232909905995) (lf 909804095509020684) (lf 52232909905995) (lf 52232909905995)) (lf 3408193) (lf 123152819290136))) (node (node (node (lf 112711552835717) (lf 7379517379178834346028) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362575931) (lf 8412724223781565628506) (lf 4362575931) (lf 4362575931)) (node (lf 16040927463) (lf 6494019610548032061466) (lf 16040927463) (lf 16040927463)) (lf 3539325)) (node (node (lf 18143619768329) (lf 900819985864540214) (lf 18143619768329) (lf 18143619768329)) (node (lf 44535120437257) (lf 137999044263958) (lf 44535120437257) (lf 44535120437257)) (lf 974947) (lf 123154631229498)) (node (node (lf 123705863954589) (lf 1008916274136809530) (lf 123705863954589) (lf 123705863954589)) (node (lf 1712335) (lf 138004683096174) (lf 1712335) (lf 1712335)) (lf 3260687) (lf 954857684640038936)) (node (node (lf 130304007577741) (lf 1026926275673751616) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510321741) (lf 7453250294686092181516) (lf 6510321741) (lf 6510321741)) (lf 3490125) (lf 8412490002516081475612))))) (node (node (node (node (node (lf 286725) (lf 819740897981153308) (lf 286725) (lf 286725)) (node (lf 7449485359) (lf 1116998268758130752) (lf 7449485359) (lf 7449485359)) (node (lf 15101305051) (lf 7674638245168773726220) (lf 15101305051) (lf 15101305051)) (lf 3391829)) (node (node (lf 7527046286980976582794) (lf 8486322023603420708908) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4094009373) (lf 1026940569324912730) (lf 4094009373) (lf 4094009373)) (node (lf 16040911015) (lf 8781415875692177211418) (lf 16040911015) (lf 16040911015)) (lf 3506559)) (node (node (lf 50029725442067) (lf 1026920777309962294) (lf 50029725442067) (lf 50029725442067)) (node (lf 15638012101) (lf 16845832214) (lf 15638012101) (lf 15638012101)) (lf 2056419) (lf 7516667915)) (node (node (lf 1008894837821505680) (lf 954875276826345530) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1712209) (lf 936825693675814920) (lf 1712209) (lf 1712209)) (lf 3227925) (lf 100059450884120))) (node (node (node (lf 1335443) (lf 1116978477548388380) (lf 1335443) (lf 1335443)) (node (lf 62126769446959) (lf 109958679838792) (lf 62126769446959) (lf 62126769446959)) (node (lf 1843297) (lf 127553281114132) (lf 1843297) (lf 1843297)) (lf 3514795)) (node (node (lf 1187857) (lf 7822284272944942678060) (lf 1187857) (lf 1187857)) (node (lf 106115221553312) (lf 125351842627684) (lf 106115221553312) (lf 106115221553312)) (node (lf 13355938164705535475786) (lf 7453250308979743342630) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 918820095219302428)) (node (node (lf 15944730714125) (lf 8412616117599299239990) (lf 15944730714125) (lf 15944730714125)) (node (lf 120410282221763) (lf 1130534358689366042) (lf 120410282221763) (lf 120410282221763)) (lf 206716307161204) (lf 1008918476045942860)) (node (node (lf 15235113123) (lf 1117012562409111610) (lf 15235113123) (lf 15235113123)) (node (lf 1008921229322191048) (lf 101166210138120) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3440925) (lf 126450682773528))) (node (node (node (lf 73735) (lf 918820093004709916) (lf 73735) (lf 73735)) (node (lf 1499315) (lf 8486511192379956658252) (lf 1499315) (lf 1499315)) (node (lf 6913040483) (lf 7453367392674450538516) (lf 6913040483) (lf 6913040483)) (lf 3506539)) (node (node (lf 14027202705) (lf 9150503889449974857772) (lf 14027202705) (lf 14027202705)) (node (lf 55530505183301) (lf 138000118136840) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676909) (lf 127555698294832) (lf 15906676909) (lf 15906676909)) (lf 1008900883859898412)) (node (node (lf 121506840682645) (lf 981884781439172662) (lf 121506840682645) (lf 121506840682645)) (node (lf 121510062301387) (lf 1071947978631921702) (lf 121510062301387) (lf 121510062301387)) (lf 974959) (lf 1117015860944044043)) (node (node (lf 19864616998) (lf 900825485704495168) (lf 19864616998) (lf 19864616998)) (node (lf 1843413) (lf 15570026504) (lf 1843413) (lf 1843413)) (lf 3309867) (lf 1117002666804314136))) (node (node (node (lf 1400971) (lf 8486511165991677591580) (lf 1400971) (lf 1400971)) (node (lf 12953526455) (lf 1008922871877861460) (lf 12953526455) (lf 12953526455)) (node (lf 15906676963) (lf 114361557975062) (lf 15906676963) (lf 15906676963)) (lf 3473785)) (node (node (lf 10537312389) (lf 1008900881645305900) (lf 10537312389) (lf 10537312389)) (node (lf 7822338331541218279556) (lf 137998105296908) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040902830) (lf 100062672109579)) (node (node (lf 778271) (lf 918839882200645690) (lf 778271) (lf 778271)) (node (lf 8707854109071898132620) (lf 138002669437008) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3260681) (lf 918820090991050776)) (node (node (lf 11068532865974057410602) (lf 8265123235300205346880) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 12765561280206010400794) (lf 693631314737446924) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3547567) (lf 1117018059967332376)))) (node (node (node (node (lf 548875) (lf 8264961085922410414108) (lf 548875) (lf 548875)) (node (lf 909359) (lf 918844282663174216) (lf 909359) (lf 909359)) (node (lf 15101305045) (lf 936849886958714892) (lf 15101305045) (lf 15101305045)) (lf 3359067)) (node (node (lf 81605370723245044590002182) (lf 864785690750566444) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 532535) (lf 119854284488794) (lf 532535) (lf 532535)) (node (lf 136904835915977) (lf 1044942876024799258) (lf 136904835915977) (lf 136904835915977)) (lf 100059182202891)) (node (node (lf 85232590957989897477251082) (lf 1116992771199549494) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15638012101) (lf 16846225430) (lf 15638012101) (lf 15638012101)) (lf 991349) (lf 136348770959418)) (node (node (lf 1335331) (lf 112157702848570) (lf 1335331) (lf 1335331)) (node (lf 53331750395977) (lf 101165002031112) (lf 53331750395977) (lf 53331750395977)) (lf 3227927) (lf 981884780365135896))) (node (node (node (lf 872488965) (lf 8265006121918684200988) (lf 872488965) (lf 872488965)) (node (lf 7583834161) (lf 8265096220299510841420) (lf 7583834161) (lf 7583834161)) (node (lf 1585320401457348688) (lf 6125039689778361270292) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424613)) (node (node (lf 5435957261) (lf 8486367059599694495788) (lf 5435957261) (lf 5435957261)) (node (lf 1153027619828400288) (lf 1117019159479009382) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1941613) (lf 936849888703545382) (lf 1941613) (lf 1941613)) (lf 85771235967004)) (node (node (lf 51129505521677) (lf 7822338321638029361206) (lf 51129505521677) (lf 51129505521677)) (node (lf 981897982089117834) (lf 101165808132128) (lf 981897982089117834) (lf 981897982089117834)) (lf 2056411) (lf 1008922871206674439)) (node (node (lf 1876141) (lf 123152819290170) (lf 1876141) (lf 1876141)) (node (lf 1008921229322158224) (lf 1071953475719790600) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3178785) (lf 900825483422728216))) (node (node (node (lf 1677860873) (lf 8265096193911231774748) (lf 1677860873) (lf 1677860873)) (node (lf 12282388627) (lf 1026932872340865100) (lf 12282388627) (lf 12282388627)) (node (lf 7181459491) (lf 1044949472692011028) (lf 7181459491) (lf 7181459491)) (lf 3441009)) (node (node (lf 1812127763) (lf 8486457131592242069548) (lf 1812127763) (lf 1812127763)) (node (lf 97926681079912863791333380) (lf 138002668584968) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129856929895) (lf 936856486981271620) (lf 62129856929895) (lf 62129856929895)) (lf 94567329038380)) (node (node (lf 990878240020267148) (lf 8486511180285328752694) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 130305886871749) (lf 1130514568553513002) (lf 130305886871749) (lf 130305886871749)) (lf 17249018081) (lf 125353654616164)) (node (node (lf 58827831877675) (lf 8265060184905422045248) (lf 58827831877675) (lf 58827831877675)) (node (lf 2040033) (lf 6124985642184786214924) (lf 2040033) (lf 2040033)) (lf 3522861) (lf 112157702848536))) (node (node (node (lf 24740957888517) (lf 1026906484061798428) (lf 24740957888517) (lf 24740957888517)) (node (lf 136352328261814) (lf 1026937270790029396) (lf 136352328261814) (lf 136352328261814)) (node (lf 15906676933) (lf 127557308121110) (lf 15906676933) (lf 15906676933)) (lf 3219847)) (node (node (lf 954848892909928580) (lf 1026915280557473836) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15503794371) (lf 1130491477332590612) (lf 15503794371) (lf 15503794371)) (lf 131407076245678) (lf 1116992772475125814)) (node (node (lf 53328528777241) (lf 1026926274868150330) (lf 53328528777241) (lf 53328528777241)) (node (lf 5436465227) (lf 1130534361507938372) (lf 5436465227) (lf 5436465227)) (lf 3244301) (lf 1026906483658555416)) (node (node (lf 11068532865974057410572) (lf 9150566950839874437184) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 137453651968154) (lf 1044923083875680268) (lf 137453651968154) (lf 137453651968154)) (lf 3424585) (lf 774704901707366428)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864776894657544220) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452199) (lf 954873079682203720) (lf 11745452199) (lf 11745452199)) (node (lf 14832803997) (lf 8781559983183671934988) (lf 14832803997) (lf 14832803997)) (lf 3490139)) (node (node (lf 1695889) (lf 1008900880973905964) (lf 1695889) (lf 1695889)) (node (lf 1581121) (lf 1026943867859796064) (lf 1581121) (lf 1581121)) (node (lf 1117020816129425608) (lf 7674638256163890004000) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 9328607256)) (node (node (lf 711654513434574986) (lf 8043645207327418089526) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 58829979623499) (lf 765696606900404250) (lf 58829979623499) (lf 58829979623499)) (lf 8121147495) (lf 1026926274868150283)) (node (node (lf 1368227) (lf 1026937269984591930) (lf 1368227) (lf 1368227)) (node (lf 62128917192777) (lf 15569436680) (lf 62128917192777) (lf 62128917192777)) (lf 3490073) (lf 1116992771199516696))) (node (node (node (lf 4630618117) (lf 864776897878818844) (lf 4630618117) (lf 4630618117)) (node (lf 864788446912544912) (lf 954875278705459276) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101304993) (lf 6272640663966070390804) (lf 15101304993) (lf 15101304993)) (lf 3359079)) (node (node (lf 3288604689) (lf 900814490588217388) (lf 3288604689) (lf 3288604689)) (node (lf 13624713411) (lf 16845283350) (lf 13624713411) (lf 13624713411)) (node (lf 7315742765) (lf 1044949473899970598) (lf 7315742765) (lf 7315742765)) (lf 94561892663303)) (node (node (lf 85837127663781805736280076) (lf 8043735279319965663286) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 59928551710789) (lf 137999447474208) (lf 59928551710789) (lf 59928551710789)) (lf 1711431637323710524) (lf 1117009263874179083)) (node (node (lf 1368103) (lf 1117018059967332410) (lf 1368103) (lf 1368103)) (node (lf 51132995625029) (lf 12348801032) (lf 51132995625029) (lf 51132995625029)) (lf 3227943) (lf 105560230330392))) (node (node (node (lf 79791760533807327459983364) (lf 954848890426392604) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1515669) (lf 1117004865827897420) (lf 1515669) (lf 1515669)) (node (lf 15504007363) (lf 127553683800086) (lf 15504007363) (lf 15504007363)) (lf 3539313)) (node (node (lf 97866870849683) (lf 8265123224305089069100) (lf 97866870849683) (lf 97866870849683)) (node (lf 117111747289283) (lf 1130488178260787212) (lf 117111747289283) (lf 117111747289283)) (node (lf 7584211047) (lf 936859785516154954) (lf 7584211047) (lf 7584211047)) (lf 100064886734902)) (node (node (lf 2214846487) (lf 1026920777712959542) (lf 2214846487) (lf 2214846487)) (node (lf 121510062301381) (lf 1130534359763107882) (lf 121510062301381) (lf 121510062301381)) (lf 3162371) (lf 7517061131)) (node (node (lf 783720904639398026) (lf 9150503900445091135552) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 136354475966664) (lf 7674512144379207122956) (lf 136354475966664) (lf 136354475966664)) (lf 3277119) (lf 119853881704472))) (node (node (node (lf 81000834017446539126980612) (lf 1116978477548830748) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959840811) (lf 116555749605460) (lf 3959840811) (lf 3959840811)) (node (lf 13208400242012121219110) (lf 828750302701420570) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3441021)) (node (node (lf 10256632915856606773254) (lf 94565517049900) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1892559) (lf 1130514567077117972) (lf 1892559) (lf 1892559)) (lf 13577312605488510795824) (lf 116557561364538)) (node (node (lf 87046200935750735069642768) (lf 1116998268757737530) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7449731147) (lf 1130534362313244752) (lf 7449731147) (lf 7449731147)) (lf 3162383) (lf 819749693805658136)) (node (node (lf 11611234445) (lf 1008911877164236864) (lf 11611234445) (lf 11611234445)) (node (lf 6241869901) (lf 1044926382410612748) (lf 6241869901) (lf 6241869901)) (lf 3342667) (lf 7822194192156302082076)))) (node (node (node (node (lf 1597573) (lf 1026906483658801180) (lf 1597573) (lf 1597573)) (node (lf 1450033) (lf 9150593976835685220424) (lf 1450033) (lf 1450033)) (node (lf 6510338127) (lf 747678904554274836) (lf 6510338127) (lf 6510338127)) (lf 3408225)) (node (node (lf 1433759) (lf 94565516656684) (lf 1433759) (lf 1433759)) (node (lf 106115288670369) (lf 123152819372128) (lf 106115288670369) (lf 106115288670369)) (node (lf 59930565173291) (lf 1044942876427452448) (lf 59930565173291) (lf 59930565173291)) (lf 819740903416971292)) (node (node (lf 981871590588432522) (lf 864791191127326774) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 99740291179273090748661770) (lf 1130514567479771162) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7986798647) (lf 1116998268757737483)) (node (node (lf 11476983971) (lf 1008926169741606970) (lf 11476983971) (lf 11476983971)) (node (lf 101553901283135817486237712) (lf 127553683800072) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3244315) (lf 116553870163992))) (node (node (node (lf 13221601413) (lf 9150485866255372320796) (lf 13221601413) (lf 13221601413)) (node (lf 105564995944592) (lf 981896876067078220) (lf 105564995944592) (lf 105564995944592)) (node (lf 17248821409) (lf 1044931880505704468) (lf 17248821409) (lf 17248821409)) (lf 3359083)) (node (node (lf 11879456909) (lf 8265060173910305767468) (lf 11879456909) (lf 11879456909)) (node (lf 15235375299) (lf 16844505096) (lf 15235375299) (lf 15235375299)) (node (lf 7315693645) (lf 936849888971980842) (lf 7315693645) (lf 7315693645)) (lf 864785695783780396)) (node (node (lf 88521223397517) (lf 954863184077553718) (lf 88521223397517) (lf 88521223397517)) (node (lf 51132458639373) (lf 138001058676774) (lf 51132458639373) (lf 51132458639373)) (lf 2105581) (lf 1026943867054456839)) (node (node (lf 126455515504802) (lf 7517061178) (lf 126455515504802) (lf 126455515504802)) (node (lf 14832804037) (lf 127556502716424) (lf 14832804037) (lf 14832804037)) (lf 3457321) (lf 1008916274136809496))) (node (node (node (lf 352267) (lf 981870487788011548) (lf 352267) (lf 352267)) (node (lf 101167352135846) (lf 981901274516242516) (lf 101167352135846) (lf 101167352135846)) (node (lf 13134604257418382426180) (lf 101166210138134) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3375481)) (node (node (lf 83418980732527781374738436) (lf 981879284283686956) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 125908377247941) (lf 792710508083281932) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076833871) (lf 1071971072872398928) (lf 61030076833871) (lf 61030076833871)) (lf 954863185889493046)) (node (node (lf 253979) (lf 100063075188790) (lf 253979) (lf 253979)) (node (lf 130306155323533) (lf 138000521216048) (lf 130306155323533) (lf 130306155323533)) (lf 3514795) (lf 136347495825419)) (node (node (lf 1417261) (lf 8486457142587358347328) (lf 1417261) (lf 1417261)) (node (lf 52232909840411) (lf 127552744243212) (lf 52232909840411) (lf 52232909840411)) (lf 3440961) (lf 1117015860944044056))) (node (node (node (lf 112711552966797) (lf 7822239236948668891180) (lf 112711552966797) (lf 112711552966797)) (node (lf 4094124077) (lf 1008926170412744794) (lf 4094124077) (lf 4094124077)) (node (lf 131407277777063) (lf 828755800259641370) (lf 131407277777063) (lf 131407277777063)) (lf 3359103)) (node (node (lf 18143619751945) (lf 918834384642457654) (lf 18143619751945) (lf 18143619751945)) (node (lf 180325276262468) (lf 137999446966294) (lf 180325276262468) (lf 180325276262468)) (lf 974931) (lf 125351036928007)) (node (node (lf 123708011454623) (lf 1026930672914726970) (lf 123708011454623) (lf 123708011454623)) (node (lf 16040730831) (lf 765688905285599240) (lf 16040730831) (lf 16040730831)) (lf 3293455) (lf 981879282806915096)) (node (node (lf 1062946280693907596) (lf 9150611986836148224064) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6510321693) (lf 765688908775505932) (lf 6510321693) (lf 6510321693)) (lf 3178833) (lf 8486276978811053899804))))) (node (node (node (node (node (lf 548869) (lf 7084369465202851627036) (lf 548869) (lf 548869)) (node (lf 3154468903) (lf 7822338331533634011208) (lf 3154468903) (lf 3154468903)) (node (lf 14832853205) (lf 1044931879968833548) (lf 14832853205) (lf 14832853205)) (lf 3424597)) (node (node (lf 139275) (lf 819749697295401004) (lf 139275) (lf 139275)) (node (lf 4362559543) (lf 9150612001129799385178) (lf 4362559543) (lf 4362559543)) (node (lf 1071984270166999206) (lf 909828290133966874) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 100064886702087)) (node (node (lf 50031738724379) (lf 1035927976698921014) (lf 50031738724379) (lf 50031738724379)) (node (lf 1712329) (lf 138002265882646) (lf 1712329) (lf 1712329)) (lf 2056371) (lf 9329049658)) (node (node (lf 1008911880453079196) (lf 1008918473160097850) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 62127843434573) (lf 127552744161288) (lf 62127843434573) (lf 62127843434573)) (lf 3277077) (lf 864791188308672536))) (node (node (node (lf 1597587) (lf 7379562406379015110684) (lf 1597587) (lf 1597587)) (node (lf 4362477613) (lf 1117002666804592712) (lf 4362477613) (lf 4362477613)) (node (lf 53332690051153) (lf 5903651739295679725588) (lf 53332690051153) (lf 53332690051153)) (lf 3539297)) (node (node (lf 1140957193) (lf 8043645201829859950636) (lf 1140957193) (lf 1140957193)) (node (lf 140750441873584) (lf 1117018059967381604) (lf 140750441873584) (lf 140750441873584)) (node (lf 13355938164705535475754) (lf 828759099599880230) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 981870490002604060)) (node (node (lf 18143888187405) (lf 900819988146356278) (lf 18143888187405) (lf 18143888187405)) (node (lf 8043708269824413548682) (lf 1130494776672829472) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 17249018089) (lf 1026932874555457612)) (node (node (lf 1417379) (lf 1026943867054456890) (lf 1417379) (lf 1417379)) (node (lf 8265082710607389065360) (lf 127554489204744) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3473693) (lf 7114014744))) (node (node (node (lf 188423) (lf 918820093407363100) (lf 188423) (lf 188423)) (node (lf 1466531) (lf 1008918473831350348) (lf 1466531) (lf 1466531)) (node (lf 7181475939) (lf 7674728321559367811092) (lf 7181475939) (lf 7181475939)) (lf 3539307)) (node (node (lf 1204243) (lf 8043735273822407524396) (lf 1204243) (lf 1204243)) (node (lf 55531042054213) (lf 138000520839176) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906480301) (lf 1071957878195994672) (lf 15906480301) (lf 15906480301)) (lf 94565113888779)) (node (node (lf 121506840682637) (lf 981884781841825846) (lf 121506840682637) (lf 121506840682637)) (node (lf 130306155323595) (lf 1130534359494672422) (lf 130306155323595) (lf 130306155323595)) (lf 974943) (lf 125351439925259)) (node (node (lf 162730942447624) (lf 900825486107148352) (lf 162730942447624) (lf 162730942447624)) (node (lf 1745097) (lf 130857453862920) (lf 1745097) (lf 1745097)) (lf 3375405) (lf 954875276826345496))) (node (node (node (lf 1663115) (lf 1008892085552283676) (lf 1663115) (lf 1663115)) (node (lf 16711622839) (lf 1008922872280514644) (lf 16711622839) (lf 16711622839)) (node (lf 15369789637) (lf 15570763798) (lf 15369789637) (lf 15369789637)) (lf 3506553)) (node (node (lf 117108525670533) (lf 1008900882047959084) (lf 117108525670533) (lf 117108525670533)) (node (lf 8412634141899923931268) (lf 1130534357749841932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 131407076245678) (lf 100064887128118)) (node (node (lf 10805829787) (lf 954868679756480570) (lf 10805829787) (lf 10805829787)) (node (lf 8707854107422429315212) (lf 16845832286) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3326217) (lf 954848888546885656)) (node (node (lf 11068532859376786292748) (lf 8412697187890150195264) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 137453719216330) (lf 8781343810401557757964) (lf 137453719216330) (lf 137453719216330)) (lf 3195205) (lf 7517061144)))) (node (node (node (node (lf 286739) (lf 819740901202378780) (lf 286739) (lf 286739)) (node (lf 11879702699) (lf 9150503904843137646664) (lf 11879702699) (lf 11879702699)) (node (lf 15101305037) (lf 127555697999884) (lf 15101305037) (lf 15101305037)) (lf 3391835)) (node (node (lf 1187979) (lf 918828887084318764) (lf 1187979) (lf 1187979)) (node (lf 483383) (lf 1117012562409242714) (lf 483383) (lf 483383)) (node (lf 136904835899593) (lf 828753601639006240) (lf 136904835899593) (lf 136904835899593)) (lf 100064886702104)) (node (node (lf 85232590957989897410068490) (lf 7379562420672666271798) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15638077641) (lf 138004682096662) (lf 15638077641) (lf 15638077641)) (lf 958565) (lf 918839882200645643)) (node (node (lf 2886000675) (lf 1117004865827602490) (lf 2886000675) (lf 2886000675)) (node (lf 62127843418185) (lf 127553281097736) (lf 62127843418185) (lf 62127843418185)) (lf 3277079) (lf 1026920777309929496))) (node (node (node (lf 1409359877) (lf 8412580074508629049372) (lf 1409359877) (lf 1409359877)) (node (lf 7583703057) (lf 8412670172889455689804) (lf 7583703057) (lf 7583703057)) (node (lf 1585320401457348640) (lf 6272613642368306118676) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3457381)) (node (node (lf 2214731785) (lf 864785693569187884) (lf 2214731785) (lf 2214731785)) (node (lf 1597507) (lf 1117019159479058534) (lf 1597507) (lf 1597507)) (node (lf 7584194667) (lf 101166210596902) (lf 7584194667) (lf 7584194667)) (lf 85771236016156)) (node (node (lf 33537050976269) (lf 8265060179407863906358) (lf 33537050976269) (lf 33537050976269)) (node (lf 1679437) (lf 138001058627616) (lf 1679437) (lf 1679437)) (lf 893021) (lf 1008922871206674443)) (node (node (lf 15369347205) (lf 1117015860944044090) (lf 15369347205) (lf 15369347205)) (node (lf 1008921229187940496) (lf 107764488110088) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3211553) (lf 981890277923356696))) (node (node (node (lf 40133852274697) (lf 8412670146501176623132) (lf 40133852274697) (lf 40133852274697)) (node (lf 1515699) (lf 1026932872743518284) (lf 1515699) (lf 1515699)) (node (lf 15504023779) (lf 127553281703956) (lf 15504023779) (lf 15504023779)) (lf 3457393)) (node (node (lf 10403094675) (lf 954857686116761644) (lf 10403094675) (lf 10403094675)) (node (lf 97926681115941660810297348) (lf 16845094920) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584211051) (lf 107764488323140) (lf 7584211051) (lf 7584211051)) (lf 1116987273641295883)) (node (node (lf 990879889489035404) (lf 1008906379203444790) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 112713566560397) (lf 1130517867088445482) (lf 112713566560397) (lf 112713566560397)) (lf 17249018049) (lf 1117018059967332363)) (node (node (lf 90067113590792198824411146) (lf 8412634137495366893632) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 2040009) (lf 6272559594774731063308) (lf 2040009) (lf 2040009)) (lf 3359035) (lf 981901273039798296))) (node (node (node (lf 42334217805837) (lf 1026906484464451612) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094124075) (lf 9150611997831264501844) (lf 4094124075) (lf 4094124075)) (node (lf 1062977070778040516) (lf 15570026518) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3375485)) (node (node (lf 84022336846697872777953286) (lf 1035922479409578028) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1892553) (lf 1130494775867523092) (lf 1892553) (lf 1892553)) (lf 62129856716849) (lf 105557411708939)) (node (node (lf 53330676293661) (lf 1035933474257109050) (lf 53330676293661) (lf 53330676293661)) (node (lf 6376005711) (lf 138002266046538) (lf 6376005711) (lf 6376005711)) (lf 3260685) (lf 85769020735512)) (node (node (lf 11879686315) (lf 8412724209487914467392) (lf 11879686315) (lf 11879686315)) (node (lf 1810525) (lf 6272640659568023879692) (lf 1810525) (lf 1810525)) (lf 3490121) (lf 7084324429206577840156)))) (node (node (node (node (lf 1138821) (lf 954848888547131420) (lf 1138821) (lf 1138821)) (node (lf 16040452267) (lf 981894677043822664) (lf 16040452267) (lf 16040452267)) (node (lf 14832738461) (lf 1044949472155140108) (lf 14832738461) (lf 14832738461)) (lf 3277151)) (node (node (lf 1302667) (lf 1026915279751823404) (lf 1302667) (lf 1302667)) (node (lf 4362575921) (lf 9150612004428334268512) (lf 4362575921) (lf 4362575921)) (node (lf 136355080093896) (lf 1044931881311010848) (lf 136355080093896) (lf 136355080093896)) (lf 9329000472)) (node (node (lf 8043492070650799079562) (lf 8265006136212335362102) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 58829979639883) (lf 1130496975293464602) (lf 58829979639883) (lf 58829979639883)) (lf 8121147447) (lf 105560230330379)) (node (node (lf 1400995) (lf 116555346772026) (lf 1400995) (lf 1400995)) (node (lf 53331750363153) (lf 720660604922314760) (lf 53331750363153) (lf 53331750363153)) (lf 3522841) (lf 105557411708952))) (node (node (node (lf 4630683653) (lf 9150449837458353291292) (lf 4630683653) (lf 4630683653)) (node (lf 105564995961004) (lf 9150539935839179931724) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709890896033) (lf 828753600833699860) (lf 123709890896033) (lf 123709890896033)) (lf 3408231)) (node (node (lf 5436088337) (lf 9150485875051465343020) (lf 5436088337) (lf 5436088337)) (node (lf 15235326147) (lf 16845283422) (lf 15235326147) (lf 15235326147)) (node (lf 7584194661) (lf 828759099868315690) (lf 7584194661) (lf 7584194661)) (lf 94561892663307)) (node (node (lf 85837127663780156267462668) (lf 8265096208204882935862) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 42336231399437) (lf 1130534359092019232) (lf 42336231399437) (lf 42336231399437)) (lf 2105595) (lf 1008926172627337306)) (node (node (lf 6912663591) (lf 126450951569466) (lf 6912663591) (lf 6912663591)) (node (lf 12544308438262509879364) (lf 15570763784) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3260711) (lf 105560632983576))) (node (node (node (lf 1138699) (lf 9150539909450900865052) (lf 1138699) (lf 1138699)) (node (lf 12349489300) (lf 8265123246295321624660) (lf 12349489300) (lf 12349489300)) (node (lf 15504007331) (lf 747685501624123414) (lf 15504007331) (lf 15504007331)) (lf 3359091)) (node (node (lf 1220629) (lf 8412697176895033917484) (lf 1220629) (lf 1220629)) (node (lf 125907840311491) (lf 1130491476795719692) (lf 125907840311491) (lf 125907840311491)) (node (lf 7584211023) (lf 127556906319946) (lf 7584211023) (lf 7584211023)) (lf 864791188308672523)) (node (node (lf 270367) (lf 1026920778115612726) (lf 270367) (lf 270367)) (node (lf 130306155323589) (lf 1130514568956166192) (lf 130306155323589) (lf 130306155323589)) (lf 3195139) (lf 9329049706)) (node (node (lf 95669055742090) (lf 8043735284817523802176) (lf 95669055742090) (lf 95669055742090)) (node (lf 1794139) (lf 693631310174011404) (lf 1794139) (lf 1794139)) (lf 3309887) (lf 119854284357656))) (node (node (node (lf 112711552868493) (lf 819749694074175532) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959775259) (lf 1117009263874359380) (lf 3959775259) (lf 3959775259)) (node (lf 15638257891) (lf 6272640667264605274138) (lf 15638257891) (lf 15638257891)) (lf 3473789)) (node (node (lf 18143619768341) (lf 1116987273641803820) (lf 18143619768341) (lf 18143619768341)) (node (lf 126457663258818) (lf 137998642167828) (lf 126457663258818) (lf 126457663258818)) (lf 1657386792527724592) (lf 119852807700487)) (node (node (lf 87046201075363972919787536) (lf 918844280247222330) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 7449862223) (lf 16846225502) (lf 7449862223) (lf 7449862223)) (lf 3211535) (lf 864785690750451736)) (node (node (lf 11879686285) (lf 9150593972437638709312) (lf 11879686285) (lf 11879686285)) (node (lf 6241869853) (lf 6494019602851450667020) (lf 6241869853) (lf 6241869853)) (lf 3375437) (lf 8043555121041219354652)))) (node (node (node (node (lf 1204363) (lf 1035913683047759900) (lf 1204363) (lf 1204363)) (node (lf 3288719405) (lf 1026930673317609544) (lf 3288719405) (lf 3288719405)) (node (lf 6510338079) (lf 765693303332192276) (lf 6510338079) (lf 6510338079)) (lf 3440993)) (node (node (lf 1695903) (lf 1116987273641410604) (lf 1695903) (lf 1695903)) (node (lf 141300197695665) (lf 1117015860944126048) (lf 141300197695665) (lf 141300197695665)) (node (lf 59930564976683) (lf 1044946174962384928) (lf 59930564976683) (lf 59930564976683)) (lf 85765799510027)) (node (node (lf 1286173) (lf 864791191529979958) (lf 1286173) (lf 1286173)) (node (lf 99740291233317385855918090) (lf 1130517866014703642) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2039929) (lf 918844284475113544)) (node (node (lf 12013854883) (lf 1026940568519524410) (lf 12013854883) (lf 12013854883)) (node (lf 101553901350691461298487312) (lf 101165807435784) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3277083) (lf 119852807700504))) (node (node (node (lf 1220741) (lf 7822338307344378200092) (lf 1220741) (lf 1220741)) (node (lf 3959873587) (lf 981896876469731404) (lf 3959873587) (lf 3959873587)) (node (lf 141302345375905) (lf 936849887495585812) (lf 141302345375905) (lf 141302345375905)) (lf 3391851)) (node (node (lf 14026940557) (lf 8412634126500250615852) (lf 14026940557) (lf 14026940557)) (node (lf 1613893) (lf 137999044263944) (lf 1613893) (lf 1613893)) (node (lf 7315693613) (lf 127555698245674) (lf 7315693613) (lf 7315693613)) (lf 918828891312324652)) (node (node (lf 121506840682651) (lf 9150539923744552026166) (lf 121506840682651) (lf 121506840682651)) (node (lf 100344827939109294114947084) (lf 1130514568285077542) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2105565) (lf 123152416636935)) (node (node (lf 126456052375714) (lf 136347495776314) (lf 126456052375714) (lf 126456052375714)) (node (lf 14295802005) (lf 936859778536783880) (lf 14295802005) (lf 14295802005)) (lf 3522857) (lf 1026930672914726936))) (node (node (node (lf 614411) (lf 981870488190664732) (lf 614411) (lf 614411)) (node (lf 12349530290) (lf 9150566961834990714964) (lf 12349530290) (lf 12349530290)) (node (lf 1603345246266892386) (lf 127554489204758) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3408249)) (node (node (lf 10182981044251920580612) (lf 9150566939844758159404) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 117111747289221) (lf 1130500272888872972) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449960527) (lf 130857454469230) (lf 7449960527) (lf 7449960527)) (lf 981884783653765174)) (node (node (lf 6375596059) (lf 1116992771199942710) (lf 6375596059) (lf 6375596059)) (node (lf 8707854109071898132676) (lf 138004279984176) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3178761) (lf 136348770959472)) (node (node (lf 33538393350187) (lf 954868681233039424) (lf 33538393350187) (lf 33538393350187)) (node (lf 50033349713947) (lf 6125012663782550487052) (lf 50033349713947) (lf 50033349713947)) (lf 3473729) (lf 1035953265466703896))) (node (node (node (lf 6346382602072256233604) (lf 8043600165833586163756) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4094124061) (lf 1008926170815397978) (lf 4094124061) (lf 4094124061)) (node (lf 15638257831) (lf 7674611231267590848538) (lf 15638257831) (lf 15638257831)) (lf 3383707)) (node (node (lf 1261025489527668744) (lf 954863182198292534) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 180324806459400) (lf 137999849668630) (lf 180324806459400) (lf 180324806459400)) (lf 811091) (lf 125353654517818)) (node (node (lf 123708011454621) (lf 109958276907066) (lf 123708011454621) (lf 123708011454621)) (node (lf 1695947) (lf 101164465094664) (lf 1695947) (lf 1695947)) (lf 3326223) (lf 1035922479140667416)) (node (node (lf 1433647) (lf 9150620994035402981440) (lf 1433647) (lf 1433647)) (node (lf 6241820749) (lf 1044928581433901068) (lf 6241820749) (lf 6241820749)) (lf 3211601) (lf 774704904928591900))))))
set_option maxRecDepth 524288 in
private def p21955 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ba606680ee8c1f09dc0e745dd80ba073a2ddc52515d616ec57480630a0e14e40b38d5d04be098c6d081fd01820a746e945bd8a1a36fa08cc0630a7614b41088235012202f408c8d35019e053a2ddcaeb00c6149429685070b7a2ba40b48167023204ec12b860f04ce280c47b8ddf0bba198c2dd8ddc9bbf0a04113829a8b7b143457580630a4a14b45748167023204ec3078dbf0cca19442de8db71bbb141c6ee81c5036a098a6eec2270452280257ec20f03b52ba62928ae904ca2bf26e3c045015e05540b980ef1b7335a42d84afd8a4a141c12f4afb81fa2bf2574c5250a0e097c6dc8ae915fa03e4576c25515d92ba607e80fb04aa2ba2575cafb1b8e2baa6edc26504bd3766060823a9baf180c2ec85729bab17142b8c6190ae1374e108823a9b6b02f40fb82349af3018405e81f71af12bee55f8db515f636e26e5c6610bb92bee07c8afa9b8307dc11e4db98f4e0a2c3da4db581ae183c2924da1833a08540ed460f8a0e099412b45258a4a372c3078db9051e368457b80f70f213686296894502d224746da85490836253c6d08af901ee37026dccae91b7237026e8c2110375148e2918dcf8a6a197c33986709b9b19442de460f8c1e0a3c292460f9b9a1b9c29689451b9624746da860f15d6059c08c817f129e106c57b460f8a4a37046e7891d1b6a03e457d86e70a5a25140b3811902fe183c4a74dcf8dce14b44a2891d1b6a2afc0b3811902fe253c20d8ace9b9b372c5768afd158203e43c84dcb8a4a24746da852d1b8e018c067811b1a6a04ec04e809f1b82372c6e780fb166a0a3c4a285490836373459b4dcf8a6e24746da82ab1b9e096c6e18ac29b9f2b3c48e8db50a5a25142a4841b15a637366d0894e9b972c2c55e8053051e15244938b0f1b930bbc2764dc784aa2c6a6e0c28f0f2114966e0852515f5368629d853705561104586c2131b4114966e087030a5a149458281188a4b370429280cf1a6a2c1604e809f1616152455ac4e9161d14966e08525078a14b44d089ab0c1f106c58545259212265c6e381b7136e3704582852d13420fcc1d88ab51212146c48e8db504d626fc292865f0ce6183c1f18549161e11ec5864dc79b8224746da85070a6e2bfc12b826b1b86065415581bf02fe371617783d49b83242412d851b0e0614b44d0891d1b6a14dc3d38dc105520aac13589bf1b8a035c2ae899701d2038c410811b162205b41e289aa8abb14341d883f30ab937166e18b2701ee2bba6e1c2111a6d370648487030a5a268448e8db50a0e05a46e08167023a0464067817f04ae26ac135841b07e226fc2868ce9075e10ba6e0c90904b62c4c6d98219090a07026dfc5130a4536f6339860e9b770c241d44db981fa2af2330c6630cc136b62be808c8c0b19cc302491d852a24746d64db39b662c926dbc89b051622ba6dac91d12e136be6d7889a9b6715245904db1923a24226d7c28f110d2476147828b123936b614689089b5705fc1554da980c607640eb8025013a34d26d3c1671ab936966b182ac9b47018c29680cf0282046a6b1c0bb1ac536861be84e89b3f2c5c2508b1c9a0b341455f4d9d86fa028a6cdc3731b0134f604880971a79366612a8aba9b2f0dac27444e1809215ec2db808d09c206e26cac52d1b27346c5a64d918cb616d26c7cb0115e22b146c6c0f901dd362e05880ab157136262d885638cb6158a6c3c52d1a362b2a6c2c04701e1360e29683751b03346c59f4559808e15622e7c67f0b9d35fe2968d1a9afb02d40588ac09af719b42b54cfd8a0614d467e86569af300ec03f4d778cda17026bac5750cd615a26a0c3791a8135ce2bc808c9a8301842968d409ae300940ed4d6f9aba2caa6b6c52d06ea35ae68d8b569ad3196c2c64d678b1a196c2bc4559811a15e42ac858d01e9359602d805d162d358e03081431a79358633585888b3f19242cf4d5f82b603ba6aec13d1aa9356e336859a9ab3065c0ed4d578b3619b42bb4d558a5a354e03181189aa3024411a4d4f811a35362bc8d4b8ab216340784d4983862d1a6a3c58f0c9216da6a2c17301b6350e2d785838cda160a6a0c349065534fe339863e9a7b00e403f4d3b8a5a0dcc69ccd1b16e134de0ca81ba8c9f13cc2adc55b0c9d34d629681a180c604720cfc19f0342142a2aec3b90c1214942ae86669a670ff40b6842e9a63041c0994d2f848a095a696cd0b005534ae11688ec9a5310242a145a58b4a181e33186068b2b15742ca460d8cfe1832693c50519fd075610a81d49a4b104c26182dd06bd348e2908d21885a0ebe33086630c3d0e961d28095075d347e29f840f054e061a68ec2b9087d346e033837f05720cb268cc095013e061268bc6490b1d34561bf82f71a2711dc2854d11813600aa687c50f08c2343629a862d0cc619d2685c1990337066c285418b881e0da20c3c18b0122061a684c4c70a85341e060829d047513ae10984ea887f019c1bf8326886f10fc21b85429a0b2b2c1ee8ace9a07019c15a834306f20c9a680c1b1035200aa67fc4170a8533f633f866e99f712cc18a84a899f31434291845f19ef197c315c6730c5533d629a85cb0ca219da679c4c719e3103c2a14cef87ea0c541f24ced87e20f8a33ec67f0cf933ae2868ce98a2e1492673c283050a22c2672c83505022002671c4bb045613da290c50d0a4133861c783951495) (q (ReplayFast.packedGroup 6 0x2ad4052817b8a922c2a052c50703820a242dc826304b6082c0798151013e01140e1817b16222c8458d8b19053a36fc05286d709d62c5a0bdc1c304b6082c0a8809f013a011402d817b165637e46fd818f04ee0a4c2e985d50cb619242da84e103722bb459b417b8386096c105817b15de2d9c14e8b5c82f7027421082771bd22bdc14e8589020e106c403817b122d2bde6df8b4a884314b42108900922b03a41e146598ce6196428145b9852a0a242838263122a2bba2b8c5710b712bbe048809d038608ec5ae491584b6082c079809f013a24542a48b2509da11ec59149159c0a0a2c210c0cd00b60544210841b0ab2240c1e58785009e23ea2dbc28d1c090a2604e809f051238322c4c52d09a324541478968851315245a041c18b6e16240e1850704c60704079809f013a14b414485bb163236fc2748b251a36367a144c15101f602bc1058169013e0274022852d0a6e016c0668ae91b8e163c2c686490cb60a242bd85d30556023414984e904ee041c26e894509a2251a2dbc58901e6070407d8151008a2c4c0668ae90b6e371c2c68ad9023e048432d8aef0ba634f40fa8b39041209dc149458981e6096c589858902422bbc12a8b3c923b027c04e84e88b1303cc58980fb02a2027404b80450b1209dc70845b781e62c4c02d81c101f602bc0a8809d012e011409181730b1216cc13b8649167215bc0eb81dd005a01c22c4c0cd00b604246a5859c83830a3414a80fb015e03cc0a8804503820a24589805b15d216242c7866b0c9215a42bd85b7011a03cc589805b052a02bc048809d04422cec6bc823515b20774016891c8b6f0a646c18b3a851303cc048809d03860a2411d8b18851305440e180fb015e011402d8ae90b1e19242bd85b71be20a22576c47109d92476091807089bb36fc5aa428982a2027c04e8de9031e081c04681b91ada11c42768b6083830a540b480f30a76052c0e0828900b614ec0b480f30296011407d815105122ba40e1858d0cb61674066811f013a042426e8de90396377226ec09d1b690a26079809d038636d458c41c181e6047c07d80af02a201142968b1300b60334574858f0b1a192432d857b0b3a04240858d8100b605442838263123a0a2418b808c81e7054404f809d012e14b40b384dd160a07040798da7164e382c7078b391b52076c0ee80250052046c196811f167e017c5768299167638040f8864915b215bc0384aed81f6382c6d381731b8e16cc6f0864915de15bc6d1807115b103ce04f809d1ba62bdc08c8d3b01e50466296805d00be364a079cdd302ce05440228119165202bc57680f301192bb66e9809f013a08342748b5481e72c140b38dd3165203ec0794119960a059c08c8afb01f62bb4597411996a607045828151008a04640018dec82332d4c0e08b0502a2025c022852d0232046c0638ded81de163c324857b1bd92d4e0538b528233059c08c8df30412054402280f3011904660a8804502322d4c0798ded84120232079c1c1160a054402280f30af12d4e08085bb02ce027c04e80af01662ccc56b8d4116a62cc208cc11f02ce14ec29b8069029e37b40ee811904aa0aa26f6c0a703822c140a8804500e215b4079c65b0b1a03ca57bcdd303822c140b381510122027404b80450a5a2cd45a880af01f601741048e17011a15d42bc866b0cb615a42d6858d1bda03bc14a8299018e000c0648b5d02362bdc11a811f1b4607740388ae49c2f14b46fbcdf71c2b346c5b74df7813e02741ba8b7916ef121427641c18382096426e8b411ba62d4408085bb013e027404b852d03762ddc0148df7065a2de4709c4a116dd070626e809d012e07047078e119ab22ce2707c4dd020216ec04f809d1afe2cfc2508e0d89d22d1a705c02d005e2b646d18aee9b3714b46cd41c1813e02740e08d3b86ee13a469d4df5841a2d525a9c4a11be907060e08dd304b22c140b38151013e027404b80450a5a06ec012802902360cb408f8b31169a02bc07d805d041202342ba866b0b5a0a340b941c19ba6096408085bb013a382c25081c108fe2d4a705c259013a0704242847f16f5382614a823a9bef027c04e847d09d9137658281671bee13746f9c0af1afa2caa26ecdf71be604042dd816702a2027c04e804503862cac6f484dd0c923802703c3771a7538162968e0385162402700c58f02a2011407d80f29bef0274048823b02ce37e414a8df71b7e2d446df809f013a13a46ffc54916a937f632485d49bf736fc5944df98122027405780a715ae07dc11c4df79be604042dd816702a2027c04e804509ba19242c785b31bda2cd42a48df589d22cda6f6c151012e011429680fb01de05cc0638dec9be7096c5824df18122027411d4def851e1bba6f6c11f0235370612d8b0289bb081c0c7805d0af616dc04681b908e213742768dec814b029405780a716222b5414e8dc09bdb34ec5bc4deb9ad216722e2c6190b8937a65a4857d80ca3562275c18f09d60a4c13b85491bca2c92275c5d30bae196c30c85b50afa06e4046847106ee13ac69d4de79bce2c926dfc1971b7d379e13b8b5483e301840f881d69b070dac6c18b471bcb084c2744d759aea02326f1c5770119355e13b808d1aae04226d3c0af014e2c9c6d38ad89bc3032457f4ddd84ee2d226e9c0651b41372e6e5829a9b7f019457e4afb81f22bea575c5630ad9) (ReplayFast.packedGroup 6 0x73c2758dd3162e016c02284dd02ba02342bb866d0b82166c080810c89d713742758549163513ae0e78d4909b904365aa8de7021913760038b05039f073c1d0c38312f1073e0ae805b008a0e84101808d0aee19b42e0859b039e0e841c184e9042e2b521d0c007070625e42dc8b3a839f09dc086c10500b614b408789a3001e08a40e74007800e374c108810d06d613a470384dc821b043400382111ba60414027857f09d213ac6ff852d074115fe1c1857f05131524144457f87060dec5ba43a184ee1be42a480a3018a2dd2086c10d000e0e844bc84eb9ba6137608282898a5a2d445bc8d1b04ee0a245b743a18742043400382111ba60414080804f0a5a137406080a30df215246f344dd8a9213aa1d0c10d166a001a18ecdb902ed04360ae80071ba60e0c58b805b008a0234082852d16da15245a8827716a62682003c0070a5a04347038b7906ea3852086c36b1bc9001e18e8de51682001c18e8de509c204142968d1b021a0e8413b857f13410e86027817b8a922dcc5a880c502f504360ae805b008a02342bb866d0be617042cd81050a5a2dd426e8d39018a09dc0c78b1106361be408681cf065e01bc08f81dd010a2b9a18ec00707060abe1bd81d396e615245ba41918cda17ca0bdc065041e028a009c0670655001e003852d06de0db470a400782f637942708b410a5a346c02d815d008a02342bb866d0be60414003801303220c740ae805b020a15dc336859b16bd004e17c805b02ba011404685790cb616d42bb866d0b360414157801100260bdc0e9810e800f14b468d85770cda17cc2cd815d020a016c00383a104ee043408f831d009e13ac5728b6a874314b468d81918aee19b42f9810500b6064426e40078aee19b42cd85750cd617f42af815d020a016c0278045000e004402a810f021609dc08f8af709ba0e84572c0c11b050c860608184863b0c8418e41918a922dbc5a8831b03220ccc572417b808a0e0c1b5805b02ba13840468b6d02f62d020e9c471051e06e20bdc36b03a605ea5b6c5770cda17042cd815d00b634e426e8b1116d92d065a08549168d2db62bb866d0be6166c0ae836b012a026c082805b1a72137418d8277065e0cc4199810d16da2b9c08f803d0101360e14e818287430e1429d852d0a6e11046fd816d14fa133c1d044eb870a14dc29d8441020a14b45bc8b3709ba10a42754d818a5a35fe033832c9acb2cc42ea8b069ab308440514d4b95c606445a74b7196aa06445734b6785f60e6a59ac21109d116e627181c30b71074e0ae805b03a51a0604a80a1047118fe31f86730d02152a4bcc21909d10c4e101820b1675074e066825b0ab104166bf897916e22de45b78105015e02c40538b3516ba2b940c88b51094209dc0e982111a0e2d9a0e9c0b316e62de40e981f189aa26f20e9c505136e0144243830912fd064610781f0820b2dc45b7897916e22de41ba805b008a0574106808d0aee19b42cd85c10be604146e98b51094209dc0c881d3001e0422082c97916e22de41ba805b02ba0114106808d0aee19b42e08b41020a2d442508277031e074a082cb71168225e45bc837500b60574022820d011a04140e18b5c820b01942bb866d0aae15d4335856916e2016c022820f03e2075c0ed8ae503ba06340168b7700e20c4c08280149a83025411d4d3b80ce34ea5b8cd7f16e134f615a80bd06d134ee1bc80c501452dde016807496e325e41ee854916e125e64bc81c1042608645ae8b1b83862d0256fc47109c92b5e05880a715bd2b560e18b3892f3070410c821307ba14b468d83de8b3b17f41ce43df96ae070c59f41c1870613a2079c38109d103c610b84e8814b019410b8d58809f027404f80f307be029c059804f15aa2c7c6a084e91635013e04f809d0a5a35fc0e084e915ae013c5b78b7904ee0a22027c54916ee054407980a51ba635940e08ad7013a027c1ef80b309d22d7c2ce865b0b1a2c3c0668b75008a14b40788307009e25e25bbc27715af027404f80a509d2374c55a41c1813e35fc04e84e91a960c740e083dd07be02cc5b9809f01220c1c55bc43b075907061ef80af014e2b5c0598b331a8202946e98b29123a2cdc0e08b3487bf029404f809d0a5a0f7c68d8b7716350f7e07980a51ba635940a8809f013a01141ef8d3d1a7602342bb866d0b3617042f98b770a5a346c55a8ab716bf2d7c5874ab7956e2d7e0668277021d2ade5838b11064115fe2a48e128a8b15fc04643df81e602946e98d6502a2027c04e80450a5a34f45af8d3b04ee02342bb866d0b3617042f9891d1a36352c6c083df019a04221efc191063b15245b7419187ee09dc25083dd07be2c440e881d3063a2adc2a282850321360658583dd160d352e5bc83dd1a7134f66e98b77162d34ee04f809d0a5a13a47038df69a7314b469c4b5f9b2a0f745a84b53899e268a597c3bf07a92cae197839a964f03e40784b2381222c8604e82388323064c0c884c119f92c6e0528dd301e62c662dd8d9f16490c862508320962f08246fa4b138ac61802588c20904ee0044009810f0632074a582cb610a922d7257dc4a115df1524576c52d1c292ad65aa854916a1175607d8dc68ba715d404645b988f62d7a275c27713391386106820b168d108658981c31631070629681c0851312844d041c1966209dc25083dd13410296052809f013a))) (q (ReplayFast.packedGroup 6 0x3340238d5e83ab01940ea432780ce0c9a041c06101050ca6033832883b701940ed41d780ca075a0ecc06503b10fa629683e887d714b41f543e78a5a0f9a040c061010101fe030807e810b0184042411780c6045a08ac0630229046e031811a87db14b41f6456b800e361a2a3c007157513b60038ab8894719442e5449f8542150c26181b288fb154467843a18aa233ca189c4c706bd0abe0ae804904b62ba2144c02705ed070630c85d6831b14fc153417b8bb217d2086c56901e319ac2cc408d86fa03c4086800702f62b2c02f81671aaa04ec08f8d5d000e2b1c55e8d8b15722aec101804702c200cc0c680710ad619b42bb808d06e62b3a0c6c00703ba07846d48ac482f7001c56580f1031a374c0bd85370556043402f8007158e35f455e8ac1008e058414c81c11576032407b8acf06e6353a0e0c007158a2b1c559852d0a72368c55c81fd03c236dc453888d093e128c0e08ace831b001c565810d0a0e098c29b80f1055616240808525062e017c189818d000e2b0c5638d7d157a2b0412d8161011a15e432d858d1b32047606480f701dd03c60788007051211f426f40f1821a018c29680f102ce04740128afd021a03c4283826302ce355409d8d5d0202149428382af04ad0df60038ac8855f0a742c480070a7614e45618acb157a2b1412d831509420abc5698b0d06c903c6078810c855f0df4488418d808e012457f40f180c6001c5618acb15822af4105815704b60a2402f8049000e084c5868acd01e20db404685790cb616d415781b9031a063c0ed8ac4855f084c56f410d821a0e8415744eb8182084411c447d842211f427244e1832a06ca26fc00715a10436086832a89bb085c276442192e60a3c48f43df851626321bec28b06f9043615780a5021a013a1edc007158d0f662bd808c86fb14b44848901062a23f2196c00715a50cae0038abe855f001c144cad30a922b3a0e9cd7500e9073e402828d102907062a3826f04ea0caa086c50704c6001c2968ac3157a341414440f1800e2b0405b8acc809f001c562404d8c92161a003c52d1a36001c2dd80f1009a374c2cd80f1009a374c0e7852d00c6013c08e80cf018e04340e980070b762c5c02281c11a722c1c57a8b4d01f2017415784df01190abe0228d4c838303c40268dd3039e14b4031804f023a033c063810d03a62c5c022805f038202341b9837516f1070600385bb1ba60cb402285790cb616340e084a107b107062bc865b0b1a01141ed404d809a04341ef80f109c204340e082af03960df427583750afd0df66d481dd00be14b4031804f023a033c0638d55023e074c022808d0aea15e4335865b0ad216341be81c31c1601c40fa8ad886fb01145818af306fa2cea157c58f055d0f6e5938af887b32c9c578432d89ba2c3a078c38312f201341c180f109c611ec5a140f1821a0704031804f03a614b408e80c70626070c0868b571b822c0c078805f0ab10cae1ed83d919f9074e02780af016235bc56b41c1800e10820bdc20904062d22086c1c1009e14ec2968539021a16e46e9821102f6074c0e7838500ce0cac1968d3d1ab116e60e084e1021a013c2dc817b041e01341578aef0b1f14b4031804f023a033c06380070b76011402f837509422ce45788b0101f2096c077858f0c9215ec04680af014e2ca46ae8ada855f01342968063009e047406780c7008a2d545bc85f300ba381c2c786490af60abc04645b9800e36ca23fc789051e1e62157c0af014e0aba0bdc53b0a5a05ea0e7c007163104360e0847f009a04346e98b17014207046e981d30a5a026c027811d004a031c6aa811f06d6141c6e8825904be16e469d81cf16122d3c02e85588b73025405080070b76341c11d82950b7217042508d648b832c3c2ea8b368b732c042ea8b2883a7001c2dd804f163e2c9469d8d9e821b070423f80a1009e043469d81d2821b001c02681c109c2028404d85bb009e14b42dc811d004a031c06781db021a02bc0538ab5055e12845988d5d15c116e600385bb0b722c9223fc0a101360704027852d15aa170408e8025037a374c00385bb08fe2ad457d8b7a95ab01340e084e10166028404d804f0a5a170408e8025018e033c0ed8d1b021b0dac00385bb008a043402e808d0af2196c2c685f309422cfc583837d15e917ce0228b0f15f20df45a3410d86d6028404d8045021a2ce4580805f04b602346b38d8e8b83001c2dd852d164a346c2dccdbf1b3d166e0b08b0f160e13762508b0086fb096c6c642af966e357457341c1842607020bdc0631aaa0474067817b0145073e003804f015e029c0598b3315c6357458f417b817a03040a7410580c60412086c007009e14b458e8b4d020b35c408e404d82c205945854007809a001c0588105160a001c05380b3020a2dc4027817b000e02cc1578105820a0df46f280070162013426e4105800e02cc05380b116b6352c026c277000e0414296804d0f3d03c62cd8b56800f0434082852d01e2001c70382771342137c5bc4007821a001c10c8d96800f073c58d8006839f043400381c31b35001e003810d039e166e1b98b5c8b1316dc2c440f1821a001c0788e0709d615fc1ba8aec8aff2d540328da11a9113ae6b68b6081e304340788d9506e62d42078c36b01e113760528b48851309dc12d8900839f14b46b5410d839e04142758dd30512) (q (ReplayFast.packedGroup 6 0x1bc60f8c3504b61b6a5f5c06100ca2fdc0928c3a972f0194357822919711c8e37386ad0a2e0a842a184ad002e008424f87290d53100c5bb468984d634143908beb0d121c8c13e81dd1a4e1b343548bcf020e347c60c87370dbe0ff461746a984fa019434e86a90d5e145c114852116ee324c332842b162d1c8e0e68b968d4b1a940838722972f2f4439c468980c61a240e682550d2e1ab43a1816d18a2309c07c8b968d1301940318c5300ca018c6398255179e30ac07b8688985f145c5bb4beb8aa2077404c808f04720aaa5e7c06519fa2f3c0918125185d2f3e67e806100ca2f3c0908bea9a73019c0464d2783ba2eb239cc7390d591c8603080630e42306e208817f02951c8660d8721082e345260dc27d0a1a130460d8afe99d3373c6744c1b80c2018c1f783ff07f6053407487308e4309f4286806100c61b6c3928ce90cc2306c2ab83ef07f205340748720983712d43944c1980ce018c20383ea979330645e481231835307e60f827718313416682870c9a3f007c00b80ec98c3073418a8c60994b0ec41dc4c6198c2096c6524d1580c2018c12a814c9a0f15040a54bd79a0e096c60c8c51024e2f5a683c06100c631c4614812717bd2c562bc855b09e1173e032806304f22c542e7464f8c9e15e2682c28f0dd933f6030806500c62f846398127185533c6223845e95d30a3c34e475795d2129a39cc1070e711b36366875709761b22366c4af096a1b322aac18f0aa9339e25a86e699cb0eb41b24c0588360f8a5e8c06700c60faa575c02d00aa2bac2fc4bad8132023c11c4b7b8ab615e25bcc3b10bff17fc2ab4b0d961a0eda5bbc50d0a4506961088b728347068c0d2850a96eb01741008dac96e706540de4b71865235fc20483e896df017c1b985d296db12dc5984b6788c22d7e67b852096bb111c22e4b5b808619ba5abc33306622f425aacae3094d2d4e2798b518ab619925a7cd0b08b12d36016833300e52d261ee831a968f07840388dd50bb92d0e2f385869683011c6a74b3f808600aa592c4550a151a161bf8b248c27176434286130b82133c25284fb0a952cee1e283cb05c92ce60fd823d817a020a11bc23d012608da59bc2a9028a150a59ac41700fa053a599c67d0a952cc6222845e8b6711d42d986289653153c2a14b278a2615721d5c0bf07552c9615c82f6963f117458dc5f10c810bae58683ba85c70b8c00e82ea963315e458bc55b09ed2c4605f8082961f0ad41724b0d8bae161a585c54d0a852c2620d83f1085d2b5e2588ad6960f1814315845d09fe0eda57ec4af15f92c1616e83c2895312d42bd85b5095112ae2bc85c109552c0e2da85c69603197c2de4aff8aae19842de4ad995b21902579caf307712bf626784a895f715440bf82a895f316d42fb4af78c3a10b257ac3af0a412bce2eb86670a4117fe30383b8859b0b342c485fe95e3197c2904aef87220cfe25c833e81cf039c1e14aed88a611440154adf87fa2b7a574c5b50af52b9e1c2842c95a70fcc5694ae5845607a256bc05f00ba2b5a571c6610c812b7e02d8059050605bc09a4ad98cc2148256bc44709552b562a8854295a70ec41f24ad188120faa567c03d01012b360098d7f056a062a565c0b3014e02c46024ac7840608345d6411d8066011c0548ac7023a2b266b08568958f049c0384ac58822053a561c4c706cd2b0604a809309d12afe0698114957b058412d80ee957710141f34ab98366091c12b4ab5815a00d419d807495670f9c6a94979847202841d444818902142a488c4150a85240615d850a91fb01741048d56900b0a8c2a1467f86f60bda33dc29f0a8519e61d883e08cef031411d4675805a0bec19d805515d601ca2e1c5c31ad20aba339c4130a8519c613b815d021119be15b82e88cdb0ffc29a466b8b0a15b2324c64901b5198e19d80728cb735846c245cf8b9e15ea32bc02905cd194668581b28c9335842c0459d8ba61672321cd851bd6042a31ec38305660bda31dc5e30a6918e625b857e8c6b0acc18282e88c5f17f41cd462d9a1a1172312c2db0986349c23746238ada161406d461b85660ba230cc0c303090ade15b850a8c2f161c2f3842c8c2b030c1d341d380b2074a307c2b91a29182602e860e8c0702cc5b345fb882e347a08ec155023917e602c8b7680ab011402a410980b6042203ac05900e9042e02d810a821f016c087407180b201c20dcc049037103d602380f481df011c077431b80be0c6a18fc05f063d01ce02c8072877714441dd43b98a220ee21dbc511076d074602e81d08beb339c67244618a1e118222ec50f08b9117e287845e8be7198c31c45ed8cc617b22c9c6630b2517c6331862c8aff19cc2bf45ef8ce617e22e4c6730b91168e33985a28b0b196c2c245d38cd6174a2aac66b0aa9179633585f08bc717942f145d18bca17422e6c5e50b9916fe2f285be8b5717942d545978bca165a2f3c6250c45176631286148baf189430445d58c4a17ea2e5c6250bdd16a631285a88b83194432145bb8ca218ea2dcc6510c5d140e33f85028b6b19fc31e45b38cfe18d22cdc5d90c3516662ec86028b1f192430b458d8c9216ca00ac66d0029162633685e68a6b19ec29a45878cf214d22bfc6710a6915ee33785348af319dc29a45578cea14d2281c6570a0500562ab80148aab155400a457784ee057410482928aeb) (ReplayFast.packedGroup 6 0x1a8617d80f918c51a76134806a8d3713142a1468b845a0a6a07ac1b91a8e03d22d0c0fb01fa308a2b7c56f1745057e2058542821b1a2c57b40cb815a057c09283dd0cc60434065459f9a220bda1c1c38305ed15be64b81c31921042604f80950311032e0658125021500160cf81ba800709dc0f080050212000c007869a800b16842cf85c50ade182400280708d3708045a3432388120c8c1f3464382b6033409080f70c851a5e0a58ac5019e068234ac5790b821292347c2c716b918fe20884408c2712bc20d861309fe13f431f84a48c27106c257861309cd1a2e25b83f90d130b1c5834149889e0522343c46f00862c3a2e7c4b7099e111c58f84a489cf0fc420d83e089a7133422584a4881b131c03e81fc874f12fc140822703d9008600a81ad0042148c1d343e3892601aa1d3c06b079e124a121c4db08e9008600a8021035a1242120cca3195612846594021813200840dd852304861ba412087528487148c04d809900ce01941218cbf19ae139c3a884a119bd090e04c85230136139c04c8021037609041218cde863317c43264243899a1b9a120c1b7196101ae2a7852a802b0054035870d0a461b5428b85210482143435c86950cbe15fc38386b90132023c0308065047208a460181e3196d090612186fb0d4a1a841fb84010481090e1fc83f104831bd460c86f8847f32fc60781e11989005614780148293122c237406d871e13c2035c54f0a4602640478239054d007e01081ba802b005429186ed00d6007c36f854f0a46025c0478bd108160614154401f80c2018c00f869d0e42007c34e86b30dba1b8404d808f0046005c1e786d900da105c36d83a705ca0e341618ccc80db14441f88ce704fa0184031814d01ae2de200fc6e1012e023c00f801700c6047c08383c90dba1a3c0c280ed02da0364613406b802a0f3437640158a46019c11f8149081a0a3c34e86e10d12005455d86de802b1b742008ce704fa143408383b10af618342da8ad307c60dcc08386dd0802339c343827d00c2015c03280630dd21b9c0e6831917c2314c2e7806b00da058c28082430482129c00a84d31bc51a2660c86df020e01940318c7d039a1b9a32cc2390559103639986a500ce0194206841708161c9439b8743039a0c5465d449d8bae0eda206c6a50e621b8428b806100c6053406b8bd10aba1cda0a4c23f081a052224dc41706c90526291828f04fa1434673869d0e661b741fc85870bae179c1fc806100c612740b4814b0292102c24d449d87f2019c0308431093a105c20586db0dbe0ec434483b6893b0fe4033806100c605341f5849b81ae329436f440d847e0ff413e850d081a339c57f440d84fa1434675865f0d9a15fa11fc5230d661034360868b0d36145c11f86c104fe1004286806700ca148432f857f0d521afc34b86590d92126c24e8cba8d2f019c03183b115a21b0a345c5170d4a1b1434583b10d5e102c361468b87f2019c03080630a42197c33386050bce1aac1dc83b702d2035c218814d082e1afc344c33b0662302a206c52318321b0c3448415081a1a6c083868a8d13306436186890d36041c1e2868b8d361a2c04b808f00c61b140c2816d18e91a2603080630d4d148e1358d050a461a5c344828f0d651abe033806307620fac36146ab80c2018c0a581490816035c65286c28d5312cc36446898d521abc35581ad0dc612dc344869d04fe1ab420083f70dba306436f46ad8a262dda355c6a90d5e026401081bb053a06b4344851704aa148432f862b0dfe1aac25b8cf10d591abe04c802103761ba414e825500c2018c0a486af0dff2f3c13b87228d53018403281fd095a150426384c50a1a345435484fb0a2e1b6c371869d08be09fc2018d0c8d53148432f862b0dfe33c439386a90d551bfe35687290d5309fc354469784d6341436a851715e2148c35c825504d6341436a86890d42145c04c806100ca0084031862b037614843328dcd0d2e07f410e829d038a1c8c12d8bc9024204945ec4697895a13143818cf10dfd1a2612a806100ca018c0a4814d053a15040fe452384d6341469c80990042148c36a81bb0d121a9437d8ceb0e66197c34b86f48e6701840318721882a1a9e074814c8d4b01840318c1a8d2f181428b806700c2018c67583f90cce179c34b86f9076215741db80d7029205340b4841708621bcc198833b17b6096c5f9469788162f42344c6950a1a1a8414286890df60ff46744695896a1c0a344c6a10a2e019c34b8d1f0dea1a2455d86f88d1315443448543081e1bcc037806700c21a5438180d9062a2f4a34bc5510a2e306420686f90a861a261fb8285095a2dda291c26b1a0a1c84344869700ca026401081bb012e023c03082550e660a740c28b99080a103c29186a50d4e01bc5f58b7d03862fba353c06700ca1a7463086a68e672f3c57446978132077404782390d2d1c8e030806317ad1a5e344853f04d6341439086970555148e1f7827d0a1a1b9c39c851708121ca426085228d2f073404b808f0d2e1ce420281848d2f025c047806100c609543568697030a103420787330e5203640378bca8d1309ac682872104fa077469c8689053a2e5c5cc81cd0e452e6604c8021037601940318c7718f6070c5cc4b978e4209dc1508543002e0a7404c802103760774030806504aa06cc24f8469172e2ffc0328063024a)))) (q (q (ReplayFast.packedGroup 6 0x104456a4d0d858e34326eec4470949375e1f983ff147937562898cf0983f143c60f4bcb8c562f2a6e7c4cf168d2c0e58181e89b9709ac1544dc79b8e0fcc1fa8a369b8f297c1ff8a409b83112c2534db98a161ace22a86b29a7734ec0154db785aa0f0a6dac3c3078e36ce02182e71b4f00a40d94da3857e1182678c4b119e1368602186509b3f133c18c4d9b82760a9267bcdd7073530ee2f28568863312fc2878319187519063208d948b8b08042e24cf18a4233dc6784a0d8c5633c22c7c2c9058e2832211c3d90b1e108a5a3c4b1045a1bec678431999e20c645a34ced89fa33b26ccc4cf09e52d1e22384f303be2d1c6ca4a3984560a0451c4d4d9a9a12bc25a84b111d9365e1fc884c9b2b111c2534d0d9a1a2d726c9c3f907e22972313c3f907e229622cbc5970c4d04361ca810c9b1f112c28e84cd08eb06dc23a4c93856e0b9a420c841192536362878c3a97ef2fdc2304d6d897613546b64d8b845213da6c3c22909e51b2626786c89b0708a43944d81899e355a6bec311057e0d7a327c22b0c9d18461338d2e8c0f184430383b69aeb0e441c68a1494930ffc5244d71844e13ca156c53d0559146e267851b0a9513d619984f4947305c414d4a2b947228aa677c3b119dd295e26784f09457295c1fd83f11455295e51683f514ad35be227850a980b0ec46024b5596aa1482383c707095e12d44684d6d8452355a540c3f907e62a026b5c3f907e62792672c06100ce023c04d8ce49acf0fc452f4d65889613342534915882a24526a1c189029530ae615836681bb03746a181749187133c3544613862a184a460c8c1096612d425788c29abf357c54684b511b9357e25784bb11b5294652884b5095e23e2462cd5f096612d44624d5f91ee13045294d5d896a12bc4444d59895e12d44734d5796a616f26aac4d509e12fae2618bea87cb04041f24a51956212ec47b48f587f20fc452d48c19182294426088f49a9f0ff41fd8844887f0ad421f48c1897212ec4604d4d9a9a12ec25b88ea9a9b2a9425f88f49a9700e403f413387fa04ca6a4c3fb07e228ea6a3cd4707ea0fc45254d4795020fec5204d3d92920a344f64d3b88ae142a69cc0bd00fd34c602980fe9a4f290c1fa8a7a9a4320ac1f8882c95b32b6464b4d1593ee0ff441b48c7880e010c01f83c2909b231c1f888c89097212c1f883f71099212e52b83fd1095341669085bc96bf12c45af8b5c99fb12fc2bf449d893a18c242cc40110b133ae1f983ff1475282e16482c7141533a61f983f914f921661f983f910b1339e1d88b0c99770b245834a3987e60ffc1fc8a3898eb31d43184cb987fe15e2406c3f910193296222851519f12c362888b0c8c17182c2cb80fe908312c44204c978896136c2524c93992612fc25e88c0992723ac2608a4c908312d425988be907f2104649883f07f62132649c3fd080628b2420c3ff07f210044204c918076020263bc857080628da63ac5d70775318e15e845898c30de41944c5385720dfc1944c51851a24d261dc447096230d6686845e8d2b111c2588694985f041c5474c2b9afe0de41b4476f82de1dba57acaf5085d309e0138d7e81cf104c16f80e68c8319042f88b5c9847009401381db014235fa5f7c09d013e2fba60fc4b715fd306e080814a98070e542784bff9b9614825fbc5d70c61085e1c0821717df076c0148d7e97d70b6c0a440c381860eb256cc51315b12f660b781388b3712242cd4bd7872a17725e7cd3f1797192c2784bc994ea13545384a9b899e136c54d4a73899e136c53944e78762139a5dfc0b90b392e6606c855c972f02740c443af875e16f25c2c4cf09c92df614589b496f3010c1b44b6d82ce028a5b3c4b70a692cce2238b32968f2c6c22f4aa9895e2aa25a1c2c716cd2cce2898cf8963f2b8c57e4af78a1e2bda58ec39509ed04ce0b78132961f12bc258886e960b12bc2588a9495ef12c422384aa95d32ac425b8aa68d2f104434b40038406000a47ec15d11f91c8e25887228df309fc37c4613899e184a347c4b10d1d198e05686628ceb02b433a46098412182223dc36d08f51b6e01986da8d4f105c35345f9814e17e2568c05b0a5a017c68d8b1c8ea714b408d80271aa6027c3a8cd7f01191d0e1c8842c8c7f05fc31f473999ea07a2269c4d31a7e192c2794737897e2cc2398c195037d1ca636284f68e4f02fc042472599ae337c2508cbe8e470b245ae47218e421c8c25c84b714991c8e3908aa5097a2942390c4af096612c45274707919e12ec53a46ff8f9e0fdc3b346fb863213ca0e9c0ad06e2074a37cc3f71a611ace22b802a89cb144c359447b85620cc418d438388f60e0a0eac19d03a9138e27180a109c916ce2228b6d09aa16ca37ac03d00fd1bb625e845c8dd312f467c46e7827a0202371cd850b16160c06f43b787e60ec41db45dd968610c22e2c5dd0b8a2dd2321c3dd0c851b862618cfe88730d0c1d44433887210cc2a146df82c6361236ec22b05020a6a21bc43707591b6e09380a900e5032e01b80ca8cd700cc054866a8db30f5436ac41307851b262de8b5109e1166e227846e8b23108c2cd85908d8b2d442de46c39b020232360cbbf066e2e1235fc3f319491ace2908b330cb91abe22384b108bd19ae093866a8d57104c58246a98a26152a353c4c700fa0da2335c0730cd60372352c4bf08c1) (q (ReplayFast.packedGroup 6 0x133c5e58b5c9cef010473b4ea198ba03ec5d24dc1845a33123fac3fd0fe9285626d8dc08b1f163c50a82c514693a7e0aa81749a1b12c46864dcb8a9e372a40ac8150fde09ec3f64815850209f440a4bbb850a09fc44f42eb8a220baa5dccbbb06662ee200dc01b004a03b25a4c0e501c21aca30bc0410cdd021605d808486d30da42048d7f06c118262678858866b0cc419a86168b870dcc5a4418f831e170c3044d65839a359269dc245164b2c9469d4117819e045a5f6cbed066e327274ec0bb007300e40404e9b849a1b0c2854e999482130446f4b43896e2d0a00cc025003206ca74bc39109e13a5616486ec85bf0b7c36a425f848a097a749ccbf04ee322a275c24504ca0a9c15484eb04b93a46141827b103117fe20080d90bfd3a3e29e82a683170e8c0c54e8d98ca30fc07c8bb29d17059c0c24e89898e0ea2743c51307860afc5af4d65895e3592737c2bf06223772702ce6f08020ff45344d6780560b547324a819502359c534449b898e126a630c4bb099a112c7024b1186de05942e947858f0a0a341478796869314fc0a7423586922c4400e8c60842308446e18e5104693a160ca82b69d0706b424c4d9d875236441d684c715a906f60cf81bc860b0acc1824d918752103c1d640f5818a03d26b9c4830a152efe1b8820d1ae503d61098d9c8017082c005400f92020bda005c161008e096c0058d730ab2364400781b88017002400580f4967f13bc5df42b7856e2cfa182c305070538a6697891b807e03b2482c90512320a3c4b64905851a0a2c482490792360a341458906989738a443c828f1119311e48b828f12d50d2e1a5867a980f092c12f4111881604425eac41706bd2d5e5ab8c4697a72f4c625833717a92f4e19d833117a52bae0538aea873b0cc41ce4bf5980e2fd45c347858f0a1e1a740c28b187b0a344814c39987a2e3c0e18c3891f70a3447d412d825a0e9a73fc4c308260b747194e7d8a5a10142a146958a1e1a5273dc4c719fd381671681cd1c0a171a73cc4c319ca0b6c7194be9824a2fa273bc3bf05d139d62678e389ce71a1433f83649ce3130c23748179ce2206c1fc88169ce30ff420089929cdf215c1fc886a9cdb0ff41fc884e9a430da41b282bf0622173a4f2cd2107fa0fdc4f24e37850a0ff42bf435986b22b3a28ec0b31c6d121e24382ef093111d628e847496ab112c2668b549cd70e3c58c4e2d84fa38b2734c26b046d2c1e5838af08caf006c32b4ba1816202d405c8ba0992b02cc0578c948d53106c35440dd8192055406e4e67819e0fa2732c41507852f7e093812117bd320e02e805b1905246e4b7828f123533b60ab80b70a89152e20d867d0c1a33b42a54c298a2210042bf4bcd979a30a40918c2c96a32d4427b401f803e028a5fac1c317e9398e01182e6984303346c2410b819a042a5f0c02d00a92e46048809f0751085600c8214971730845c88b8a863b017402d8be0842b009c17340ef82aa0c74077419d833a08540dd4e6189c2397e1228265007e095a23dc4f108f6365272ec4d7083a152a72dc40116ed0e761b6839c986b143c5bb84fb186939660748d2e8c17182c1dd4e57899e2f2c3574e55934e0a3c4a54e53836a0972728c2651a5d393e13f857e95ff143413f840315fd11ce2678513089616f433285bb08e5393622385b908bd392e26782ab043a355a694c52d1a512f3e5e784a49c33010c70c43ab86920eaa2eec16d04fe1772724c1670229391e0b18e14984303f407d8c209c8b101c1f44e438c0a17aa3a1c3fb0e85362605781731b120152720c3f915e92d465a885209c7f03e407b8ba29c7b08741534e39845212ec6ab4133850604ca2d9c5190b65388e07b8e389bd3102c7114ddd80fa37a26cac4b11bb921662588d948c7f154431f484b90b2212a5aec4b116b938ee20283e89c43102c71043639a3602321b0c3630a820d8271cc1551c2938de17d803100a933f62878cfc9c6b143c2bf4231846608c405146f980820b922d2c3f7076203641dc85a50df112ce2598ab10972294a259c4af096629526a1c06300c2350a719c06100ce0d9a718c45105b211ba001c0ab0005339e1f98ce6972303f407b8b90958b05fc562478585161e125cbc093172d38be0b381a09c0f004c04646078362381a273c60709cd292e0a7814b01c2292a592c245164938b60e681e499a70b641e14a4b80c600aa51bca4b14d20fec51b4a4b87f20ffc5254ccf999e15246694d43811e025c6a14e1980ce3862715c52d1bd938a6146828b10ed389e45283f9115138961fc843093930fe41fd89c8831303040c44e2381c2044c0a64e2182260fa270fc2270391354604e8d508cc700d43314e1d832e076270dc14b029e018c70980cf0082023470cc2b50055385e0db8a629c2b03246c24e138052009429681a1013e1b0a708c24504b9383e122850a9c1b0c941af4e0b8816379c1f4832902263442088c11107d1381e680824d1c0d37b6125850a924337b44904e0781c2095a47dc28b11f538162da84a69c030acc1264dff82e2377a6fdc9e30516266a6fcc0e10055093612382490055092e125824d005524864ba828f124137de5db8cc51beb070c658449b80fa126a0a3c1470a8537ce4b3828f122537b6146828b121937ae068850a9bd3105c5614de788160f9a5accb591631379625c8b769bc3) (ReplayFast.packedGroup 6 0x327e4e984c1116113162628ad4948b12bc25d88ee946328c452283ff14c529265248a6707f628d2524c3f91491323655584b511e120e64028440904f32440fe47f19072209c6ef87f0991334042288e0e989322ac13e896c94630fe41fd8a3092df22b413e896e902b2054624827f050a223263bc029003a06ca637c3ff14c131ae12282651cc2097262fc2451bb53156140889497c703ac5f14c49850620524cec3f307f2267261fc51307e2106c6914c0d84fa26e2604c2651cb12fb62608cf497c7038c0154bdd88020fcc42d4bb987f60fe45174bb59cda10044314bb1850630a2508c0cf01d90ce619c86a4940f284450340f7899e3a5a06ec0f701b92e6e0d5802a880b14b42028ad4971b12c47264b8384fa33f25c0c55319fd1d0e20d8742930715446d5496381d216f432f862b1b463992495c92b121f258c48785bd0cbe18ac14786af124d258e4be85bd0cbe18ac357897e925724ac147898287cb105c1f2492592fa243e147892491f723ec48788fb051e258a0d1c1a303b118b6287862c90b318a42da885896db069c0154b65829e00f459c4b5596aa1b06360833306623022360cccb0676302a338c6710d820cc419d8b8296ab303466a833719992ae655c814c967f093c1084b1b805a3622578c22d0ddb0a0c0b5829a89f70dbc1cd449d898e2ca21f0c3ff05920f8427d84fd093a1bb255fc51915e10f9603e8ddd029a0c441f241d583aa1aba2f8c5f109fe117a319c4b71c9907560ea8632942335d45084abd82de1ef255cce2f029d28360b3813b030521260728df88ce32ee45c04649898611f22c1c4b90e5116065c68b9b16fe2ebc5d880cb176915d62b7812717e913362668cba8aab145425784cd16a50f8625e83e0894305640ba42c18962283210cc27d04fe200a108c043157101b625c806c84032c6c6ca41f5993a32340908c4883c3018c5b641d58b9a38b20e8c05900be2f8a0cccbed193d063e113822d11f1046e287851114dd043e147897281e30fb420c40d398d231b45ee8c55184a31bc0658c6a817b14545aa40b595362a72055c1d504b902a6048809f07590206023804918bd01fe63b840107fe2122038c371167d00160788c3f18ca0324040807100c202ec03f8cc31a5e095c01d8005192206640ee81f5023632f4644820102b63a340c78277195a06ec10c8cdd0152162c6c240a99aee356c0e8810f09420f5c68d8cd480ff01c40788d7880e330fc60680330102319406480f100fe077412b82491c92322409280a9198602ac03840a9810203c403f8257049239246448d2f03ba31940f78dc31d1a32f40c78cac80ff30fc60680330102319406480f100fe330c0608211195a3a3455e858b0b0602a406d407f987e30340198c6500fe07540eb8cad013a096c05a8c89024a3a3406486490ae902d60788abf04ad01fe6068c3f010203c465e807f015304946448e4901a6095a03fc1e1015630fc0198c65019201c6038856d0b0a3a3406d400581e200ec002807e810330fc6328c9901ee03c4697825701523034030803b000a35e40408cc3023602d46448121176600bc05e40a981ee00cc09380a9017903c60788c991a5e047c61f8bb3005e03f40578c65017b055c06480db1a8a160414c8d6119862af46e18cac800b2d9404980bd19862ecc6978005038632b208dc11b08123a7412642af85a2365a078cc3f176600bc697811f18ca3a3406482af01b603c464442af987e00bc08f80c901b601342b285850ada160402282571a5e04f46068059014e2f84038807303ba3afc7608cc3199a36fc6e182c1197a155465640f18b02358407882af0ce232b40ce8cbc9d83066402181b308d6336a75fc0c9015600cc06d85810b0a35842b6807103c232f40ea8abd19593a5606283ac8deb0ffc1648c751d290d961b286f506bd16960b685a49d4f143c25b8e4e9cc712dc75344f7872213da403c0171cc5112e22584748c6b010c2358634839f073c145828f100d0dd61ba855898b703543594075815201d2619cc331c7e316a75eca610962299240dc17102d6206a75dc9570962257275cc9fb096228026b8cd710fc612c43f34d71896e12bc3f0420b8416082465145878b0e27cc433816b0fb120e63b1882702e220e208dc0d3023532ee25d8d708a3312f465d42438a32090a74ec32507cd38b625a8e2c800705740014db7898e34a264ac4131b6d02c60588c9497c3029c5f043ab86f20eaa706c40707cd0d660a18e9c863b016418e40bf817e0d62184c3090931360e25d8d829b2f10247064d338a5a142a577c3fb15dd34b62128d968c8312c43204c0587e63012673c2b3078516462c88e148dcf02ec3734c21807e34b2583c15b18410b9e01e82b5069e0b9a21cc37908711dbe20784c307460b6c1af45878b0e05b40b888328b0f1dbc3da43e187f60b2458343af875e34ca19ac58719ce176419a83e0885b10b41f0838506222f5258bc431162e18821aac3550cf53ade18583829d6b03643054eb3891a01aa758cca10a52326274bc4b91d2d04361fc810c96a72d4c2904cbb87fe32ea2ffc5110bfd2bce06c8af29d5f12ec3564ead89aa3aae22284749d530a1425d85569d4f0a0c2ab4ea589121a72751c4af1b012abe7518aaf09b62ac2751c4cf09aa2ab2121c44b048533d6142806f080633d40f64bcb896e))) (q (ReplayFast.packedGroup 6 0x36413f85a505d6285c6db8a0a88bb12dc28882851d5217c42ff410d879a153c135887b021a2a4c3f0886d072a05b402980d91c4a165c07f410d902212dc16388811b6e043422e4881874a0b8c6668395071e291a086c88104fe219c086885c910326ac4d0810d8836043243dc5111022353472d82a902d211745eb8a9288bb14442bc85b9058e117427f8b0c8bbb17745014855874a00122eec3cf0bb920a616180d90602390c1dd45dd879a271450089f3072a20a42ee89f9106627cc1fe85870f6a10c430f85931a62035c06c86ab13bd17764e28a0113e60e5425b850f106627cc3da85dd12e120a64e28a0113e60e541d28587030e3ac23f9ca5d07ee21521fac7f308060fd43fb47f38fe60fdc45d47eb8fd6272c1fb882890f318ac69f8b5d1afa3652427cbdd14b20fdc42748359cca092a418c52f192e0c446f34197881a1a9c24d81971c323884611482d90fa0fe44404811992a0fe420088668fe336ac1ff83f9148d0f9635f83b701ae0f923f7c4b50d591fae20183f510551af635e827b18a9189e638862707e629ea3c5c3ff11791e1e1fd898480db133c03647779996340235ecd77115115562aa8db1051a155414789708aab1af42aa87870f6e1e4a2aac6bd0eee155440885bd0cd2178c3c582270dda1fc23c5c7eb15e222222aac7770d7a147c13688111aba08dc41682d90aaa0a0411386ad198a1e2c1e5890711f51e2e28f87ef0f151556444822d1b821554442848b120e21ea416cdd5120920463bb86bd10f239d448f47f18f6e20423bbc1ad0eee1af47308b3312ae1ede1168ea28eef1af46ea81ad12311af635e8cd5051a1ddc3db46bd851a1af23f7c48b07a91af641a84af0d7a254428b85210cbe33543f888150fde30a451c47f18a3e09b41e287f08fdf39d43f747f1846e12bc28b85210cd2178c33285bb0cbe14340c38d8f10621fc473a88a08fe31fc43f7882d072a360a418c83113e2122c6628c9b045205b445449f193e238dc45648318fde20c4114848b198920d614686bd19aa17d428b8835116224f44fa83c51b7d1dde73a8776920f014c5d446bd851a241c4a885170a4219942dd851f04da33540878d8f0796371473a851f04da1af417986069b8b08dc24b88ad0452331266ac1ad12a1241e76289510a3e09b448381ad046e33546e0830b07a933564b98cd4920f3b144a885170a4219942dd851f035a3afc6c78dc5120d3afe4f089731d7d3b164a8851f04da0b6648a873305b2181a761c28f13652546482851719e1090e0db8242914322a4450816d129b014c5cf421181d2084448a493d87fa1ab23c5c5bd0cca19a42ad85e30f160fe44408951099a25323c5c78b12793b063f380d910e136ae51983fb14c92afe4d88abf131522c625a84af1161335628b8cd51b56081425a828711393afe4588cd5096a081275dc8a513c227746b289669d3b09ec140888e9ce3228c13e89649cdb12d471b40bd895e02f2732c4091d39386e29d8e1a9997114466541d180b6074208dc50d023510b61f8842c88f712dc23d45dd87fa1772102c3f916ed01c61028070979f12bc5e74e57896e395a730cebb096e12bc4aa4e5b9cb60a1413e88209cb7226c13f87fe9c9b3934452827d12cd3936140827b112138be71788af04fa25c2717c28104f6226a716ce2d115e0a144194e2d85020a0c3ff4e0b9c1625c413f88329c170a0c13d88209bf30bcc1264d4984a2252a693cd491a4d324e2de86330cc924b60d58c928a070b1c49643b58a1a111c5af83b50a051d2e3a5893c9bd7254414789ac9bb725441fc893c8faf1f5c1f887da9b7f278472d8834976327ec5368bb110dd36ae4f0893d050e26626a7c9eb128e0a1c4d14d2d8a5a2f446dc4c9594ca0ff44294809901210041f9880a901324d41fb88089297325416f493992720fe44a54ce991c20fe446548f599d223d216fc24717c60b7c1264a39851a34b23c5c9370f16244c51c887c99fb213467e8ce9039a267267ec8f5039a33ae4c883f1132531c63138a6091eb23d45324c6f899e192c71e84f294c7298c42e83f51089298e1fb8403147921966a78cfd0806291a417c17f08222b14067814a87cb0afc1f2481d905e20741428896905f09f413f87fa904720bc40e828312d92006432882304fa2002432c27f050a2272417c27b04fe20ba3a5c28f133108f63aa8ad70e9507de0fb823c85db0bb4126485190a20fe4200886490a3298c1fe88509893312442983ff10893126200840314652fa60b6843097bf2f7c42a83fd14cd2f7e1fc840110d125be4b7828104f622625e6cbcd17be2fa46384a2f99d628bc1fa8a58949f293c62449ef93de0fe44ed481f977231bc52147fd903e1ff413f8898903f0a1413e881e9b47368c3fe82811061368e1418285115935de13e896a925f35dc49783ff126d365e4a783f9127535de1fd83f9125935d6424824d04ad2036406893707fa2022696c28f12cd246e12b8019123533f66a78866976b39b45da8a60908f33f442383f510bd33f620183f7147d25ce4b9827b050222724b9c8b104fa25ca67ac88904fa242a66ac9f512a20a1c4d6480d88022032527c27b0502225a46ac2c3149d119e233850a909b34b442683f311a9332e16b8e70998737ac0764c8d807600fc0a74a45948a323265ec2dd1ce1114e69984531c15) (q (ReplayFast.packedGroup 6 0x1f84098812f095504a66278c4d02c60dbc211411d8336127a077cbab171e2e9c5e18b950f922f1410180b902c203241b7800b0ab2017c3728ad90dd503561508d190db20f5402182d50ce6131c00c8db905ed006e007825504d6006c058c6ab009719241ea401b84d60aac2a8800f04aa1b641ea84e90036093c132804b1ae61cc2025c24f0a46010c00782d5034e00ac12a80d5018e0ecc15f826b055614fc1b18265052a03bc08e80fd0162070c1738ab302a235c461c856f00963514094812b1a1e1ab43f241c381fa031c19781c281df2e545d58b8f17862e8c3e48ba11c7e1e243c9839501dd13a6155855104d6003c12a8da10db1006e291826b0556154400782550db2010c1ea82d504ca0d8c29e853f017e0d0c00d81a70056031c0fe819d03ba0ecc19780a901fa070e61c8bf50cd615ba07ec0fd186504760e1876481532e545c78b8717461f2408e401b81520e141ea84e11c1a2acc23281c300361daa07ec0fd01f63092232cbc5171e190c5d1436383a60cae2968362801f003c1e2832b0a76119429c85050d0e0232232c53b001e13a4127843515aa1194285453b8656137c12a800f09d205f41278523086a2b5468584c9120206ac0158c5301aa2aec6a9432b801e13a40c08c9104aa257c0d681d30ea60cac1ed854709da38740928003009d074e4af824f03a513a6493800e887f1f6c5ca41d39ade25420dbc1b71245034e2d089191c7e0bec5c7401b8aea30e2007c26b07aa006c21f8d190a76093c26f800e810b31dc17b401b84ca10fc0498d371a3218541d9853b04aa093c291826b052a0bcc36183291ade142c04281dd035624b435980c709d2316c37380d3121e006c4628a291cae288a069c08118722fd401980d30fb6014c0b086e281a72e545e18bc7158e19c40b081d2810b34640498d3705e61b0c6b783290c2a00646d980851b6a0fbc4958e4918722fd4069897100a61e443b6825b196925c65e18bbd178a2e740658bc0887f093c21f897f08ce25c24bfc537055510fe29d824f087e25fc0d384df0a16240422c497f89be31dc4bccb4f0a1510fe127852312e2085432b8043077a0adc696843e92e309541e1853f055514ee13583d512be11ac2318255049e0f0c29d850a92bf09ac24c495184d6125a494cbd316ae31120e1c92901f203f462b81c318b124a64948c31038630b2494cb8b01f6070c60e476b8ed61dcc61f87688c872e745e086431729249e2a882aa8b432f0c2d08ca08d670bcc3598e9a923332745de80fb18d1241e20b8b350542342247bc37b075923165148a0f0722287245ac415082e0b8a0ddc8b5012606ea45ece3f172910fe21f808c8fb731b417d8c688f932e5412d8ba68edb1db43ed838f0f9118860d282a6849b0934310476d871a0e543e643c187820b546728be28ecf1a3c4954765921e1f122c1c7710ee61d941c785828a07140c49847618ee21db43b987610ece145c5a148b59ba20aaa3cac04105d103c668c81e106d20ca407847918f2a1e443b08775050a1fba450c03f1a16142c610845103651fa623588a0836f06dc50447e18fd21f9c3e187d10fc2144c5a148a19b4e0ba2440cdc3054d21ee013801d01d9024e049809d030921ce060883b96420612100c2010d5d20a605781768fff305c17d8c108a4709942914781818a25e236ac4c91a720d82347ccdb176e0bec6684659898619ca22bc0a1012a346432c44558a12115422b862197c6095a30fcd9d047117fe20080d90bfd182e0298b928bff0b1c63a868e8bdb073446945dd88020fcc4304593871a2952175c929051e2602086c50f1a19006e2ee810d079e006c4df8265037f0a3c4af401b879e0f1c3ad801b1cbe38a40138c0680370f3c3f48873078e29dc06c895f05de2abc2718c43003606fc1758cb28603124466f42eb836e0bbc556410d8bba0434175826510e62ac42ff860b154e0f143f48a2700a62a7c1fe839502da10c430f85930bda34c418080d7057e0b1436a8a528bff1fa45138053156229dc2ff80d908022a9c57482c70c332fdc1dd460b878a289c3f48a9f07fa0e540b684310c3e18842c9855b1a62035c35581ad118a362c47b45ff944e1fa453b83d50aa217fc52984c308fa34a44df8c2f0a4917fe200838f10510bae17583c50bfd0bae1758a2710e61fa45588a9f072a05b466d85a5193517fe1758a2710e61fa45588a770a2210042ff81ad14a223dc72d857900a608a46e681c88bff1fa44398a7701b2289c55382c7188233442f8c0411cee009c07642eb8be23a0c1e28a9f144e2ac41ca887307fa1fa40b684310c3a294447b82851c6e0bac59645f18be2257c72882451c52006c013837d0a160984231847908b117c614789be821b09ac2a7810d0a560f2462f8a751d8221c41e68a9d07fa1f9c0b68a250be22a9416380530c1517c64ae8a250fce09ac0d48489037e2aac02981b71749169668c80c2821b0f2408645978e6237da175c1691a32030c1ca8b6317ad04361e6826b1022317c08687d110a62994509816d072a014c218861f0b2634c406b8005015218645cf410d879a153c135810d035a0bac22ec97f051e249a175c5111022396c154816905d612b425d88c11a5223943ff87811136169446d42eb97ae253c14789aa821b0f342a78811021a1f0c50d883b143e12dc22e88b512fe) (ReplayFast.packedGroup 6 0x28843df83911d19034e5038e8d0f75030625680c101a6118431885cb0bae0bf417f80d5072a173c02987d881ab37ac3a583f907761a843c9828f0f51030606080d3818a39541ca8e8d0f1e0a3c3d140c59d86255a060c2c7018203141ca8e8d0fa21dec0ea879c818b29d44cc81d511a103064c988c903aa2992058c2fd05fe02a6029876c80ef01dc0548bb901620e5458b40b191aa29b2054ca610586290a03bc58f00ee0b1416383951d1a1f1a049c01b001e0842042c36116aa290a03bc2c5058e28b200dc32b001e097c00d8551001e0f3403b81ad110212646fb800f003601dc2a881f9055210d456a40778036154400782a7002a01dc00782570492142400d8d791b8615441e682a90182392411c8e3b042602a468d80850c9206c43c08df9092e001434780c501a90216243808480ef1a0401f82530036003c03b8d6f078a0a240764077878a246a00dc00f06fa003c03b854f003606b4069401b801e01dc1f1800f00ee01ac1e480e30126095c0d5801a8127024c03b800f01c606ac07184c700d612241e48df900460ba405840e38a9e034e06982a680ef01dc1ea40b180c2046c672407780ee04a40d38093098e0914728800f0826142c07183c11c66115407885a5016104a603b8e5f1ca2024c12283d501c6342c4508e7f0365046e033808f013636441b040ef84322eec41240eb8d023a5203bc3d50126003c20980ef0236125c03b894b04ad01de08d8685082603ac071877700ee0bdc2cf867f012a069c1b2853d08ad01de20982d518ee0bc40948ac300ee3672094c35f06c214f426386d51b49046e179811a81df03bc00a411b88aa0b7c28540f19a16228415b850b1842131c15e835e81df131c6724093801e024c7288e5f048a03bc2a783c90d3a330c13084790c4103be0498e5f1ca2003c1ea82451202038c685859f1ae60982058c25d034a0a92049c00f01620f24035809309261a1423184690a162ca4124841907da39246e540938a9e01ac1e483a509120bcc1718dcb01260a9c6bc80d3018207e40788b2881ab32cc2a48cae80a30e94028876d00a6182c5d2825b01a9014666e8cd918ca2ecc656837700a2002a06acbaf16fe2ecc19d850281a721cc15440c58d8206da058c3d5074a003c06284970162095c010824901aa24ac054868e816302c407580e301a606b45d68aed01cf094c28540d384a602c407580e3018a02140d389010b3d02163408084818b003c05880c504ae092406980e7035a2eb406a40e784ae0e94495868f0086201c70040d384ae12640d681b1175a37e2062c00f074a03ac07182531b7235bc40384990ecd02c61ea800f0162346415240b1801e02c412b824701a606b40d580c509320934179859681a7003c12b8249002a034c24b808501ab3404718854119a5034e007825704920e9406982f3015234043b340d3893211ac0c683c28163094c07180eb001e02c40d68499018a36e42cb40c580ca023c04b8827030a0ab2058c0e3002a2282054c0431c01012e2c08004801f0cac007804b0152154423e8cf30162031431f40c784a2185a062c17f018a031c0698239157620bc683809d034102c600789830153012c007826b0152045416e83d48153003c025852304d602a41ea8b2f01ce352448380190336359a025c00f00960a7c05880d508221a6c07740d5801e012c14f80b10236035423689108237003c02580b1035a1e0431f80a8822b24541ea40b180960a7400780b1116a0b8c33d80e916c902c6025800f015237840588ac503f603be3c0863e8163003c02580a9053a37840728b39016208cc31f841107520de45c883e70d2d02c62648de08153003c48a80d48097012c05880a881ab09ac1ea40a98a46012c10a8657049e0ada025c00f04d624544c183d4801f0cac007826b0152035408a811b01de349402540ef8152003c14f826b01de03541278043023b066c0d9411b869a0d2a08ac35706a90356054800f053e09ac06a86490cb20f5206ac0a9001e0a7c13580d501df33cc263867307a90356054800f053e0a7413580d504aa1b64207844081ab02a40e9800f053a08741358265070a0314063868104723a5404e83c51576354c6a6892b04aa119407e87610fc207d406a87291cae1f9206ac7e3058e1f4a069c35d06b619ea063c347068a19ea058c24f08cd02a605481ad0152003c1278d6f12020352054c00f053e02a417183bd0a8607e46d940a983a6003c14e821d0a4609ac13280b1049e09546bc8dc301a607740d381ab1256142c48080a9087e00ac07e87ff018e160c22c81dd05ea08c462981511b0a162c6bd85f91252049c0cc40d3801e09946e18d7904aa074c058829d043a09ac00c80ef087e034c2c184c90cf60fbc3c8811b1646045208dc25b179903be0078265043a09ac4878a23107a283c45b850f17d902c600780c501620dec6ce40d58d020bda058c781001d0206491828f12ed006e23b8cc2801f0d8c26f800f04aa09ac058801b0542003c127852304ca02040ca8d370e6206ec05082f319e600642708e851c9200ec71d8d7f08760d82040c26b00360a841b1800f04aa093c291826501aa10941e2840f08fa06040be8cf30876046c49584ad010203bc08e8043007610fc3ff83611596142c1bf805906221a1468d8443014612041eb81ff0436072c09480f90ec2))))) (q (q (q (ReplayFast.packedGroup 6 0xab426f401580fa001417c8295023e2cd412a82ad002907c603e84c7000a1544679817f1c36062a05ec005079600141e3845b1a9a16f432f862b017a144c3a58deb07f2081467a81f10d5e2e0c4de41f1851e227205ec0bd08b6353428f85bd0cca373428981f1033208a416141f19baa36ba05ec45b1a9a16f433285bb0cbe18ac2898211017a37ac1028cf503e2093c0fd41f1888a07c205ec5bd0cbe18ac108851308b63534332855b0b760cbc00282f905da307c1758b5305e208a410a8887110a09bc05e42f19d5637540aa42ed87f200841f984e516a613c4176836f02ca080c05c873f0e82108a175c4d5099e05564db827d11dd04c62de82eb099e197c332853d0ab604c207acc270341005664d8bb7002a319c6078155163503ce48e80f501e6126a156c30d061e1a9a108c2ad0421041e0838c0485d738f475141cb8aaa37540e582eb05fa0bc4002828f0b7a19942dd89bd1d5a0bbc4db42f188b60bfc178827f12110bfe00284c70b7a197c289855119e6101429283d105fe041c3d38b99132d0bfe54689a114b6100475342fd901e0a3c41042f1929e398449e42eb8b7a197c31586af05d50bb62898b5f0b7a19942ad865f1a7e133c5c28d8109e211ec05c836f0bca18ba175cdaf0a2633c417585bd0cbe116c6a682851852143c71b800505da0aac147894e85db265c1e889aa858733e40e284cb08860b0a175c51305be3754147880e85bf33c4410429f853e0fc41fb8868853f29fc1fe885e82431afc60281211611072e175853108b6072c16f850f0a2616f467c865f088e0a7a175c45b05be0bb41758c3485db116c39042eb966621920e5c4bd05be144c2de86e90cce111c2f3886505d62bfc4d587a7039626f2175c5bd0cca156c289886710e23a5c1c885491a450b7e2aa800507a20bac390851319f213fc2238a33108a0b7c3e542eb8aaa0bac28b8005097a1ba429084470cbe18ac23082c905da30d41e2885304fe265a176c3d118910bae00284bd0a2616f4374865f088e18ac23083d1059224ea174c55110710b9e2578e4a85bf100457941b7880e3a1a0d2c1b70a260a3c0d240b181621aa216cc28f12ad0b5611484f6858706d424342ad8e6e21f4147889085570f2c00242a98a5a30646f642a7897612e4451429f90ca2114727898a853b130451f428988e61ff2139c6c501ed098621384f084b7100c1a042519a661144229424f84fa23c20f8c28f03e226e2126cda31c5a11cc2fa41f1848607c423a424982c61642123c8e707f22342119caed1a65070e587886c831f063c502818f0385079e11481e684372164357421987f60fe445c41f59b7a34fc2bf81f519dd030669f857f0a2213e453b80c1094d085635789088423375453841fb93662cc44dc41f787a200120fac27319f5074e1e3800483970e445f441c3845222ca0ddc1b105d906de4aa893b129e0f8449941a5957e265a0cdc4bd146906661148b52831b08a46304181845a2ffa0b8c171106e09fc4ba40eb897603aa0becae909622aa20b8c28304f620920b0ce530b65057e145899882970a2c448413189e20e1443c412f8fe610041f9885e825704ac25b84bf113904ae44b84bb136504a61fc89a6823b26b41fc8998823725ac1fc8966822b0ffc4c940fd9b2629fc1f98a6681f73a04623406b80d603ec0b8886a81f71ee4035883681e30a2c146890a81d70a0432740e3877e17c2028c0510ee5035607e88bd171d02d605a80d384fa0a044ba40b5913e09ec459402181620fe405a8a9b0041030653b85ed133502c65398bc8815314b40af40939d3a39c2047c5dd14be0fdc42b40859be60a2c14688fe81031b440e6870c80ef3384462406b82da05ac4fb40518fba05bc3dc404b957a1eb2011c7af08361ec2010c4d51531007e37f840107e61da200dca6d0d7e2a1200bc53f0546052a00acbb7193603ec633400f93820a3c4b04005801e006c57d80050036003c72c801507aa1a7472880170a6e03841228e5f003e1224310825c803f124c00f81a705e63444361401f8a5a1a0463b8750802f14dc1534015800a006c0078e59048a397c00a81ad0cde045434e8493048a344a00ac01b000a003c72c83d50a9e13aa002c01b001e2bec1958005035a003c00a801b000a153c73d83a507920b8c00b8051004211c404780970136026400f80610046012c035405180ce01845aa871e80970b8c1c18050802f006c00a8005001e01ac01d82f30925005600d8015002e008c39982e902290056007801b000a005401dc1a7035635d200ac01b07aa10540748ce6800b003c040854f054e006c01d80810a9e1b841d2800f00d60054303801d0d020214234846b03ee2ca42058dcb027e004c03b80050152012a042c03b002a006c007860708a2039a040c03b0036003c16c83d48077003c049803b00d60f5201dc03b001e12642a782a680ef2d54040403b8036003c01d825701ca047201dc093001e091c12981b318ee03ac59f803b01820d844208077125601ac1c180d280ef024c0758253167e091c0d9803b06c2087400783d51b9605a403b80b10bd6172c315865308c2021458e80c48183094c59f801b001e030403581148183094c04980eb167e0c4410e801b001e126468d840b1652030406a40d381a6333a06ac92505d61174267820081a7034c04082c91432) (q (ReplayFast.packedGroup 6 0x77447a8cfd1d46075454040e581ca01e40ee8021046e044c08d811d0332089c75184cf04662d1c094848909c6099c66341138042045417681fb0225045603c81dd004208dc114828b034a073475181d50585039603c81dd004208dc08a819900f20084072811b044e04741f78bd11d46133c1198b470252092c2718cc8822b06bc0fd81148427099c66241fb80f2089c12e80e503ba14b40108237039a07542a986e103f60d146ea821283f701e40798ea3050d07561228267015632da0d7c3ef17a20394010807904ba0bb411481a51d4603cc16189ef04ce104a0d2c021049d04560108199022a0fe4098c28b13bd04560108199051627ca072c1150043008452481a500f208a475187f08043008409883ef01ca2f4412e8265048a0bf46974131834a0054098802117d60012010c021035e06942978213194a375455541af804204741f7825d01ca14b40108e79051e376c7108c88804300840d28e3900f106962188a37068a00140d28079035e0c045f5828701e60d020d7c07909aa101c3258d3f1aca0d020d2c431046506664cb83f91355044e53a83f91539044647f83f912050396515807901ca130c47a80fd0c4e1194079c22903a903960028a2b00f2097429780e50c4e2fac0798a810a2603f4010819881e7153c247862481cb0fbc23a8a8104d60df45944079835e03cc0d68079150211d4313407987de2f4412e824701ca14b40d280f300fa131c0d680a904ca01e42848d0b03f6103400b880508aa044c6468b2518c501e60d2832307de097407280f3034a131c123826517a202940d681af04c20c940888e2b046201e42068dd3090e0c240108cde84c30fbc1f34247835e0394123801507860a3c119424781e606b4098c939051e04a6094899481e7115c079828f105903ce0728265035e03cc0d280e507de14bc123800508ba04c42398ce917d6118210cc52f099e098446141af835e086423081a501ca153c12e884d0a5a1b84674824708ba0b041bc882c8583363c16086368433039410c826b01c906be07281af055b09ac10cceb3000906be0d280e506b609741f7849d035a189c03e84c7011a0c4447a844707de03f401082ad179d06960728219145609740d2854f14921fc4297826b000a31bc7598d3f106228c20d2ca37034a28ac12e83ef0a5e2f440d68e5f1ca2207c0708ca5042a28c20d2c015035a207a072c0e5022b0694145811481cb03940d7846b08d202f223ac0fd192623d2235c0e5035e0a2c23284698a5a131c5c0825c850f29bc1fc8a968467266c1fc89ae835f115c1458e2682c309642aa40f391a60fe447440e582c2389c072882d050e115a072c16101e614b412e83ef1a86184413380e506c619420b0c0f308ce09740b083ef17a208cc0d68ddb127206bc15bc91307f2245a0d7c25d02c20fbc5e88233045a06bc6cb423380fa37a4296824504ce069c15b803b064a37720d7c52f088e117c315864b1b3106964e481a5139905862348161103e0fbc12e8bd1048a0fa408981af04650586524846907de2f4412e824504ce11ac0b0411588ea04544c3447587f21e1a235c611048a0bf2234c92f08cf0a3c146811a842729b41fc8a9481e7213405e81ad0c4e03f46e788f4814b029410980f2814b02942064465933a33aa230c8e307f2233222ec8e507f2233a22bc89107f2225212ec25d101a0a3c40b425d84be381422e825f1c0a14bc12e8bb50a2633e4223881084bb097c7028bdf107e212c1f78e79089e115c114825d035e20d4699445d97be2144239881088af14bc6c0881084bf099c12f424b898614b42cd844f0496142a1bcc26706f1115620b83e688a72fbc69a444593760c0414589fe8883381c2a143018602256c14789ba86032abc132843f155a26ec18088f3039a138c6604301835a138c180443f848a09940fd4431879e0012216c2b1066e170c61d8072884f05b41fe8430883300142aa44139996181a203c4bb1b0d0fb61f6828b13010fb600289c687c715f420643e1897e361a1b2c36513f608a445543d5844e23721cec00504d90b36198839d05620b321e1c93f07f2254a1e0c51119710cf628784c10c5617242bf86a5067a07b21dec27b0af1024604f8091013a19dc187861e86db0db4198860282cf059c11682291149059e468822713c1053e0508d40829b053c0b3814c8707062404e8dd88213153467940c38212030a040c0810eb50d8e697803f06c6383a1bcc3cf092614aa0fec14303f90dde244852a86cb089c695432d89c60cb21b1c451180d0d6e29684090939059e0b38188854f0a9c64f4355857e10b2170c4bb09aa0b821a6c4bb05c32dec6c342d7916222bc25d8a0084970b5c170824a869712440c7823709c62abc6644347880639aa1a2caa107f229e21a0ca7707f22a7a17fc6a709360afc18884e685fb2d2469942f1979639bc5e742ed93ea0fe44f0425d84ba232420087f885d70b446ee42c393c60fe44fb42ad870a348210cc2190f16232203bc0771542164c514425d87f21fd205ecd6b0179093e4ef83f913e508562968d3a8423019403081fc83f7374c12e41a587fe27620b0c1611461067600a855480f3105c03c8b78817b275c1f889d8802b0aac00283c708b600542de865f0c561abc0d24015839602f4002801503f60a84151840d033a0ab46fb41fb9cf6) (ReplayFast.packedGroup 6 0x15b42c28019002230dc01980db002230dc01ec0c918b900e60088c370032391c62e4035802230dc00c8035195e31740b18e151a2e159404b4035995e00d417c837f01fa00f468e83d7007210e46564039802230dc00c80fd06de3174124839708520e3401c8c8f17e204f4567403d86fe0cbc1a1834f195a2fc4056836f18ba00e602c8011186e006407e80c902c62d0470a81ff0b1607846bd86db191d00d65d282f9002230dc017801918f200d41978343069e32b45f880ad18ba04940388072806b0ad468e8e4500860b92016c32f06660b9401e8bf0804b1474589836c802300940088b3d006a02f40168ca900820efc15980cb0c361be4068840f098635bc739402d807203f40088ba5006a2fc401680a700b201142128019167a011c656843b06f6323c657815901ca32ac1b982b1066e039c63c8063012220a4051817b0ae601d42a240a3852a32ac012831b07ae045c14c8d51194d0246053802d01ce31e4031833702b2011407e8b3d0b5e16b46bd8b6f00eb01d40ff821f1962028c0488ca681cf048c21640e5817a006459e8005196203941228784808f2e940898046817b0c2c6584039806a2fc45d2801903ba00e465680bd05f20c0c575833b195102f601c8cad00222e941e28caf06de011c6548041035a186a01cc0fd00222cf41bd83071d1210ca01ac01101fa009401c8d4b098e2e9459e8433195e32b41b78047006a32a2023c0250022109400c80ed0a3a2c4c30140258022109400c811f004a2fc40a18141191e31e40a980351952011c65680b702ea16c42b180bc808f00d4654802517e2050c647814118f2054c008811f084a006407e8b3d174a00c405781750b62158c02a82f906f60ea41ae8432806b039c65840258022047c212802519522e9401a8c8f008e31e403180f905f20acc3038e7681f3029c00c8be10aca32bc2c684a0808f00d403480110822306a01ac0251952010408f8011027631e462e801902b600d46578b070b16356c08583d707ba340c6554035819a056c00c865b195a2e9401680a70ad22d340398cab065e0ad459d4025804a029c5d240258022317401a811f084a006407e8ba50cea32b421d8c8f1d3e16bc6bd807319620cbc1bd8dba802300940238010817b14745d2407195922c1a012ccad004a2e940388ca9191e02dc00882f9003214742b38599017a03b4657842909f503b607e832f067600e45f840bd803201c4654851d0aca163464780b7023e19d45f8814118f2054c0ba8429195d01c61818010804b32b400880251952012e1868cb0804b2e9400c80fd0095004600c80fd002232a45d28025191e01c4656804b8a3a157c6b08c5d160e31e409d8e8a804b009400c80bd000a012c3b140bd974a00446548019023e01c465680bd0cea2fc205ec0bd023e050463c805b02a60fb405b801901fa2e9402280310a3a36242af8565052a16340ba838b0ba607fc112823b194d01c607e88f6804b004465480fd017a23dc65640118082004459e861b05660b94197807118f203b4065802501a231746b782b300321a1417b863d195602841b58caf160e0f742c58191063e076c12040cb9a3e0104065861a81db004402082b305ca186c20b8e790022010430d82b30c0d01c6008807081970acc68040718082186c03180cf0566181c02080ec80230f1c0388cad00220cbc065401180e232b41df8ca9017a0ecc00c87bd174a00c428e855f0ac235842c482cb002232bc20f8d8518b9032e1df8ca901fa0cec5f880e90071025e5f08ba480e303f418388f680333a846478019195a10ec07e88f7003232b4023c30f1961006600c83851d42323c59e8ba5008e01c461b83590286358c26380cb012e0d442a1843d000a061a065c0191d42323c0388c3702860c2c6bc8df6812f358c0a18359062635e42fd4071822a2e92023c0191d42323c06582b31ac60c0c1df81ad0f2900660388ca918ba006404b809f174a03e461b8041077e0acc181879505ee113c74d4019823631740238bf1015a3a8464780fd167a2e9407c8c370032060c0c48a0d023e051421e8c79023a150a00ccea1191e01c4654811b070a31745d280f9186e0efc0208b3d025210d457d82e901da11b40fc80188253046c7508c8f0546317407e8ba501f230dc0238bf1015a2cf40c2811f02762cdc63c811d819a32bc1b788fd1946083c0f981d6823731740388ca9174a03e461b8df701cf0efc31a40cb822a30da038c0bd17e20cec15f838500e2039c7508c8f02262e94022833b015a016408d81dd156a15cc6bd85990c0610941c180cb064205446f181ef0415032e7508c8f0546077455a8569167a05e4118811d041608340f98cb30a862cdc1c0813f186e32bc65580cb18f1047605680590239046e5d28045015a016407e811b023e198c094856882373a846478113174a011419d80ad00b203f408d85fd025308e40ff811d962232ba08dc603084a20ea073c06300ca019c63c8ca306c209dc379407197e2329c5d2833b00b237d408a8c37008a2cf462e811b00e232cc75b82bb01cd046e0b18cae822b03e462e411386de32ba088c33b19ee198a07eccaf0a922b0465940e58616183a05ec2fb174901e6223807d1a420e14178402180f20084233407980f20444145807900420ada03cc02100f2077411b80e500f2008405e822701fa))) (q (ReplayFast.packedGroup 6 0xa5c1af8797062215ac32440a38f560f1400380230f4d00de3d585bd0cbe18ac35787a68047008c580862b006e1abc3f140378046133c2398d710b7a1edc332855b1806026c01b8c5f033a0bbc3ef40379baa1eca011cb01004600dc0d687750f0611cc12284cf0efe1394227841b1a661df201bc5bd0cca16ec12c85551602008c0d6800504860bbc3bf40238a1a12d401b827d0afe39b42de86650cba156c33e82190ee216f4332855b0a1a12d401b827d0afe197433e821907f6109401081dd0a3e008c05187e30f9a03a406140a381d206da01bce750f51008e25a80230a26143431586051b7a028c3cf83f10afe0a043cb800505f21abc1e3879d1a0a2c9c5c28af5076e02f405b80370599028e25a850d04fa15fc5c287d68047144c20d877d0f3e12d413e82050f9e0a3c3c6828b1812008a04dc7c308fe026c1f680cb0ef208a406484070c9618ac35780a3019a1f042448ea5046e084a066c0cb0ef20fb4203864b1a7e35943cc40cb800a0fb43d681ad1b9e028a064c7c5000a1eb43db83ec81870b741e386d8817f14b422940a78502029a05ec3f30cf102ce25c82d4814f12ec572404380861fa2051c0a3051625f2051c0051385026e26783ec808318146de804081330b4c0a440798d2a2c54198862c80eb10ec061400780ea26bc00389a70b7a197c31586af1355001e4d68075135e06b444a8079000e08a403882ef1351025e3568089878e008203cc4bb135901d61e7800780ea26bc4d68007004201e400281ad112a1af4757407592f626b403a8895045202244d487a100a607242df8655012e13344d5408992f626b43d0805300f2122403a889504522eac7348bb680eb06b403c4007879226bc4bd80071352145429086651b9a01e400281ad12d6225411380750391001e04483c9135e01e42de86651b9a00140d6824512d622541138d6f000e0722044c3c9000a022204bc00512d502465d48529175501e60028097012201e204bc97b0f42014c002896b134e26bc2de865f0cce025c2ca8099057e0b144c386d901ae03a440d80fe813326bc2898b5f1355025e4d3803500421a2401e89ac812300144b5897b04ce024472c87a1030e206c4a6409184ce25ec4d38035058e1e840298baf04ce09141be8b5a811315544d74079987a25aa03ac0530f4101c626a8d5680d30a2c5024055815a0442026c89f051622ca025c4cf082e131c03c4047895e1b2201ecd4d095e12e425b8a4d095e12dc535803d0a5e16f432f86051b7a010425784b71506197c30284170a5e011c06b83bb057e2f446ee832504aa00ea023cb3502d219a42f184af096e14c44d8868b051e27e47288e6080830ec41f2403d807a01046b884b7095e144c4368b991505010625b84af14d500f625b84af1ae229ac29780410b7a197c30283b909fa00f2020c4b7008100f6290865f0c0a12dc297803d057e01041dd403d896e00f4020c0d9038500f629084090a5a12bc25b84ad0a6221b4191803d15aa27e40b58180807b12bc25b886d0cce179c32f85a30a5e12b42988a93084e05b41c281391cca01a41b44039881e2c2a01ac035086200e44ec4035807a29845348035033900f601e81ad119100d64c9803513b229a401e88c9004209ec0d68ebd0d5900d6534803514ca14c414a8259007a2324396872f14ce16f475184cf0cbe19942728d3f0ab6059410184f106de02e41ec8dfd052609bc3048040806b299c01e88c914d200d425b8041835a298201ec04114d2008401e8eaf14cd010601c89d9007a01041348a6514ce0084267831914c23a942718b690699010649b8a6514ce00e44ec8021099e0ab42718e170e622d141a6403d84fa264a01cc28b132500d601086ac805f356447284bb153900461be8363005e004412c806300ca015c0308067181e2edc65f8cd71916029c103803518ce337c0ad80cd06e900d604d80991b9100be177802e80670df4707402f8e622dcc04c837d06c500b6288834c80332a3420d8a9c802302f4657802d19522e940088c8f003203f401c8d170aca1474656837b156d00b65d2804501ca32ac02f8cb1060a32cc0168cad016632bc62e803902c635a45df402d81fa0dec1d48b3d01fa0dec0088c8f06ae10da012c5e9009a037a008ccaf007a32b421480b700662fc40128ca901fa00d41978acf023e01040728cab002230dc159802d0766317406e802f174900d601a8c5d03fe00f46578cad085202dc0ac801901fa011c653804b1ad216c47048176809700447118c36808f004461b8caf007a32b421480b701ca32ac1b98047073e18046b48e22808f004461b80c9195e00f46568429016e056400c822502ee16c46b486de804b00f46578cad08520394655801900490106657803d195a10a40728cab0032012c6548025804a2e9201ec03518ba004461b8e23174a345c2b28d690b6202240ff8011186e00f46548037195e056400c80fd00aa0be41bd83ad084a01040bb403d995e05640088c37003200f462e8e231ad216c401a81ff0112011a01accaf18ba004461b80c901ca32ac1b9815900be006401a8b40808f05cc020c295044219dc653403d802230dc08f8127017e2fc2019c011186e049c0194035815e2e9200ec01d065100ce0088c37007a32b40568011186e00cc00c8ba5006a32ac3118b4c806b00d46568ca90cc6) (q (ReplayFast.packedGroup 6 0x98a02bc50b089e06ca024c3d513d50116114822d114d010625d816f1c6e176c36e40298a2219b2012c04105fe187457340138af216e4391400d809201140e3400b896a2852000c0250002002c0068012804b00040098295004a1d1c2de865f0b9200a40d686c6804b00940728012803b12bc2bf40138002004c29085130001004e32f8d3f002608f4382865f0b92016402e81ad0d9609f40f584b50ea9004e00e80130cbe016c00080150e8e06b402b405b9a7e017c02e8afc80af197c69f805f00ba2bf432f85c900ae1b1a009c65f0b92015c32f862b00b612dc69f8ad70d8e004c122808788be110c28540138026034202dc65f0b92016c0d68057004a1b1a02bc4bb00ad016e012874680af016402e81e6804b000402f805d163e16f200ec71b00be0174012865f1a7e0072012c5bd0001002e2de8ae315ad0006012808900be017438d80010b8e16d400e40018112009400580010d760a1402c805d097608a40f440258002015c005828300b6016402e8227004a021c0f4852f026a16a42f08dde804b0094005816b051a1a32043c4a30bbe377a012c25f010d00262878b668003000404480e680030004005805f00ba0ff40048adf0b4e170457e800d85161c02004c08900be0174377871704fe2bdc0d687148003017c02e800915fa191c32285c10b561754006800b0002022a005c00b01121a7c14586a2801b0034043800b01a2022438781090e210036043800b01a20a2c00381090de1002604480dc800312bc00680090002016c02f805900ba0a0c201825b07820cfc57b8137026a0e3c0b58025059d022e0448087019a0f34388400b8016021e044871d05161c2a005c089079a021c13380870016016c02f80591816022c6434087810e0a2c06540878dde0a3c36b405785161ada014c05900ba1d540538716803b2bf438b400b80160074043802900ae022e0a086108053021c0148056810f0a346f740578dae0a2c369402980b201741338bf8801700740058da903450076005801d03ae0764050802916e1007600e805d00b6321418e800b075608dc63f8c7b09de1b2c113871a803b016c02e8c81003a149c641401d80160e0418e8ad100b6017411a8c7f01da10a463980bb028e0d4c00e80828017017c04e805901f2002c0528c148017015c07c809d00be01645ed805d17f61374043808b00be0164238800b090a2fca02bc05701f2027402c805f00ba2fec05081d1013e041204ec057013a0e0405f80da813b015c07c80fd063a027468e840d1be2068401380cf1bb22cd4193409d813a03d206dc0f901b503f602b8217017f02fc07c805b00b22f942a48be681b7016402e8c010a922ff2052c5491825015e06d80f900ae14b40528de901fa0c946858b9a81fb017c02c8c1501ba133c07340f980fa036e06d80ed8e22037e145800681b7036c06f80e78e360396145870481bf033406ec70105161c5a06dc70f05161bc205fcbef18460682009c05f00b201742968ad100262b6c05f8ae080272b44709852d00fa04640ed808d0142004a065c6ef051a1b4a044c089079a032a05fcc23017d03463a98ad08197017c02e875901961d7406d873501a2191457e40db83ee0222065c5410a7212b43ac80cb0d62022402f805900ba036c3a784c50d9e1d741428afd04522c0a06dc005095a1d6406586b10112017c02c8ad70c8e19142e685d501b61b3c263872b04b60b241e8873481b7016402e828503d50346044855100b6017c2ec8ad31cfa1cea065c08915f60994375828f0e15022621887450112032a066c05f00b201745778af915f9022604486b100be01740e9873500421d742888759017a2bf42e08579019a1d3c0d686cf04fa1c2a066cd9f00961b3a044c74507fa02243678759035a1d3c02f805d15ee09fc38540cb80be016402e872b0eba2bbc2fb85b515fa1d62044c08909761d72044c28507fa016c02c81d30e6a144429a85ab026e036434c406d80da074c044406d811212fc4b1851300da032c67888328197144c036828b05bd02260ee845b033a31ac0448dd503ba38ba044c021097e1ab2036c11f050a12fc0ee845b186a01b4044800480db0a1425f81cb186a31dc2de8021097e197c334862b0bc6117c221806d01962792036c06d1bbd032e46382a881930f1c002806b0792030e2aa892080d70f1c12281ad00d60f24061850b057625e2061c49509bd01ae1228263035a030c122806b0a15030e17982f50d8501ae480819f1ae61162028c06b00a10196030806500c63a4c11f86b8817b05f40d68a5081470a0c31d86ec8137220c00a888a80db0a0425f85c9025a38d201bc50f0c71008e011879b006e19942ad80a301361ea403687a681471ea401b86650ab6008c3cd80a3000e3a5c26a82ef0f49028e011879b097200dc32f87ab0a1a0f1c3ce83ff0afe02f43d580370cba19f4332855b0cbe34fc011879b0d222aec3cf87a7062a028a05ec7ab006e197433e86650ab6197c69f80230f361a4418887a7014712e426788c3094a2bf427884f302ca11340ef8393070e171201bc5bd0f55008e01b87a30f561e9c01180070f5212bc0518beb0ede1e941888ad881471e9c01b87a30f56008c00387a9095e103c051879d098614343498691013616f40238b851d46197c1c2839907120594101860508460fcc1db857f057e) (ReplayFast.packedGroup 6 0x141c0558b4a81830ec41fc8334816702cc139898881670a3c1398930808f143425785bd0cbe199432e855b0cfa007c4c48ea304320a2c10e801d1c9e09c413789cf10860994728843f1b3631f200fc5bd0cbe1434212801f008e00740738020808f31ac527401f8b7a19942ad865f04b2143421284af00d6008400e80470dfa133c52b8ea309ca107c14b8203003d011e212806b004214342de865f003a011c41182651ca2397c21f827104de284463e4047808e08747514047832e0e1402340ad80d629b2053c50f1cc50226002805904d901c617c805880ab033c237868f08a2113c33f404588120022020c4b7033500260048041008a1342004c005079e0022022c25f00110106004825f0081002602281ad0011007e14981c100b9002600f800900aa279c54287b715050156004801f0b7a197c31586af00e1011602a8009003e0114751807193d20a2c4d04055803e27ac14589a2809301540f6401f801201242de865f0c56007c3578a8c803f012425b8009002a16f432f86050c56144c00f8c091ca2099406b8afb0d5e33e427f80210772296a024c049011201c400485bd0cbe34fc0d688dd151a073414780050016251c04f8a8a80e300242de8661035a007c2868d5f00e215440bf82e711b638e413e84d50aae2a2400281f717d6375c52d4071801216f4332855b035a029c46d8a7d016600140388beb1479029e267828f001216f4332855b035a101c07e80ed00b2027e1328010811301240d680091346268473a88928093002400f80490aa205fc54182e715090126024899e80df08741c2819680932a140248a7b0012144c00f85210cca156c54180f71d4628ec10e8109087e1032024c00911ae2a1473a8a82801301240048d47078a371a004c06f11be269413e8089150e012452084bd0a1e2a4411480091a1e2c642e6833b03d901be547806f009203246e38a5f134a29040448a87097a143c39184470b720ef44f68e5101ae1bd2037c06f134902260d6808911be269454781cd1522133c13e80491d322904114809f1b8e030425487390c9613d204fc3c701ce00144904089934a144452f828f01ce2522024ca91134a0124037c28f129101264d2805900922a1c54781ad11be2fac0c684448093007c02488df134a03cc547404980962a3a01cc2c7019d007e01c83cf003d00e6044801f007201241e3808e8073022401c8a87096e2a42024c0f9011200e4543850f152215e43198a8e803f022400280d1000a016401c801f12860a344f3401f8792033c07c8049003e1f3c08687d480930f2400280cf009220ac05385ff13d1012606783c900a60164146880b101224d40b582c71d6901160228048807306b404480f9007201bc46f886115220f1c114808f14be1444170844517d62fb4520406f879e00e6002803900de027c3f5406f800a01646a78039000a08dc06780f9008a027c45382a71056272c037838f068e2d643938adc813f0164020c28d1c0500e60028237011200e44f589ed008a001406787af00a6024201cc00500b2022401c8d3d00b20f2462840398986001402c80890a2234f42db828d128e202c43f804100722502044c08901f2027c6af86ac813f027c04480ad020a03345f58071053e0f440974105909e03fe1e380cc815b14bc28981cb0b7a016432f8cf1078e044204fc089015a0fd404f8846815b02b407c86ac815b022407c852f0a2602b46f284bb117502b614e88dc8113041404480ad096e268c14580fe8113041407c86ad015a16f432f8089021604bc649811181f221746148a5a82170f4402c40ad835a267c0568105835a0412084c28f128502260d68089020b072c4a1828f133d02260d68089133e02b61458c5f13cd022603581050b7a197c28f80f900421ab401b84bd015a0a2c00380231322036404440ad85162062044c5bd0cd2178c33385e70cbe168c02c82f90a260a2c0b7813317b21bdc4c8829b1c8238940ae80ad04420222082c05901f2025c07fc4b718be27aa038cd5f01da08a473a8071151103f64a28e7510fd03e674880ff04fe25a407c8431134903e607f827f01fa03e44d040ff9d2203fc415885b086221842de865f0c561abc42e40ff835a03f43fb827f112503f613e8285103103e62de865f0c561abc4cf81ad112503d613e87ee81db236c23988d881cf0f1c02c40e59382133c4df40dd83e201f426383a309362b340a7819681b7102c263807d064a0b441b340d180b22482012c41b0049022620e8088819f001402c88fa80f3111c03c40cd800a01642aa40cb8762106c1aa83b68147032c25d80a281972274257889a817f208425a87ec8177106c00340a7814e278c2de865f0c561abc4ef40b9814e02964f185bd0cca02944f081ad13b618cc4ef40a784be0212052c0a7114a02944ee808513c208dc114826700b2123466240a7914a277c4f18e7513c102964f084d5014a276c0d6847113c222944ef8ebb1a7e192c203405d81720dbc02e40a593c202944f185b3010a06d41338e10814b12dc65240a3896a26f2050c50d0afd027e73a8a6280030004588409d8002108a045c00119d90226000859c80bf00042e9405d800236b2008c48b0021016e25b850f045a028a02cc059048a0ae4046890080b30914131805b05ea1b0c02c405b8d0a0bdc04680a103790166122850b0906)))) (q (q (ReplayFast.packedGroup 6 0xb5c28f828b000e226c6ff8022803703345f581ad0a3e12d400d88ad0516226200dcbeb09b60cb45c040178a6238bc64b896e801b06b4000c0ff001a005c000881d0056000400f86ad002e000400684010035007e006801e805700046a6401f919629ac73a8a6c803721b43fd8e7510dd000600b800d0a1a16f432f800110da2a9400d8a6b080200f472789b0803701ac1e38418800300c42de86650ab6005c0068001003600dc00b8001003616f432f800d0a3e21bc00f83b30032002462f8553176236dc390401f8002005c00680ad003716f432e867d001a006c00486a90836133c43783af0fc5006e00680c5001a16f432e867d0cca156c32f8d3f0a26143472e88c31d460864023841f045e007426784af03ba006c1888afd094a09bc0c986fd0b89006e20483e68003005c0068a95160a218c72a85bd0cba19f44618ea30446003439e81650cca156c52b805d038208bc00085fd06de1edc12c829315fe01c41cd4017802e007c195800d0a3e16f432f860500562a943a689b30082394472f8265181210fc0d380d701c2006c10a8e0f09c6124463187248083003416c402b801a00ac4d88017003e0aac01580410b7a19942ad8ea3095e295c10e8385032e001c023c00d016501062de86650ab6003400389b1006f03dc023402b8b7a19942ad8513002e007c15580cd001a00ac3a48a93006e394472f8c09034e035c070884914d600f42ae80270012293410a83911aaa2a8a01bc00d051e2552015c5bd0cca156c155800d1d4612bc52b821d070a0a3c0cb802b1caa03dc498402b9ca210fc13282a51d1e07f200fc00d0a3e16f4332855b005600c401b80410452238447580f7051e22fc00f809a8083003455288ed051e010201bc28f001a00dc55288ed0083255c07a8c09004100de0068ea318d62552015c0ff001a225c2de86611a9a0034286802b004226c407c8556805700344d9855102fe003417389b0802f003400b8365001a00dc751802b13f100de0068040802f003401b8017008300ac4fd4017819a0f1c2de86650ab6003401e801700570a2c0154017802e27e201bc7210b7a197433e86650ab6003401b83d700560a2c4fc871313f6273c75180f714ae230c111822f06de0a4404e40378e4216f4330800d0a1a00240208d270aae032401b40418012033439085bd0cc2003428683d1145e155c01bc7210b7a197c006850d005609ec4fc89fb139e02e426781f4805700344d889b30f6e25b200cc5bd0cce179c32f8dbd0c0a048200bca5700de3a8a006c0170192003200bc19d002e0064020802b006e262c4c687b712c9010600c85bd0cbe34fc330801708b61434390802b006e0104024855704f6274c1378608809316f432f85130cba34fc00b83b50516274c13a860880830a2c4e840378b7a146432f402b802e006472880d7048a116c39085bd0cbe18ac22f84430c0a34cc35f80088033005c12280410b7a197c315832b010d005e0ce8017019a0f1c006802710f639442de865f0c561abc33084c700560e8c157800900320122015c00d033a16f432f862b019a0f1c00b86af004e21ec728850d004200da013c2d1004e105c03e80db1bba03b415e8032802f16f432f862b0d5e005a00cc3f70a2600645cc89df00b629d200cc7b5014e1f9a00bc00d033a16f432f80cd002e017c1e384c70a1a006401584051c1600dc297804918520182024c821051620ca01bce0b0cc2197c22d8557006e3ae414589bc8057033400c83a3081e003426380631a360d7a00cc00d019a067400b805f034e012403d802b001a03341e3851f003236dc20485531cce394200cc0210b7a199c2f380190cbd012600680cd078e147c0ce85bd0cbe005c02f86670bce131c031818b0042019c20480198092382c2c38037153a00642174049801200842de865f00923942033c4c7031630ac6db8c5f0aa5018e18180cc80c304c44cb405f80fa00ec0d5805f01ba37a45b6405f84ca06ac03e8417034e0954525814d172e0f8a00bc0cd078e00342de865f0c56131c031806100ce084404686af0e060a2c38c8e511a3e005c67f404981ae181435f899710a63a9c53a401587ce0022006c00d002a116c635400d801a01b4018c3cb01990036082845b0a1a033400684250b7a197c1e3802102150036066800d079622a2006c28b019a0be4082845b113a04ac35a888d045a144c2de8b5116a61ab433484d709b2178c345842b016e022c0038599165601cc07e85bd0cd2178c332855b1b9a197c2e4862b0062047c08280cd05f2003405c85191146274c11483e109ae1a940248d82801b00341ef851902bd003606682f9014202bc1158cbb19c61b741b880b7073608340ab85fd001a017a057c28b111d028631581050a1a14642bf814b0672338a039c45b1a9900c608480cd07a216f432f862b014200c43578832806302840b0810500620a2c3f640318b7a19a42f186651b9a197c2e4862b097e1a9439b8ddf044e387c1d3845f067a07940e28031015e01cc22482090ae206e2085cd4d0afd042603680df1151028608285bd0cbe116c6a680a10c56100408486af0fa1042608285bd0cbe116c6a680a1080202e433485e302d6059c14d41058b7a197c31586af1c5d03f61e880cc81f309f473a89b281db095455c40d196fa27f40688c5f12b1034614789b48157) (q (ReplayFast.packedGroup 6 0x36004804b002d002e003839100910026004800b00de09fc020400b80320024299801b012602c4020827d00c20aac02e800b00e606b4000800d001e394406b861880170cac0028e7b00fa0094009800b0075004e03182ea80170a8412a83488013007402e80210026006c288801901620104005806f0af61834083804500120a3c0178e511cbe2842005c041002600640058027051e00ba013c093000a0994013803a8017002c020801900c2005c00781cd04ca397c0558650801706b400e80210036144405885790b82004c00c800517d6002a00ec2ab0031004e03980170036007400080b10a220ffc009401d8162006c288807307fe15e42e08019000a06b40058041051e027c017400b80c2005c057800b039a010200cc069002e006404a85110162133c00f80a9003a15e432584f301362e340284019807e01a405880290032028c13d8037009208b40d68001002e02cc37d8722803300a401f80190516015200cc019005200fc03480b1012a01341458048809b144402b401980320132014c0b9007e01ec058802907fe006402f851100d2015e00b84cf00f20142014c019011600fc03d805f017201a400b802900a306b40004029899e0b2413786408033014405c803f00f60ffc2888069003202c4050808b00520f042e885c1002e133c0e68cfb0eae12a4280831100d609e202ac03707fe0122028c069007e005c267828b006e012428883ff01d500fe0288069018602c402c801700aa02bc04b84e30096026c11b80ad16c200fc18884d2809706b4025800080ab005c02c8beb0002012c00b80f30099014603480c301620164045822d002e02cc279864b1a7e01445f58dcf0001014600b80af192e0c44046803f0002012c056403f89861dbc5c040038192000c1e383c901ce001424c809b046e0e74662400387920f1c073839d078e0f2400183c50d5601dc42a400387920f1c073805109860b74001839d00a9000e231825300a20f2401f8255035a06a41be8057000501461e481d301d20f1c07383c5074a01dc136818700a2326200cc4170032016c20b8411082a01fc041808f051602e403d8089010d023e041807f0822016c20a84170092001c01b80898a220302041c41100b6106c06f808680ff104403f841700b6020c02480890081020e208807f082e016c13d807b01060226309801680ff021c13d800680d301a4020406b820201aa029c053019d01b61ca80ce80130fa4004406b87d60022031c3250011016e2058008809f14b4004402b84e2152a00fc04f078a013c031800100fe016c5f5808f0a5a007c200864900b202941468066803f013c031800100fe016c5f5808f0a5a192402c802b051a007a031c01700d6023c296807f009e133c3578b470c56192c2038063080200ac1d0806c80c7018c1d080b880d7006c200806e80b7013c1e58497012e138c0448cde809f00841e3800500b2029c146805b07fa007a00bc04f002e0a2c035400180020342059c00101c902c600080bc80d30004034405180020142026c001009902be00084448103000404040ad80020d2a054c00102e101de0008076814f000468a408f8002023a007c001001d028e00080b481430004069409d800203ba04dc001031d01fe000807e812f00045574095800237ea049c0010ebd022e0008974810f00044fb40838002281203dc00113a901ce0008a5480e30004435406f800221d2036c001100501ae0008a0280cf000449f40638002234a030c00111f1017e00088b280bb0004550405b8002254a027c001137d0126000898e808f000444f40418002270201ec001121900de000899a806b0004386403380021c22018c001111500be00089608057000441b40238002209200fc0011025006e0008a78803300042594017800226fc0008c5f037d003600082c9035a0342001c3c7092e32f2000c0ff00020bbc0664001800600c40108001001a29143568155002e303447840179cea226414788848003000c0188001035a16f433285bb002e36bc2398019051e222200bc5130042005c00d827d16ee12ec147895c803735b44de40178b7a19942dd8021096a11cc00b86ac8033090c43b4017848633d2001c031000600040d8824504ca394406b80170032006c12880088037033400885bd0cba19f432f86050d7e02c401a40198006394400b80e1000209940d88031082e39e45768032802f000c066800104ca004472880d7036206b401885bd0cbe1814010850d002e15fc46086cd0e0e1afc0048e65180d005e72d82891001000e0188003095a005c04b80cc802f000400184c3035a16f4332855b00621af4717809301ee25ca001c003000200c400b83ef035a230435680010062005c0d685bd0cce179c00c840b0d7a024c4b987430011006600081ad1029005e1f781ad019a16f432f850d17d60f1c20b84090012005c126857e802f00bc16b87070516006405f4003800206b406685bd0cbe00c42868003078e008440a857f05ae0a2c05140038062005c28f8003012a154c05484408007005c00080ff035a38740d880830062008408f85bd0cbe36f428f850d0aa608dc46080a90a8615fc00483db009e13b435e8e4d0006301200bc001019a00c428f801717020c3c26f40178b7a197c0d6850d01fe008469f80cd17d60b6c5ea8311002e15fc33485e30036) (ReplayFast.packedGroup 4 0x1c02981ad091e0f4c11b80651bee1cc41bb81bb089e06c429e819504ae330c04c8d74800f002c0d682371896001c5d4400b8012002c00089050012000c0428039000a0df45db8baf0a4e0b8c0068e7b008500363c280fb039e038c0c3816d01b22e22005c0530f0900261e78000800f08a41138420800b0f34000c003001200640068017099e00046358019087e0994002800d0022138c6608b6b01020d8a000c009002e133c0008009001e0034147803100ce09f401640018002007400340018012005c26780370a22003c00680b10026192c2bf809d0012005c26784250026003c01b85110162192c2bf8d3f0bde003402380010092002c309805b002a0c4419f81e315f9000601b800d008e002400780171b3e000426780130ca6179c32685f30c9636f43028035003200145f584c3015e032c225804f007a09941b14013801a011c0048229016213ca007c01905560082006c017001206b4000800d099e086c72b801d0042002c1378d8c801b0034022800f06220052006c00f06220064006808d0741003600b81ad0002003c18b8009099e003400f8019052a02c431986af1b1a086c34186290c56004c32584f3045e006c015854b004600cc081857703822dd200dc00704fe01c2009c28f0176146a007c0170012133c0d682010001))) (q (ReplayFast.packedGroup 2 0x1e06380068027004c01c801e80030244000400d801a043a011c00d00e9008600680fa803f0034482401d801a1e1200dc00d18950066006891e802f003411b4015800214a40034013801a0212008c053171d003e0298bc2800f00042188006801b10c40004007800e002e12f8000800f00043c2800b06fa) (q (ReplayFast.packedGroup 1 0x352000c001001600240d6800300a6004426f800700262ef2000c0190016005c00480010452006a00cc00b001b03c4006400180a60002006c00d0031) (ReplayFast.packedGroup 0 0xa800100160072000c00b001a0014010800900da000406b800f0046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21955 : (runProg 6 (evenMask 217) (s21955,get4 s21955 0) p21955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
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
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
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
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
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
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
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
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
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
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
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
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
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
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u105 := (R u108 (R u107 (R u99 Z2217 99) 107) 108)
  have u111 := (R u108 (R u107 (R u99 Z2220 99) 107) 108)
  have u123 := (R u108 (R u107 (R u99 Z2223 99) 107) 108)
  have u75 := (R u108 (R u107 (R u99 Z2224 99) 107) 108)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s21955 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4934 u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1132 7),(R (R Z5647 u117 117) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u62 Z2367 62),Z6981,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3691⟩,⟨⟨Z295,Z5215,Z295,Z295⟩,⟨(R u62 Z1515 62),Z5821,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u99 Z2651 99),(R Z7340 u111 111),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3882⟩,⟨⟨Z599,(R Z5423 u93 93),Z599,Z599⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z6188 u75 75),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u57 Z2946 57),(R (R Z4407 u93 93) u117 117)⟩,⟨⟨Z804,(R (R Z5529 u93 93) u120 120),Z804,Z804⟩,⟨(R u71 Z2019 71),(R Z6723 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3412,(R (R Z4780 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4975 u93 93) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z1187 20),(R Z5695 u120 120),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u63 Z2415 63),(R Z7042 u75 75),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3761⟩,⟨⟨(R u71 Z332 71),Z5235,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1651,(R Z5850 u120 120),Z1651,Z1651⟩,⟨Z2735,(R Z7481 u52 52),Z2735,Z2735⟩,(R Z4068 u93 93)⟩,⟨⟨Z653,Z5441,Z653,Z653⟩,⟨Z1897,(R Z6284 u111 111),Z1897,Z1897⟩,(R (R (R Z3092 u44 44) u52 52) u64 64),Z4516⟩,⟨⟨(R u65 Z853 65),(R (R Z5562 u93 93) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2055,(R Z6788 u68 68),Z2055,Z2055⟩,Z3447,(R (R Z4819 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5005,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1253 57),Z5730,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2504 u111 111),(R (R Z7135 u28 28) u52 52),(R Z2504 u111 111),(R Z2504 u111 111)⟩,Z3805⟩,⟨⟨(R u71 Z368 71),(R Z5264 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1713,(R Z5972 u68 68),Z1713,Z1713⟩,⟨(R u62 Z2792 62),(R Z7651 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4216⟩,⟨⟨Z683,Z5481,Z683,Z683⟩,⟨Z1949,(R Z6440 u111 111),Z1949,Z1949⟩,(R u126 Z3207 126),(R Z4659 u117 117)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5584 u93 93) u120 120),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z2180,(R (R Z6872 u52 52) u68 68),Z2180,Z2180⟩,Z3519,(R Z4844 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5034,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1391 u75 75) u123 123),Z5768,(R (R Z1391 u75 75) u123 123),(R (R Z1391 u75 75) u123 123)⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z7232 u75 75),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,Z3860⟩,⟨⟨(R u90 Z472 90),Z5292,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1757,Z6080,Z1757,Z1757⟩,(R u63 Z2842 63),Z4344⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z5506 u120 120),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1972,Z6532,Z1972,Z1972⟩,Z3352,(R Z4736 u76 76)⟩,⟨⟨Z1079,(R Z5614 u120 120),Z1079,Z1079⟩,⟨(R Z2316 u61 61),Z6920,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3618,(R (R Z4890 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4956,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5658,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u126 Z2382 126),(R Z6993 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3713⟩,⟨⟨(R u7 Z305 7),(R Z5219 u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u31 Z1555 31),(R Z5828 u117 117),(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨Z2694,(R Z7357 u28 28),Z2694,Z2694⟩,(R Z3976 u76 76)⟩,⟨⟨Z620,(R (R Z5427 u93 93) u117 117),Z620,Z620⟩,⟨(R u99 Z1850 99),(R Z6216 u75 75),(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u121 Z2962 121),(R Z4413 u93 93)⟩,⟨⟨(R Z809 u76 76),(R Z5536 u93 93),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z2036,(R Z6733 u68 68),Z2036,Z2036⟩,Z3422,(R Z4801 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4980,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z1195 20),(R Z5705 u120 120),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2463,Z7055,Z2463,Z2463⟩,Z3775⟩,⟨⟨(R u7 Z336 7),Z5240,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1655 u94 94) u95 95),(R Z5860 u120 120),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R Z2743 u61 61),(R Z7589 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z4096⟩,⟨⟨Z664,(R Z5451 u120 120),Z664,Z664⟩,⟨(R Z1920 u117 117),Z6304,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u108 Z3117 108),(R Z4540 u117 117)⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R Z5567 u93 93),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R Z2079 u120 120),(R (R Z6829 u28 28) u68 68),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3456,(R (R (R Z4823 u76 76) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5010,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5735 u120 120),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u57 Z2516 57),(R Z7150 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3823⟩,⟨⟨(R u1 Z389 1),Z5270,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1729,(R (R Z5992 u28 28) u68 68),Z1729,Z1729⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7732 u52 52),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4240 u117 117)⟩,⟨⟨(R Z699 u94 94),Z5486,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1954,Z6452,Z1954,Z1954⟩,(R u63 (R u31 Z3231 31) 63),(R Z4680 u117 117)⟩,⟨⟨(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52),Z5598,(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6884 u75 75),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3528,(R Z4852 u76 76)⟩⟩,⟨⟨⟨Z247,(R Z5039 u120 120),Z247,Z247⟩,⟨Z1427,Z5772,Z1427,Z1427⟩,⟨(R u82 Z2599 82),(R (R Z7270 u52 52) u75 75),(R u82 Z2599 82),(R u82 Z2599 82)⟩,Z3864⟩,⟨⟨(R u90 Z485 90),Z5296,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1762,(R Z6104 u75 75),Z1762,Z1762⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z4360 u120 120)⟩,⟨⟨Z758,(R Z5513 u93 93),Z758,Z758⟩,⟨Z1976,(R Z6565 u28 28),Z1976,Z1976⟩,Z3372,(R Z4743 u76 76)⟩,⟨⟨Z1100,(R Z5628 u117 117),Z1100,Z1100⟩,⟨(R (R Z2344 u105 105) u111 111),Z6933,(R (R Z2344 u105 105) u111 111),(R (R Z2344 u105 105) u111 111)⟩,Z3637,(R (R Z4899 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4963 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1161 71),Z5665,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u126 Z2390 126),(R Z7014 u52 52),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3737⟩,⟨⟨(R u71 Z320 71),(R Z5225 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u63 (R u31 Z1569 31) 63),(R Z5835 u120 120),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7421 u52 52),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R (R Z3993 u76 76) u93 93)⟩,⟨⟨Z629,Z5432,Z629,Z629⟩,⟨Z1871,Z6236,Z1871,Z1871⟩,(R u62 (R u57 Z2971 57) 62),Z4443⟩,⟨⟨(R u1 Z828 1),(R Z5543 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z2044,(R (R Z6753 u68 68) u75 75),Z2044,Z2044⟩,Z3430,(R (R Z4809 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4986,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1210,Z5712,Z1210,Z1210⟩,⟨(R (R Z2480 u44 44) u64 64),Z7071,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3782⟩,⟨⟨(R u7 Z340 7),(R Z5244 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u1 Z1666 1),(R (R Z5869 u117 117) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2777 62),(R (R Z7595 u28 28) u52 52),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4115⟩,⟨⟨Z670,Z5458,Z670,Z670⟩,⟨Z1925,Z6328,Z1925,Z1925⟩,(R u62 Z3192 62),Z4564⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R (R Z5573 u93 93) u117 117),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u57 Z2089 57),(R (R Z6842 u28 28) u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3471,(R Z4831 u76 76)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z5016,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u90 Z1317 90),(R (R Z5747 u117 117) u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u121 Z2541 121),(R Z7173 u75 75),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3830⟩,⟨⟨(R u65 Z421 65),(R Z5274 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1739,(R (R Z6024 u52 52) u68 68),Z1739,Z1739⟩,⟨Z2828,(R (R Z7746 u28 28) u52 52),Z2828,Z2828⟩,Z4248⟩,⟨⟨Z705,(R Z5491 u120 120),Z705,Z705⟩,⟨Z1959,(R Z6484 u111 111),Z1959,Z1959⟩,(R u126 Z3306 126),(R Z4696 u117 117)⟩,⟨⟨Z1047,(R Z5604 u117 117),Z1047,Z1047⟩,⟨(R u108 Z2279 108),Z6893,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3596,(R (R Z4864 u76 76) u117 117)⟩⟩,⟨⟨⟨Z268,(R (R Z5051 u117 117) u120 120),Z268,Z268⟩,⟨(R u31 Z1450 31),(R Z5779 u117 117),(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨Z2613,Z7294,Z2613,Z2613⟩,Z3874⟩,⟨⟨(R Z515 u43 43),(R Z5304 u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u107 (R u99 Z1802 99) 107),Z6124,(R u107 (R u99 Z1802 99) 107),(R u107 (R u99 Z1802 99) 107)⟩,(R (R Z2899 u52 52) u64 64),(R Z4379 u93 93)⟩,⟨⟨Z777,(R (R Z5517 u93 93) u117 117),Z777,Z777⟩,⟨(R u7 Z1987 7),Z6672,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3378,(R (R Z4748 u76 76) u120 120)⟩,⟨⟨Z1105,Z5633,Z1105,Z1105⟩,⟨(R u62 Z2351 62),(R Z6961 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3661,Z4925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4971 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1174 71),Z5687,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2396,(R Z7037 u75 75),Z2396,Z2396⟩,Z3756⟩,⟨⟨(R u71 Z325 71),(R Z5230 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u31 Z1614 31),(R Z5843 u117 117),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7448 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z4043 u76 76)⟩,⟨⟨(R Z649 u93 93),Z5437,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1888,Z6252,Z1888,Z1888⟩,(R u63 (R u57 Z3029 57) 63),(R Z4456 u117 117)⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R Z5548 u93 93) u120 120),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z2049,(R Z6767 u68 68),Z2049,Z2049⟩,Z3441,(R (R Z4814 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4995,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5725,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u108 Z2497 108),(R Z7105 u52 52),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3787⟩,⟨⟨(R u7 Z344 7),Z5258,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5956 u68 68),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u62 Z2786 62),(R Z7641 u52 52),(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R Z4200 u93 93)⟩,⟨⟨Z678,Z5467,Z678,Z678⟩,⟨Z1935,Z6404,Z1935,Z1935⟩,(R u126 Z3197 126),(R Z4636 u117 117)⟩,⟨⟨Z943,(R (R Z5578 u93 93) u120 120),Z943,Z943⟩,⟨(R Z2159 u44 44),(R Z6857 u68 68),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3505,(R Z4836 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5029,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1341,Z5762,Z1341,Z1341⟩,⟨(R Z2556 u117 117),(R Z7191 u75 75),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3835⟩,⟨⟨Z453,Z5287,Z453,Z453⟩,⟨Z1746,Z6052,Z1746,Z1746⟩,⟨(R u63 Z2834 63),(R (R Z7760 u28 28) u111 111),(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z4324⟩,⟨⟨(R u7 Z714 7),Z5497,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1963,Z6513,Z1963,Z1963⟩,Z3322,(R Z4715 u117 117)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z5610,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2297,(R Z6902 u75 75),Z2297,Z2297⟩,Z3613,(R (R Z4885 u76 76) u117 117)⟩⟩,⟨⟨⟨Z291,Z5209,Z291,Z291⟩,⟨(R Z1472 u61 61),(R Z5786 u120 120),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2643,(R Z7322 u28 28),Z2643,Z2643⟩,Z3878⟩,⟨⟨Z548,(R Z5310 u120 120),Z548,Z548⟩,⟨Z1818,Z6168,Z1818,Z1818⟩,(R u57 Z2935 57),(R Z4392 u93 93)⟩,⟨⟨Z787,(R Z5524 u93 93),Z787,Z787⟩,⟨(R u71 Z2007 71),(R Z6708 u111 111),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3385,(R Z4772 u76 76)⟩,⟨⟨(R u82 Z1115 82),(R Z5639 u117 117),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u62 Z2360 62),(R Z6972 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3672,Z4930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4935,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5648 u117 117),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u62 Z2368 62),(R Z6982 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3696⟩,⟨⟨Z296,Z5216,Z296,Z296⟩,⟨(R u62 Z1516 62),(R Z5824 u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u99 Z2655 99),(R Z7341 u52 52),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3884⟩,⟨⟨Z603,(R Z5424 u93 93),Z603,Z603⟩,⟨(R u108 (R u99 Z1846 99) 108),(R Z6192 u75 75),(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,(R (R u57 Z2948 57) u61 61),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R Z805 u76 76),(R Z5530 u93 93),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z6725 u68 68),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3413,(R (R Z4781 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4976 u93 93) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z1189 20),Z5696,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R Z2423 u43 43),(R Z7048 u75 75),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3762⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z5236,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1652,(R Z5853 u117 117),Z1652,Z1652⟩,⟨Z2738,(R Z7568 u28 28),Z2738,Z2738⟩,Z4071⟩,⟨⟨Z654,Z5443,Z654,Z654⟩,⟨Z1899,(R Z6288 u52 52),Z1899,Z1899⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),Z4524⟩,⟨⟨(R u65 Z854 65),(R (R Z5563 u93 93) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2067,(R (R Z6791 u52 52) u68 68),Z2067,Z2067⟩,Z3452,(R (R Z4820 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5006,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u57 Z1254 57),Z5732,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2507,(R Z7136 u28 28),Z2507,Z2507⟩,Z3806⟩,⟨⟨(R u71 Z369 71),(R Z5265 u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1723,(R Z5980 u68 68),Z1723,Z1723⟩,⟨(R u126 Z2815 126),(R Z7692 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4224⟩,⟨⟨Z689,Z5482,Z689,Z689⟩,⟨Z1951,(R Z6444 u52 52),Z1951,Z1951⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z4660 u117 117)⟩,⟨⟨(R u20 Z976 20),Z5592,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z2187 u105 105) u122 122),(R (R Z6876 u52 52) u68 68),(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,Z3521,(R (R Z4845 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5036,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),Z5769,(R (R (R Z1393 u75 75) u95 95) u123 123),(R (R (R Z1393 u75 75) u95 95) u123 123)⟩,⟨(R u82 Z2590 82),(R (R Z7249 u28 28) u75 75),(R u82 Z2590 82),(R u82 Z2590 82)⟩,Z3861⟩,⟨⟨(R u90 Z476 90),Z5293,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1759,Z6084,Z1759,Z1759⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),Z4348⟩,⟨⟨(R u7 Z723 7),(R Z5509 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1973,(R Z6549 u28 28),Z1973,Z1973⟩,Z3353,(R Z4739 u76 76)⟩,⟨⟨Z1084,Z5615,Z1084,Z1084⟩,⟨(R Z2318 u61 61),Z6926,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3619,(R (R Z4891 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4958,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5659 u117 117),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u126 Z2384 126),(R Z6995 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3715⟩,⟨⟨(R u7 Z310 7),Z5220,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z5829 u120 120),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨Z2695,(R (R Z7360 u28 28) u52 52),Z2695,Z2695⟩,(R Z3984 u76 76)⟩,⟨⟨Z621,(R (R Z5428 u93 93) u120 120),Z621,Z621⟩,⟨(R u108 (R u99 Z1852 99) 108),(R (R Z6224 u75 75) u111 111),(R u108 (R u99 Z1852 99) 108),(R u108 (R u99 Z1852 99) 108)⟩,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u123 123),(R Z4415 u93 93)⟩,⟨⟨(R Z810 u76 76),(R (R Z5538 u93 93) u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2038,(R Z6737 u68 68),Z2038,Z2038⟩,Z3424,(R Z4803 u76 76)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4983,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1197,Z5709,Z1197,Z1197⟩,⟨Z2469,Z7056,Z2469,Z2469⟩,Z3776⟩,⟨⟨(R u7 Z337 7),Z5241,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1656 u94 94) u95 95),(R (R Z5863 u117 117) u120 120),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R Z2744 u61 61),(R Z7591 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z4100⟩,⟨⟨Z665,Z5452,Z665,Z665⟩,⟨(R Z1921 u117 117),Z6308,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R (R Z3119 u122 122) u123 123),Z4547⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R (R Z5568 u93 93) u117 117),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R Z2080 u120 120),(R (R Z6837 u52 52) u68 68),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3458,(R (R Z4824 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u20 Z157 20),Z5013,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u121 Z1276 121),Z5736,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2518 57),Z7158,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3827⟩,⟨⟨(R u1 Z392 1),Z5271,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1734,(R Z6008 u68 68),Z1734,Z1734⟩,⟨Z2825,(R Z7742 u28 28),Z2825,Z2825⟩,(R Z4243 u120 120)⟩,⟨⟨(R Z702 u94 94),Z5488,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1955,(R Z6456 u28 28),Z1955,Z1955⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4683 u120 120)⟩,⟨⟨Z1023,Z5600,Z1023,Z1023⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6885,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3531,(R (R Z4855 u76 76) u117 117)⟩⟩,⟨⟨⟨Z261,Z5040,Z261,Z261⟩,⟨(R u90 Z1433 90),(R Z5775 u117 117),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u82 Z2602 82),(R (R Z7281 u52 52) u75 75),(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3866⟩,⟨⟨(R u90 Z486 90),(R Z5299 u117 117),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1764,Z6108,Z1764,Z1764⟩,(R (R Z2876 u120 120) u127 127),Z4363⟩,⟨⟨Z770,(R Z5514 u93 93),Z770,Z770⟩,⟨Z1977,(R Z6568 u28 28),Z1977,Z1977⟩,Z3373,(R Z4744 u76 76)⟩,⟨⟨(R Z1101 u18 18),(R Z5629 u120 120),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R Z2346 u105 105),Z6934,(R Z2346 u105 105),(R Z2346 u105 105)⟩,Z3653,Z4922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4964,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1165 71),(R Z5668 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 Z2391 126),(R Z7024 u111 111),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3738⟩,⟨⟨(R u71 Z321 71),(R Z5227 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u31 Z1574 31),(R Z5839 u117 117),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7423,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R (R Z3995 u76 76) u93 93)⟩,⟨⟨Z632,Z5433,Z632,Z632⟩,⟨Z1876,Z6244,Z1876,Z1876⟩,(R u63 (R u57 Z3019 57) 63),Z4445⟩,⟨⟨(R u1 Z830 1),(R Z5544 u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z2046,(R (R (R Z6754 u28 28) u68 68) u75 75),Z2046,Z2046⟩,Z3434,(R (R Z4810 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4987 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1222,(R Z5713 u117 117),Z1222,Z1222⟩,⟨(R u108 Z2491 108),(R Z7080 u52 52),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3783⟩,⟨⟨(R u7 Z341 7),Z5245,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5874 u68 68),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u62 Z2780 62),(R Z7596 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z4196⟩,⟨⟨Z675,(R Z5460 u117 117),Z675,Z675⟩,⟨Z1928,Z6332,Z1928,Z1928⟩,(R u62 Z3193 62),(R Z4576 u117 117)⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R (R Z5574 u93 93) u120 120),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z2136,(R (R Z6843 u28 28) u68 68),Z2136,Z2136⟩,Z3472,(R Z4832 u76 76)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z5017 u117 117),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5748 u117 117),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u121 Z2542 121),(R Z7176 u75 75),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3831⟩,⟨⟨(R u65 Z430 65),Z5275,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1741,(R Z6028 u68 68),Z1741,Z1741⟩,⟨Z2829,(R Z7747 u28 28),Z2829,Z2829⟩,(R Z4315 u93 93)⟩,⟨⟨(R u7 Z707 7),Z5492,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1960,(R Z6488 u52 52),Z1960,Z1960⟩,(R (R Z3315 u120 120) u127 127),(R Z4700 u120 120)⟩,⟨⟨Z1049,(R Z5605 u120 120),Z1049,Z1049⟩,⟨(R u108 Z2282 108),Z6895,(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3609,(R (R Z4865 u76 76) u120 120)⟩⟩,⟨⟨⟨Z269,(R Z5052 u117 117),Z269,Z269⟩,⟨Z1455,(R Z5780 u120 120),Z1455,Z1455⟩,⟨(R (R Z2634 u35 35) u52 52),Z7295,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,Z3875⟩,⟨⟨(R Z518 u43 43),Z5305,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u107 (R u99 Z1805 99) 107),Z6128,(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,(R (R Z2900 u52 52) u64 64),(R Z4380 u93 93)⟩,⟨⟨Z779,(R (R Z5518 u93 93) u120 120),Z779,Z779⟩,⟨(R u7 Z1992 7),(R Z6680 u111 111),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3380,(R Z4749 u76 76)⟩,⟨⟨Z1106,(R Z5634 u117 117),Z1106,Z1106⟩,⟨(R u62 Z2354 62),Z6965,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3663,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4972 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1177 u95 95),(R Z5689 u117 117),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u63 Z2404 63),(R Z7038 u75 75),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3757⟩,⟨⟨(R u71 Z326 71),(R (R Z5231 u93 93) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5844 u120 120),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2725,(R (R Z7451 u28 28) u52 52),Z2725,Z2725⟩,Z4056⟩,⟨⟨(R Z650 u93 93),Z5438,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1893,(R Z6256 u28 28),Z1893,Z1893⟩,(R u63 (R u57 Z3031 57) 63),(R Z4459 u120 120)⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z5549 u93 93),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z2052,(R (R Z6769 u28 28) u68 68),Z2052,Z2052⟩,Z3443,(R (R Z4815 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4998 u117 117),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5726,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u108 Z2498 108),Z7107,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3789⟩,⟨⟨(R u71 Z362 71),Z5260,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5960 u68 68),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u62 Z2787 62),(R Z7646 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z4203⟩,⟨⟨Z679,(R Z5469 u117 117),Z679,Z679⟩,⟨Z1937,Z6408,Z1937,Z1937⟩,(R u126 Z3198 126),Z4643⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5579 u93 93),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R Z2162 u44 44),(R Z6858 u68 68),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3510,(R Z4839 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5030,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u31 Z1358 31),(R Z5764 u117 117),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2560,(R (R Z7200 u52 52) u75 75),Z2560,Z2560⟩,Z3854⟩,⟨⟨(R Z461 u26 26),(R Z5288 u117 117),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1750,Z6056,Z1750,Z1750⟩,⟨(R u63 Z2836 63),(R (R Z7761 u28 28) u52 52),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4328⟩,⟨⟨(R u7 Z716 7),Z5501,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1965,Z6516,Z1965,Z1965⟩,Z3335,(R Z4716 u117 117)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z5611,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2306,(R Z6911 u75 75),Z2306,Z2306⟩,Z3615,(R (R Z4886 u76 76) u120 120)⟩⟩,⟨⟨⟨Z292,Z5210,Z292,Z292⟩,⟨(R u62 Z1504 62),Z5817,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u99 Z2645 99),Z7332,(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3879⟩,⟨⟨Z551,(R Z5419 u93 93),Z551,Z551⟩,⟨Z1831,(R Z6172 u75 75),Z1831,Z1831⟩,(R u57 Z2939 57),(R Z4396 u93 93)⟩,⟨⟨Z788,(R Z5525 u93 93),Z788,Z788⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z6712 u52 52),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,Z3386,(R Z4774 u76 76)⟩,⟨⟨Z1118,(R Z5640 u120 120),Z1118,Z1118⟩,⟨(R u62 Z2362 62),Z6976,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3677,Z4931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4952 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1139 7),(R Z5650 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u126 Z2377 126),Z6987,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3708⟩,⟨⟨Z297,Z5217,Z297,Z297⟩,⟨(R u62 Z1520 62),(R Z5825 u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u99 Z2658 99),Z7342,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3885⟩,⟨⟨Z606,(R Z5425 u93 93),Z606,Z606⟩,⟨(R u99 Z1847 99),(R (R Z6196 u28 28) u75 75),(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u121 Z2958 121),(R (R Z4411 u93 93) u120 120)⟩,⟨⟨(R Z806 u76 76),(R Z5532 u93 93),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z2030,(R Z6726 u68 68),Z2030,Z2030⟩,Z3415,(R (R Z4799 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4977 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1191,(R (R Z5702 u117 117) u120 120),Z1191,Z1191⟩,⟨Z2454,(R (R Z7051 u52 52) u75 75),Z2454,Z2454⟩,Z3763⟩,⟨⟨Z334,Z5237,Z334,Z334⟩,⟨(R (R Z1653 u94 94) u95 95),(R (R Z5857 u117 117) u120 120),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R Z2740 u61 61),Z7572,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z4080⟩,⟨⟨Z657,Z5448,Z657,Z657⟩,⟨Z1902,Z6292,Z1902,Z1902⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),Z4528⟩,⟨⟨(R u65 Z856 65),(R Z5564 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2077 u120 120),(R (R Z6808 u28 28) u68 68),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3454,(R (R Z4821 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5008 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5733,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u57 Z2509 57),Z7146,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3808⟩,⟨⟨(R u71 Z370 71),Z5266,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1724,(R Z5984 u68 68),Z1724,Z1724⟩,⟨(R u126 Z2816 126),(R (R Z7695 u28 28) u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4228⟩,⟨⟨Z691,(R Z5484 u117 117),Z691,Z691⟩,⟨Z1952,Z6445,Z1952,Z1952⟩,(R u63 (R u31 Z3229 31) 63),Z4667⟩,⟨⟨(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52),(R Z5594 u117 117),(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R (R (R Z6881 u52 52) u68 68) u111 111),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3524,(R Z4847 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5037,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u90 Z1421 90),(R Z5770 u117 117),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u82 Z2593 82),(R (R Z7252 u28 28) u75 75),(R u82 Z2593 82),(R u82 Z2593 82)⟩,Z3862⟩,⟨⟨(R u90 Z483 90),(R Z5294 u117 117),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1760,(R Z6092 u111 111),Z1760,Z1760⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z4355 u117 117)⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z5510 u93 93),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1974,(R Z6552 u28 28),Z1974,Z1974⟩,Z3355,(R Z4740 u76 76)⟩,⟨⟨(R Z1098 u18 18),Z5625,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R Z2320 u61 61),(R Z6929 u111 111),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3620,(R Z4892 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4959,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5660 u120 120),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u126 Z2386 126),(R Z6996 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3733⟩,⟨⟨(R u7 Z317 7),(R Z5222 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u63 (R u31 Z1560 31) 63),(R (R Z5832 u117 117) u120 120),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2700,(R Z7375 u52 52),Z2700,Z2700⟩,(R Z3991 u76 76)⟩,⟨⟨Z623,(R Z5429 u93 93),Z623,Z623⟩,⟨(R u108 Z1858 108),(R (R Z6228 u52 52) u75 75),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4416 u93 93)⟩,⟨⟨Z811,(R (R Z5539 u93 93) u120 120),Z811,Z811⟩,⟨Z2041,(R (R Z6738 u28 28) u68 68),Z2041,Z2041⟩,Z3425,(R Z4805 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4984,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1200 20),Z5710,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R (R Z2475 u44 44) u64 64),Z7069,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3778⟩,⟨⟨(R u7 Z338 7),Z5242,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1658 u94 94),(R Z5864 u117 117),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2772,(R Z7592 u28 28),Z2772,Z2772⟩,(R Z4108 u117 117)⟩,⟨⟨Z667,Z5454,Z667,Z667⟩,⟨(R Z1923 u117 117),(R Z6309 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u126 (R u121 Z3156 121) 126),Z4561⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R (R Z5569 u93 93) u120 120),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R Z2081 u120 120),(R Z6838 u68 68),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3469,(R Z4826 u76 76)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z5014,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u121 Z1277 121),(R Z5739 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2525 57),(R Z7165 u52 52),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3828⟩,⟨⟨(R u1 Z398 1),Z5272,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1735,(R Z6012 u68 68),Z1735,Z1735⟩,⟨Z2826,(R Z7743 u28 28),Z2826,Z2826⟩,(R Z4244 u120 120)⟩,⟨⟨(R Z703 u94 94),Z5489,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1956,Z6472,Z1956,Z1956⟩,(R u126 Z3302 126),(R Z4684 u120 120)⟩,⟨⟨Z1032,Z5601,Z1032,Z1032⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6888,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3534,(R (R Z4856 u76 76) u120 120)⟩⟩,⟨⟨⟨Z264,(R Z5043 u117 117),Z264,Z264⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5776 u120 120),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u82 Z2605 82),(R (R Z7285 u52 52) u75 75),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3868⟩,⟨⟨(R Z488 u76 76),(R Z5300 u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u99 Z1794 99),Z6112,(R u99 Z1794 99),(R u99 Z1794 99)⟩,(R (R Z2877 u117 117) u127 127),Z4364⟩,⟨⟨Z771,(R Z5515 u93 93),Z771,Z771⟩,⟨(R u7 Z1981 7),Z6628,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3375,(R Z4745 u76 76)⟩,⟨⟨(R Z1102 u18 18),Z5630,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R (R Z2347 u105 105) u111 111),(R Z6944 u52 52),(R (R Z2347 u105 105) u111 111),(R (R Z2347 u105 105) u111 111)⟩,Z3654,(R Z4923 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4966 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1167 71),(R Z5669 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2393 126),Z7026,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3739⟩,⟨⟨(R u71 Z322 71),(R Z5228 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1606,(R Z5840 u120 120),Z1606,Z1606⟩,⟨(R Z2716 u84 84),Z7439,(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R (R Z3996 u76 76) u93 93)⟩,⟨⟨(R Z646 u93 93),Z5435,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1879,Z6245,Z1879,Z1879⟩,(R u57 Z3020 57),Z4447⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z5545 u93 93),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z2047,(R (R (R Z6762 u52 52) u68 68) u75 75),Z2047,Z2047⟩,Z3437,(R Z4811 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4988 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1229 u84 84),(R Z5714 u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u108 Z2493 108),Z7095,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3784⟩,⟨⟨(R u7 Z342 7),(R Z5254 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u65 Z1692 65),(R Z5886 u75 75),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2781 62),(R Z7625 u52 52),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4197 u93 93)⟩,⟨⟨Z676,Z5465,Z676,Z676⟩,⟨Z1930,(R Z6340 u111 111),Z1930,Z1930⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),Z4583⟩,⟨⟨Z917,(R Z5575 u93 93),Z917,Z917⟩,⟨Z2141,(R (R (R Z6845 u28 28) u68 68) u111 111),Z2141,Z2141⟩,Z3501,(R (R Z4834 u76 76) u117 117)⟩⟩,⟨⟨⟨Z163,(R Z5018 u120 120),Z163,Z163⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5750 u120 120),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u121 Z2547 121),(R (R Z7186 u52 52) u75 75),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3832⟩,⟨⟨(R (R Z436 u75 75) u105 105),Z5285,(R (R Z436 u75 75) u105 105),(R (R Z436 u75 75) u105 105)⟩,⟨Z1743,Z6040,Z1743,Z1743⟩,⟨(R u63 Z2830 63),(R Z7754 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z4316 u93 93)⟩,⟨⟨(R u7 Z710 7),(R Z5495 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1961,Z6492,Z1961,Z1961⟩,Z3317,(R (R Z4711 u117 117) u120 120)⟩,⟨⟨(R Z1072 u117 117),Z5606,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z6896,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,Z3610,(R (R Z4879 u76 76) u117 117)⟩⟩,⟨⟨⟨Z270,(R Z5054 u120 120),Z270,Z270⟩,⟨(R u31 Z1458 31),(R (R Z5783 u117 117) u120 120),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R Z2635 u52 52),(R Z7297 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3876⟩,⟨⟨(R Z519 u43 43),(R (R Z5307 u117 117) u120 120),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u107 (R u99 Z1808 99) 107),Z6148,(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,(R Z2902 u64 64),(R Z4384 u93 93)⟩,⟨⟨Z780,(R Z5519 u93 93),Z780,Z780⟩,⟨(R u7 Z1993 7),Z6688,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3382,(R Z4769 u76 76)⟩,⟨⟨(R u82 Z1108 82),(R Z5635 u120 120),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u62 Z2356 62),(R Z6969 u52 52),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3670,Z4927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4973 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1182,Z5691,Z1182,Z1182⟩,⟨(R u63 Z2409 63),(R Z7040 u75 75),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3759⟩,⟨⟨(R u71 Z330 71),(R (R Z5232 u93 93) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1649,(R (R Z5847 u117 117) u120 120),Z1649,Z1649⟩,⟨Z2726,(R Z7466 u52 52),Z2726,Z2726⟩,Z4064⟩,⟨⟨(R Z651 u93 93),(R Z5439 u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1894,Z6272,Z1894,Z1894⟩,(R u57 Z3033 57),Z4463⟩,⟨⟨(R u65 Z849 65),(R Z5559 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2053,(R (R Z6777 u52 52) u68 68),Z2053,Z2053⟩,Z3445,(R (R Z4816 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5000,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5728 u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u108 Z2499 108),(R Z7126 u52 52),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3801⟩,⟨⟨(R u71 Z363 71),Z5261,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1704 65),(R (R Z5964 u68 68) u75 75),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2789 62),(R Z7647 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z4204⟩,⟨⟨Z680,(R Z5470 u120 120),Z680,Z680⟩,⟨Z1942,(R Z6412 u28 28),Z1942,Z1942⟩,(R u126 Z3201 126),Z4649⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R (R Z5581 u93 93) u117 117) u120 120),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u108 Z2173 108),(R (R Z6861 u52 52) u68 68),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3512,(R Z4842 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5032 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z5765 u120 120),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R Z2581 u52 52),(R (R Z7217 u28 28) u75 75),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3858⟩,⟨⟨Z462,(R Z5289 u120 120),Z462,Z462⟩,⟨Z1755,Z6057,Z1755,Z1755⟩,⟨Z2837,(R Z7762 u28 28),Z2837,Z2837⟩,Z4332⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R (R Z5503 u117 117) u120 120),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1966,(R Z6524 u111 111),Z1966,Z1966⟩,Z3337,(R Z4723 u120 120)⟩,⟨⟨Z1076,Z5612,Z1076,Z1076⟩,⟨Z2310,(R (R Z6915 u52 52) u75 75),Z2310,Z2310⟩,Z3616,(R Z4887 u76 76)⟩⟩,⟨⟨⟨Z293,Z5212,Z293,Z293⟩,⟨(R u62 Z1509 62),(R Z5819 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2646,(R Z7333 u28 28),Z2646,Z2646⟩,Z3880⟩,⟨⟨Z557,(R Z5420 u93 93),Z557,Z557⟩,⟨(R (R (R Z1839 u35 35) u44 44) u52 52),(R Z6176 u75 75),(R (R (R Z1839 u35 35) u44 44) u52 52),(R (R (R Z1839 u35 35) u44 44) u52 52)⟩,(R u57 Z2940 57),(R Z4397 u93 93)⟩,⟨⟨Z794,(R Z5526 u93 93),Z794,Z794⟩,⟨(R u71 Z2013 71),(R Z6719 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3388,(R Z4776 u76 76)⟩,⟨⟨(R Z1126 u94 94),Z5641,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u62 Z2364 62),(R Z6979 u111 111),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3689,Z4932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4953,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1141 7),Z5653,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 Z2380 126),(R Z6990 u52 52),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3710⟩,⟨⟨(R u7 Z302 7),(R Z5218 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u31 Z1554 31),Z5826,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R Z2661 u123 123),(R Z7356 u28 28),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3914⟩,⟨⟨Z609,(R Z5426 u93 93),Z609,Z609⟩,⟨(R u108 (R u99 Z1849 99) 108),(R Z6212 u75 75),(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,(R u121 Z2960 121),(R (R Z4412 u93 93) u120 120)⟩,⟨⟨(R Z807 u76 76),(R Z5535 u93 93),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z2033,(R (R Z6729 u52 52) u68 68),Z2033,Z2033⟩,Z3417,(R Z4800 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4979,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1193 20),(R Z5703 u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2456,Z7053,Z2456,Z2456⟩,Z3764⟩,⟨⟨(R u7 Z335 7),Z5239,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z5858 u117 117),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R Z2741 u61 61),(R Z7578 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z4092⟩,⟨⟨Z663,(R Z5450 u117 117),Z663,Z663⟩,⟨Z1919,Z6300,Z1919,Z1919⟩,(R u108 Z3114 108),Z4532⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R Z5566 u93 93),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z2078,(R (R Z6816 u52 52) u68 68),Z2078,Z2078⟩,Z3455,(R (R (R Z4822 u76 76) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5009 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5734 u117 117),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u57 Z2512 57),Z7147,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3809⟩,⟨⟨Z387,Z5269,Z387,Z387⟩,⟨Z1726,(R Z5988 u68 68),Z1726,Z1726⟩,⟨(R u126 Z2818 126),(R Z7696 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4239 u117 117)⟩,⟨⟨Z693,(R Z5485 u120 120),Z693,Z693⟩,⟨Z1953,Z6448,Z1953,Z1953⟩,(R u63 (R u31 Z3230 31) 63),(R Z4679 u117 117)⟩,⟨⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R Z5595 u120 120),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R (R Z6883 u52 52) u68 68),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3527,(R Z4849 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5038 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u90 Z1424 90),(R Z5771 u120 120),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u82 Z2596 82),(R (R (R Z7255 u28 28) u52 52) u75 75),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3863⟩,⟨⟨Z484,(R Z5295 u120 120),Z484,Z484⟩,⟨Z1761,Z6100,Z1761,Z1761⟩,(R (R Z2874 u117 117) u120 120),(R Z4356 u117 117)⟩,⟨⟨(R u71 Z733 71),(R Z5511 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1975,(R (R Z6560 u28 28) u111 111),Z1975,Z1975⟩,Z3359,(R Z4741 u76 76)⟩,⟨⟨(R Z1099 u18 18),Z5626,(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R (R Z2342 u105 105) u111 111),Z6931,(R (R Z2342 u105 105) u111 111),(R (R Z2342 u105 105) u111 111)⟩,Z3633,(R (R (R Z4898 u76 76) u117 117) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4962 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1158 71),Z5661,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u126 Z2388 126),(R (R Z6999 u28 28) u52 52),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3735⟩,⟨⟨(R u71 Z318 71),(R Z5224 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z5833 u117 117),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨Z2706,(R Z7413 u28 28),Z2706,Z2706⟩,(R Z3992 u76 76)⟩,⟨⟨Z625,Z5431,Z625,Z625⟩,⟨(R u108 Z1861 108),(R Z6232 u75 75),(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R u62 (R u57 Z2970 57) 62),Z4427⟩,⟨⟨(R u1 Z823 1),(R Z5540 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2042,(R (R Z6746 u52 52) u68 68),Z2042,Z2042⟩,Z3427,(R Z4807 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4985,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z1201 20),Z5711,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R (R Z2477 u44 44) u64 64),Z7070,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3780⟩,⟨⟨(R u7 Z339 7),(R Z5243 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1659,(R Z5866 u120 120),Z1659,Z1659⟩,⟨(R u62 Z2774 62),(R (R Z7594 u28 28) u111 111),(R u62 Z2774 62),(R u62 Z2774 62)⟩,(R Z4112 u120 120)⟩,⟨⟨Z669,Z5457,Z669,Z669⟩,⟨Z1924,(R Z6312 u28 28),Z1924,Z1924⟩,(R u62 Z3191 62),Z4563⟩,⟨⟨(R u82 Z909 82),(R Z5570 u93 93),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R Z2082 u120 120),(R (R Z6840 u28 28) u68 68),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3470,(R Z4830 u76 76)⟩⟩,⟨⟨⟨Z159,Z5015,Z159,Z159⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5740 u120 120),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u121 Z2535 121),(R (R Z7170 u52 52) u111 111),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3829⟩,⟨⟨(R u65 Z418 65),(R Z5273 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1736,(R (R Z6020 u68 68) u111 111),Z1736,Z1736⟩,⟨(R u63 Z2827 63),(R (R Z7745 u28 28) u111 111),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4247⟩,⟨⟨(R Z704 u94 94),(R Z5490 u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1957,Z6476,Z1957,Z1957⟩,(R u126 Z3303 126),Z4687⟩,⟨⟨Z1044,Z5602,Z1044,Z1044⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6889,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3589,(R Z4860 u76 76)⟩⟩,⟨⟨⟨Z267,(R Z5044 u120 120),Z267,Z267⟩,⟨(R u31 Z1449 31),Z5777,(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨(R Z2607 u122 122),(R (R (R Z7290 u52 52) u75 75) u111 111),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3873⟩,⟨⟨Z514,(R Z5303 u117 117),Z514,Z514⟩,⟨(R u107 (R u99 Z1799 99) 107),Z6120,(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,Z2888,(R Z4371 u93 93)⟩,⟨⟨Z774,(R Z5516 u93 93),Z774,Z774⟩,⟨(R u7 Z1986 7),(R Z6664 u111 111),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3376,(R (R Z4747 u76 76) u117 117)⟩,⟨⟨(R u82 Z1103 82),Z5632,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2348,Z6959,Z2348,Z2348⟩,Z3658,Z4924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4969 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1171 71),(R Z5683 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2394 126),(R Z7029 u52 52),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3754⟩,⟨⟨(R u71 Z324 71),(R Z5229 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u31 Z1608 31),Z5841,(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7442 u52 52),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R (R Z4036 u76 76) u117 117)⟩,⟨⟨Z647,Z5436,Z647,Z647⟩,⟨Z1885,Z6248,Z1885,Z1885⟩,(R u57 Z3022 57),(R Z4455 u117 117)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z5547 u93 93) u117 117),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z2048,(R Z6764 u68 68),Z2048,Z2048⟩,Z3439,(R (R Z4813 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4989,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5715,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2495,(R Z7097 u28 28),Z2495,Z2495⟩,Z3786⟩,⟨⟨(R u7 Z343 7),Z5256,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1695 65),(R Z5942 u111 111),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2783 62),(R Z7633 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩,(R Z4199 u93 93)⟩,⟨⟨Z677,Z5466,Z677,Z677⟩,⟨Z1931,Z6348,Z1931,Z1931⟩,(R u126 Z3195 126),Z4624⟩,⟨⟨(R u20 Z926 20),(R (R Z5577 u93 93) u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z2157 u44 44),(R (R (R Z6846 u28 28) u52 52) u68 68),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3503,(R (R Z4835 u76 76) u120 120)⟩⟩,⟨⟨⟨Z194,Z5019,Z194,Z194⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5761,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u121 Z2548 121),(R Z7189 u75 75),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3833⟩,⟨⟨Z440,Z5286,Z440,Z440⟩,⟨Z1744,Z6044,Z1744,Z1744⟩,⟨(R u63 Z2833 63),(R (R Z7757 u28 28) u52 52),(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z4319⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z5496 u120 120),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1962,Z6512,Z1962,Z1962⟩,Z3319,(R (R Z4712 u117 117) u120 120)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z5609,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2295,(R Z6901 u75 75),Z2295,Z2295⟩,Z3611,(R (R Z4880 u76 76) u120 120)⟩⟩,⟨⟨⟨Z289,(R Z5208 u93 93),Z289,Z289⟩,⟨(R u31 Z1461 31),(R Z5784 u117 117),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u99 Z2642 99),Z7320,(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3877⟩,⟨⟨Z547,(R Z5308 u117 117),Z547,Z547⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z6160 u111 111),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R (R Z2904 u52 52) u64 64),(R Z4389 u93 93)⟩,⟨⟨Z783,(R Z5521 u93 93),Z783,Z783⟩,⟨(R u7 Z1997 7),(R (R Z6704 u52 52) u111 111),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3384,(R Z4771 u76 76)⟩,⟨⟨(R u82 Z1114 82),Z5636,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u62 Z2358 62),Z6971,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3671,Z4929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4974 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1183 20),(R Z5694 u117 117),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u63 Z2411 63),(R Z7041 u75 75),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3760⟩,⟨⟨(R u71 Z331 71),(R Z5233 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1650,(R Z5848 u117 117),Z1650,Z1650⟩,⟨Z2729,(R Z7477 u52 52),Z2729,Z2729⟩,(R Z4067 u93 93)⟩,⟨⟨Z652,(R Z5440 u120 120),Z652,Z652⟩,⟨Z1895,Z6276,Z1895,Z1895⟩,Z3071,Z4472⟩,⟨⟨(R u65 Z851 65),(R Z5560 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2054,(R (R Z6783 u28 28) u68 68),Z2054,Z2054⟩,Z3446,(R (R Z4818 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z5002,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u57 Z1248 57),(R Z5729 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2500,(R Z7132 u28 28),Z2500,Z2500⟩,Z3803⟩,⟨⟨(R u71 Z364 71),Z5262,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1712,(R Z5968 u68 68),Z1712,Z1712⟩,⟨(R u62 Z2790 62),(R (R Z7650 u28 28) u52 52),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4212⟩,⟨⟨Z682,Z5471,Z682,Z682⟩,⟨Z1948,Z6428,Z1948,Z1948⟩,(R u126 Z3202 126),(R Z4657 u117 117)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5582 u93 93) u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u108 Z2177 108),(R Z6869 u68 68),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3515,(R Z4843 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5033 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),Z5766,(R (R (R Z1390 u75 75) u95 95) u123 123),(R (R (R Z1390 u75 75) u95 95) u123 123)⟩,⟨(R (R Z2582 u18 18) u52 52),(R (R Z7225 u52 52) u75 75),(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,Z3859⟩,⟨⟨(R Z464 u26 26),Z5290,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1756,Z6060,Z1756,Z1756⟩,⟨(R u63 Z2839 63),(R (R Z7768 u28 28) u52 52),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4340⟩,⟨⟨(R u7 Z720 7),(R Z5504 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1971,(R Z6528 u52 52),Z1971,Z1971⟩,Z3351,(R Z4724 u120 120)⟩,⟨⟨Z1078,(R Z5613 u117 117),Z1078,Z1078⟩,⟨Z2313,Z6919,Z2313,Z2313⟩,Z3617,(R Z4889 u76 76)⟩⟩,⟨⟨⟨Z294,Z5214,Z294,Z294⟩,⟨(R u62 Z1510 62),(R Z5820 u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u99 Z2649 99),Z7338,(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3881⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5421 u93 93),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R (R Z1842 u35 35) u44 44) u52 52),(R Z6184 u75 75),(R (R (R Z1842 u35 35) u44 44) u52 52),(R (R (R Z1842 u35 35) u44 44) u52 52)⟩,(R u57 Z2945 57),(R Z4400 u93 93)⟩,⟨⟨Z800,(R (R Z5528 u93 93) u117 117),Z800,Z800⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z6721 u28 28) u68 68),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,Z3390,(R Z4779 u76 76)⟩,⟨⟨Z1129,Z5645,Z1129,Z1129⟩,⟨(R u62 Z2365 62),(R Z6980 u52 52),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3690,(R Z4933 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21955 ok21955)
