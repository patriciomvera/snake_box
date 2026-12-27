import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s32941 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539307) (lf 155653) (lf 155653)) (node (lf 125355869642884) (lf 837755301054070812) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535388921925) (lf 8265060189303468556360) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 134705744511064) (lf 1941613) (lf 1941613))) (node (node (lf 95118293082253) (lf 105562444922920) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719403) (lf 918839882200645672) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 1026937269984641108) (lf 1728595) (lf 1728595)) (node (lf 206716307161192) (lf 828744804740546580) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5704425477) (lf 125353654517850) (lf 5704425477) (lf 5704425477)) (node (lf 1414197357163397146) (lf 918828888023990316) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 6510321755) (lf 1103463281961631756) (lf 6510321755) (lf 6510321755)) (node (lf 3244303) (lf 8560289131788860375062) (lf 3244303) (lf 3244303))) (node (node (lf 778271) (lf 7527172385566955733016) (lf 778271) (lf 778271)) (node (lf 55530505183301) (lf 116560715481146) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474425541) (lf 1130514568150859812) (lf 128108474425541) (lf 128108474425541)) (node (lf 3350935) (lf 7674638261661448142890) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 1333122667527872548) (lf 8412616103305648078876) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 114912724033677) (lf 8412724213885960978504) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438291535) (lf 666609716570521612) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 81605370723245044590002182) (lf 11543863340) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 112158642372648) (lf 16040452267) (lf 16040452267)) (node (lf 46734814781461) (lf 126458065109076) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007725) (lf 7231871355800711905300) (lf 1007725) (lf 1007725))) (node (node (lf 10256524826167014998022) (lf 123153758814219) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12684992669) (lf 1035922479141044268) (lf 12684992669) (lf 12684992669)) (node (lf 69825364451359) (lf 1130485979774369812) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195163) (lf 8191210137324945391642) (lf 3195163) (lf 3195163))) (node (node (lf 6509797401) (lf 1026904284635807768) (lf 6509797401) (lf 6509797401)) (node (lf 117111478853765) (lf 12483117114) (lf 117111478853765) (lf 117111478853765)) (node (lf 13208400242012121219110) (lf 134701315194918) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490125) (lf 1044939579503476798) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074117765) (lf 3473791) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 1008892084881145884) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 13422805064) (lf 14966989007) (lf 14966989007)) (node (lf 1666398940256026706) (lf 7231817308207136849932) (lf 1666398940256026706) (lf 1666398940256026706))) (node (node (lf 401425) (lf 954868679756480519) (lf 401425) (lf 401425)) (node (lf 106114751766673) (lf 1035953265466703912) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728663) (lf 868442) (lf 1728663) (lf 1728663)) (node (lf 69826438225983) (lf 882786896731209748) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 50031738740763) (lf 1032203) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581121) (lf 1035922480751755308) (lf 1581121) (lf 1581121)) (node (lf 141302345490641) (lf 1130534358286712852) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309863) (lf 8560081973902582349860) (lf 3309863) (lf 3309863))) (node (node (lf 2886000675) (lf 10201579544) (lf 2886000675) (lf 2886000675)) (node (lf 1892559) (lf 8486421113790339317824) (lf 1892559) (lf 1892559)) (node (lf 66527500755017) (lf 134701986283568) (lf 66527500755017) (lf 66527500755017)) (node (lf 3211609) (lf 1071984267011932264) (lf 3211609) (lf 3211609)))) (node (node (node (lf 106507) (lf 85771235835932) (lf 106507) (lf 106507)) (node (lf 130303739125925) (lf 136349911810076) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396644407632502292496) (lf 8486511192379956658252) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 9224480056518695862450) (lf 909828289194442764) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10134659219) (lf 1026932871938015239) (lf 10134659219) (lf 10134659219)) (node (lf 170428463366166) (lf 837764097147093036) (lf 170428463366166) (lf 170428463366166)) (node (lf 12691900407449987481624) (lf 15033417824) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3293443) (lf 6493992586751244533782) (lf 3293443) (lf 3293443))) (node (node (lf 15944730714125) (lf 7822194189957278826520) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570601027) (lf 9150449853951027707962) (lf 5570601027) (lf 5570601027)) (node (lf 15504023779) (lf 1130493676758532122) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 882806693175001126) (lf 3375413) (lf 3375413))) (node (node (lf 6778298403) (lf 8264916049926136627228) (lf 6778298403) (lf 6778298403)) (node (lf 15638077641) (lf 1008911876761583680) (lf 15638077641) (lf 15638077641)) (node (lf 136355080077512) (lf 1130525565012131902) (lf 136355080077512) (lf 136355080077512)) (node (lf 3440993) (lf 1044949469739286608) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 286731) (lf 3309935) (lf 286731) (lf 286731)) (node (lf 6912598055) (lf 864776896402423836) (lf 6912598055) (lf 6912598055)) (node (lf 51132458688525) (lf 9150503904843137646664) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315693645) (lf 1130534363923857512) (lf 7315693645) (lf 7315693645))) (node (node (lf 112710479093893) (lf 9329164328) (lf 112710479093893) (lf 112710479093893)) (node (lf 3154468903) (lf 1035933474257109032) (lf 3154468903) (lf 3154468903)) (node (lf 6107586627) (lf 116556688998484) (lf 6107586627) (lf 6107586627)) (node (lf 136905775456441) (lf 6051225691885624573972) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 117108525670547) (lf 737291) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015911211163) (lf 112161729380396) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321749) (lf 1130488178260787212) (lf 6510321749) (lf 6510321749)) (node (lf 3178773) (lf 747682206444732442) (lf 3178773) (lf 3178773))) (node (node (lf 4228112407) (lf 109961363914776) (lf 4228112407) (lf 4228112407)) (node (lf 97926090784102505085681668) (lf 12482986042) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074085041039229124) (lf 1130525563267301412) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3506497) (lf 101166478983210) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 58827831894059) (lf 8265060165114212745244) (lf 58827831894059) (lf 58827831894059)) (node (lf 1062963875027697804) (lf 1008916276150272072) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13503584176538181550126) (lf 5682272791614206427148) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695889) (lf 864793387331960839) (lf 1695889) (lf 1695889)) (node (lf 8781505959783715651750) (lf 116555346772008) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51132995510293) (lf 116556689129556) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105595) (lf 765693306419363860) (lf 2105595) (lf 2105595))) (node (node (lf 1253401) (lf 15301959780) (lf 1253401) (lf 1253401)) (node (lf 8523358271) (lf 94566456442924) (lf 8523358271) (lf 8523358271)) (node (lf 12913288357382577569822) (lf 1103475377126588436) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3490077) (lf 1071941381092212762) (lf 3490077) (lf 3490077))) (node (node (lf 6510092313) (lf 8412724187497681911832) (lf 6510092313) (lf 6510092313)) (node (lf 125908377182341) (lf 12483280954) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577798375) (lf 1130500274902138922) (lf 16577798375) (lf 16577798375)) (node (lf 3260753) (lf 999906881764573252) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13221798021) (lf 774702708119928856) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 85770363420700) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 8412670172889455689804) (lf 16040714443) (lf 16040714443)) (node (lf 2007251) (lf 738667310608580620) (lf 2007251) (lf 2007251))) (node (node (lf 11879456909) (lf 105560230330375) (lf 11879456909) (lf 11879456909)) (node (lf 105564995960976) (lf 125352782102568) (lf 105564995960976) (lf 105564995960976)) (node (lf 135254830104726) (lf 1032282) (lf 135254830104726) (lf 135254830104726)) (node (lf 14093884496544365527102) (lf 936830092259754004) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 85232590957989897410068490) (lf 6862891440528599253016) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691389105) (lf 136350985551916) (lf 106115691389105) (lf 106115691389105)) (node (lf 140752589668560) (lf 1130494776001740822) (lf 140752589668560) (lf 140752589668560)) (node (lf 3244331) (lf 101166076330020) (lf 3244331) (lf 3244331))) (node (node (lf 11476967587) (lf 918820090991149084) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874309) (lf 8412670166292385923136) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500738601) (lf 138001461477438) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391835) (lf 936853182003937342) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1155211) (lf 1035913685531148316) (lf 1155211) (lf 1155211)) (node (lf 130304007577765) (lf 864785690750451752) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085573325) (lf 1008918475173527628) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023543) (lf 1071957875780075532) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 13690830859) (lf 10403111059) (lf 10403111059)) (node (lf 136902151184537) (lf 105564659515436) (lf 136902151184537) (lf 136902151184537)) (node (lf 52233044189211) (lf 15301689444) (lf 52233044189211) (lf 52233044189211)) (node (lf 3416479) (lf 792716003695263766) (lf 3416479) (lf 3416479))) (node (node (lf 10478164980977407000588) (lf 774702705905336344) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13624713411) (lf 900822187169611834) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 138001058578458) (lf 15504007331) (lf 15504007331)) (node (lf 3506485) (lf 999900283486847014) (lf 3506485) (lf 3506485))) (node (node (lf 6778331173) (lf 9150359765465805717532) (lf 6778331173) (lf 6778331173)) (node (lf 58829979607107) (lf 1026926275271098432) (lf 58829979607107) (lf 58829979607107)) (node (lf 59930565173323) (lf 1103509465208782916) (lf 59930565173323) (lf 59930565173323)) (lf 3424613)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15436406946) (lf 864776897476165660) (lf 15436406946) (lf 15436406946)) (node (lf 100344827885064449117683724) (lf 954873079279550536) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906676941) (lf 6124985642184786214924) (lf 15906676941) (lf 15906676941))) (node (node (lf 7526974222789667537028) (lf 94564040146951) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468967) (lf 1008916274136809512) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 123159530176596) (lf 14295916739) (lf 14295916739)) (node (lf 1121531563521933496) (lf 7010456383720266088468) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 117108525670533) (lf 136348770959450) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227824150619963546) (lf 8265096202707324796972) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241820701) (lf 1130496974353940492) (lf 6241820701) (lf 6241820701)) (node (lf 3326229) (lf 7010528444612839030810) (lf 3326229) (lf 3326229))) (node (node (lf 12819095707) (lf 8412634115505134338072) (lf 12819095707) (lf 12819095707)) (node (lf 125907571876035) (lf 1008908578226700346) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003074085041038983332) (lf 1130500274633703462) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3260741) (lf 882806693846089776) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483200005) (lf 3441021) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532267569981440010) (lf 918820094346887196) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 1026930674659786824) (lf 5436465227) (lf 5436465227)) (node (lf 131407076245678) (lf 675616915825278988) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433759) (lf 102263910252602) (lf 1433759) (lf 1433759)) (node (lf 35737416605737) (lf 7114276904) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544200348022960848916) (lf 123152416637018) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2105581) (lf 936849887495585812) (lf 2105581) (lf 2105581))) (node (node (lf 5972893717) (lf 868359) (lf 5972893717) (lf 5972893717)) (node (lf 106115691405487) (lf 123156845821996) (lf 106115691405487) (lf 106115691405487)) (node (lf 1843297) (lf 1103489670777962516) (lf 1843297) (lf 1843297)) (node (lf 3244321) (lf 7231889378995314442276) (lf 3244321) (lf 3244321))) (node (node (lf 10625756967207314882584) (lf 1026904285038542872) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 8412670170696942895236) (lf 8412616123096857378880) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577847527) (lf 138000118513706) (lf 16577847527) (lf 16577847527)) (node (lf 3342675) (lf 111063023157322) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13490135173) (lf 85771235426332) (lf 13490135173) (lf 13490135173)) (node (lf 11068262641749675245580) (lf 1008892086894460956) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1712209) (lf 954875279644983372) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 828755799320117260) (lf 2023635) (lf 2023635))) (node (node (lf 14027202705) (lf 105562445430848) (lf 14027202705) (lf 14027202705)) (node (lf 102266595197074) (lf 8456585256) (lf 102266595197074) (lf 102266595197074)) (node (lf 66526426865737) (lf 125359358771296) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303889002688) (lf 1071938082557329428) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 711654513434574986) (lf 8412417942723020161048) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 141300197695665) (lf 7527136375461634375738) (lf 141300197695665) (lf 141300197695665)) (node (lf 7181475939) (lf 1130507970141470742) (lf 7181475939) (lf 7181475939)) (node (lf 3457325) (lf 8191210142822503530532) (lf 3457325) (lf 3457325))) (node (node (lf 12013854883) (lf 1035913683047612444) (lf 12013854883) (lf 12013854883)) (node (lf 15638012101) (lf 9150539929242110165056) (lf 15638012101) (lf 15638012101)) (node (lf 128108608659657) (lf 16443179096) (lf 128108608659657) (lf 128108608659657)) (node (lf 3539291) (lf 8781695118660283990078) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1155085) (lf 10470121500) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 1026915279751708712) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085556881) (lf 126457528238156) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523800679) (lf 7674728317161321299980) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161240211) (lf 1026937269984591883) (lf 14161240211) (lf 14161240211)) (node (lf 16644513944) (lf 7822320301741961707564) (lf 16644513944) (lf 16644513944)) (node (lf 52232909905947) (lf 15301853284) (lf 52232909905947) (lf 52232909905947)) (node (lf 3383707) (lf 7674701301061115166742) (lf 3383707) (lf 3383707))) (node (node (lf 103364630364308) (lf 7527109335172172431384) (lf 103364630364308) (lf 103364630364308)) (node (lf 1728707) (lf 8486421110491804434490) (lf 1728707) (lf 1728707)) (node (lf 59930430971941) (lf 1130517866014703642) (lf 59930430971941) (lf 59930430971941)) (node (lf 3424567) (lf 8560145025396877279270) (lf 3424567) (lf 3424567))) (node (node (lf 88255274378863047984037892) (lf 7527109337371195686940) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291233317385788735498) (lf 1035933475868033088) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076801067) (lf 1130525565817438282) (lf 61030076801067) (lf 61030076801067)) (lf 3359079)))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 1597573) (lf 1597573)) (node (lf 57727112241189) (lf 7527172387765978988572) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724082885) (lf 109958277054536) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 7010429357724455305228) (lf 1957999) (lf 1957999))) (node (node (lf 647179) (lf 94565113888779) (lf 647179) (lf 647179)) (node (lf 12819243183) (lf 112156226453544) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 1026937270387376212) (lf 1744981) (lf 1744981)) (node (lf 1007723) (lf 7231862348601457147924) (lf 1007723) (lf 1007723))) (node (node (lf 954846693886673028) (lf 15033171979) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12685107373) (lf 9150539918246993887276) (lf 12685107373) (lf 12685107373)) (node (lf 69825498701915) (lf 134699570364428) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277079) (lf 101165405241370) (lf 3277079) (lf 3277079))) (node (node (lf 14966841503) (lf 116558433779736) (lf 14966841503) (lf 14966841503)) (node (lf 117111747322053) (lf 125356808634426) (lf 117111747322053) (lf 117111747322053)) (node (lf 13208400242012188368994) (lf 1130507971215212582) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3342667) (lf 1044936280431722544) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1220741) (lf 3359103) (lf 1220741) (lf 1220741)) (node (lf 783720904639398026) (lf 954848890023739420) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731147) (lf 13422641224) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 6272586616372495335436) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 102263910383674) (lf 1187857) (lf 1187857)) (node (lf 11215841098488869093392) (lf 1035951066443415592) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 134154714497172) (lf 125351439925338) (lf 134154714497172) (lf 134154714497172)) (node (lf 1941693) (lf 7674701299961603538964) (lf 1941693) (lf 1941693))) (node (node (lf 12416393365) (lf 9329164394) (lf 12416393365) (lf 12416393365)) (node (lf 105565935583390) (lf 125355869110316) (lf 105565935583390) (lf 105565935583390)) (node (lf 6510338129) (lf 134700107235348) (lf 6510338129) (lf 6510338129)) (node (lf 3162407) (lf 828759099465662500) (lf 3162407) (lf 3162407))) (node (node (lf 1335331) (lf 10201415704) (lf 1335331) (lf 1335331)) (node (lf 1695945) (lf 7822338327135587500096) (lf 1695945) (lf 1695945)) (node (lf 1908841) (lf 138001058758704) (lf 1908841) (lf 1908841)) (node (lf 3473749) (lf 1071971072872398928) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13422952580) (lf 864776899690758172) (lf 13422952580) (lf 13422952580)) (node (lf 103915728511147) (lf 126454307012636) (lf 103915728511147) (lf 103915728511147)) (node (lf 53331750363153) (lf 13690945612) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056371) (lf 792710506137124876) (lf 2056371) (lf 2056371))) (node (node (lf 5570207763) (lf 1008916274136809479) (lf 5570207763) (lf 5570207763)) (node (lf 20669825044) (lf 7527109346167288709164) (lf 20669825044) (lf 20669825044)) (node (lf 53332287234073) (lf 15033253984) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227907) (lf 693636811892932630) (lf 3227907) (lf 3227907))) (node (node (lf 1286173) (lf 702645113209454616) (lf 1286173) (lf 1286173)) (node (lf 1153027620231119024) (lf 8412580091001303466042) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6913024067) (lf 137998776336406) (lf 6913024067) (lf 6913024067)) (node (lf 3244337) (lf 1044925280483475492) (lf 3244337) (lf 3244337))) (node (node (lf 8338730055520019054755) (lf 7084324429206577840156) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1908937) (lf 12885639232) (lf 1908937) (lf 1908937)) (node (lf 136355080093924) (lf 1130511271360757822) (lf 136355080093924) (lf 136355080093924)) (node (lf 3277151) (lf 8560289157077627813956) (lf 3277151) (lf 3277151)))) (node (node (node (lf 81000833945388945089052676) (lf 94560953106439) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488486540) (lf 94566456066088) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 941365585509941392) (lf 136353133035596) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2040055) (lf 8781587004781436207116) (lf 2040055) (lf 2040055))) (node (node (lf 5704425491) (lf 116557561708628) (lf 5704425491) (lf 5704425491)) (node (lf 34638576050203) (lf 109962706092076) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825608357357961242) (lf 16643981418) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260685) (lf 8560172038198548529174) (lf 3260685) (lf 3260685))) (node (node (lf 1302559) (lf 102264782405656) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 954865381624414266) (lf 1613893) (lf 1613893)) (node (lf 13134568226422340206628) (lf 1130500274499485732) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3391803) (lf 1071947978161979430) (lf 3391803) (lf 3391803))) (node (node (lf 125355869642914) (lf 8412553052910864777244) (lf 125355869642914) (lf 125355869642914)) (node (lf 113263389532298) (lf 12885934144) (lf 113263389532298) (lf 113263389532298)) (node (lf 109412288176133265261609002) (lf 1130525566220091472) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3391851))))) (node (node (node (node (node (lf 155655) (lf 3195245) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 7379562406379015110684) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 8412634141893413404744) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742821) (lf 138004682096728) (lf 7315742821) (lf 7315742821))) (node (node (lf 112710479126669) (lf 327687) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719399) (lf 954868679756480552) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 116555346821204) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161176) (lf 7674521155976508391444) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 83418980732527781374738436) (lf 7114276875) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105016045559979) (lf 8265060173910305767468) (lf 105016045559979) (lf 105016045559979)) (node (lf 6241869909) (lf 1130484879725854732) (lf 6241869909) (lf 6241869909)) (node (lf 3260687) (lf 6272631660065350516762) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 900803494398197784) (lf 2080595991) (lf 2080595991)) (node (lf 55531042054213) (lf 954865384040333370) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108474425509) (lf 1103496268921569316) (lf 128108474425509) (lf 128108474425509)) (node (lf 3375425) (lf 792726998811541546) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 109961632350236) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 1008916274808094792) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438291503) (lf 8191020978444014092300) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1187979) (lf 1116987274916986924) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 116554273030184) (lf 12819226791) (lf 12819226791)) (node (lf 51133264076869) (lf 1035944470984310868) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007709) (lf 7674593213570546450452) (lf 1007709) (lf 1007709))) (node (node (lf 10268893331) (lf 125351439925255) (lf 10268893331) (lf 10268893331)) (node (lf 1564735) (lf 94565114265644) (lf 1564735) (lf 1564735)) (node (lf 12913153249393756454942) (lf 1130488178797658132) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244315) (lf 8781505947684724785178) (lf 3244315) (lf 3244315))) (node (node (lf 4362313745) (lf 83569997987864) (lf 4362313745) (lf 4362313745)) (node (lf 125908377247941) (lf 1116994970223198266) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257891) (lf 137999850078246) (lf 15638257891) (lf 15638257891)) (node (lf 3178833) (lf 909834889216999492) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221601413) (lf 3506559) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 85769021243420) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 1117002667207360584) (lf 16040730831) (lf 16040730831)) (node (lf 2023669) (lf 693631314334793740) (lf 2023669) (lf 2023669))) (node (node (lf 663569) (lf 954868679756480523) (lf 663569) (lf 663569)) (node (lf 864788446912544912) (lf 125351439925288) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 2023647) (lf 136347495776346) (lf 2023647) (lf 2023647)) (node (lf 14093884496544902529118) (lf 8560172037099036901396) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 85231410240267290920763402) (lf 1138814) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592305) (lf 11543593004) (lf 4362592305) (lf 4362592305)) (node (lf 140752589668560) (lf 1130488178931875862) (lf 140752589668560) (lf 140752589668560)) (node (lf 3457321) (lf 855785095276511268) (lf 3457321) (lf 3457321))) (node (node (lf 6644097059) (lf 774704900767809564) (lf 6644097059) (lf 6644097059)) (node (lf 126457663258818) (lf 112163071557696) (lf 126457663258818) (lf 126457663258818)) (node (lf 66527500754985) (lf 1130525564072607792) (lf 66527500754985) (lf 66527500754985)) (node (lf 3277145) (lf 7674728344649111994430) (lf 3277145) (lf 3277145)))) (node (node (node (lf 221195) (lf 1008892084880637959) (lf 221195) (lf 221195)) (node (lf 103915460059277) (lf 10470015004) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396644407632502259728) (lf 1008918473831350348) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2040053) (lf 936849886958714892) (lf 2040053) (lf 2040053))) (node (node (lf 10403094675) (lf 1026932871938015243) (lf 10403094675) (lf 10403094675)) (node (lf 170432221659174) (lf 7822284272944942678060) (lf 170432221659174) (lf 170432221659174)) (node (lf 12691900407449987383320) (lf 1117015861346893920) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3318163) (lf 828752501456273430) (lf 3318163) (lf 3318163))) (node (node (lf 51129237069845) (lf 774702704831594520) (lf 51129237069845) (lf 51129237069845)) (node (lf 5570650179) (lf 864793391492759610) (lf 5570650179) (lf 5570650179)) (node (lf 15369789635) (lf 1130494776270176282) (lf 15369789635) (lf 15369789635)) (node (lf 3391797) (lf 909828290939273254) (lf 3391797) (lf 3391797))) (node (node (lf 3020234789) (lf 8412490002516081475612) (lf 3020234789) (lf 3020234789)) (node (lf 1663051) (lf 123158187999296) (lf 1663051) (lf 1663051)) (node (lf 61030211084387) (lf 1130531062570352702) (lf 61030211084387) (lf 61030211084387)) (node (lf 3490145) (lf 8781695128555888640080) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286739) (lf 3342703) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 8265006121918684200988) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551710733) (lf 954873078205808712) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315693613) (lf 5534689831825006821388) (lf 7315693613) (lf 7315693613))) (node (node (lf 112711552835717) (lf 837764092583575563) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243499) (lf 105560230330408) (lf 4228243499) (lf 4228243499)) (node (lf 6107586579) (lf 8412724220483030745172) (lf 6107586579) (lf 6107586579)) (node (lf 141303956185273) (lf 6125012668180596998164) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 86321931657349) (lf 1138778) (lf 86321931657349) (lf 86321931657349)) (node (lf 102816351084699) (lf 9150503889449974857772) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321741) (lf 1103472078054785036) (lf 6510321741) (lf 6510321741)) (node (lf 3195157) (lf 8560036932408750424090) (lf 3195157) (lf 3195157))) (node (node (lf 6375596055) (lf 900803496814116888) (lf 6375596055) (lf 6375596055)) (node (lf 97926681115941660810297348) (lf 1116994970223067194) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041039229092) (lf 1103509463061299236) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522881) (lf 1044936280029069354) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409392645) (lf 3375485) (lf 1409392645) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 918820093004709916) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062962225558880396) (lf 8486529204579442917448) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040902862) (lf 6051207673089068548108) (lf 16040902862) (lf 16040902862))) (node (node (lf 1302667) (lf 864793387331960843) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 14227767336) (lf 1450033) (lf 1450033)) (node (lf 12544200349672429731908) (lf 136353669906516) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2056429) (lf 7231916391796985692180) (lf 2056429) (lf 2056429))) (node (node (lf 1677910037) (lf 15435874315) (lf 1677910037) (lf 1677910037)) (node (lf 8523341883) (lf 8412724198492798189612) (lf 8523341883) (lf 8523341883)) (node (lf 15101321423) (lf 1103478675661520916) (lf 15101321423) (lf 15101321423)) (node (lf 3522845) (lf 828753601907441700) (lf 3522845) (lf 3522845))) (node (node (lf 6510092305) (lf 1008889886529028120) (lf 6510092305) (lf 6510092305)) (node (lf 8412670172896167502018) (lf 1116994970625966138) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257831) (lf 1130507971483648042) (lf 15638257831) (lf 15638257831)) (node (lf 3293521) (lf 1044942878038360132) (lf 3293521) (lf 3293521)))) (node (node (node (lf 188423) (lf 1008889885857349639) (lf 188423) (lf 188423)) (node (lf 59926403964941) (lf 8412724189696705167388) (lf 59926403964941) (lf 59926403964941)) (node (lf 1827023) (lf 954875278302806092) (lf 1827023) (lf 1827023)) (node (lf 2007219) (lf 8560027917512914272268) (lf 2007219) (lf 2007219))) (node (node (lf 14026940557) (lf 12885426187) (lf 14026940557) (lf 14026940557)) (node (lf 105564995944592) (lf 15435874344) (lf 105564995944592) (lf 105564995944592)) (node (lf 53332287332425) (lf 136347898544218) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249018081) (lf 8560226080294565445652) (lf 17249018081) (lf 17249018081))) (node (node (lf 102815008792731) (lf 7379400274593406222360) (lf 102815008792731) (lf 102815008792731)) (node (lf 141300197744825) (lf 11543756844) (lf 141300197744825) (lf 141300197744825)) (node (lf 17181712592) (lf 1130496975025029142) (lf 17181712592) (lf 17181712592)) (node (lf 3260715) (lf 999900283352629284) (lf 3260715) (lf 3260715))) (node (node (lf 12013838499) (lf 954848888546983964) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745221) (lf 8486457142587358347328) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731139051561) (lf 134703329247300) (lf 57731139051561) (lf 57731139051561)) (node (lf 3440987) (lf 8191291221909447508030) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1269899) (lf 85769020735495) (lf 1269899) (lf 1269899)) (node (lf 103915728511117) (lf 954857684640038952) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085573321) (lf 1026932872340865100) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523817079) (lf 7231979437793722482700) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013723795) (lf 13691347020) (lf 12013723795) (lf 12013723795)) (node (lf 12886417560) (lf 9150449846254446313516) (lf 12886417560) (lf 12886417560)) (node (lf 51133398278219) (lf 1117018059967381604) (lf 51133398278219) (lf 51133398278219)) (node (lf 3449251) (lf 101165136805910) (lf 3449251) (lf 3449251))) (node (node (lf 86322065875085) (lf 94568200896536) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 109963645616186) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 1130507970409906202) (lf 1876069) (lf 1876069)) (node (lf 3522869) (lf 1044936279760633894) (lf 3522869) (lf 3522869))) (node (node (lf 3020201989) (lf 774704906270769180) (lf 3020201989) (lf 3020201989)) (node (lf 99739700883462732043010058) (lf 125357211287616) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 59930565173291) (lf 1130534361507938372) (lf 59930565173291) (lf 59930565173291)) (lf 3457381)))) (node (node (node (node (lf 1138821) (lf 3424627) (lf 1138821) (lf 1138821)) (node (lf 15436464295) (lf 105563585773596) (lf 15436464295) (lf 15436464295)) (node (lf 100344827939109294114947084) (lf 116561655005256) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676909) (lf 6272559594774731063308) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046280383705464964) (lf 94567328858156) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449600047) (lf 1026930672914726952) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 9150593983432754987092) (lf 14295916691) (lf 14295916691)) (node (lf 1153058410180968632) (lf 7674539170375017906196) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 702645114753925252) (lf 8456454155) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9224218816401005428890) (lf 8412670155297269645356) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241755165) (lf 1130500272888872972) (lf 6241755165) (lf 6241755165)) (node (lf 3162391) (lf 792718202718519322) (lf 3162391) (lf 3162391))) (node (node (lf 14966579355) (lf 112160387203096) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289283) (lf 123157785346106) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892455) (lf 134702523793446) (lf 1892455) (lf 1892455)) (node (lf 3342661) (lf 936849889374634032) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630683653) (lf 3473789) (lf 4630683653) (lf 4630683653)) (node (lf 102816082665643) (lf 954848888949997596) (lf 102816082665643) (lf 102816082665643)) (node (lf 6376005711) (lf 126457259802696) (lf 6376005711) (lf 6376005711)) (node (lf 131407076245678) (lf 8559964867118130970636) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695903) (lf 1026922978950807610) (lf 1695903) (lf 1695903)) (node (lf 35737416605713) (lf 737320) (lf 35737416605713) (lf 35737416605713)) (node (lf 12544200349672429617172) (lf 15033172058) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2105533) (lf 101165002588180) (lf 2105533) (lf 2105533))) (node (node (lf 10268893333) (lf 868363) (lf 10268893333) (lf 10268893333)) (node (lf 106115691405471) (lf 9150593961442522431532) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510338141) (lf 1103492969312894996) (lf 6510338141) (lf 6510338141)) (node (lf 3277089) (lf 7674611236765148987428) (lf 3277089) (lf 3277089))) (node (node (lf 10625756967207314882576) (lf 125354526933016) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 8412670172895966150788) (lf 900825485704495168) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911015) (lf 1130525563669954602) (lf 16040911015) (lf 16040911015)) (node (lf 3375445) (lf 1044946176573243466) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13490135185) (lf 774704907143184412) (lf 13490135185) (lf 13490135185)) (node (lf 11068532859376786292772) (lf 1026906484061798428) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 53331750412361) (lf 1008918473160212556) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023603) (lf 7453250294686092181516) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 918844280247222279) (lf 1204243) (lf 1204243)) (node (lf 2523172) (lf 16643981352) (lf 2523172) (lf 2523172)) (node (lf 48933972287513) (lf 1035951066711900256) (lf 48933972287513) (lf 48933972287513)) (node (lf 3187075) (lf 8781695095570539806740) (lf 3187075) (lf 3187075))) (node (node (lf 837756402579759242) (lf 8486204919017992585240) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 869299194305118384) (lf 7822284280641524072506) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6778806339) (lf 1130511268676403222) (lf 6778806339) (lf 6778806339)) (node (lf 3522861) (lf 8560172045895129923620) (lf 3522861) (lf 3522861))) (node (node (lf 15235080355) (lf 85769020833820) (lf 15235080355) (lf 15235080355)) (node (lf 1646789) (lf 954868682575216704) (lf 1646789) (lf 1646789)) (node (lf 136904835915977) (lf 138003608961118) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293533) (lf 7674755369545411149892) (lf 3293533) (lf 3293533)))) (node (node (node (lf 42334217707533) (lf 1116978478823964700) (lf 42334217707533) (lf 42334217707533)) (node (lf 6936768500368374268044) (lf 94565113888808) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085524113) (lf 13691076684) (lf 123709085524113) (lf 123709085524113)) (node (lf 1040503) (lf 8560172032700990390284) (lf 1040503) (lf 1040503))) (node (node (lf 7748434236364146507923) (lf 14227767303) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261784) (lf 900814489514475564) (lf 136352328261784) (lf 136352328261784)) (node (lf 52232909840411) (lf 15435907174) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 855766398478565398) (lf 3178765) (lf 3178765))) (node (node (lf 103364630364300) (lf 7822257240352062128152) (lf 103364630364300) (lf 103364630364300)) (node (lf 1859779) (lf 918836585679126586) (lf 1859779) (lf 1859779)) (node (lf 57731139018789) (lf 1130525562596212762) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473719) (lf 882796792335859750) (lf 3473719) (lf 3473719))) (node (node (lf 125905692565667) (lf 7822257242551085383708) (lf 125905692565667) (lf 125905692565667)) (node (lf 113813212455107) (lf 12885770304) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076604459) (lf 1130534361910591562) (lf 61030076604459) (lf 61030076604459)) (lf 3408231)))) (node (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 57727649128487) (lf 7822320292945868685340) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912724082829) (lf 13422510152) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438324327) (lf 7231790286609372577804) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 647175) (lf 94567328989228) (lf 647175) (lf 647175)) (node (lf 16040468655) (lf 1008918473160097832) (lf 16040468655) (lf 16040468655)) (node (lf 48933972369429) (lf 125358553464916) (lf 48933972369429) (lf 48933972369429)) (node (lf 1007707) (lf 7674584206371291693076) (lf 1007707) (lf 1007707))) (node (node (lf 954848892909928580) (lf 15033524320) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12685107357) (lf 954857687458938924) (lf 12685107357) (lf 12685107357)) (node (lf 69825498701903) (lf 1130525561656688652) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293463) (lf 1044936278955327514) (lf 3293463) (lf 3293463))) (node (node (lf 4362330141) (lf 9150539907251877609496) (lf 4362330141) (lf 4362330141)) (node (lf 125907840344261) (lf 1026922978078392378) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798886) (lf 1130511269750145062) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375437) (lf 1071957878195994672) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 837765199746654346) (lf 116558702215196) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449862223) (lf 1117002666804592712) (lf 7449862223) (lf 7449862223)) (node (lf 1007715) (lf 6493947545257412608012) (lf 1007715) (lf 1007715))) (node (node (lf 139277) (lf 12482723851) (lf 139277) (lf 139277)) (node (lf 11215908654132681342992) (lf 123152416636968) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1098995421161226388) (lf 15301640282) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1153058959936815292) (lf 855765298966937620) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 101165338640532) (lf 16643981319) (lf 101165338640532) (lf 101165338640532)) (node (lf 864796144299262110) (lf 9150611975841031946284) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510321753) (lf 137998642118676) (lf 6510321753) (lf 6510321753)) (node (lf 3211559) (lf 7231916400593078714404) (lf 3211559) (lf 3211559))) (node (node (lf 2617548835) (lf 1116976278525526040) (lf 2617548835) (lf 2617548835)) (node (lf 15503843529) (lf 918839883140268096) (lf 15503843529) (lf 15503843529)) (node (lf 66527500755045) (lf 1130507971886301232) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490133) (lf 127555697705048) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13423018116) (lf 954848888546885639) (lf 13423018116) (lf 13423018116)) (node (lf 97318390292621) (lf 10469851164) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502292552) (lf 1117004865827717196) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1859795) (lf 8560081960708442816524) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 13422911560) (lf 1812127763) (lf 1812127763)) (node (lf 4228177943) (lf 837764094731173932) (lf 4228177943) (lf 4228177943)) (node (lf 66526963769369) (lf 1117015860944126048) (lf 66526963769369) (lf 66526963769369)) (node (lf 3252619) (lf 8191048005539336503318) (lf 3252619) (lf 3252619))) (node (node (lf 1946378261) (lf 10200875032) (lf 1946378261) (lf 1946378261)) (node (lf 1153027620096901296) (lf 8486367067296275890234) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6913024035) (lf 1130525562327777302) (lf 6913024035) (lf 6913024035)) (node (lf 3260721) (lf 828755801064947750) (lf 3260721) (lf 3260721))) (node (node (lf 1351717) (lf 7527046286976412385308) (lf 1351717) (lf 1351717)) (node (lf 128107132035269) (lf 1116998268757950528) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108541542600) (lf 1130514569895690302) (lf 128108541542600) (lf 128108541542600)) (node (lf 3318163) (lf 8781695121958818873412) (lf 3318163) (lf 3318163)))) (node (node (node (lf 81000834017446539126980612) (lf 94560953106443) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 102261695397928) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1008921229322190992) (lf 13691240524) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023655) (lf 1044912086343942156) (lf 2023655) (lf 2023655))) (node (node (lf 1946361877) (lf 123151745499143) (lf 1946361877) (lf 1946361877)) (node (lf 1414197357364863018) (lf 9150485875051465343020) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 104576584825608357357895706) (lf 1032298) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326221) (lf 8560199059796312801302) (lf 3326221) (lf 3326221))) (node (node (lf 253979) (lf 7822284261949826400280) (lf 253979) (lf 253979)) (node (lf 42336097181763) (lf 8265096210403906191418) (lf 42336097181763) (lf 42336097181763)) (node (lf 13134550210374361710628) (lf 134702523777060) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3440955) (lf 8781695105466144456742) (lf 3440955) (lf 3440955))) (node (node (lf 1026915284114751620) (lf 837755299711893532) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112163810721930) (lf 1116998269160849472) (lf 112163810721930) (lf 112163810721930)) (node (lf 109412288176133265261412394) (lf 1103509466014089296) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3441003))))) (node (node (node (node (node (lf 548871) (lf 3162479) (lf 548871) (lf 548871)) (node (lf 2751782947) (lf 7527136358968959959068) (lf 2751782947) (lf 2751782947)) (node (lf 59928551710789) (lf 918844282260521032) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742797) (lf 1130534363252768862) (lf 7315742797) (lf 7315742797))) (node (node (lf 112711552868493) (lf 327691) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228259887) (lf 1008911876090232872) (lf 4228259887) (lf 4228259887)) (node (lf 5704933443) (lf 14227816532) (lf 5704933443) (lf 5704933443)) (node (lf 206716307046488) (lf 675621313871790100) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 86321931657363) (lf 9329000538) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015911276715) (lf 8412634126500250615852) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241869901) (lf 1130485979237498892) (lf 6241869901) (lf 6241869901)) (node (lf 3293455) (lf 6493992588950267789338) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 8412616101106624823320) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 1008908577555562554) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132933) (lf 1130517866685792292) (lf 130307766132933) (lf 130307766132933)) (node (lf 3408193) (lf 8560081977201117233194) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597603) (lf 3539321) (lf 1597603) (lf 1597603)) (node (lf 25841543503907) (lf 9150485866255372320796) (lf 25841543503907) (lf 25841543503907)) (node (lf 1062963875027697860) (lf 123158724870216) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13503516619794991923246) (lf 8559955859918876213260) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302673) (lf 94566456066059) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 1008922871206674472) (lf 16040452263) (lf 16040452263)) (node (lf 51133264076821) (lf 14227947604) (lf 51133264076821) (lf 51133264076821)) (node (lf 893021) (lf 747678907909849108) (lf 893021) (lf 893021))) (node (node (lf 10671562903) (lf 125351439925259) (lf 10671562903) (lf 10671562903)) (node (lf 4362592315) (lf 11543461932) (lf 4362592315) (lf 4362592315)) (node (lf 105785658228184424664121374) (lf 1103472078591655956) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277083) (lf 8560172040397571784730) (lf 3277083) (lf 3277083))) (node (node (lf 6510092317) (lf 10201284632) (lf 6510092317) (lf 6510092317)) (node (lf 117111747289221) (lf 102263037968442) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040927463) (lf 1130525563401519142) (lf 16040927463) (lf 16040927463)) (node (lf 3211601) (lf 936856486981271620) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074183301) (lf 3539327) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 10469720092) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695947) (lf 954875277229064268) (lf 1695947) (lf 1695947)) (node (lf 2056437) (lf 828752500785184780) (lf 2056437) (lf 2056437))) (node (node (lf 5436219409) (lf 105559156588555) (lf 5436219409) (lf 5436219409)) (node (lf 105564995961004) (lf 15301640232) (lf 105564995961004) (lf 105564995961004)) (node (lf 1826967) (lf 8456585306) (lf 1826967) (lf 1826967)) (node (lf 14093884496544902529086) (lf 7674755343157132083220) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 85232590831888008332066826) (lf 136348771008632) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028272) (lf 1116987273641803820) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101313232) (lf 1103472078725873686) (lf 15101313232) (lf 15101313232)) (node (lf 3162411) (lf 882806693040783396) (lf 3162411) (lf 3162411))) (node (node (lf 6644129827) (lf 864776894657396764) (lf 6644129827) (lf 6644129827)) (node (lf 1646665) (lf 954868680159297600) (lf 1646665) (lf 1646665)) (node (lf 57731273269289) (lf 1130534360165761072) (lf 57731273269289) (lf 57731273269289)) (node (lf 3342681) (lf 882809986475393086) (lf 3342681) (lf 3342681)))) (node (node (node (lf 352267) (lf 1008892087766876188) (lf 352267) (lf 352267)) (node (lf 103915728511141) (lf 1116978477951549468) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396644407632368042000) (lf 123158993305676) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007269) (lf 101164465717260) (lf 2007269) (lf 2007269))) (node (node (lf 12013707411) (lf 112159515033676) (lf 12013707411) (lf 12013707411)) (node (lf 170432221659158) (lf 8412580083304722071596) (lf 170432221659158) (lf 170432221659158)) (node (lf 52233044189267) (lf 126459138850916) (lf 52233044189267) (lf 52233044189267)) (node (lf 3326211) (lf 828753600967917590) (lf 3326211) (lf 3326211))) (node (node (lf 1946329101) (lf 8264916047727113371672) (lf 1946329101) (lf 1946329101)) (node (lf 6644392003) (lf 7822320309438543102010) (lf 6644392003) (lf 6644392003)) (node (lf 15369789603) (lf 1130496975293464602) (lf 15369789603) (lf 15369789603)) (node (lf 3424565) (lf 936849888703545382) (lf 3424565) (lf 3424565))) (node (node (lf 55528357437477) (lf 774704904928591900) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979623499) (lf 1008911878103760960) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030211084363) (lf 1130534361105285182) (lf 61030211084363) (lf 61030211084363)) (node (lf 3514795) (lf 1044957166320730200) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (node (lf 11678310562) (lf 8412580074508629049372) (lf 11678310562) (lf 11678310562)) (node (lf 44535388872717) (lf 8265096218100487585864) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 5682263784414951669772) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552966797) (lf 864785690750451723) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468971) (lf 12885426216) (lf 7449468971) (lf 7449468971)) (node (lf 12470404363979179180050) (lf 8486511196778003169364) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 1153058410315284712) (lf 6272586620770541846548) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 117108525703317) (lf 136347495645191) (lf 117108525703317) (lf 117108525703317)) (node (lf 9224227824150620029098) (lf 918828890439909420) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321693) (lf 1130493675819008012) (lf 6510321693) (lf 6510321693)) (node (lf 3227925) (lf 6494019610548032061466) (lf 3227925) (lf 3227925))) (node (node (lf 6375858207) (lf 7822338305145354944536) (lf 6375858207) (lf 6375858207)) (node (lf 112713432342723) (lf 102263037837370) (lf 112713432342723) (lf 112713432342723)) (node (lf 9003056068993060733092) (lf 1130534359360454692) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3547567) (lf 1071957877793341482) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3391869) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 112160655638556) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062963875027648652) (lf 125357748158536) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16040902830) (lf 6272568601973985820684) (lf 16040902830) (lf 16040902830))) (node (node (lf 1433739) (lf 918836587893719098) (lf 1433739) (lf 1433739)) (node (lf 35737416622125) (lf 116556688949288) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544200349672429731860) (lf 14228111444) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2056381) (lf 7674638249566820237332) (lf 2056381) (lf 2056381))) (node (node (lf 48929945346069) (lf 15436177510) (lf 48929945346069) (lf 48929945346069)) (node (lf 8523341871) (lf 8486511174787770613804) (lf 8523341871) (lf 8523341871)) (node (lf 15101321375) (lf 101165002874900) (lf 15101321375) (lf 15101321375)) (node (lf 3178785) (lf 7453232293481722200100) (lf 3178785) (lf 3178785))) (node (node (lf 10625612833327407104016) (lf 123155503644696) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 7822338331541218279556) (lf 7822320312737077985344) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911075) (lf 1130514568553513002) (lf 16040911075) (lf 16040911075)) (node (lf 3342673) (lf 1071964475802632260) (lf 3342673) (lf 3342673)))) (node (node (node (lf 319495) (lf 1026904287253135384) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 123155772080156) (lf 26941055082509) (lf 26941055082509)) (node (lf 1958095) (lf 116561923440716) (lf 1958095) (lf 1958095)) (node (lf 2056439) (lf 8781388846397831544844) (lf 2056439) (lf 2056439))) (node (node (lf 1450129) (lf 12886040640) (lf 1450129) (lf 1450129)) (node (lf 12550824099) (lf 868392) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769429) (lf 8486529217773582450784) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018049) (lf 8781587009179482718228) (lf 17249018049) (lf 17249018049))) (node (node (lf 102814874558611) (lf 7822122132363240767512) (lf 102814874558611) (lf 102814874558611)) (node (lf 141300197744817) (lf 1116987274044571692) (lf 141300197744817) (lf 141300197744817)) (node (lf 1859683) (lf 1130500273559961622) (lf 1859683) (lf 1859683)) (node (lf 3309867) (lf 1044936279626416164) (lf 3309867) (lf 3309867))) (node (node (lf 15235063971) (lf 85767947091996) (lf 15235063971) (lf 15235063971)) (node (lf 57730333810761) (lf 954868681233039424) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500509225) (lf 138002266783818) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473755) (lf 999903577189843006) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1400971) (lf 85771235967004) (lf 1400971) (lf 1400971)) (node (lf 130304007577741) (lf 94564040146984) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085556937) (lf 125358016593996) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147495) (lf 7674701295563557027852) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 112159515197516) (lf 14161207443) (lf 14161207443)) (node (lf 16644571321) (lf 864785694911365164) (lf 16644571321) (lf 16644571321)) (node (lf 51133398278171) (lf 125352782151780) (lf 51133398278171) (lf 51133398278171)) (node (lf 3514795) (lf 1044936278686892054) (lf 3514795) (lf 3514795))) (node (node (lf 103914386137229) (lf 774702707247513624) (lf 103914386137229) (lf 103914386137229)) (node (lf 15235326147) (lf 9150485882748046737466) (lf 15235326147) (lf 15235326147)) (node (lf 59930162520101) (lf 1130511268944838682) (lf 59930162520101) (lf 59930162520101)) (node (lf 3359031) (lf 1071957877524906022) (lf 3359031) (lf 3359031))) (node (node (lf 6778363941) (lf 7084387479601361141788) (lf 6778363941) (lf 6778363941)) (node (lf 99740291179273090748661770) (lf 1026926276613275712) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 59930564976683) (lf 1130517869235929162) (lf 59930564976683) (lf 59930564976683)) (lf 3506533)))) (node (node (node (node (lf 1204357) (lf 3539315) (lf 1204357) (lf 1204357)) (node (lf 126455515504802) (lf 9150449837458353291292) (lf 126455515504802) (lf 126455515504802)) (node (lf 100344827939107644646129676) (lf 9150539933640156676168) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906480301) (lf 6493920523659648335884) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046286980775231620) (lf 1008900883859898412) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702699) (lf 13422362664) (lf 11879702699) (lf 11879702699)) (node (lf 1728707) (lf 1008922873220038740) (lf 1728707) (lf 1728707)) (node (lf 2056315) (lf 693635712381304852) (lf 2056315) (lf 2056315))) (node (node (lf 7822122132367603810436) (lf 9329164378) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9224227823600260169882) (lf 954857686116761644) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 105180088500219139439820828) (lf 1130507969470382092) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3211543) (lf 855785094605422618) (lf 3211543) (lf 3211543))) (node (node (lf 12819095703) (lf 954846689926742040) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311491) (lf 9150593969139103825978) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616103) (lf 101166210834470) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195211) (lf 101166881636400) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630814725) (lf 3506557) (lf 4630814725) (lf 4630814725)) (node (lf 102815948431523) (lf 8265096193911231774748) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449747535) (lf 9150620998433449492552) (lf 7449747535) (lf 7449747535)) (node (lf 1007735) (lf 6051225687487578062860) (lf 1007735) (lf 1007735))) (node (node (lf 1695919) (lf 1035930178205564986) (lf 1695919) (lf 1695919)) (node (lf 35737416572945) (lf 8456454184) (lf 35737416572945) (lf 35737416572945)) (node (lf 117112149942421) (lf 1117015860944044122) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007277) (lf 1044936278552674324) (lf 2007277) (lf 2007277))) (node (node (lf 101715094462613) (lf 1138794) (lf 101715094462613) (lf 101715094462613)) (node (lf 864796144299262110) (lf 1008900882987483180) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690018385) (lf 1130514567077117972) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326241) (lf 765702102512386084) (lf 3326241) (lf 3326241))) (node (node (lf 10625756967207314849808) (lf 1026904286380720152) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 8412670172896167501956) (lf 109964048269376) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16577781927) (lf 1130531061228175402) (lf 16577781927) (lf 16577781927)) (node (lf 3391829) (lf 114361558040656) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10201727108) (lf 864776894657298439) (lf 10201727108) (lf 10201727108)) (node (lf 11068532857727317475340) (lf 125354795368476) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53331750395977) (lf 1026932871938129996) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056419) (lf 765688908372852748) (lf 2056419) (lf 2056419))) (node (node (lf 1543675923) (lf 954873077803057159) (lf 1543675923) (lf 1543675923)) (node (lf 2523156) (lf 1032232) (lf 2523156) (lf 2523156)) (node (lf 66526426865689) (lf 126458870415456) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195139) (lf 828747003898052630) (lf 3195139) (lf 3195139))) (node (node (lf 837755303000948874) (lf 85772107743256) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1153027620231151800) (lf 864793389076840506) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778806307) (lf 1130514567211335702) (lf 6778806307) (lf 6778806307)) (node (lf 3178801) (lf 936838888352776228) (lf 3178801) (lf 3178801))) (node (node (lf 12013887651) (lf 10469310492) (lf 12013887651) (lf 12013887651)) (node (lf 15638077641) (lf 1008911876090445888) (lf 15638077641) (lf 15638077641)) (node (lf 136904835899593) (lf 134705745166440) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162463) (lf 8560199085085080240196) (lf 3162463) (lf 3162463)))) (node (node (node (lf 42334217805837) (lf 85770362912779) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 11543085096) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1008921229322191048) (lf 1117004865827848268) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 974951) (lf 7674755338759085572108) (lf 974951) (lf 974951))) (node (node (lf 1220629) (lf 14227767307) (lf 1220629) (lf 1220629)) (node (lf 136352328261784) (lf 8265042159511796252716) (lf 136352328261784) (lf 136352328261784)) (node (lf 50033349713947) (lf 136354877866086) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195149) (lf 8191210135125922136086) (lf 3195149) (lf 3195149))) (node (node (lf 846763051944411276) (lf 837753099614896152) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14161633475) (lf 112162668904506) (lf 14161633475) (lf 14161633475)) (node (lf 59930162274341) (lf 1130534358689366042) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522871) (lf 936839987864404006) (lf 3522871) (lf 3522871))) (node (node (lf 125905692565637) (lf 837755298638151708) (lf 125905692565637) (lf 125905692565637)) (node (lf 927853687049044106) (lf 105561572851776) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 58830516477995) (lf 134704133767248) (lf 58830516477995) (lf 58830516477995)) (lf 3457383)))) (node (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 57727649128485) (lf 900805693421453340) (lf 57727649128485) (lf 57727649128485)) (node (lf 112713566560397) (lf 1117002666804461640) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324303) (lf 7453151215494289850380) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 647199) (lf 11543085063) (lf 647199) (lf 647199)) (node (lf 11745452199) (lf 13690830888) (lf 11745452199) (lf 11745452199)) (node (lf 51132995625029) (lf 9150611997831264501844) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007675) (lf 738671708655091732) (lf 1007675) (lf 1007675))) (node (node (lf 954848893111279748) (lf 1117015860944044039) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12953559213) (lf 1008900880974168108) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701855) (lf 1103509461450686476) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326231) (lf 7453340374375221149722) (lf 3326231) (lf 3326231))) (node (node (lf 6510092319) (lf 954846692342661144) (lf 6510092319) (lf 6510092319)) (node (lf 112713432342661) (lf 1035930175990972474) (lf 112713432342661) (lf 112713432342661)) (node (lf 13208400238713586335782) (lf 1130514568285077542) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3391821) (lf 7674728336952530599984) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1613957) (lf 3408255) (lf 1613957) (lf 1613957)) (node (lf 837764100167843978) (lf 9150539909450900865052) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14027448523) (lf 109959619362888) (lf 14027448523) (lf 14027448523)) (node (lf 1007699) (lf 828747003226963980) (lf 1007699) (lf 1007699))) (node (node (lf 3288473613) (lf 12483387450) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681310224) (lf 15033172008) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 134154714382484) (lf 15435874394) (lf 134154714382484) (lf 134154714382484)) (node (lf 69826975227999) (lf 7453367392674450538516) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1269787) (lf 16643981323) (lf 1269787) (lf 1269787)) (node (lf 105565935485086) (lf 1026915281496997932) (lf 105565935485086) (lf 105565935485086)) (node (lf 6510288977) (lf 1103509461987557396) (lf 6510288977) (lf 6510288977)) (node (lf 3227943) (lf 7674638258362913259556) (lf 3227943) (lf 3227943))) (node (node (lf 2885984291) (lf 83571340296216) (lf 2885984291) (lf 2885984291)) (node (lf 1892553) (lf 8265060184905422045248) (lf 1892553) (lf 1892553)) (node (lf 57731273498697) (lf 1130514568956166192) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539285) (lf 130854232637528) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13423018128) (lf 954848888546885643) (lf 13423018128) (lf 13423018128)) (node (lf 103915460059301) (lf 1116978477548781596) (lf 103915460059301) (lf 103915460059301)) (node (lf 101553310987325458780586000) (lf 112158642487372) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859763) (lf 855785093665898508) (lf 1859763) (lf 1859763))) (node (node (lf 5570224147) (lf 112156226453515) (lf 5570224147) (lf 5570224147)) (node (lf 7986470951) (lf 837764095804915756) (lf 7986470951) (lf 7986470951)) (node (lf 66526426767385) (lf 123153758896224) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260675) (lf 8559982887014198624278) (lf 3260675) (lf 3260675))) (node (node (lf 1946378253) (lf 7084324427007554584600) (lf 1946378253) (lf 1946378253)) (node (lf 1597507) (lf 864793390150582330) (lf 1597507) (lf 1597507)) (node (lf 7181459523) (lf 1103509462121775126) (lf 7181459523) (lf 7181459523)) (node (lf 3309873) (lf 828759099599880230) (lf 3309873) (lf 3309873))) (node (node (lf 2751766563) (lf 7822194192156302082076) (lf 2751766563) (lf 2751766563)) (node (lf 14027399365) (lf 105561572720704) (lf 14027399365) (lf 14027399365)) (node (lf 1117020816129425608) (lf 1130517868430622782) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3342687) (lf 8191291228506517274698) (lf 3342687) (lf 3342687)))) (node (node (node (lf 81000834017453136398098442) (lf 94567328481320) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8707709976289488437388) (lf 12482723880) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1008921229322158224) (lf 1117004866230616140) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2039929) (lf 8781695091172493295628) (lf 2039929) (lf 2039929))) (node (node (lf 5704458261) (lf 123154631229530) (lf 5704458261) (lf 5704458261)) (node (lf 1414197357364863002) (lf 900814491930394668) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 104576584816600607743361050) (lf 136347898544234) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162383) (lf 8560226081394077073430) (lf 3162383) (lf 3162383))) (node (node (lf 253975) (lf 864774697379168280) (lf 253975) (lf 253975)) (node (lf 46734412128323) (lf 8412670162993851039802) (lf 46734412128323) (lf 46734412128323)) (node (lf 13134568224772871192612) (lf 1130507971080994852) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3506491) (lf 828759099868315690) (lf 3506491) (lf 3506491))) (node (node (lf 125355399856260) (lf 102265050841116) (lf 125355399856260) (lf 125355399856260)) (node (lf 113263322349706) (lf 7822338331533634011208) (lf 113263322349706) (lf 113263322349706)) (node (lf 109412288167125515646877738) (lf 1130534362313244752) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3457387))))) (node (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 6912548903) (lf 7822284264148849655836) (lf 6912548903) (lf 6912548903)) (node (lf 42336231399437) (lf 112163608428616) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742765) (lf 1103512766159634536) (lf 7315742765) (lf 7315742765))) (node (node (lf 95118293049477) (lf 1138728) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449485359) (lf 1026926274868150312) (lf 7449485359) (lf 7449485359)) (node (lf 5704933395) (lf 1117009263874228308) (lf 5704933395) (lf 5704933395)) (node (lf 141303956300009) (lf 8559964871516177481748) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 117108257235091) (lf 737287) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015911276699) (lf 918828889097732140) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241869853) (lf 1103466580496564236) (lf 6241869853) (lf 6241869853)) (node (lf 3326223) (lf 828753601236353050) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 900803495471939608) (lf 6375596059) (lf 6375596059)) (node (lf 55531042021381) (lf 102261695660090) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108474179749) (lf 134701180977188) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440961) (lf 855785095679164458) (lf 3440961) (lf 3440961)))) (node (node (node (lf 873787397950750852) (lf 3187075) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 58827831877675) (lf 7822338307344378200092) (lf 58827831877675) (lf 58827831877675)) (node (lf 936861435992506508) (lf 9150593976835685220424) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13503584176538449985582) (lf 8781316788803793485836) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1433745) (lf 94567329153068) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 1026937269984591912) (lf 16040583343) (lf 16040583343)) (node (lf 48933972254741) (lf 1117009263874359380) (lf 48933972254741) (lf 48933972254741)) (node (lf 208915397443676) (lf 8781397857995132813332) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 86871620378770) (lf 15301640203) (lf 86871620378770) (lf 86871620378770)) (node (lf 69823350956091) (lf 1116987273641672748) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913288357932668928030) (lf 1130494775867523092) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3391773) (lf 909811793030365210) (lf 3391773) (lf 3391773))) (node (node (lf 4362280977) (lf 83571340165144) (lf 4362280977) (lf 4362280977)) (node (lf 125907840311429) (lf 136351925076026) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407277777063) (lf 1130534359494672422) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244369) (lf 107764488273988) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221666949) (lf 85771235328007) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416811) (lf 1116978477548650524) (lf 59926672416811) (lf 59926672416811)) (node (lf 14966972619) (lf 8265096220299510841420) (lf 14966972619) (lf 14966972619)) (node (lf 2007267) (lf 7010501415318493364236) (lf 2007267) (lf 2007267))) (node (node (lf 1187981) (lf 1026926277485690944) (lf 1187981) (lf 1187981)) (node (lf 97318457409680) (lf 1117018059967332392) (lf 97318457409680) (lf 97318457409680)) (node (lf 2023575) (lf 16643981402) (lf 2023575) (lf 2023575)) (node (lf 14093884496544902398014) (lf 909808494495481876) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 85232590957989897477251082) (lf 702645107438092312) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691421873) (lf 94566456573996) (lf 106115691421873) (lf 106115691421873)) (node (lf 17181712606) (lf 1130493676490096662) (lf 17181712606) (lf 17181712606)) (node (lf 3195179) (lf 936849888569327652) (lf 3195179) (lf 3195179))) (node (node (lf 11208532131) (lf 900805692213231644) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852101) (lf 8265096213702441074752) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500738633) (lf 134702926594110) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359067) (lf 8781532989073698357310) (lf 3359067) (lf 3359067)))) (node (node (node (lf 614411) (lf 1026906486276390940) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 837764092583575592) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858317001) (lf 9150593979034708475980) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007253) (lf 1044936278015803404) (lf 2007253) (lf 2007253))) (node (node (lf 14161191059) (lf 13690830855) (lf 14161191059) (lf 14161191059)) (node (lf 170432221462550) (lf 864785693569187884) (lf 170432221462550) (lf 170432221462550)) (node (lf 52233044189259) (lf 1035953267077333092) (lf 52233044189259) (lf 52233044189259)) (node (lf 3350935) (lf 6494019608349008805910) (lf 3350935) (lf 3350935))) (node (node (lf 6241361941) (lf 8486276976612030644248) (lf 6241361941) (lf 6241361941)) (node (lf 1614019) (lf 8265042167208377647162) (lf 1614019) (lf 1614019)) (node (lf 15504007363) (lf 1130500273828397082) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 101166210547750) (lf 3473717) (lf 3473717))) (node (node (lf 2751766533) (lf 94568469331996) (lf 2751766533) (lf 2751766533)) (node (lf 58829979639883) (lf 8486529200181396406336) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030211084331) (lf 134703328460868) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391845) (lf 1071984262045827160) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548899) (lf 3359091) (lf 548899) (lf 548899)) (node (lf 126455515504802) (lf 8486367050803601473564) (lf 126455515504802) (lf 126455515504802)) (node (lf 100344827939109294114947140) (lf 8412670170690432434248) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429720636300764741676) (lf 6051198665889813790732) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 6346382602072256233604) (lf 954857684640038923) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 954873077803057192) (lf 4228243495) (lf 4228243495)) (node (lf 1745107) (lf 1008922871877861460) (lf 1745107) (lf 1745107)) (node (lf 1153058410315284664) (lf 828747003763834900) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 117108257235077) (lf 136347495645195) (lf 117108257235077) (lf 117108257235077)) (node (lf 9224227824150620029082) (lf 954857685043019820) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241820749) (lf 1130494775330652172) (lf 6241820749) (lf 6241820749)) (node (lf 3277077) (lf 828755800259641370) (lf 3277077) (lf 3277077))) (node (node (lf 10671579287) (lf 918817892907712536) (lf 10671579287) (lf 10671579287)) (node (lf 117111478853827) (lf 8412724206189379584058) (lf 117111478853827) (lf 117111478853827)) (node (lf 9003074083391570215076) (lf 1130496976098770982) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227973) (lf 855785096081817648) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532267570048622602) (lf 9150503880653881835548) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695823) (lf 9150611991234194735176) (lf 1695823) (lf 1695823)) (node (lf 16040706222) (lf 6493929530858903093260) (lf 16040706222) (lf 16040706222))) (node (node (lf 1695883) (lf 102260621656075) (lf 1695883) (lf 1695883)) (node (lf 35737416622121) (lf 123151745499176) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544182333624451366932) (lf 1117009264277127252) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2105589) (lf 792714904183635988) (lf 2105589) (lf 2105589))) (node (node (lf 5972893719) (lf 126453166358630) (lf 5972893719) (lf 5972893719)) (node (lf 8523341855) (lf 1008900881645305900) (lf 8523341855) (lf 8523341855)) (node (lf 123160269275294) (lf 1130507970007253012) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211553) (lf 828755800930730020) (lf 3211553) (lf 3211553))) (node (node (lf 10625756948515482959888) (lf 1008889887871205400) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 8412634141899923931268) (lf 900825484630753344) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007335) (lf 1130517867088445482) (lf 15504007335) (lf 15504007335)) (node (lf 3277139) (lf 936859785516154954) (lf 3277139) (lf 3277139)))) (node (node (node (lf 10268844165) (lf 83572212711448) (lf 10268844165) (lf 10268844165)) (node (lf 59926672416805) (lf 9150593952646429409308) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040845519) (lf 9150539935839179931724) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 828753600296828940) (lf 2023651) (lf 2023651))) (node (node (lf 1712273) (lf 1116998270033264704) (lf 1712273) (lf 1712273)) (node (lf 12550824083) (lf 136347495776296) (lf 12550824083) (lf 12550824083)) (node (lf 53332287332377) (lf 1026943867457142880) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248821441) (lf 1044916484390453268) (lf 17248821441) (lf 17248821441))) (node (node (lf 6862900449933387776138) (lf 8264843990133075312664) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557171377) (lf 7379562422871689527354) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913040483) (lf 138001058545686) (lf 6913040483) (lf 6913040483)) (node (lf 3326251) (lf 855774095059959844) (lf 3326251) (lf 3326251))) (node (node (lf 11476983971) (lf 1026906483658653724) (lf 11476983971) (lf 11476983971)) (node (lf 14027399365) (lf 116561118134336) (lf 14027399365) (lf 14027399365)) (node (lf 136904835916005) (lf 134704134553680) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490139) (lf 1044939574134636606) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1663115) (lf 10469212171) (lf 1663115) (lf 1663115)) (node (lf 103915460010125) (lf 1008900880973791272) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724066449) (lf 9150611993433217990732) (lf 114912724066449) (lf 114912724066449)) (node (lf 991351) (lf 855760900920426508) (lf 991351) (lf 991351))) (node (node (lf 12013756563) (lf 1008922874092453972) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261784) (lf 7527172396562072010796) (lf 136352328261784) (lf 136352328261784)) (node (lf 51133398212635) (lf 136354743648356) (lf 51133398212635) (lf 51133398212635)) (node (lf 3547567) (lf 7231979443291280621590) (lf 3547567) (lf 3547567))) (node (node (lf 86321998758028) (lf 7379535382582227583000) (lf 86321998758028) (lf 86321998758028)) (node (lf 1663171) (lf 900822188511789114) (lf 1663171) (lf 1663171)) (node (lf 59930430971973) (lf 1130514567479771162) (lf 59930430971973) (lf 59930430971973)) (node (lf 3408183) (lf 7231979452087373643814) (lf 3408183) (lf 3408183))) (node (node (lf 6778298373) (lf 7379535384781250838556) (lf 6778298373) (lf 6778298373)) (node (lf 99740291233317385855918090) (lf 126456722931776) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076801099) (lf 138002265997386) (lf 61030076801099) (lf 61030076801099)) (lf 3539301)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 26940786663461) (lf 864776898818342940) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344827939109294114897932) (lf 954873080621727816) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307430383788) (lf 828743704692031500) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 253969) (lf 94565113888775) (lf 253969) (lf 253969)) (node (lf 11879702695) (lf 954875276826345512) (lf 11879702695) (lf 11879702695)) (node (lf 1728659) (lf 8486529211176512684116) (lf 1728659) (lf 1728659)) (node (lf 1040507) (lf 8781343814799604269076) (lf 1040507) (lf 1040507))) (node (node (lf 954848893111279762) (lf 123154631311456) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12953559227) (lf 116559775957036) (lf 12953559227) (lf 12953559227)) (node (lf 1826911) (lf 1130514566540247052) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 882806692369694746) (lf 3227927) (lf 3227927))) (node (node (lf 14966579351) (lf 8412670144302153367576) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182403) (lf 1008908579568877626) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808365607) (lf 138001058676774) (lf 61029808365607) (lf 61029808365607)) (node (lf 3260747) (lf 999900284157935664) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1155205) (lf 3539325) (lf 1155205) (lf 1155205)) (node (lf 6862972516324592599178) (lf 8412670146501176623132) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989323) (lf 1035937873914544200) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 6125012663782550487052) (lf 974947) (lf 974947))) (node (node (lf 927837191354318986) (lf 102261695397895) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 91880723694654925561987088) (lf 1026943867054456872) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 134154714497220) (lf 123153758814298) (lf 134154714497220) (lf 134154714497220)) (node (lf 2007229) (lf 7231979442191768993812) (lf 2007229) (lf 2007229))) (node (node (lf 12416393367) (lf 136348770959466) (lf 12416393367) (lf 12416393367)) (node (lf 105565935583406) (lf 1026915280154820652) (lf 105565935583406) (lf 105565935583406)) (node (lf 6510338137) (lf 1130517865612050452) (lf 6510338137) (lf 6510338137)) (node (lf 3260709) (lf 8560054952304818077732) (lf 3260709) (lf 3260709))) (node (node (lf 10625756967207180632080) (lf 126454038577176) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 1646787) (lf 900825487046672448) (lf 1646787) (lf 1646787)) (node (lf 9076870068535266394278) (lf 1130534359763107882) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424597) (lf 1044949475108126800) (lf 3424597) (lf 3424597)))) (node (node (node (lf 109961364504708) (lf 864776894657298443) (lf 109961364504708) (lf 109961364504708)) (node (lf 97318390292645) (lf 1026906485403975708) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388905489) (lf 112157300310092) (lf 44535388905489) (lf 44535388905489)) (node (lf 2056403) (lf 8560054939110678544396) (lf 2056403) (lf 2056403))) (node (node (lf 1812111379) (lf 954873077803057163) (lf 1812111379) (lf 1812111379)) (node (lf 20669825044) (lf 7084387488397454164012) (lf 20669825044) (lf 20669825044)) (node (lf 66526963769417) (lf 9150621011627589025888) (lf 66526963769417) (lf 66526963769417)) (node (lf 3219847) (lf 7010456384819777716246) (lf 3219847) (lf 3219847))) (node (node (lf 837756402512576650) (lf 9150287705672744402968) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1153027620231151792) (lf 8265006138411358617658) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7181492323) (lf 1130517865746268182) (lf 7181492323) (lf 7181492323)) (node (lf 3211569) (lf 8191291207615796346916) (lf 3211569) (lf 3211569))) (node (node (lf 15235113123) (lf 85770363011100) (lf 15235113123) (lf 15235113123)) (node (lf 1712329) (lf 1026926274868363328) (lf 1712329) (lf 1712329)) (node (lf 1117020816129425608) (lf 138004682702958) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3211615) (lf 936856480538820676) (lf 3211615) (lf 3211615)))) (node (node (node (lf 80999653353768227677749252) (lf 85771236130844) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 1116987273641295912) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8265082710607389065360) (lf 112158642618444) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16712130791) (lf 8781559983183671934988) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946329107) (lf 116556688949259) (lf 1946329107) (lf 1946329107)) (node (lf 1531963) (lf 900814490588217388) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961290) (lf 15436071014) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244301) (lf 882787996242837526) (lf 3244301) (lf 3244301))) (node (node (lf 103364630315148) (lf 837753100688637976) (lf 103364630315148) (lf 103364630315148)) (node (lf 15235375299) (lf 918836587021303866) (lf 15235375299) (lf 15235375299)) (node (lf 13134568226422340206660) (lf 1130496975964553252) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3359035) (lf 8560226090190170095654) (lf 3359035) (lf 3359035))) (node (node (lf 94569074278532) (lf 8264979100320919928860) (lf 94569074278532) (lf 94569074278532)) (node (lf 927853687049044106) (lf 136352327729216) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 109412288176133265261609034) (lf 1103503968455868496) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3359083)))) (node (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 10920940892388331929636) (lf 8265042150715703230492) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 130306155323589) (lf 109959619231816) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438324271) (lf 7674512144379207122956) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 647215) (lf 11543085067) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 1117004865827602472) (lf 12819226795) (lf 12819226795)) (node (lf 51132995624981) (lf 1026937271729553492) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056379) (lf 828753600833699860) (lf 2056379) (lf 2056379))) (node (node (lf 1237015) (lf 1117015860944044043) (lf 1237015) (lf 1237015)) (node (lf 12953559197) (lf 1026915279752085548) (lf 12953559197) (lf 12953559197)) (node (lf 69825364451407) (lf 1130534357749841932) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162395) (lf 855768597501820954) (lf 3162395) (lf 3162395))) (node (node (lf 1946361873) (lf 1008889885857890328) (lf 1946361873) (lf 1946361873)) (node (lf 125908377215173) (lf 1035930177333149754) (lf 125908377215173) (lf 125908377215173)) (node (lf 13208400242012188368934) (lf 1130517866820010022) (lf 13208400242012188368934) (lf 13208400242012188368934)) (node (lf 3457357) (lf 104465953390654) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10000375941) (lf 3441023) (lf 10000375941) (lf 10000375941)) (node (lf 837765199679471754) (lf 954848891365916700) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1712335) (lf 136352864600136) (lf 1712335) (lf 1712335)) (node (lf 811091) (lf 7010456379322219577356) (lf 811091) (lf 811091))) (node (node (lf 5435957261) (lf 102263037575179) (lf 5435957261) (lf 5435957261)) (node (lf 106114751783085) (lf 1117015860944044072) (lf 106114751783085) (lf 106114751783085)) (node (lf 1827027) (lf 1117019159478976602) (lf 1827027) (lf 1827027)) (node (lf 69826975227967) (lf 7674728321559367811092) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 50031738724379) (lf 16644137080) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015844126878) (lf 126455380754476) (lf 105015844126878) (lf 105015844126878)) (node (lf 12986944728738600517712) (lf 1130531059751780372) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260711) (lf 792723700276658212) (lf 3260711) (lf 3260711))) (node (node (lf 6644080675) (lf 136349643374616) (lf 6644080675) (lf 6644080675)) (node (lf 1892547) (lf 8412634137495366893632) (lf 1892547) (lf 1892547)) (node (lf 57731273498665) (lf 1130517867491098672) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178841) (lf 1044957171689521246) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1138699) (lf 954848892238331932) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 85770363551772) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396576851988690042896) (lf 8412724216084984234060) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1728691) (lf 882806691430170636) (lf 1728691) (lf 1728691))) (node (node (lf 5570256915) (lf 112159514902604) (lf 5570256915) (lf 5570256915)) (node (lf 7986470935) (lf 102266124582956) (lf 7986470935) (lf 7986470935)) (node (lf 12691792317210304249880) (lf 136354475212896) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3285391) (lf 6272631657866327261206) (lf 3285391) (lf 3285391))) (node (node (lf 6241361947) (lf 7379472332187444281368) (lf 6241361947) (lf 6241361947)) (node (lf 5033730115) (lf 105565599039546) (lf 5033730115) (lf 5033730115)) (node (lf 7181459491) (lf 1130534358420930582) (lf 7181459491) (lf 7181459491)) (node (lf 3326257) (lf 855785095410728998) (lf 3326257) (lf 3326257))) (node (node (lf 3020202019) (lf 774704903854850076) (lf 3020202019) (lf 3020202019)) (node (lf 15638012101) (lf 8412724209487914467392) (lf 15638012101) (lf 15638012101)) (node (lf 136355080093896) (lf 138001460691006) (lf 136355080093896) (lf 136355080093896)) (node (lf 3408225) (lf 8781650089261079969866) (lf 3408225) (lf 3408225)))) (node (node (node (lf 86321394720901) (lf 102258474024971) (lf 86321394720901) (lf 86321394720901)) (node (lf 1433647) (lf 900825483422728232) (lf 1433647) (lf 1433647)) (node (lf 1008921229187940496) (lf 1008922871206723668) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1693419988264484952) (lf 5682272796012252938260) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 5704491029) (lf 125351037190155) (lf 5704491029) (lf 5704491029)) (node (lf 11585104751532957843482) (lf 7822338316140471222316) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825607806998102042) (lf 16644030584) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211535) (lf 1044917583902081046) (lf 3211535) (lf 3211535))) (node (node (lf 516127) (lf 105563317338136) (lf 516127) (lf 516127)) (node (lf 46734412161093) (lf 954865382698156090) (lf 46734412161093) (lf 46734412161093)) (node (lf 13134568226422339960868) (lf 1103489671851704356) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3522875) (lf 7231916403891613597738) (lf 3522875) (lf 3522875))) (node (node (lf 1026915284114751620) (lf 9150422815860589019164) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 918844281186779208) (lf 1679437) (lf 1679437)) (node (lf 109412288176132714901618730) (lf 134705073340504) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3506539))))))
set_option maxRecDepth 524288 in
private def p32941 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9ec0e38da70512013401280bb21aa01840598199032a0ff47028d5f1be642e406d84f321ed43fe4148720a1fb347c11490f90176435414c806104821a7c12b823f1b1a0084012802d15b635d40ae80770de61b4c38f90fd067602cc0cc819507fa38146af8df301b613cc0a250fd8452437c87cc6ad0d561a7c13c827d00da0a7c87c50fb84fa43e60e4823ea1ef051487ac0a10e421e5e41486fe8dbf051439087250dae1b7c37f8797014200141f542298452375a879c725100e1e5a878c6d321df1cb40d750e581b6012c87247398e72209c39650cb8142432c39650ed8d3e43ae0358152914f1ab4354869f066e0cfc14c835a84531a7c45382291b8a0d2419d80a5058508a61008db70452090c6c682452192347a874c0db21cf0284872c70121c71b6c38b8120a1c31a7c19f50c9808201a435680c703ee023c02a8021027205c456dc1911681229e11482011b6e1ab405380ad01620a646e28243048a363468f8041011e01540fb813900422d040b8489381c2049a448c13900a91c2e39783fb90521c2a114c3fb0d3e08a419f43fba1922242114c22907f60a8c14c8da71b8a085c0fc8d8c9123224c44890d5040236dc0528199032a06447028d5f1aea036c56d88a6a1bf0d246eb42018d3e01b410050d788360fe2859c0d301b642ca826c06f209908a65368229219306640c88e051aea37ae27988a684531a7c114833694cf00dc02a487d907a1fe641787f88453375c1a08a730d3e299c43e90d71b6e08a443c887b14da43541a48dc5219203046fe90cf085e42e41f38deb1c0a37cc297847107f1437609a8126a1b71d0405086e30e09436634f8336a1a31a7c86850d78d3e080614f823a83f307e400b8200a1ab05e434f817b02fa35d46af90d380d643460748156a19f0adc866c0a10eaa432e41386fca193031415b87550da61bf40508431114d37ae34f80c1056e1d543ad86d30dbe1bf439980a12172381429785310366056486481531ae92b6e6ba90c92172018c356869f09e62c8c56d822913be05140b981710e421c9401f80930dae1b7c1ff86ff0f2e0fac050835f018637ac2108dfca19305640ad815d1a82347c01f808ea17310dc453d06b1be50fee8618323218e0a8c14c8da71b8a29d410d8e092172016445383faa18f1a7c19f8199032a431632b9034a1871a7c860c0a5217f029c19f50bd854642ee0e3820ca1731aac32a8645007600f42c750b7803200940fb50b5807a409a859cb411ae942c6063805887f70fec2ea8b48a15f19c4856c6c51c0720e4378882b90561a9a1fdc6ab0d52195432686450b121a341cd8391168a2c9c4518b0b07f60f946f94b418d3e27ae0358156914f1a542dc8ff7168e229c57e85d11682155c336868110321bc43f88598914f2ca434f8ae1114e380c32b864509ba13444b68b1b09724254083815513d604fc6ba4ff78cd63fda855c6570c9a0ce61e1844b09910cde19c80b1066d1dd63338399096d1bbe37787748dd30bf43bb87790de21ba43b088190ede0b4c340821905c5423e8478776a153199c34750a783a2074c33050a5863e41fa851c6630ba61a32850c4ad0ddb1eec34186ed1045427e3359092a11342243bb509d90361d8e41787628dd7207437587870689426e8278026a1331bc43c150978ce61b1a3b6c83b0ed94256333848f021a12e2849c6970d8d424641c908f90761d82828c2d50ecb1a9c8288764a11b081c1714813902619023dbc81f0f6d1df63e787e50ef9422e3d987c790761f1a844c83b1031421e375877105c9421632087cb103e204a841c69f061e0c441668238a103207c3b2507f810605ca83ec6550c8e403a11bc29f046d1f8614e823888ff14fc40e881f0fc111d623a80a908fd41ee33284b6a0f319cc19482e2a0ef005401183aca0eb072c0e49062a0e70c3c831806d03920a7c11c425d8392097411b5071898a12fc079506f819a0152836c36f07e941ae037844506de0ff2834cc6d18f216ec63850678d961782832c2b90e72209c3aa43138d3e0c6418950638d3e0c4a830c6790d21417e18e86baa0bb19ec1e1505b900e1c6282cc3c30b53168c2d48660a0af02bc01350558afe414e35387e920a3207c418504f83960734330504d888e0ff2825c6790d1941265a48319174d411e22780b6a08b193c32d84c88d271b3434950438cee1a423eac8270fa92bae575831916c141061f08058a07f1a7c5d2503d819a016281dc3df00b140e641387a2a06f0a6c31843f580de11141fa50358c9a1322819c6a90a9540c62a086baa05f110423e80a50a5d40b6264867b205710fc1e7902986ce0f0a80fc43f203d409e067902587ba0162811c43f07ae0f0a810c0cf07ba015a80fc3d708f940763538345105a20bc3c2501b90624066375876505a5405e33784db0d05405630a86570c92404e19086baa023195c324900f863e1aea806c5050d360f94302900b89ee1a9c3e39009907620aa2fdc69b0c0a0f942fd50078d0215e4802c81b0fcf20bc3f3500384a61a9c3a8880d1065400632b86491fff185435d44ff8d36147c27f84390d853ff634d850507ca13f27fdc50109f13fe62358473016d3fde34086c51feb20647f9c83b10713fc607881509fdf0a941064fed8cde1a0a249c4910926009a7f5c60715993fa634e832505f508560e7829d0429) (ReplayFast.packedGroup 6 0x1dde84c8bf5159a1a5434f82fd0eee20ec3b0916d1b9235a40c8833f05460a646cb916b1b7145b6322865705d226f416a80f501fa12e4654509999f61a5417e877b103e1dc43bb883b0ec22b3484c907922d7085c16951698cde1a04171821b0689459e326865722cb145c264481d903e2072382c7050141458e6b586df1aa11ed641787b4a2c304ac16a515f847e36aa8acc34122b20ca481f515b8d3e456a8aec69f1741456e5ae9159864a0cac5fa5099a2960d1484c8776a2af16dc8aac44d0c5d454e8358ddaa2a3376c21c8de4a29f01ac34f823d047600840588b40a037406c35346df831e1b7a8a6c06b0d3e038c0b58154a2970cac17e5149888618ba8a3c83b1072427a8a2c2fd22871ddc41d88190d0143f66b285f31add43262418e02a18f110c05b4db583220cfa6bbc2a70c5d21e60718ada84030804155887900bd21ee43d8d0302b6342243dc16502ba348a100c20110f30a9c86342bb832a049a102c0b30c5d0806102887902f21b7c43d822904020aec2f9906b1a1b05f46aa487982f2343400a886b10f121ee102869f164629cc56e8217028221ea686c879026e43f243dc69f15ba0c8c34a913290f305f40bd8d42857705e40bd817d1aca1b7c6a54205969608a4141869f066e0d04102887b018221e2102c69f066e0d048618283009a080410b821b040a030415d8d771b6a432487b8d11228636ba3cbc22d0e8b02843cb874685770194141804d0eba0aec30e8755045a209c3a246db8db63434688514380c236228a0c0c700a944fe8358ded019e0f5c02e513d887210d48358d171bda0f5c89dc037216144be8358daca1a3205c39e46db849a09146bb46d3826e015202fc229050e1b5c34f80c100be1b6c0ca8337067e0d0405680b5053e363c369886b826e049a369c6df1ac605ec89b86ad004603841fe8d2702e236740ad85f310d6290c05084f30dfa3694369852f0e5a14c40d946db8dae017c0608d4902fa1b6a02fc69f00be018c0328d631b1e064486846db8dae35240258229226e0a1c05087010db61c5c897812f1b4544be89791398096048289bc43920d63672897c0d301b644ba89ac0c5014144ce169908f05f944c641d8776a25f2b6c6b1512d81660cfa895c2d3224f427434046f5a24e1bd2894c747224f360415c51258b2a33ca686c2431a19448e41486f4a013433415c4e038c821a9c804880e8d8f380c36346f18de220e48495121898a37e288fc4c51a354476020808ea237019402681c1220a08b439d911990521d1a88bc04d220944560bd815d014201e4889c6fd104e1bca888c069006e023a887c6ad221a015c0998170a21b1ab4885c037007205d286bc43d21ad1b9e05086e70e0d442638080a0a20f1b8c15c51058382082a86bc06921ad43465a0829f004208fa36fc06b21a11b5e11486df0dad440e8358d6ea1f32b341138a7ca1ef00ec8204d89818a10d43ae487994e629e443c861d219d360641487569af300e402a4d4780de10f405b46d7a1f2080415186ad0d3e430c19f820d015602cc0bc81990322005c01281b9038e05cc1fe8d470dae359c6898d791b52370c6de815d09e609244ef46d78096438487b8d810dae090c1228d0c9b030a1c0258d811ade37c4060843b1b1242cc0958d34a1ef1ab40b98d111aee35946d68db3049a057427989de9a8f065405582011a8e352a36fc2a321761b7a879c8170e2d43a65fc8bf30c362fba3aec0a10e0a0aec371c6e30eb9438603180651ac91c4e4138712a167012c87446df8dbe375e151820c8dbf1ab435582a300d2350413a8229002e00840128adb21c2029405981790332024c04783fd02e20ffc0ac86df032a375a36fc02115b606e400b8065051a42cc02586df1b12359c6e18dbd01b610ec27985f307de43cc0a250e5900e1c926c4c2430dae22446e646d7851a019421c85f3045a1d1c36b86ff0182028236fcd791ac236246c080db01821b7a870c2a321c142ce35686ab0546350413a869f067e351e0108adb004a02cc0cc819507fa35346a38d431aaa356c12185f309e62c8a6ebcd4b1b5235946d98dad01820a1c03180db0dbf10ec27986de9a831a7c87242298d5a1aac34f822921ee01a46a08dd7054642cc13a90e5839e08fa86fc69f06920cda6ebcd411b1a43dc8618da71bae0864704803721ab0f6402c4dd7a1aa375c6e290b38d3e437c19b4dd79a82369c87b80690452090435686ab0d3e0aac13a829f047e008456d8d7500c642cc0608dd6a1670a7c87b8069218610bc85c80b7033238126ebc283009a1a7c8594d41a1ee430c114825f04ce01046db8dc500ca0a046a08179033206540c88e051abe35d485c804b0182375c05050b3a19e0d0419b4dd780aa04a48724d41a1ee42cc0ac90ed1aea01048618dd700aa04e40ad8d40a20317440fe50b3a1c20a8c6d391010252013487b822904ce371406090d50d3e0cdc4538341026e06b46af872d21661b4c3898120a20343dc02090fda186015287bd0f70156440287bcd1f045243e405d829900c21ab435590fd1b6e09ec87b9101033206540c88e051abe35d488281290256440a882c04b2172435487280a1051208346d35101845243e414c869f2201440e6a0804520dd43de11490f905321a7c87b9101a1be0cea87bcd1f0452008456d8d7502ba43f46db86ad0d56)) (q (ReplayFast.packedGroup 6 0x57468a42dd9bc21aa42a48ddd0a7232c20e2c4c521fa438490781c505ba466a0e2c2f9098a047c34f84390be622dc5c384f3001e20a437f80a10176030c68d920d0389483e17c84c5019a1a7c6f585e707ae443c90491eb93ea057468f45e79c0a1aa42a485e71bf946062f98ba09acb10fc6b28ddb1be237cc17c86c11bd935963548549085e47fc6b28de11b4a38146fc90db009a030c8c0800e9acb13cc8f585e71bca14e42f98cb08bcf1a7c2f348fd81863772292cdad11fa36dc21c8d8f009a35948ff90e10a4a028405d80c31a2236bc906c3d72411482e0998054a41300dc81e4525898a36dc21c8db309e6149247ec8391b5e0a6c0668d651b5a1aa422691c5016e15246d984f311f947fe8ff828b051236628ffd1ff1b55481e29c85228e1f201c387519d868606b26a5cd4b1abd37166de8da90be637126a1c2db1a851af68ce86bd1b5148168e392030be64742901cd5f24030b6c6d34d4b8be6352a8aac29b22a947fe1478d8e9ae706240c68d5b0dbe35ca8fec44d016d469e1a18b54a34b469c8d251fb8d5a1aa48d38357234947e61ff8478a3ef0b4c8fac66b224d47ce16d8d54a39b11348e651f1830a060c8f384c51aa147b66648cc10c3632f28f5c44b089a47ac8f691e521b647be34f82f90d822e328f6c44d087e37f28f5c43f1b5d23f629c88fca1b71a7c6d98e0520d60be486d8df0a3d3100c46f51e7830a061c6f051a98a7232ca482c06d235224128f2c43f1bb946be0ae91aea3c720a43ca51e180da0a5405b43f980de0fe28efc0c9016d47766c791871a1d179e29c85e6a3b734548c38daaa3b3110405b51d785320cfa8ead0330a5d2dde06491d287fb01bc1fe4b7395962b3430d8ad496e31aac038840308521a7c5b98b770c362dc28e9c297016d003e39087470f2a003a8e8cd5522430b6c6ce41c5a242355a007c2f90516061403186950d3e13d4277800f0be607128e7c4c505b6357a8e6c2a50c5d472e142828f1b21472622784c50e0e471e6c782db1a9547162279184a30f0a548c351c38bde380a6f2c2291bc947062988526a37f02a41644ded9bda1aa434f85490a722e5a8decd1704f246ee12291aa8c67113431951b9889218ba6d8c4430e0f0a8431745258e06201c3ec8dab1b6636dc36085250a6e36c2117c707014107165d2822f04620fb435f81c4a36f356c2798d549bd737ac70251b59abe10e46aa51b39bc241ac2798ddaa25f44bc2798db28a531b0429450fd80be43f46ba51b18be60fc28d7c6c109e629221f4c53922f907160e2860d1c05003e14582f9001a003c0a483e904610b7e16f8e02a35b1bf405051ab86860be456b46bda33a0a146d545e785f22e121f7c3ef05220a4c6cc43ef9b4e0a3c6f2436380c610ec0bc869505ba36648af8ddb09e617cc1168cc507de0fc435e836285bb1a5434f86c105f22e345d284f309e213a42f885e71b3a0b7470150db8be62e1a1b2d0db04150d8e306800d06c60d94701815f028946a62f98daa902320bc4088640a34f1a7c19283291719469634f8bdd06562d528d1c0b3234302c43174d6982b235a28afc0b101561a7c0dc81c122bd467e0328067225d467614582811b75466e8358df0a23b02cc0588439223a38128ccc3430579465e29c8462a17310ec85c5195814a02c416451939a5e03540905191886e02828a9c43722a5463e6dd82db1a9946368798722a2b345645ae474d8fb61d328bcc1c922f11e3e40b878ea317072413c518981c20aea8c3c0690d3e096c11d5185853618ba889d1130141460e0e481f6a30320a48bfc6ff014140e6050903908b945f60508463207340e437e517b9b520be46dd4d4180da35028bcc69f00da095c11e51778caa19348ab517585f208aa8b9c299067545c6032822a96ff2dfc050516f853209d28b6cb4101c605da8b5c2b117e5457619383449a831a7c6a0511d8b6618ca871c83d0ef320bc3bc50dfa1e61cc2865c8070e9543163d687810df5430e14b82c8a17701a4064826722391b9e37387ac9a83073c14e823e80bf017c6a0915ca143112c297503f8dbe431281ac297041940963408dd98d4e206c417882c9ad306b487187309a830cac67d4d238ece1d0e406874297eb005401b8b9d82ee05525c8d0cb03652dfe403870296d31ab4354813906a9229e0528d7890730a6c8a446e98906135428190a082a70a5c85d405f8dd2017c8b18d6b0d3e22e408f88a71a5e20e40ab801502a61ab432286a90cae377c25c8b7f094e37645b48b9102ee152c063902496d3191432686a90d3e13342658ba316d20f443464839823e195c41c48a78cae038c5a08839832640d2100c2171af9017e453869f0dd20cdc56688b90402348c0c8833f05320a9c15186df0caa193402f8207173a16dc2dc8bf50d3e40fc32b82e910722e8a691c69f0d5a191432b8d2302e227ec07f84b916fd080635686ab10f235a486f8d67218635840f182170402358c13a82a31a81430e8618045112120e68b38819107620e484f85172069459e3358680914f229c0c88d68a133152c2974db980d61a7c0ab81530d5a008400a80e303ee099c0bb405f80be36423e4c83d0eef20bc3e446e98dd236e434a87770edd36e6339869505ca047c8b39097107a1dde417877922951ba656686950eee33f433786e897eb2b6c861801500a9) (ReplayFast.packedGroup 6 0x1aa4356835702e62d5a448c03911212d5e34a834316ae358468d8d0982ba282450b88b114212d5e7028d1f09e6057450448b78d521ab41ab8549068643a46fe88b71c0922a635486ad06ae36446b08d131b851afe03686ad0d561a7c87d823a838b003c0a382a9038a1afc03480c7089602da35fc00f028e1aa43568357040a1aac34f827902e61afc45481c50d521ab4007835723962d5c220852f0a6234225abc6a9038a112c84c46bf8d5a1aac13c91cb0d2a36dc6c78d11009a0d0c0ae8d6d1412276450b8a110a0213d430386bf2385081634f8dc522f645620a3c00f028e0a8410286ab0d5a01b4150869f047608fc0e4827d018e47f20a3d1a3028d22a68dd8d0e828f003c0a38dad05f236f435686a906ae0d0c45480c7006e2d5c227852f0a9635be1eb805896af1a7c5aa8b630d5237c428c854716ad22a66d68dbd0d5a1aac34f91bc828f051c221800f2396061403186ad0d521a7c1ab8d6f1b1e364406782f9068603044548b5d16aa0f941f384f316a202846d286fd0a5e209c298846d0e5a06cc0da815b02ba04a46938d0f007e015a6b7c6a90d5a003c1ab81470886472c0e2852f0a62342406591c905f235bc01b91a50d3e0d0c5ae83e516a211b402c4d6f801e0714689c2db098a3532684c04d0d5a1aac13c81731ada344c17c8d090d5a05cc355869f068646ac5ae89ed048a1b6c1f2887b00762d4416d842b1a0a04cc8104d1385f21a7c689815d1a8628026b6c18500c636a4688815d017a0d0c5bfc1b31422282439983e716fd359638180a0838b1aa4356800f06ae071401b91fb09e644841f78dd29ac7370c6b0c4f323490fbe09b9140838b1ab4355869f04f205cc0e282f907de342427991bb1a35342634f91a687df1a7c6898dc302ba13cc4fa41c59b5234446d9815d068613cc5044147828e363c17c800f1b221ab4354869f06ae0d0c5aa84f3038a3692115c4312269051e00791cb0d5a1aa41ab83ef038a031c026818500c62dc417c81c11ac21bfc41487210e8e08ac12091111a1205640a3814301b646da6b0cd5f1b7e37e406091909abf10c406180a09a1300dc06380690d564444049910f170f0f4c2124b718d5215246d48db31b5e0d0c45bc4f30a722f521f7c6a90d5a003c1ab86ab085205cc0e286a90d3e15241f782f91abe13cc4fa8b85034a2d521f7c6a90a9236a46888db31b5e100c1a18539177907162279098801f1a7c0e280ab016205e40078d6b1ade358c033804d051e468c87e8d7522f2461c11d823f087235846848241002e00b41f780bb05b90fbe20384031ada409c6b8400f838a05e405880ab0caa193434f8063001e3664026915f1ae60fbc6f29151116e36ac8ed9179047e35f40128a430b6e378c81185950432377405f8364916f003c6b991511bca0fbc0e28d9922be376c0bc80a50be622dc1eb88b9009a018c68a80bb01421bfc414874700b208b401d82491af922de0e2800f1b32376c6b98de50be619348a883ef22be013403181790166029405586550d5623f405086ff10521d1c11682410a4a00dc04990d5084a16dc1b383d3078514966ee8ddb0d5a1aac68a842902e6100c0ae8a2a801f003c6ce91f31ae6003c6f981c5016202ac34f81971be21b0445b82f91b5a08fc2928dcc916f37c46f684511b9a04dc89f400f9ae6071405880ab0caa193434f8d65047e009445b869f038a02c40558d65047e009401080170d5a461c0b99179044619340078d730166191432a86a90d56195c2148a430b6e162c1e183d30d1a12dc6f58e09170e0b6c6cf8b7123b9382635681730656298c09f887b234a2da408a4deb9bfa347c704840320d135960078d730d3e471c17c9181240522de52185b72045003e6b981c5014a02c4055869f032e003c1eb910f1aca005c01b823f116d35960528058916f1a7c45b82f91aca436c8f791ea9acb1a7c2798deb1a3617cc0ae89fa916f36dc68891af1b65003e0e281971ae60fbc0bc80a5016202ac35686a90d3e003c11f852506aa0b22007c0630d3e359417c85e71c0a436c6fc84390be6003c06188290dfe22dc05045e789e647bc2f34d73a34607125c3c69f1aae2e1c6824d658d52152434f8daf225e36cc29c8cb706562e126afc69f1a3637e45c3c15d080627c2521c0cd002e43520e2c1c500da1a7c14a823f002e033405b88ad87720162292c0cd0a491b4e06891d88a4b005c36942dda22601ea0e2c1c505ba47c487e42dd85ba35ac8e28d7285bb47148f341c5a1c21ab435486ab038a22b487e8525170e376c6f280cd0be6359416e852f0a960f5c02c8039007600dc886887b04f635f468a824913c90b768d982dd07ae016401c8037221a21ec5214b87a3a20be48ff869f1aca357c5c38d4b0be648026afd1210a5e357c6d38d49226e368c007804b01b620a438a812f0241357e06686a9009a0b6c6af91b5001e20a437f80a10a960f5c05d8059006e34126b2c44b1ac9448627991b705b636926a1c32913d914960e28524917300dc02c48b189ea13bc35f85ef0bca380a456c1c5115a35ac6a18d62915b20e40e286a90a4a113484c883905361aac06680b700d210a44568ddb236637748f48d14915b1a7c17c88b1117222b48db83e5224114968e38daa838b14948aa90fd098a03348ff81c51bb646cc6f285f305ba0f5c88792091486))) (q (q (ReplayFast.packedGroup 6 0x4823cad0ed0e8305643a0474580ce357c05080c11b7d1d060c486fd104e1cb416d8d910e7b03048ce47218dbe35340bf80c10686028437e88270e5a06d40d68d590a6e05646ad819321d9149636d86ad00aa450405285248dff038c09c88a716810d8e13d80c90591051e0a3800f0dbe193432b9035004213bc5a04147801e051c6ed86db019a01ac356869f00aa0d8c8c38295047e00840aa8177027237221b1c6db019a0154033813d22c605f436f82df00be47fc6d585f31bca20e46ee88fd0862028438088170e2e3724094817d0272464a0a3c00f0db6033403586ad0d3e01540a39187052a08fc010815502ee2da41644147801e051c1b146db807201ac356869f17e9179e06690d48a4b05dc8764363827a017c36f9204828f0a6c00786df019a01ac356869f028e461c11f8017004201540aa8177027214946a741478536003c36f80cd0d5a1aa4355814706c60d54161827b229a00dc09d91408a4b0b6c6cb43638dbe4744066883900d61aac292803700b20d8c5c3809286c7033401b805906c604e441c829b0dbe18bc31680b322ee43b41ef808d0bce1b6c16d8d9f0802366a36dc6a90a96191432b84b905b6367c6938da31b36129c29e8c468d2b07a480345e78d52152c32286570972355c6908d591aa614f42538401188d14961b181390dbe1ab4326865702ee43b4277c19309910d8e066806b0d5a1a7c02a8a67002a00e45ce4147828e003a16fc04b009a35220a3cdb901664612007c00f1a82051c8e690fc828f003c6a086ad0d560b7c0a38ddb1b7636ac8e68de50be60d8c06783d700b200e401d8037221a09d436d887b13c90d8e0a38ddb001e35046d591cd1bca17cc356869f0a4a00dc5d08cc1027e372439e8a5a828f1aa435682df06ae003c6a0869f028e36f46d6834310a9051e16f800f028e13bc06785e705f20d8c6b745e7819e1aa435683571a8236a46db834307ae22e4356869502e6342468844f5886210e46fe44ef801e0b7c35486ad06ae35040a384f505f20d8c27785e700b2112c2a5852f077a02c410945e78d520294054909889eb1a546d48db706862fe45f988b117b113be5b885e705f2370c1a188a886c71aac34f8039006e443401e887b085627d44fd83e513e10b7e00780cd052e350435686ab058e054c13d803700b20ef410942a981421c0c40387d90a4508163a28230828f4734007c147001e35ac6b386ad0d520d5c1a182051ad5080601e9020828f051c0078ddb00c605ec16f9151055213bc6e48dbb01823664026828301421bfc41487471bca080406783e10e8201646d5801306c513be6f28d990caa193434a85b71bc61c842ca912509ea13bc67b85ef0bca1d763398e028e830a0c35681c10be608b41208243048a35f468a803b22221cf68a0813902e108066dd80c11b3201341418de50d521ab41ab869f0e7a01b43a0823b047e09040e4820120111d0605880b523a91cf6060804d0506028437f88290e8e36ac0e085f3045a45ac56642a99bca376c6f084f3120a1cf415483630e43379432a864d0b6e47b21b1c0cf0d5a1aac34f83e121ee016400b803704fa08f2154cddb1bc213cc39e80cf08a23794482817b00c636ec0608d99009a0a0c8a880a10dfe20a43ca87470e4236ac154836323ca02da39ecde10d5237742a491a885bf36ec6cc828305be1cf406783d70eba22dc6be81bb089e05ec026862b0b26377c262820b1aa21d0406d812f0fb61c6c09048b7807601623aec21700b200ec6be473d889e46848ea42df82f6018c6f0843709e60b7c6d88dbb0182013414180a10e02205c39e8dab019e110c6dd8283009a1ab4355869f0c562e246608593044e44145928275043643dc6f142df82f6018c6dd80c1009a0a0c6f0843701421c0c40387d909e6481c6ee42058d3e2d7c1958bf8838b0f1423141b389ea13bc7014147828e003c8e586ad0d520d5c0e282051b3a36f40268343018206cc6f8819723e508160e280b101561aa4356800f06ae051c34f88b7032e081411d86bf04be09048d284ef09ea472c0c280630d2a2d5c1a180c122b60f9c5bf85ef0bca1d7416f8d488ebb01343ae4b7f9b4e36340268217219d2d5e8c78d90840b1aa43568357040a0d0c8ad8d4b240217cc16d8d8e916f1aa4356800f06ae22dc6b148a98d3e2d545ae84f30be638120e2c6a90d5a003c1ab81472396061403181c51b3a36f46f9804d06860304454806d036637c45c8807116fe14bc2a58b570e66201c381913d01412dfe2178b7e972336f406080630d5a345c0b986bf02ba02d450b8a110a5e18742988b90836737cc0c280630d3e42e436080a117ba2d8c37e813f104e1cb40d985371bdd22a66de83430d521ab41ab869f1b5a215617c8b5e838b1aa4356800f06ae051c0e288a9116e215403691cb030a018c3548343018234146d39137089614bc2a58b570e66201c38180a1009613146a44d0581820d0c036818500c61aa402691cf0872028437e88270e5a2dfc2978b570a952dfe026806d0d3e02d4220823b0482097c6c490cf042e36125abc531018e00dc0d981b502b204a4048846d00ad215628b91cb0d5a05cc35f80b50a5e14c40c28063068603045ab8d0f02ba21545bf4b57830a018c0268b7f02ba0b6c88f8d04916f003c0a38b57018e00dc6b786550c9a22dc86a85b696af) (ReplayFast.packedGroup 6 0x36460c48185031a3b6a6c7c187030a3bd26c6c7130de536260b280769b0b19940fe42dd817a101c01782dc9b0300dc0484d7d8c2a10aa6bac0771a2606ba6b9c0cd1ae300f481d4d6d831e43721b6c24306d935ae05282c68b6316b42d886609ad30a6419e420580ca0a2c17c82049acf0a641a48d589ac710fc1e1487b891e12da136c26d10f535863f887cb09ed357e85d826702e20c7c1654d5b890613da6acc0d10591355e1e883c29aab10d473b47658eca0b5a6a9c0a5066935460ca80b685870d24161434f869e1aea6a7c7ad08c5353607081350225352e0cb81269a931c4c8774d418e6606b269ac137028d34be14d82c2869b0d3435d4d27866602da369c29903321b4a690c1991a1d347e24787749a37164c1e14d15835e01e4689d1230e5d343e15390469a1b1c3437b4d09881a01e2682c0cf20812fd601281fc973b0b4c3b1878506892e4629e81ae970f44e45bfd05b0db909c6138826f0d752dc601283ae96d314dc0d78b57a1be44e2533c2830b2a419410549fb8fca43ba482c4a7020523f683a81f6919344e48c6814491731c3c36e48b1889a40a2454c7450ec121ee211809284ef060c06d913884e709dc35c827290ab0d9c1e883b09077414c2be483981961084049483786ce0ec241ad0f322710db614081bd225208b21b5c36d06d61982419c2a7067920c6171882f8eda1d82416c3d9116d1bd605e86f500ed20a60c390b285bb018416e4365809a0d92363c6970d8d209e3379144903f02ec88a481780ca45d240ac433232d204e1429198901f019c8d84529887614a2406c6971fed202e331906090131a7c83948078512446a402c69d2265200e34e914a8ffb1a5c84b45ff8d3217fa2fec6990bf917e634c85f88bef1a642fb44fb8d3613ea27bc69b09ed050e031814280f7018403d422d80ca08b20a2c06302890526031814880ef018403b43ed80ce0fb2105c04d04150fae03383ea80f3018403c407d80c201f2118c06504610fc603383f08d871a5c36142fb8d3a0bea27ec69b09f913e634d84f88fef1a6c7fd43018d3a0c0217fc69d05fd0bf634e82fc8d8b1a5c36246c98d2e1b223fac66320951fc640f88128ee3207c3b847e9903e1fa23cac82f0f291e76417879c8e4f20bc39346d9902e1b62386c8170e191f9641391ac8f1b209c402478b8f1a1e2a3bfc78d0efd1dae3c6876a8ea71e343a9472b8f1a1caa3f1c7e50fc51f3e3f287ce8f771f943dd47a18fca1e82394c7e50e511fae40687fc8fc320343fa479f901a1e7a3eec80d0fd51d1641d87448fb720ec3fb478190761fc2246c78109191f663c0880a8fa71e043ee47c58f021f123d6c7810f591e4e3c087928f871f6c40446e5900e1b923d8c8070fb11ebe40387c28e67201c399460f9052183a36ac8290da91a9e41b86a68f3320d43534795905a1a9a3a8c8330d4d1d1e41886a68c8320543204745901e1902307c8030c1d14563e98514891b1ec424646e58f5e1232008c6e500211b8637080108dbb1b7400846d98db2004236ac6d500211b6e0bd86da8e83031c53347258cee428a390c67921511c7e03687e0846f01b411b47198cc6410a12ec06d04b91a4e33186928e2f033c80f409580d20252049c0690125162e332858a87ef01bc1fb423f80da08fa11cc06d047108ee036823a847b01b411e430f8d3e0c3a346c6630d1912e633384b8812301a4048408f80d2023a2c4c6650b11164633285908b1b19942c6458f8cca163a25ec667097912de33384b68977199c25d46918cc61a42347c6630d1d0c5634f831486231a7c188430d8d3e0c32381c06b1fe105460358150829f01ac0a7415580d60552380c13523111bfe01d903c8dfb033c87b46df8c221aea36dc06301ae056c0a146bd8ece1496406875089eb185413a43ef806e0fba277cd810e8d0f9e367831d1ffd0d6610b82b886a7029c31842dfa1961c92115c3590d660d4a0abc7810f31051e01d906e824300e4905405f8de6209c38f400f801e017c09083e71681048636f80e30276149202fc147001e04f402f8d410d7a04848b18ddb1b76012c0be86ff00ce030469780d50256377c115819302ae439a115c00f027a458c697812b028e36ec6ed86db02fa012c6a086bd0d5a08ac8764121828e003c36f864d0cae04846de86ff01820d0c27786df1aaa34d406a85250252012c68682de8243017c00786ff02420f9e0c9903e82af10dc88e4121801e051c3568d410d7a149409483e70312012c36d806b0d3e43b40ab817701a6031c02c84f502421c64403870307ae1d1227ac42f016e0a941eb84f487cf019c0a38d410d7a1aa43568357001e1b7c6a6834307ce1c848e691b487cf350446491cd1a950b7e6b490ec80bf051c00786df027a0b7c02f91631bb636646dd817d0db61bfc03380c1050634bc06a812b07ce43b40c98de122a6439a1f3cddf1a5e04ac6cc828302fa0b7c356822b82b205dc063805901420f5c6ee40a18182019c115853d21e21bf202fc00f0dbe474400786df0d521ab40a38357234a472c09e805f05be019c1f386ff0a4a04a439081890e02029405c879501411c0600781470c9a1aa43568357234a04f402f83e70dfe149409486db0c8a016438083e10d1a0bb2380c6df05be472c033872103121d1438088170e2e1d040c486df05be01ac34f815501a6)) (q (ReplayFast.packedGroup 6 0x2282746c2d50ed62094341485fa2aa02b400e820d06a20c7442f89298c26199435d485f8692217c18e806900da00744948d9122b209ea42fc06900d605bc43888539d1a217c17c8852a2b3221c3378601126a07a42a888870b92401a8aac31d00d201b413c82730c2638fa8a9c57922a31f743b3514d81f60b52436c86d117925160ae8e0e901b0cac406485380d201ac429885e90db3c8c4a2886ca2371a0c71dc81b1c731d8c169486d8482004c00e8e39223638ec0fb886c9c7302b412080a300d201b40358e3910b23c0c12682c71e1938ee034806b0492090c71d51458aa215e2746ce8d02ba3a34034806d02b6384a89fc0ad015601bc19f800e9e470c7c8904f2187ca17da78ec3e509ed3c462678e8b890612b271bc0f502e938a6174801301460152488c50b0e8d23361f285fc914712b443bc2d510e71dac3de486d80d201b40358e351e0609147824859802600740fb48539c6e0b6c73f81651c5104d605680ab114621644368853067e006c0558127026a3a44439806900d6233209ac2e9026a21ca429c86d10b2228c45e801b0156049c08f80ad014601a40368335122204d4428887705ca1dbc3b182d303b6078c4298917859209ca43bc67310ed244648b887300d6244409f8f14922f02bc05680ab223e1b2c297862f122e2516438813f1215245e037806d00d63c4478e8f1f1e423c8c29b85f3122d04d609a885e90db22f44a2886c9c6f01a40358e8b02ca38da4a2c859117a44fc3668944a283361413d513f8156006c093911510b224fa4a2c32b12894456174911ea2271d443ee85769d1b01a4036806b1c720594746508784f202b405182c89c7f004c00e81fc91df1a743ca41d78d3a075a466d1131e29218688a8e3e90b302ac45188bd015a44fc42c8861067e2332468c66f22992336466885f80d2445442f48658ef21dba42cc0ab227e37cc45188bd015a219419a885910db0c944684859823e216409f885f80d201ac71f48598cde1a7442f88590906140c19282e50ede1de440887951fd217ac4364865815644fc6f988a3117a047c05688650d9e151c28b833f11de19bc43b832b213e23e6843883e91df01a4035813f11de23e41958e3e91df04fc283848309f21f443bf88031285233e8a582e490cb44fc45188bd0156006c6f98127023e04dc8a0832310ca233c09f806900d638f40b28e8e90cb01ac43288ef027e03fc74751418cde45148a08864a28b4514337885f099a4536172868322971bbc41251478dfe0d6a8a2c66f228304fc17e90870ef5234619588d0a27f02ac00d8133024d44f623e84289f13146427c48cf90be13347c448cd86562452451c8bd003602ac093811f00d201ac46788a3227a23343598172a27b02ac056806900d60cd489bc31f02e544d633782d5105e0b92466c8cd22670c7c1aa512f80d201ac894c6b902e52336466866f00d201ac19282e50ede05bc892c7631f3f03d416a4f8980da01ac78c8f8905f23e7a451c01b0156049c46788bd015a44843598321063e0cd445148cf80d201ac09a816e914701b488f88cf11460c947c38227126d4486034806b02e5447e33c868ea23b1fc441f511b848202b405182c69db73b6c2554e918cf21b343474e3f9d22059471f511582b6057470c511382ba3972888c297221942be34b86070c3642ba0ebc607044e20ac89882fa83ab07540eb8660a21f19840eb9062a21b071c10751059fe20c84048447b81a211ea6abc3671aad43f629a852684b7032412d8092a1f719c436250f78b8e30ca878c5c10b7630b2877d14710314156281838320a943b68028680a1d3125426183730cc1439e2a8857ca1c3100c2008e1a9cf337647f64e758d9619e4175868e9aab355473c84391ce943762f9836c9aab10c46aa50db808a0462867c5f307d9432e241900c920b00cc48250bb80da0a7c05b50b981aa036c70650a981de27aa852c4a7162d426602590e689df060c41a872302850ade14082b709de45c204ac58f0c22184c04a5097850206f4121822ca0f702d4054820f20e7005c02c4ff7888a3fda6e9c1910612374a837c309046d41862fc832304460c32165c0c901250b1616580a70589412e28f861d0d85411e19590439fda3fd48495041811a05da81fc35b0da6152a81ec54f0af140ee3f18842829f1b3435d411d81c6053a08bc11d002a045a813c5d50fe940861bc84aaa03f12dc32d85889fff0a7c19e4ffb8d9a0ba43474ff786de0f0a1dac54b0a8e0d6c369835487570eac00c83b49fe3032c0494ef58ed60b4a76dc7bb0f313b5e3018db29cef1ed43f385770c7e12aa704c32705fd38161cf84bc9bfb0ca41724df98ea21fac2fe4df3891e12e26f8c3a30b1d37be3bd8deda1020b526f5c323061d37961bc84b69bc70e7c83d4de18aca009a6eec51909f5376e33586829ba70a7c19d4dcd90361a0a6e2c1110975370e2b28563004d36fe18c86ba9b4f140c6d34dbd821a12e26ddc0ff02d136e63f587509b6f1a9c31a86829b6b376433f47cd8f3e1f326d9c06700ca36a26d8cdd90d0536be3e58dab903a1a0a6d4c5510bf9369e24184fc9b4b0a7c1848db49b47019c21c87e49b3f00540fb4d9da14a0c7c05b806902e5344e0d68d1300ed366e02180909b330fe41fe83690859364602281fc9b1f36440c18d8e9b23364476b818b1e41) (q (ReplayFast.packedGroup 6 0x4b2e8e58590a5930a5411f52c78042008c11f80b507f94b1605880b3255d4b0e0678058a583008c00c8118a57f0c8c171446f88de02da95ec0fd05a94aee33186cb0d751ba607e86e89b53180c6d452b98b922b4295bc67306521b1295ac0f5027a05d294ec6990aae19b4408929ca11f423c17d52b38d3a4142958c7bb0fd947d68fa82d486ef0ff41bb83690b114abe11f802507f936be33584cd1b5e4a2a935d26b107d4ab626684d118454aae26692a989a23092454c8a905a94a9e1cd8e50a54b063c0748150a547076c1bc858ea54338ec342529f8d2e499294ec81b0d014a6e40d8684a117422c25851ed8b9e47b294cca5b01fe329294bc76105a54a567c985391f2d4a4e30d8c32a523186c66a528f8c363282946c0ff01fa2562945c48322c54a2601382cf250f125c33052858906369c84584aaa507146487752818aa21a562e48694a4ff334c66d8f0f157549f63018bdea4f700640fe52798c861aea93bc2c104f9053e331814ea4eb0c0484782d28bff155c30d85fea4e703fc938ce291fd921063f588410d8949be1d3926d83ea163a935c81d22cd49a653080ff1955499e0ed82d8a4cb1e5440d91669bf31a646fc5263864e2012930c4cb099a289292fc4cb099a30ea92ec6790cc1496e40d867ea4b319ec2ef47bd8f7a12ca92bc0e3023549563018a54a49b14f492652538c06326a928c6990c0615446fc524f8d2e19ac6d84dd99bb21a12926c5391bfd492e34c8db0a2eb144c8ba50478ce6411a6bac0bb1ae92da60c08b68840b06141024d5f8192357a413c69d104d492622483fca31316ec8c44d15817634528a0c6b522813c3e2e18f0e857b031415e50fd886643f2533c21b14cd488e30192229a1f01a468751ef805a47ba788c5031e2105260c38148a2f3180c8bc50f78b7643da684c0bf1a1113be06d84ee9b1300ac6c44ddd8a02377240bc13905d5205614588169027030c40a480f8182204a294c439101d06360c68528a48f074410843eb88620faa922c19302a147f601591fca1cf180c873524386521ff2920c1991065441606591049adb03a46b6426d819609b2881c06300ce440a91fc69f02aa008c87580b307fa064400749e38326278a12ec29f04b948f6365911ea4770ba4748523980c601941804db39b6624ca91bc44f054202da6d9cdb30d32180444f875100c20194292825503c622126d9c6990c02184c4938db91b6548d61848356a467173c3465231852e084a917c021002a07f2916c02123d30c548f4830ca457038400a80231be60ec2914c1c70421489e022811aa44b3ecc7e085f31f15488e1c290e6a443487c674860918e5487e302860318d9252e4a6894b09a2255a878c0cd0591288660780ff144130ae61790f11855343e0638d0ea16300dc1f090b09b03031c6c04115807203840998114a43b07240fd411d8326047290dc66106d648662b4802687d70d7c20083eaa42f0cfc19e831720c548562d291a08e3f073c38f49e381e227aa4e1c0e9057518b631681e303d2278a316c9c303da273a315c62b016a18b2909c285018a45f2908c6090aed4626336854f23121a02907c503090612aa906c6c31fea1a0a68ac02b1a29476e0dd91daa41703d46f9430382ee054212ec30304b9480e0be9202a41303545ab4d138176344a903c16502b6390a902c6cb0a95480e0609098a40305f406a9138a3ff0c6c0b8483581aa20d28fec165017601e28fdc70d0e45017e019805e9a2b059468a51f3805602ec68651f18cb612ea8f7c24d00f547b62b085888dcf0a0c804434f86a20d3a230c6e708c147ae1138fe8a3d30c6c0a851e78d9e151a8f2c1c106c947768a8857ea22f0a2488b50efa1de459a8edc2172339476643d811aa3ab449c16a51d18a063a2a0e1c1c30e89473e2a886030af147362b0858aa39717842ef85610b1d207e031881ea3931d8c16c4d0d82ca34328e3c66b0d85471630a808d085946f6193909ea167060c85951bb83d20b4a8dbce290d0946d60f6860b0afd343603c8d0d020546ce28086c6a36303f425951af91520b4a8d6d15105a546ae19487fd23530d143c58844a0830c8482051418d6e45028cec28306c9076632d865f03b1058618c830e80bf02fc0c3816109e6342402f919ca34f06ec148820aa34b00dc0638056a0af415c1e151a1889a0f0a1a9c0a906a5467606b81610289466e18d86ba829313cc0a451998096062c3825197892a0ddc33051938306036c0ad812b119146461d480450b1d463e190817302ee038c4f5518d8ea21fac2fb4951a31a254407e8a36a31b03ec07f8996a313206c3f38576a30f1a7c18b86baa30b1834207505f8d9e417a8c0c03900b512be1c187bd095e18fc2be915105a91ef63de917b8ed60b5a8bcc38322ef15442bb48a38c72228a728c5611ca145d6306807522d71d443cf8416a2c7140428c84f6a2bf0c8430a808d04f1456e2408e02a2b33d6c7b185f31ed93c3e1038f6a9dab1b343fa48bd9f16399c1228f988497092c45e4e518ba21622438c6750aae380a0ebc5090656075a42fc24d1ca1092e09a885f11423c8c438890b015a01a4036801d00d6141c09f869d1e1e38f476a824b0d4e1dfc17e82db041a3c1a8aac46d0a9544fe3dd84aa9d1f3a3c0ae8e169c53206c436c76305a9217e89f81351c5224fc43688bd10be) (ReplayFast.packedGroup 6 0x1a40ba51858a02331a6dbc69b0d32330a63bc8251b6d262e968842a9303040c38581ae927320ac3e38ffc922b0f948b148df8cca1a7c16685650cc1139e46f879f09cd23b647686050c0e2c32476cb470c1a31da3cfccfb0c0e2d2a273c8df09ce260443d83a318ba1e7c48a939f19951e7e34d839f07460de43a8879f127246144c583a311da4e7a8c2cc7d169a310c1f28455230924e649c939f19f926064c0887b0746317466486990ea21e7c1cf83a306f231ec4c5c3e5081e11546204983a12a262a4c0ce37198a14043a3881d10f60e7c4c38fec91bf21ec1d188df11cb4e4430286071611237e43d84e7130223944c188df073e4eac9d8c45518354eae34b88df0a160de418d916b00e205cc035939f198d237e1d18c5b11be4e7a4c1c31b22c60f941d188eb273e31e2472c98110f60e8c2739381073e0de434b831b0d4e1dac472898322d601c47cf81769307115461c48e5874623949cf8c74930321ec1cf83a309ce4eac4c08c591306142c92753afa12a26924c1c4db09ae42544c153ad8aae186c83090fa9303140418d916307ca493c26d84d7212a26029d5c66b0d2e4e043a3881d0d06261e26d84d7212a261a9d4ccc10c0e2c929d3ccf90c0e2d229d2d3a50c0a181c58553a5968a183463a532384464c8a9d1d3910c0a31629cdc4812735139e67084e719654e5e16981e3155d139e43d8cd909ce0c6c9cb539f87520e7c1cb86650d3e123c6f98109273e19e401382cd0cc14e7e2b2856120ad4e5e1d193a10d2e1a7c632939719be0f94282814f0d9a1d442c287eb25f2335433b868c90131624404859089cf4e84273837907460e7c9d0869718ca30941f2939ea72f2cc46328505272d4e863038b30a707120425b44e7a74619ac30893a10d2e206c40c87f90f2a3fcc27385612705139e9488cd5238e139c97c53a38d2e4e8c2828c64a7471a9c94f84b70ed616e432d84bd0b1a499e07a9266a7431a042dc901ea73f14143a8924f253e1e7c9cec3cd081d420e058819921054a9e30892a6a6d31994308919aa3534adc19491a8a2c7140434c882b0f8e1d443f585191bba458c09e863f0c7217f4363822326d14e6e7cf84baa733413c0fb44fd827a13f29cbc6990c0e20ac7f986a70dde1dac48c8cb319c22f8c339832905ca4adc825901d05aa03548b0861f240538de34b869b198914963a387512102149416b825500e238da567cacf272b078c16953298d364ca29c9c5090a02320a90dc69f004e0b3490d539198e618345a1538f874612da9c6c36907e94e2e67485c718714e26674860b16854e1e1d1887aa70b00fc0475383874618446f8858903b616e48fb53818a16140462b511b965e333c0f6911b09721dd40868c2309ba26aa9bfc10d09794df65a3860b19d937966f2857ca6f7142c6d8536583da4d929bcc50b0a0231529bbc1ed03d229ba9bac51926554dce28c924294ef07b40f48a76a6e3418c187829f047131769b885010a1631729b8cc690a0a32da9b7c4550a7d4db62e38a7e94db07b4536536b9412140450551258d0612ec892881aa6d30c8c18853678d2a2aba9b2c74726c742043f482d726a215f29b0c4b706f243b29afd0050cfd29e6337869514f14d7602383aea6b7171c803535986f203d49aa535783c62ada9aad17b21cd4d4e33d921aa6a30de407a84baa69f03048ed453b8a760ca47f688190a663fcc3fe534da69a2ef42898a0aa69b142c2868a04a69714643e5883f1bba37ae84f813d1bd54d26194901ca68f0ac480e4c519912141462853458c0a180c6245343961e14045884a35a68614042838a34a68731fc2868a328dd71bac3404b9d86522e72876c60321da45da43ed2f910fa4caa9a0c2b117394cfe8bb913fa27e1fb2534c1ed03d229a2520c51114814cf68299176a677140c9275333a66633145a393398d364cde305933583da406a999c5030a1232c2520c5030a1229028cdc69f23354cc6281850f18b94cbe3038798a65b210c995c61b0ce21b0a994c4831db537364088dcc98a7140c287850918a54c9e2818509196d4c9607e92eaa64704f4188532183da4b7298fc151067a0c4298ec1e3154d4c6e1118da8a63321dc25953178e8e420497d52e7a5ce1fb298ac1e914f140d600b9034a627078c55453118cea1d126f0c5910b160e9c6f0530f83d229aa986c5c91559202632e8808a617154434c867305a61d9c3b087dd0e8a127487353098c3e1874983c0d524054c160f68e3b9c763fb2981c1ed22354c06341881b0fce1d8c87384a905b145e62e39178a5c719b497152ff83da0b4a97ec4a721cd4bee0f682d8a5eb180c97a52f98aae186c2fb52f7a5ee182c3048b06a5ef2cdc3068c6aa5eb181c3028b04a5e7133407f92eaa5e34bc49798a270a1628d2979c50d0a26311a978c50f0a121444514517ba2f61fba977c2ab04e94bb626692eb91463a32974c6050c0631ba973c7bb0965427684e867ea5cb076c1694e979d2e057471352e38b761a02970c7690ed61eec353863d09614b7e241929ca5bb1a642a8860325b7414c2bc518d8d321544301918ca5b3158496bc67b0cc14b5692889269b7f1a7c6df52af814e02a49574ac18b9a170456052d38b8e288a968c3fd087a10b2610d2cf184213744d452cf89ae136c4c252cd81660cf26e2c3a51b8936ae3bd866b1b55))))) (q (q (q (ReplayFast.packedGroup 6 0x12ae67086ed074e2ccc03986ed157e336434c831b0c224e843ca883d279e173c47e92910b1e0e549e0832321f633521d3c611063620241cd83a7227a12aa4d5c2b123551bb603984e71c6e1bb4366936915f618f44d58c91027a32cc3cc87cf0d9a120c7fe887118c2307633c923293571b3471b8c8f222a26ac605c0fd20a12cb635887f4959f1ac434646ed957e1bb466c8e3727421e643e78795107a04f46598ce117c6120c6d3867323864ada55fd3db0dd9243e3ca883d0d851ba61de8c12890b143c63241eb888e0fda041c0fd1e2101ce041807303d6331c6db93a509ce18f43cc87a1090a120c374890f157e2b3c1f2900d0a6a103c2539050959f4e943a3908116164e5454f4abf89ce18f49d283bd157d243e9d2874721022b3c5a246e9890a139c31e8db7274a1e643dd8483095a03d43e78cdf0dd233f2242c4e7195507ae04181eb09ce18f49d18485121e133428e93a3164631dc3b582d303c62ac2487c4e71909243626a9324890b38dc58e874721024e5a0f5c08300e6243c0f584cd0d36139c31e84851cf11ba609e91fe89df15842c644858d3612120f5ccd915f6120c34d84e70c7a20ac632866f181607ac1de8b2c83d71a6c3cc87cf09063ff40318747210220ac3b6815905ee1ba42778e0305a64144173855f03d601344864c0b8aae1d1248fd0af0c36155c830491d8d361d1c84082d300621e643e78e030abe2432487c90f0dda139c57f869b0c7a247c1f2891d16361d1c84082d303c62ab248fc69b162a1d1c840931305a5247618d9162921f139c626490d8d3640343f88ffd030e157406b8ca68ddb139c648463d98a63112039c08300e5147634c8e78890b1804337891e882b19bc376407389ce0c6c31e8c5300e610520d9c51d1a2501ce65f831b123a4e943cc86a710561e843dd87e30ed61f6c0d98c1d198624344878b2718b6332c265837f08aa3b6c259916b0a7e103c31f8485090e040403984370a3a0b4c0ef82490db217e430f9108836720ac7f987990f9e33f40d98c0b184f132c92f4c0b988649fc61d41b398ea31f48b186730a3206cc2f786c2923b32fc266891d0c0223b49d1866b123f120c341881b0ec61ed440882d3241e1534951491d899a4e7220ac31b09ce18f40ac8afb08291bb6376920e882b314c65f82f70f321e843dd87cf1816319c6138ce3123e24749e28cb519b63e241bf8673201a380c1f284152786061c2af855d005603e4653c14321ca1b72605ccbf2552314c73c463d997e311431e8aff194e32246058c870cd6135c6d84ca795fe329a23fc47f0d05329e653939d09ae367460b4ca7994e313c48a8caea73b32fc73c4aff95fe18343028b1495ff312c3038afe8c7b311465f8c47192632546068c7f191e18f41f2866f1b621e6494f87a107964e7293fc3e52515497e1bf9328a0eb120c3fb4f8998ce4f1465a8ffd19b533f661a8da718fa0f9467e4f0f89063ff277ac017004a0eb271bc69b0d3232c2622ce370a1614046224e37988e141463f4d9da49e135c5fe8c0b122a304266bc3e51b5d32fe34c8e36996f3bd463b4c3589063e2257dcafb0c0a181c5814afb98c61834597463d988e181464744ab86364f3c30885890b160e5483a93aa866732943038b1681070c6c04193cf0c220ccc1cd858f11fa022402281748667184418d8083279e2ccc47e858f27a20e542c585df16664f04199833107823672041c61127a22ccc9ea80830b12162c18d93e1217a0cc4787832307360de427384ab274e36dc65593cd157e32fc24193c90996497c61a8afb215e310a255c61127a22ccc9ea80830b12162c18d93e1217a0cc4787936906960c8c1cd837919ae19bc65b84cd0a121a0c40d87b5241e12ac9d4863d1b6132de93f8cb722af2af42e68c24996f18ac7e093df2522120c65b4cd78b16076c2738cd71e1f19ec8ab4cd78cde3c3c66b93bb9c7220f2787caad1e1e328a66bcca5251e1b12599c611003202241d3898a957f36dc66b93c510e2336a041c08327aa4f8c1cd85b90bbe01ac1ca867b029a4eec240839b06f2139c9e393a71b6e32ac9e693c9157e132c61f4abf957e2ccc9eec1e320354f269e68edaa78f01ac1ca867b029a4eec1cd84e7278e4aac9e493d9992a135c60b53c9a79247da9e5cc9509b626729e3c48106f24f74342881b0ec632b416993c7249e4f2c58b53c9a792135c9ec53e38c220c6c2c793e1a30607dc166830c997f332c6618b27215e32fa9efd2ab27bb1a1440d87b5095614249edc5031965020e0418309072a01ac1cd85df0cf605349dd8587275616ac0ec53d9951e078c57853d78cde0b8a041c08327ab01ac9e9c5650ac64eaa041d3d10662052c03586110b1e07dc012898b010602dc1e083b90bbd4f463689368a79f19742b29370a79b14242818cb4a797181c98953c9954a078c58853c7a686078c551850115494f0618d830f27820b349d553c5996a120c64953c3996a324c28184b0a10702ac841513d80d201bc05180af22794f0603593b4a50b140c94253bf9fc214e47f253bda7220c329ddc66524354ee603580ab015a0cf49da53b780d600749b85259a4b219827efc5190c360f947ef53b5861e0c440369390a76701ac0368310a7570c6c9c88027273f05349b84fcb8a6e14f47e54fcd9f9214e47e65391859a0b3c01352d180d6) (ReplayFast.packedGroup 6 0x2aaa041c08300e633440418cd901062cc404181ed14da48cc6484a6d83da32cc30186990a06406a3efd32719291b2618d8021273d17e654d8505155d0226044817684ab4a44670408380e6095491d85f9010626c43648cb90dda3262041c5f900e6095491d86cd0cc6497c3648f1101051b26366866300e6461c3ef861681071a643a387b70d92326c04189b28d9326846058c808bf30954366866300e632fc36485f924be29b49c987df270129b691d874721021edc9118b2d14da37cc07a8dec965b020c5964a6da5fe2c522fcc5f90a023e2453692328bf31544301923b0d9a458c3a38c5d0bf2120c3ae45f98c0617e262ed08118ba40640f692bd12c531768ff8b0e8d9332fc039825518ba4df466286c9168d31763668603250a458c3ef8c5ca50b180c8978747203249fe0f6931494db07a4536525f8c02466a911d2ff164547fe0f69018a25f14242808c88922b04f40b847df8cc6466c33c8d1f091e21ec6e2868d1be60e4c2ed8109225e486a12ac073197e095448e87df26f2245465d927f19e1245618d8be917da2efc48a8bd68fbf01cc12a891d197e47fc92f87df244549fe3ca883d26e5488e12a8073123a488a92fc07304aa47fc48e831b17f22f0c48a8bf2a3ff0954039891d23fd458e33c887b0d1a0de48b151ff997e47fa8b1c5b920c114960f6923284ab32fc039916b04aa33c45f587df19750956039831b22d619e465f922323fe149484a82550fbf14642808795107a490a2fcd335162d09562808bf315d22f3c0f693210aa217e4353875122c616e42f987530fba0f8c346825521ce1ac4038837908551496039916b197e47fc92f8525035226e2292ccbf00e645ac91191ff24be49fc94285510a0201cc8b5831b0fbe458c2fc87cf0be630d409e8524a4ff49fc942c1a912d549fe28087510fba49fc43d837903da439a93fc1a91331497e280897f17e62ba40f687510e8e1f743db90e706f221ec0418bcea3ff2c9466081ed23fe4ebc7c4901aa3ff48cc7c491ff190948ce43d93591be5488e65f8cc916961b2628093348bf314642808795105620f43e387db0d9230d42fc8323264547fe07e8764a2d74e243038603167114960f68524a27b14249a15115a776490a420c8410aa217e2887c61b167d42be0f48c44a0ff1a7c8879370a0c31a6499e4fff83da46d412a87530fdd3fd6085808902e93e262848ace9e2314242808c809e1f42545354d9d8d361a645914cfd83da31168d6914488df081c2cd446788ce11ba61bc4b1256245da613c1e315852f2e1bc887a9783425458a4b2da5fe25a257dc3e5081d2afe99a8af68f730f941c2920f250a1ee409e87eb2636418a48ed2f525ed23f634c9053244521c685084c8906700fc08c47df8d324cba349c6831fea1b12242c43d07f10e9e3e384f880e701cc1d384851da9139e1748692890b01cc1d3848509ce1b349b4863d0baa173c18d88e5197e1e5441e883310e223f43ef8c1b122a31023efc4cb0fbd23f6656891519091f7e22a86a70ed61e543ef853f11fa0dfc99484aa91fb32b428c8c8490e3329461c8c27198120ce6398c7b18b24dd4638480988aa304a3e4c04302e91bb607e88771e2112ae7878b24874f12ac03984e7074e1f2431e8561197e2394353876b165a2afa1d3c6ed197e121427383a70c7a20246568cc911ca120c4388cf6901332fc47284e70c7a1e5441e831b101232f430d92b717b120268b1851907ca4cac9218bc0874f1bb425584850c222ccc1d3806b10120e6c419480989ce32fc1d3813d15f601ac47e8379123a0e540a68809197e18446f081db2035247628087950f3220f43e7891d195a120c99484cb10e230da48ec5010a3230d4995928f256e2f2a47ecb330c2220ce9e985889013139c2848c848ddb12ac37684848f9301cc33b85610636184459992a7074e162c2c4913d02960e549d593e1038e20cc2db46ed89ce4e4c65f86ed11ca2022376c4e7074e04f4376939306661e7c9d48519186a1f2447e46eda72632fc3cc87cf194a330461a8cfa895701cc25588e50dda1a642e7848509ce056417b863d0d4e1dac6228063123a2d2c9ca8ad4923b1a644728795107a367434c86a70ed6414467e8b09164a22743398483123933f61698f0f03c6120c28c900d1539311634c88e50f321f3c6228cfd1959311634c87990f9e1a9c3b58795107a173c6ce8c45186a3c3e9ca8ab29b3b4a3c95b8bce99fb31ec7878cc898a7418c7ff830e895701cc9b4868b0baa184489e86ed0b9e1214273831b1666314c09e84ab0cba0b340fb858f072a4e42629cb3300e6175418d907f00b112ae2558afb8d4a0ccc3cf93a90c0e30d428c8b3f0f9e4cb2255c69915f614243cc87cf09562d2c622c509186a2c92255c2c5188a2fe456a84ab1881311634c850910561f6c3cc87cf123e30d465e4afb959e2c5c656869910561f6c48f8ca0959f140464246ed8dda239424284e7197e18f4404c79519f620f440488fda4862fca376c48509ce01cc9b4868b194a175437648098a323302376c2c516862fcc5668c3909570ac42658f94890b33842558afb0dda01cc34b8cd911fa1214353882b0ed61f6c18d8afb101219dc56793cf157f4b942c542ad85660ab46b248fd8d2e2bec03985cf090a20ac3ed88099966319466a83e525f1121627384851921)) (q (ReplayFast.packedGroup 6 0x228448e831b11fa1ee463c490183ca2a7a47ecb2711fa316a450c75119562266039831b0d3e213630b92ba8ea321343a847eb8d9e152a3a8ccf9169232ac6db8b450636331c28184831db61d4467f83830fd6247c61f83bd19e919060f6867320364bfc88a876b09ca190244bc503198121c676d8383157d213603986cb0cf21a3434f86630aa6151c2a584bf1099213e2818b24909b198487485a31ac521261c192f48fbf0c6c0a59082874f0e9c41545558cee1b2c85145538d96455228ec51d0a061414627451d990e143c62d438787063022041c47108d202da039c387010601cc6684083870e020c039851d19d6154c26684db193242544d8455380e6020c1c3851d19d62cdc6138e3a8a3b0e1c03985530aaa197c28e850b0fbe136c7889095096e4b3c1cc89908fbf147428085550cbe154c1c3807310924de44808dc50cde1f7a424c8490a391f7e3ef93908a3b155432f8553070e01cc28e909510e2136c9678df3096e2134088838f27211476039916b0aa60e1c28e84cd193515561c380730aaa01cc427916b0d3222562478b0290e301cc1c38553112a19ac8b5924a909f0e1c0398f110aa61a641c380730636225c42784cd09ae2c4c60786070f2a1d4441e87eb275a0ef464b484f8d3221c428e8607109e2c4a438c69910e22c7a44bcc9f099a225634c8b3d10e3181c73c484f890636bc2f48dcc90930e1c0398f108fbf0e4c89245558a0232ea2a9c07325220e1e1c38cd9070e1f7c16782cd0cbe154c2aa8849097212dc07a810d02220de453c889512ca009c26e838f15e921262aa8387260a2cc22aac083070e337a2a9d0c9070e325226cc69926690e1e3ef82cf059a197c0418849070e154c25c84b7021a044426c898709b60e3c427939089b324dc4dd802709b20e3c61d4553909240642a98501260a2c8a2a9d01900e645ac63b876b05a607b46ce8e78870f21248648387099a2cb46548b150d2e4e4c99a4387a1922124337815905ee228465f8a6b16462d1c44c8897162a120c28c8dcd0d06154c2aa881b10321ed43bb8ff3241e12b461a909f070e03e44384a6b997e4cda450c50926062c52438c185194d21263ef82cf059a197c4388a6b212a228426b84db097212dc07a811106f229e44248abb12bd29e60f693549143425456788a10a02142c97c8963160219ac8978d1f15e5228653c85510cd61a640ac82f71b9a1a0c40d881910461ddc3fc8ff30fc63b5c59285190916412c8e3909f0a7e187c887817f0186228444e917f21fe050c27d83e519b62c2253cc5510c0629e2567c5510c061a649b2850125f219ac6f24a6b90e215443018b1d099a2b3c58d866b0d2a29aa567c6030d322b3c99a4b1d90e24c1489e8b1c99b73714597c3bf004d2c76301851c960746bc25c4abb871e009a438d0c90fbe197c0418b490aa2180c34c81ed26c646143a347df8fbe21c40418073157638dc6588cdb165e182c24793350a0a318c337911a92731a64282893895771f7c84a848f1576180c34c887120862c744b2866f225e2bd468f8b031be614148d7c0f520a144be2e384dd21da4d4474650438a4a1f7a2bcd1ad0af13c3e33d866119bb159c90c4abb90e2020c66f47df90e21f7c59781ed219233748fb85c915751f7e78785510c06432443887df0cd61a5489790430a0629bc62ec6030d3207b43a390810fd23172821c6030aa24d9a787c5510c06432443890430cd61a5455286030d3236c42818f0ea25f1a545525043a19221c43ef4c958fbe180c2a8866b0d2a1a649bb92a915491f7e3018699192a2cd43ef874721021fa49424f0f98fe2c740f68c80998b0de49c14bc1872612ea438d01910e2140466284db099a3c3c99c8bc112d13c3e80c8cc5099a136c43885010c061544821866b0d2a44bc78786c906364edc34f89610cce123c6f984b702220de48c4935312cd44be301869b2669410e80c8cc509b621c4280869b225e410c83fd09512d9410e30181ed0e8e42043f482d921ce03d497b4deba12a25a2662c8710a021a6c80c807322d639e2590c483103620643bb8ff31bd613e2558c66b208521c680c8871164633140f691f70b922ac2438c31b235e199c2478cbf00e645ac84a90190d924be43358de512c6405c40d88190ff23fcc9d68b210cf641fc0a5812710e14be665f8b290cde37928d7d019225e19ac97c84cd165a46ba97cd019225e4be49c98b230c16493a97cd019225e19ac30185510d2a2a8c284924e9bcb15446f251af9906154434a8aa29bcb07b430591af090207b416987670fba379297ad1ad21cd406697a85010d36020c5a2874714ee406297bc37909794bd60418cc6a563180c557529b8b922b52897d0c9197e44bc94d93330c061a9c3a8876b0fba497c9428b28a53744bc58d8ca9261a4c82864d0c925354aa6985901aa193020c66f808321922d22951c6730fe143268648083168a14246db933491fb07b447e4b458c16180c5a2529b80e64a460418ceea50b182c0f692fb25fa32da862d0c508b9497e2668509196e1e5499485732535488e2418dcca3ff1f1c83a516389b62662864c08319552ae62dd85c91571401628190c89b9b19bc6e64c81a602128c252935498bb439c25382d8965b182c3018b14955f19fc8029144953721cc2584a6d994a2c5c60981ed05a61d9c3ee91450b96) (ReplayFast.packedGroup 6 0x317662e8243049a395262ece49048a3cd262dc32705f9314635d916d02e531167c78e5d049a3d0a621c02f1a11309e0c780e9024d307e0c889ea983300846cf4c1782e605dc0358adb01c621e4023800f18130da40134b0b96162d9c2688b7a961713345854bab87ea158c1b4858e800f44e400387e496c30a7c11f4b4d8be608b256dc025004227ac56d80b3168b0ff4007437586ea0fda278c779102213c417e4b2d88960f0a594c6731bf92c9e1928baa963f036c901482f85a620bc6fe4b1d80ce10e49834abb86522aea10fc1e3043d2c2e26b8b6495eb029c6a94af195ea13345784839808620e2580cfe71f9e1b047f24477888211da57bc2a5041d1a4e3358692957f19ac9064abb86562d8217fc3272126438c17f49bd8926009c08484b8936326f44d893d894db023421449bd988632bc2658ce2936313442668c2893230b441b54961808e0462424c32b16a51fbe620845518f51fa63b8883e8fbf039407386608ebb4eec95b4743840e41e2364c0e302e5149622a837f09963f5a26cd26b238d11c6296854486630cc46934469a6623142110c07303fe1494367854b22d611b44c88221197e11a49c5847109a232a44808b1488e32bdc60887ef183111a64c884690b8e1344424446980e61b3c2a5846d123e33f457c422183fe14948b5846919f201cc36785470fbe145c2a5846d13223c8c18d869f257648ec33c84230d1a05cc0bb85b9027a03d4041833106ae0aac238822109b22c52110c1ed05aa1d9c3ee8743236a0e0c1108aa888e332fc6088abb183111a603981ff0a4a1b3c2a3854b22d61f7c28b846d08d211c44c8831b0d921d743258cab2336331c21184830a0605cc0bb8c3f027a03d41c1908b09f11d7618d89b1195604f466384830a0630fc27c83830f961fa453b90e68d9301cc367854b08da264491d86790d1a16e45368cfd15f2134c4b543f3885236641f9904c8a4b07fc039875d12c21dd429289bd0d922bdc26e8dea8d9319ac36489a6937b2bf426e907e8a4b07fc3ae896100e61dd4292938b120230f426e90951379269e247936092c31d748b5896116861a642a88b17134e19ac8028b24934f2ca4337900492c31d740ff916b12c2329465f916b0fde33024b0c961134e134455f8c1a934f154434c89a70cd632140f6935b1601258618d807312c2448423685450a2e1f7c5858b1d027a314c7fa83b727212c7658e81ed2616317258ec69915763322585cc85134e154434c8641179d269e9868cfc92c325844d34b01975a190460b49a7994a13544dc4961997e25842a884d5134e2694320897e934f13544d38abf8a0631724b0cc850aa232fc5e786411959257e4b084d109aa257a4b0caf109ba25823aed16b0eba2d2467c85511b6e331c67f864117ed1fbe28193348ebb1d7455f80728ebb1fbc03986cb22d61d7458a8ae7168e19cc1948b230a062b3e36388718a2e151a3aec0730d9619e434685530b7221c459284830a06154434c875d15fa0e0c83047ef80e61fbc55fd0951ce91fbe03986cb22d607fc33c8cbf0d1a154c2dc8abf0fde30e40f6905519811fbe03986cb0cf21a342dc81ed228a1fbc3b582d9094a129c8304abf90e2329255dc4830a060e9a4d8c30f2176418a4b4c67b0b6d1366269896883ff01cc18d869f09b2199c0ff86cf0d7626c430b4aafa3ba0b4a4d8c4d903fe264634f80730cce0c6c36789910d7523f61b383ae83ff07fc26c8073197e2abc4d888fd0eea1544337868310362aec25c84811b992aee47e867d01ea043417789b10fce1d8c55d8379071e439c1fa81ed1f622c941f28b0895773e9c2b982d8955f13640ff8685153f206c535c7631377482c16a49b1a60a1b223bac39908da1dd4248854b0d6210948268544920307b48fb46c98b8e2be22fec2230bf907fe4d884d90cce0c6c67c86c91be6123c84a80f50222042425b82ef13760b3483581ff1f623d2448083e5198d26ee1bc8cf90d3e4edc6639355120207b49a983e50a0a2d34887918c8d9333e4333831b0d3e26ec9db86c91be6123c84a80f5022212dc177837926a64d5431581ed1f7a443c5a649bb8636197c25b8dc507264ee49c849b180e60c6c34f92bb0c2e1b2c26c899190f6107c2a545fd87c617f24c3c0a7014a0cf2480c901161525962a885f6926f16f467a491f8b8e172454a48fda60a2d0a44cc5030a1e315a374c5172485136626c916b197e1ba444c88fd19f64cec6604899969619ac44c48fd83da32dc2818c81114319ac66446e9995a329458b866b03da2abc2dd85c70dd2328244ccb250a0636c23dcc6970d3232a23dbcc850a0a31323a8c329068914762e48a8c870f0e141c344d98ea213645a287b70a3a32ac6639329070a31e23dbc0731b6e2d14325831b0d3e32ac663850309064ca43cc837907061eec3e784ad01ea05c40bb813d09f2369c28b83e30f6e1ac4212846d187d1ede35d84230a911366039831b0d3e4aec30b807306361a7c95d860109b232fc2a987b919491366039831b0d3e4aec30085510d321b2c329868d0b72154c43887b70a06120c26c933f07061d7457e47b78f6e2c92438c5b9109331140f6930e8f733304281848310e1136628184d88f6f07b442481ed0d324aa460f47518ea2226428e88a11b6e1ee463a8cc3070a483c3db891d0e8d1ee63a888990a3a))) (q (q (ReplayFast.packedGroup 6 0x199c07f9261149e134450f47bf8f7e26044ac8947152614f44d081371baa373c1f089ac9343256429e894702522a4c32186490992268489d89ad1a3a37ec6ae80bb019e11dc06a83ff1a1926861ec89a0935b199433185e09303251c0948a931302362c6bd81371a8a035483f87150e3a0fec3e289ad2276342c0158165020526b61e283e109be14f46c14981928e04a45498985078a26046ea81371aba41fc38e87c509be14f44d0c3d71bf526063328980930b199401d81fd039207e435b86b522761bfc13c498183f200ec0fe81c90d6e1ad41ec85e7227609e23dfc6af0a62152c4c280cf128e04a43df88b7227601646bd8d0b005204dc05d8165130235124c2c6af0a9614c44a38a930cca198c01887bf227617840948dd51a3a04dc05d8165130235723dfc94702522a4c1e283e109be37543df81370e2641fc6ae49478262251a4acc6650cce322c0f48aa4928f251c33189be928f199c4cc84d1131213344d680ff130a2a4c4d089471a4625624d0ca93094e496c28b84a50936261407a86b70d5e45542a581771c7a26944c9845100e204f430484170f9a13e24c2ca9301ea199435b866712a2265c253849b094a13442668985135226d48b3881b0eee496c28b89a1122a13e292dc6af26c6150a246c60b24b500461b0848d00214dce0dd93678506082a9b2d12323f9287e60680ff143d37de29b853d1bed366e2108d9aa6c70f3c1ea8de8a227153c88953618d5e4d6e2968546944b198c3338c1501fe2892830c60320c120de01e8836a6b319943338836a6a703f451e5351899a13544d6533f949a133451d4a93a67e4d449a984d11525271e07f89c695274d04332891f15254d4e9a8866315a54d469a885c90b964d049a95355877a4bea9a9c663187d4d4699f86650cc64d442688ceea6a303d433286b70cce4d045109343a27605da9a0c3bd0cca198c97d533f8cca199c99f8c9b0cc6199c2e48caaa67f199c555533d88e6152a15ec0c505794cee1138300a67325a499bc3bd0bc1348e0f491f688df19d4237421f9a46087a2cdc675040e4e542cd87810ec14bbe1928fe9068a088c97753358a224142999c6672025496e0f685789cef39dc92d43f587ca0fd47e95331846a0c4a5b8c01716e14cbe0f48578a65b184c2c5514b865619bc2e1908d2296459a994c025003a005c18d93bca38f14648e3498181aa05f44c04093806e024a4bbc40704922c1a102c2f9087217cc1028b5d034e25da993cb4506d2003a992c48f1be612dc0238d4c882b133420a5179a2f213449af53239be6011c25b532186560bea98dc44f1aed419612680bd20c94c563ac82b8a62718442c84e3d8d6e05c25f8c1651c792d6e5f8832b16b54c3e124840716114c360bf80c3045d422e33a820721154c2e28887949a0f056c0b28d069c83056c0b28e40a60b006402c53019c42057474a4e3d82b638f297dd30125f62b4a980d301158a16ec565530386562182980c5c30b92339297ec03b27314bee67785bf19e94be62e58ceea5ef141452252f58b922752974d04f1b214b3e0e785a7041d4ab60698150a52319f42f05287814a02cc23c5285802a4a12866c6e3101d0af614390cd05790ade0de8243056d4a1601183ae932300940118990a4ef1b3c937d0b50a9549ae3c986faa49700ec0fe81f7245b184c2c4443d819e0f8423e913b08ea10f42154b9181862e427e6cfcb1f99229e2b085cf0b150a760e7829d0419049e07088a7024d430e06690c2a23b00e408c4d6f81a235ba29fc43b086a14fa173c04b009a0b9a5bfc2e7223a012c5bf4579a25618dc2bc445f8862117a90cc6cb0fe9447617182e7031244e23ebd11d2125148e291814521fe1f5a906c493096d48062838794a3df144c94f51dda2620bf28dac6cb0d191df63be84f8905f19cc417518d959a33ae3028a9c91f319cc47c87fc98eb4ba4675860918e946161af80350db945de8538210a2db16ac6ab514580da0a7405b513d81ae05ec0a2512f894e0e22892c0cb087a106c048801907ed37be6f782fca2371424976509fa13e424416a510f864a0bf2871c50b0f29037606e80d50959414e8299210a1934adc3f49078a1471d8c34e939b0e89422e19282e2a107184c8f8858e857b0a1c15e507f82564802520c08d1af925963018964946b290451a50558c2a49ba821c60322ed37c63088df09a1f0664687503b817a47ba80cc6cb0a8d362605d8d889aa7184c6a94b8d8d2e2e3256dc69f15b53fd6835800e9fcf0b3491643b58d9e0ed2414c063105134360158d0c9fcb018c8594fd78076426a7e7c53f2076424a7c1c2c1057e02da7bec5050e8d3cfe01c80569e6b03fc16a4f2f808e0eb2788c5cd159930469568c1109ae323a784ccf90c0a31e272ec5190ff938de04092769bfb00f402d4deb9e3e3c2416d8ed89bcb01a4037842a9b8b0c6c9dc4093818e024a6d7c563072e1622661ccc31776143c5e24d9f8a064ca26cec31f02ed366624184b09aa715940f9858a9a4f05dc0b980e321b52c9e5938bfa9a1319542c44cfd821a151c0b789e30971094e113825299b73d3473382491f15330e2818505177132de0f382d2994f078c9a04c9784860d125c6c69b0d3a2e3264ac67b250d3206035806d20c5217e7be885f1e5d31de4f58172981301bc6044c5d98ba3e0c72c82491e7d) (ReplayFast.packedGroup 6 0x67e710812f1c16063c706806302de04a405280550076383c01e8179051e06ec2738e25121608646a88365033e273c27789d09aa304a40528e21025e382c0c78e0d009a018c02e83c50a6e05e4059859307ae387c90990371c29116e05281971c46065470c84e71c4a04a405980b100ba01541e28017003200f470d83d71c3e116c2c98595041e3842273c12907b20172161c1cf038e0a8c2b4801d002e015402c85ab07760f4c7128d510b1a242c09d84e7058629c29dbc3d91c494ebe1eb930520454eae1539215089a007c05b4237887208da9d1c24305710fa621983e8a6fb033c70f50bd819a38541ec93771c4a086c10e8e11217a383a9bbc0531c4204bc4ad52af8612112c0cc90bb26ee4abc70e53778896066485d8e210172012c21880671aca1ccc097853d036a0d046e9536b8522033c1eb843f26d64df42c9859520464ddc712536b8e761cfc88c905b22720b6c06d90b91c3201ac45b81912176383c05b8e1305324dac70a537da34e22dc707503987ae033c02c8d678076383c10b8e1526fa382c70b80cd04323894026803d1c36006490a8e27052240e470f8d67273f0b6c70c50399c1605f402e81291c42030c81c83c70a7a10d470e800708ba4b3e1ff906c800f1e9c3d190f3000d40e6218806701860f646b8805d00b2386c8708019242a389c86a8e11009a0a4470b81371c42382c29e83c702fa40e286ac3d90b5641ec1e150c3a1aa38926b7c0cd016d290e13f828105060a1c7098e11259e389a273c017039e071c13980cd00aa384c5218d6f1c42387c70b81371c1614f4025817d2186030c71281290682139c0da872d0692030c0328e1905164bec2d987e5086a389a0e9c01d038e383c53781cf002e01641ec8e2503a60f4c2c6890b14e2474c1eb8e1f1c4214f42388ab694e3384c7078e1504e6090c5384a6f83a6073c70981db0152033c0668e1504e6090c53783d907a638942c6890b14e308745384a6f839e384c1218e211c3e14f40128d031a020f0c77085ab0a8a389410e8a6ea73702a402c539987c201729c9c0c508c50d661218358a06b40d402c537186be386c8f2c3d31bc941be03291e49aef03040c0800894cf11046bb425d82fa4e4a11bd06b1c3900262ca821b046e019403180091c2638345338309053e090411d4237850601341b291db201206e40e08e0f0482384c12e906f046e0c149b85397a706382a9c9c4c51c154e2e16d8e0aa71306049c1c4c51c454e060bd8e0c9a6b4e0471282191c1e34d470b538187b24df60669379a6ea01729bbc0191a09116e14984350d8214d4314878d0f46116c1ff83f714494dd609b8e16a6d706f41218def22e14d8e1e89214a6bf0c840408176929f25344a784cd12ad4cd626a84db19153a3e5ef84cd17912fc65f88e8e96b72d6c1928b9ea6072fb41928b9aa1130ca41958b5895db0ca45ad4ad7a1122b5c1958aeca1130ca41928ae09dc312fc26190a69d0304c40978e80964f2aec5934e2f86324222715ce2b0492090c7174e2b9c5609147704a0b899a03fc505499da51a2672980d0e11d7d28965128ec5080e387a512c40d08023872510c01907851cde3878736938f19943338a25144217244e352d78802117c2f992078f4a478c1f64a8f808e046a22fc40108bd271e4e38a8ea2230854888827aa1130c4c0c8830ca0af21844f05013819e3cfa607c573181d3f7e5c1832517a53b565348a869d1303346f2c03d00b12516066805c927303fc828492d8c0a24e2443c48f25ad214e1e785888677214c1de833b110e170c496485391b6214c19d494383b61d9249ac50f1b6124be07f933490cf184443348eb9fda42247f448b5a40e4c02440c39f203d219e1d18de490a717344434851873e21ea19dc93f116a02bc05680ab014601a400f801b002601b400e85b91102415c3fa86b10d661b34297891b263e0cec475892f041e0b24428813510ce09e482285bf07a607dc2c6885291d7347c4754881910216e43fa891b8d664482440c881015e19dc45a80ad0156006c036801d0b721a3448d86b30a5e4c7c1068135208a16da444c06900da1ac4359827a910316e476a4851815a02ac19a806900d62204428888906522182497c0690036004c03581730235246e05780ad0c5d22d62dc9219127d22ce30a901290d32514744486780d201ac0b78869125e4c0c45a485380d201ac0b7886710a622ca485ce0f0ae6386a475c62b125a23ac0378943123624d47ef890aa6af05740d74de18c223782997cff71ac610a2936c02500460b42930c6110b1147c61d191f11be1496e34c86050a261e52857c603215d48d69af9042a2f3171c8bc4b858b924cba5bccb790a0e140c4f94b7993ea14445bc49f793ee2e1428689f493ef141c28089f697ab4dac286850717a9450618c923504f144ae30983a924d938f613d80c90121360e2b281f31be103de07b82d49abb1abc2a54d45828e0d6a125c64b0d6e1ad40368069190209e41254d1d8b7626da686c64b0d6e0074036801300d232048a0824a8af318242bc4d0ba3a616da5fac66f22552a4e0248bf50761287e6d2827893434ddc9ab8b2a930307a4402495987aa17824a3c35705d91efe4a3812915261abc3df84a7130237546f48137216a35742a58dfb20fe05f48798731172205641e9895893030f644d649598cc6)) (q (ReplayFast.packedGroup 6 0x11342228e271c3a083c0e381cf1c1e384c10e90dc833f067c708418d9c4a34141f08019242906161b3936281db034422d40e981da0ef40c280e90046005410c80590152417424b84c8830b03a427340ed804606141e180ed07ae387a076c023030a38841e183c501d2382c06983d306ca386c0be853d22721c743d680ec830b03a47058b4d01a610bc2258445087e388c70e8e1f0316019c06184e721310526097821881db299c4e840e9969a034c01180e91c1a018c0c2818d01da389c14d82a705420a9470a8e191c26384406082f9009a131471192491c3a052421b90f481db06140768e15052a0a5c7098e1104621cec11b85931a6a445a11bc18501da385414b8e11009a06340748e0d00c62d341188ee122fe030c70f82991c320a5470982f901d60c5405a8023078641c41ea8e231c4a1b042ca8b9e846303a4706818501da385414c8e19052a384c17c82971c22070405a8b4d0046446411885f30c6103b607680eb0042340c68082371c2216bc1084237830a029c00a82370436430a11bc18d030a02d40748e0d00c62d3401184c51c4610ec11b85930b2a4edc1e14237809a030438286e320de384c14f880f1c3106360749380830b06340c28e1d03f7008c1fe418583f6389c21c801b02f2063405b80b9030a38646a78e11009a03a4706806301d62d340699071067e388c17b818721ea05220fdc62f031b353c70881fb031a384c21780a9009a03a47068063169a112c222844d1c463874713818709e608bc0ab93710a5107ee0618236831b4e2422280e91c1a018c5a6842f1a9e38440268d6521ca034c0108e1d047e0bdc0a4844b1c4506160748e0d01d6034c0108323031a06148728239089e11247118e1d02920be40fd4239831a03b40758d031a0216c411c463187fa387211cc631031906160c6823901d238340c28d4f1c2201340318b4d003605e46b2842f016e4e0c219937c8473006c0bc80b9018602dc2218e1e831b006c0bc818d0172030c05b8237887e387a0fdc2391c25063671380e91c1a06146a78e11009a018c5a681fb1dc235943d880e91c1a0614011801b02f213147118e210d82063487e84f31c3e38746b1846720d907ee33d85931c4e03a470681850646353c708804d01da03ac5a68023002a00846818d010cc2158411c8e13062a070417c8237102a08c412085f31c3a3b8483781fb1c1e41340f28e230d822e6a770c0eb01d210ec8388e22846f018c5a69119046e45fa11cc23f02c208e22d7c5af0b6a19825a6cb4d04fe353e010820c8e3f058438f8314969b09fc70882911c4e18bc7088291089a389a456cd031a023b847118e210a6a389c0e78e13004a005c45683c322da0f1470d906b14e310d42288e1d144a27442f9835f240d22b605488ac94cf0f1429e80c3259e11924e8c0c308a23874512843108b9179e2268179053635bc009833b0bce3892469c44d02f20b6c70c82a7014238540668d6f27560cec71240a1825e013403381810866030c0bc8283014242cc84c8159255a383222dc29b218d0b0e1468b4c8433086400c82c31c4a34141a5c0190bce385452180c106de387403383671c36387c2138a250862388429e83c708ba234c3d1825d0fc90b0e10c836f06ce386c1618427144a387c1e48c068587086406793048433112c59684c51c42382c10c8e110b6616ac7138e2506760f9c161834b1c3d0b0e21a82c287cf05e413f828708b50d2e712833b02f2033c85a88b7228a474c277890b14e10b0e0be804b018614f41e6800708c5086622584c51c1612fc59681791a0634041618e1f0696030c10c8e250b4a416471382911fca0b6c1f38e0d1c32359c18390bf00b108661a582c31c3e112c0bc833b04320f9c13f828308b735bc70a43e7965a164c2628e0b02fa0b6c70c80c320de3f9470992af1c190d2e1618e1f098a382c25f8b2d02f2340c68084350862389c70e92150b6201bc16d8e191a420a9c920833f1c2e0d2c9c887f5009e0bc210cc2190436383c37f8e1485871314705819f1c4e299c9cf419f9c1605f481c936a82f305e41e283e71c3e02947108de5078e386a0bcc2c31c220f9c70f817908662744711417987ce387c0bc819f1c3206540c881991c1642e4711836522721c743d68812833f0f9c70f80c308b60b0c708804d02f20a3c6b287332426382c0cb8e230a72353c0cf81b49a9f0294058834106860b2470a419f9c42065c0cf8e2288b70b0c81b8e10833f067c22d8e2687cf0b0c70880a507ce38946a782191c1e0f5c45b4d4f87ae029402c8019002a22dc1f38e25216a242c05592871bc22b121f3c2c31c22340c68082c71c2a0a0c0608d4e858f0f8405980a501620b1c6ac847d07ce4a1a6a7c3e1014a353c9bac12900b9353e1f082c31c22353c7119375206e0f841618e11009a05e46b2905b26f24e2c7055379814a4de29dcc13700b94e2e1618e11271642e40c8939ea71705e489c5375887610dc7138e1d06de4852909c2c305b6384281bc0631c1a063c0c889ce9aa3075411f4d4f858638444e8c1970332273e9c58e1889cf0d9470542c3814a02c41618e0b041a005c9ba805485870a7470980650162083400b82130096029402c83c50b660f5c1618e271c42387c70c828d086a030c29e8d4f26190d960978e20833f0294058812900aa005c0cf820d1c21) (q (ReplayFast.packedGroup 6 0x298a615cccb027e2992122cf8d1cd209147cd4bb799ea186c67c4443888611f25cfc21720c92e6e5e980ff142d1e5e0328796901f203c7158e2c969b080c83c4af78a9e116a47ec48f1be612dc02388fc958319bc8124a9183d2406a538c69d102129be017838924d601e2536c1ed1c71299e26d8dda948723e441e87630ef20b548c98c5a93a3347c5a849cf8fea0bb249bcf2b1e860b6c771490b8a164dba469c17d035d22b60988b9090d704c4482485581f603f4503481387364c4a0e0c4390381203e0388e2b1dbe0934773478d80e2091442f47558042009477a8de107611cfe12682451e61095e3679186833f095c0cf473b8d66151a17cc32506562eda15bc0c106860be415b470b82622e4438589048e0b011402081748493092481d82451e05092678282491e1918ee3a3863b0aed1af6295843f0a8918c607181508c5300fc04845e7a76231620bcc1790bce171c56045e7926e33ba2bdc1e9085e0b62294c4cd1b69139e01d805a88bf3d4429b8f4e88b70e14908444d8c76401a224c32102e110be8a8857a87d31acc9ad43e79f423e2c17c8f1a8777008c00c811286e703f407d8a3a86cb03f407d8a3286970d2c12282491e76103479e434b869609347bf840d1f010d2e798840d1e65082e1058e5b1c96090c72b431588da10b216fc6cf22650af630a847884534c6c11442bb8a2203fc98c425184a21af416942a1873212f214fc6130b1d0a5e3288de2845b42443fe4145a642200c11682df0289097611393208473185403942378cce1aea118c61514d9086618f83568417082c7c282491e81082e12682451e6d07061af90ce831b18542164179985643dc61f4153814e0832074c5390a4d02862c3885481330a740a9827a80130024713817901d2063470780991c2229bc57b4099814238940048e270bce38540bc818d1c1e08740e087ab0dc602620c6c0e9014238940048e270bce38540bc80cf1c3e029c060803b221a38440268283043607043d586e3101e063470c8e0b02fa42f47fb805b1c3a04a42188006838303a40508e250012389c2f38e1502f2033c70f80c1089a08641e183c526ee204c9cb40e9814238940048e270bce38540bc80cf1c3e030419d80e90b2616cc7088283043607043ac875f21a21eb410581b90376383c01d802704330d9c1b78e1b1c3a0f2422f41c18012389c2f38e15014238942d98e11043605e404cc0cf1c3e06347058e210a7a02620cfc03b230505e60048e270bce385422680a11c4a0cec0bc80b704fe0a9415082a71c22384c70c821b0382067c2c9820b21a21d64407419f8012389c1538e1902fe0a8470980650bce38540508e25054a384410d804d04fe03040cf8e1f101e1d543f2843305b64e5a004c0a11c4a0cec07480090b26165470882151c26067c70f80c3086a0864707803b038e443401380a706ba0d9c1b781d31c3638741e292d68433028471280090b2a38442c98219014e29bc1074219814238940048593033e387c21a80c30b2a384410a8e13051a0cec0bc81d3078a0f4c70d8e210a7a118c53887ab088a1b8c8e98e15043a4e8a0e9c05920f628820cfc0cf275d00260508e25001202a421f84451c3e38740cf8e1503a60eec37f8de51c36109c87084ef12160f2460141d3801210fc70f844b1c4614e42a28cd4833f00242228e1d00ce112c7118181087e387c29c80c3085e02a4143819f1596220c1dd84611bca43820cfc2ab015202d40508e25043608747088e0f04620eec45b40098142389419d80e90012067c70a821b043a3844707803b038e009c1b383732495067e00480a11c4a0cec0bc80cd1ade474c14c8e111a6a273a004c0a11c4a0cec0bc80091c22067c70a80cd23a5067e0048e1103a6067c7118dd71c3205fc1a182191c3e10d411b4219819e0f5c02e8129043108de70f888511060af20cfc0a11c4a0cec1f3819f1bae38620cfc43b0d82203c314878d0ea900260508e2506760f9c0048e230302067c70c82391c2a030411b880e84730024711819f1c321b040c0843b0142389419d83e702f203348f08e13222e41bc39f80c30f62387c1eb91c108f9067e21d80a11c4a0cec0bc8d771c2a052614c8d6e801309740508e2506760f9c0cf8e15018208dc407818d1c32382c00484351c3e38841eb8148846f01340508e25067603a43ac875521a2368c10591a71c3a06e4707836f0076009a0cfc0a11c4a0cec0bc8d6f0532386416d8e17046e382a0c6c0e9101e386470b81370575026604c817d050601340508e2501820cec1e683e91c4605249bb818d086a10c47138e1d1a42299c70c90cd0f550636141804d22f902660be8283009a03040508e25013238841e6812f000e4e4a050c18d1c3e08e470580a11c4e0f642d292151fee00941a58e1d1fde388c70888d31c41028630c82391c160a5c70880a100ca018c7098e0d05b6369470c40a187b208e470580a11c46052471040a1831a387c06184350472382c025819f1c2a290c0be8619052e384429c846107fe02848368e1c8143067c70a818d1c3e08e470580a11c410a5e0c68e1f0b5622b4108419f9ae6386c066818d1c3e0f6402c93750032388429e83c7043243542a28296831b16e40c68e2704720f84067937500b2006486a819e852f2a446b38e108473385c11bc0e902f221aa118ce150182) (ReplayFast.packedGroup 6 0xfa42748a090a0a281468f93871406171c50644e98a0e144c5dd8d1f270e2ebc2e38bd687d313848fa83e90a0e285a270ca150a0e2f6a1f4cbdb07ab22848ea436586ca0504359887b2056152a1b2c141063a0c646f98561171a03d461e905084df21ec1bc8df301ea123c33c9219247a4c941e8836709922cb42e782d50b722fcc3b387dd20862faa0a0c1410e7508b61ea8852828300a41908319063a145c29690eb02822f6408b8b8d0d6608b45a98a0712f604fc28380fb04de2f4426e82d520a22eb43b0876922aa1f1c3948bb909f6102c0b4426f81f61acc90c923d025e152c73f80cf07c24ee2116ca1306ca2d7a0a0c12906322e3428b802906420c7427481411dbe08b44f68b5516f22d4c79a867309061d847f987c70e8a13dc36185ef16b908b6298822d04dd0d9607f83e8845b19f4195822d178a230c4608a8309c2141c09f87c104d62014245848903ce077436a422d865603fc116426f84c6282450384830a0619cc84987d7107a1de43bb932104de13da0a0c5170d6613a4296833721d614c488f8b5f02820d945ed8bc5065603fc84f43658a0e04fc78a8849090613e407f83648283098c5048f15028206c447c826584ca1cc2274ca1716c62f745e98b9b07d3120c281813f09f20d966f687ca84df17d4508426b8efa0bf212cc32106323c12014c6b30052152a050c0490141069e5ee8bd31736266a0c4c2631a8500a60d3831906420fa487582590a620c7419b8f1f1e3204a418e86b30482273c09b8d0502723b6401480370312390c45a8d7484b31acc2a3836504b213a47324265a1e609da131c3250656285a12cc365034e04a4298826304d6096482d827704c909ae0d3836502521cc48798277026e0c84359826f1c61096629881a706ca098c094825904cb05ec0ad81af018204dc718826b1dd109663a580f506ca14b40d381290a620c84359818304ca09bc09e8319063a090445a81af0182396412c8e55102a45cc7374265830603d409e81290a6213a445a81af0182396412c82651caa06f472444e986421acc137cd8122aa44ea131c1290b4609dc879905b0e6213a409c800904c609bc75481bd1d3913a627485a30306036c0258129027219a406081ae8cd3018c09e8321116a44941378d9b1d8e3a748c28ec089d304e4004826b1d5d0d9627481a7025214c4120836502ba05ec70a8d750e6200ac87982770b4704e409b8e8486cb04a41b2812906420904091815d02f635d4014802b02363aca274c1a706420c646f981330d66151c6f9811d02723c6443d8df30272366c7328df3027204a429883659dd609dc102d0f30e6238520d3c205034d0ade2d18886840b21ec35982010a95069e39d84c506320c7419b873b0a5a14ac0d386b30a960c6419090eb022e0c7445a8069224a098c137826b019602dc13f82b7054a0d9474a8ebb1d0a3b4474e8ec71d52012c0de820486cb056c76c8f271e263ca40958b1c856f0adc0ad8dea856f3a5475d8e9d1d523abc7528217056d069e18c83210e7614ac28b86b30d5a1adc18e84e912aa09042a581a7091e12dc7128df301ea044c16a87610ed63fcc4128ddb2486285433c921912921f7a0d3c669034e0d9490c8855819e4e62334ca09140e21544cd44e99492151c29584e9147e123c25b8e251be603d408982d501ca1dac41286690cc225243fa8fed14c925262d18d568cd319a433c868314c9216e247902d096d13a6946899a86cb291c4ab899b1479069e335868310361d8c16981a716f225244f941a78cd61a0c412878b10361de43b1832705aa2f84558915d05f61a4c07e83650282069c28f84e9050e06f442d84f1249e17ac3cb499b90ee47424abc95701f64d4a4abc99b01fe255a03dc0bb00f5289e5138a29099628625f0cdab18b525ce93e8be092934bac4b989f301fa25224b9c0ff01f625ca782cb8101fe27f2116c22d05a9290e1928a4324852df65be8f3513f13c0e67d860319e13bd6921883d107e1d8c3b882d3165246ac83c82d520fe030410b8ee785063b8e883871a987b2fac5d9c60317e50a3e5d9832918790a2e147828b1eb53b861948be29dbf0c741764e8b83b6498a558c327156139de84493029cd34b4c52a4e5b81de055272bc32b0ff9392e083810f004d38560bd8e14910f199c44342538c0e094a691c5c91a4538de18f8e36982f1a7c60b42218ad608820ffc56b03fd38e634b92a29b7714446dd4e2d81a2110a715c0cd206934be0688d2e96ef01a45bb41278266049a713c15b2279004e00f80129c4b123c991418f831e434a711cb4101c61ab491f806b00462d140bb829923bd366e0658d9a89e31a742784e218d2e4aa2320c6970c8121063018840986f180c61b4e1f8d36497a70ec1cf1fcd305e3568c169b8b182c7ff40138026371261ac5031869386e28892f29c3342540a84e17808a426a70ac0bb26ad107609c901286d3152c3588424869b010c1b4841d075d0d1e1a3834c96d304bc5b44e138222042466e4e118c2211b41cd84249c1f0f841ef91c485470a8c1094e0d8a160e142668e769c171dc41714de38c2a466a6bbd1dd105535be33a908c9acf14647e74d63874212ea16fc6cf063e40fc16f4d4f89063a2c27c891581ea245269ac5611be1340e30a8dbe8a8711e42a14d01a3120de4971881b21462062665ccc9027e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fc08080f9034e283c42b90750cea1f2c4e287f1040e156c2ac8b7e834f126428c81a6828b27b40a28f3510e647422f7c4990eee30d40d345ed8fea19e443d85ed13220f4459645ed8cf217ba180d10f10ca422a0b4c31d013e05a41808bf689ef1ba465a430189ee00a404f81690602090482482d50ec244c42f6813f198d17b662d81a519c513de04f8169060203fc9058caa856f37cc6494169860200a4190831d0d661ae427b85ed056e05a437480f501fe37cc648831d064200a418084f70bda1acc15b86b9034a05a633d868d0b9e04fc28387250e120b543b087690f8e1ca40b4807117c6447c29b90750fee13ec24083e3179e4c9447e84c9205e10a215bc5ed060213dc1908319063a1ab435986c3056e1c2607a80ff1be62f3a15bc13f13360b543b0913105fa0c8c5e7911f0fea4c9415b85ab1cb637aa361c4f7060217b436186e9827e1b5616a87612262443a361c4f7060217b409f80290d6603d407f8df30d861fd42e78aa5064a260464546c3834a0c022f7c48f0e424c9426445ed8d6619ec34685cf060213dc283869b063229f45cc8a910c062e8227bc31d17b200a418081a519650c061908a45064200a45268321013e2984359831d0642284c3fa85cf13aa0c8418c89fd064a0c8452a832103d20b4c40287611fe63974665409f89ee0c0404f85ed09ae46dc2e6831d1519174633791d489ef027c2e8824109ed0c062e8809f04820c0427bc2d50ed620943618fec860317b404f802906420c745ea830125da2ed45e7809f0ba200a418e832117aa347c16a87690e521d843e3869d20a20c8418e866f1d1a13dc5068bd7177e04fc0b48537081613ea27bc60917850c06014831d06422f542f685d1013e0c04274c85117690c069768bc505aa1da43dd876122621f1c34e905109ee281c09f866f06023a34274853709f517b6014831d17c6027c2e882d50ec244c40148321149a443c09f8cb28ba30c640148b930632174404f8321005227dc2f685ef099a2e022f7c32106324bac0d289f28bdb174418c8321005227dc04f831d25da2d4a2e8c31d06322d7c2478319064200a44fb809f034a27d434d927109ae27bc68f885113e227e43048b028b470ca45b7456d83aa09ca27bc4cd23a110f685a843c89d317b45e6436d8ba247321accca50c0a313212ccf491f2a085c7b3409f81ea37cc04f825884d7155c237414581ea27b407f8df316a5027e014831d0642027c07a81451be6282c5e7414580520c74190809f17aa1a74337814501fe28242418e3b1cf2373434181db0ada153440d8a0d0f6a408414f4145863a027c9058bce813f19bc192809f1fda234440d8819104a41fc3bc876d0f161c6c7f482e3068a1b8c14480c106b238ea04fc0f500520c8418e82411be619bc192809f0ef20bf40bd80d71fd21d8c33e813102b6253c0a282e50dde1dc441287870d020d14060828104d60ae43ac87570eb61c3487f8733120a389c0d78415020600c4169426b843a0b4a0a2c0f5023e0506176813a813f0c94337876f0f0a206c8b482e305ca0d1483f80c11dcd00a61908319048214c401481410b462e342f783250dd203d46f984f70cde09ac36a87630ef20b4c7f482fd037a035c0bd815b06da290c2918a33013e129424d8811028a17ac3ca436d864a1b543bc82fd01ae1d8c169803106da1acc09885470206145c38488f90e2641fa1b6c3250daa1d8c16987791fd219bc35984a5090620443ca85eb0a8e145c8d590ef018208741b6426b8d6603d46f984f7064a13a45248a3f094a120c665887104d513a607a8df3064a13a407f876f0f0a206c8b48aac89ef03d46f986b309ee32bc07f8a6489ef255c09483250a62151c28b9243235623e441e80c102fa41fc3bc90f305fa1cc427b81ae8dd305042f783250052168c19086e905aa1d843b18ff30eda44c43c28fe905fa48e461592b724862ca48ae843b051a04bc58f46e9828217bc01482410d851b56359883d10e246f2361c325226a0b543b0876b0ec61db489888250f0a4f5c17e9169068a0a0c0bd80db025e030477191388cd314ac2a345f58ec2151c7f986e88b47168c0a083210bde17d44eb8ab5027e443c3bd908105aa3cd407a8df3155917d65318325243213a43b7908b199204fc88788050ef607a484082d51e6a03d46f98c9f0b9e328a274c7630ef20b5417e80f5027e37cc27445ef8b460c645d445a38d6621c40a082411de913de09f80ff190d13a607f8c8889c34a344ce80fb147d0fa65d0860516e90d960118019023509be301929e82830c7418c81410d660c841378df301ea09041f4836505aa1d843b59131104a138427484f7142913a616a876b104a1d843e39167142e2f7409f85470a2e13e431c91d489c32d8c8b38aea86cb0c7418c8321028209bc12084e115d637cc07a83e9171a41441b28b590b8e18244e88b4e89c30c7418c8321028237cc07a826f07d20b543b0913109c213a427bcbdb17f604fc55d82fc89d305046f980f5063a0c64190826f07d22e34828836509d2347c5f585c90c122a02274c4e90b9217345d844e9a6da2a1a1b2c33b0b720d940a0887b1be61ae44288d530b160e5c72584e689c30c645c68321063a285482884e1141a214450185cd138913862e386091406347c5024365863a0c840a0826f1be603d41b283e989c2) (ReplayFast.packedGroup 6 0x1b5e3028f20836f142428c8d4e836303ec8ea4097836e025c0d846c18c36210235ec613266517be1928c971fd116d60b8910502dd16ce34d8f7c8b5f0c84046861504f915661908613257513de3048e0c88b718242a79052888b011c3e44427828a3f42147cb6b08aa2dd2129c1db1025092697082d4848717541cf868d0d62407a105c6a50f79075e332869f11be4a220e8c6670fbe12d470b41cf807201620c4c86902ca056c71a4155860637520a9c1651ccd017e715913b0bda1cec14e80af09de017c38c8303041609cc0aa815300723ad47d584bd214a3eea0aac5ed0e7602bc277805f0e320c0c2d98e2b22760a74139801700b2033c83584270ab1017e2da85b30e7602bc2f684ef027204dc89d81cf002e00540278dd702aa120432f8e2b053a083413980b1016a12f425f906b23d22e344f5816f22d6017c176868d24321ac41248717146a10940eb8243031207444308a95176a39dc14786a70b460ac40f2875304a5017e0b78ffb00be479c23e430386060dd648f8c2d069717345624303987e4be45694263888a0dd2122ccdf255632420aac1cf002a005c2f6815504c60a7412242638b6a1ae435986ad0d1a16bc168918705d90916835913b02aa073c00b8dd7002a04e400785af02ee083405882d102a20c420e8c3cd079639c439f8f9c82ab073c00b8dd7002a44ec09c873b015e17b427786b50d6e192c0bb829d04f60c3483581551316098c683862d1afe362c6c383cb138d073e0e7802102a5073e057813900b2033c2f680cd0172029405380a3227604dc39d802703a2073c12282730b6613bc835842708b616bc35b83030695116e36b800e869705bc1318d070f7e18b46c342639a5234cc0048d31261e3492122c1cf04e6074425e85b309de120425f906b0a8a083c3818245242e3872122c4270a8a09cc094833f00be0ba4121824903ae09140c48e9710c239040b28e770ae63932124c27318ba22d413189e0848b0f9c6c78759084e09cc0eb880f009606244308293048a0d2c7f287e50de609221f3c435087610e47ee42459aaa42e484c418984e6289c31681890696391a121c54504e6116c10581d795ae3f2c82b405f84e645ac213854509ee017c0eb820b0bdd075e0eb88b510c20cac3608b7516162e2c8068ba280bf151402f81d7116a3a5c4308e4106560f2c2538b6483af39a451e89e914ba27fc0eb8a4e80bf363c213854500be3b4c22d8fdb1fc639f40b280d50e15083e0b7807313d502be2f6873b007a0f4c1b380af00b2016c05481390fee0f0a057c3d31c56090c0578367007a17b439d83c10f821fdc02b80a5112502be1e9803d06ce17b439d83c3015e02d405480570266083c6f9875484870f4c01e83670bda1cec7158805102a085459683c320463fdc45880af016a02cc107802103a21d5470c848f212a132490b86790e3e1af412183a302f20f9c7df8fa11f8248943608ba4848708ac5b88d811aa6090c5988c4519b6091412a814519a61704147424384563f3494a8ad70f1a217c1218e44902b20141e98e2b007a17b439d939b0f830d9c3e085b50b664d6424787f7020e20548538027181201b4034833b04e6082c912889a902b1b5c993480587a637f23fbcdf30f811f56014827c8f830ec41d6861123991cee01d81c70e76054a3becb4b05622fe23bdc31906191d6e1588b488eb3019403080671ca51d2624984ba8e7748a43a4873b24510e2e253803307151cee01d873a8e971334555474987a6071c01d81fd0ac2492a02fcef91dfa38cc76e8e871e02017c77d473b838e440218ac61506291ca652d8605145914765f5851d17ed118e21a84628e4300ec0fe42298452003a38dd227151e163a389c04103f91c265b584dd12f11ba679a8c9a8dab144407f87648d871754405462784aa33622f7c9e716122d2c8f78b488bdb0f640e9d0d50b5600940e980a7041d167e82289688ab701b491b445f814a02cc23e42638c5a117c0c4c18904c628022accfb31cce3e2c7d58f4d244a25da293cb2d208913de4d88c5d15fa2cd458685251635116e5808e7b277e2cd4528807518d1111e34b901a82a7054c02c42b78a26143c50d42af86e603fc4aa41fb866e069e9c88c5281a3034423e41698d62152a0a2cbb719fd0476287838525ce116a04fc9e3023a12e204dc193088e07ec5a0407ba71e196c6f84029813e0c8403d8a610052027c03d81450632069c5ca809b09ee03d415b409b996a04fc07f86d480f7051403d81a50a4e051403d83210d661ab435b831902d217b43fa85b91476275452c89fd064a120c34d86752116081c3b787730dde1dc43b1877910221f84422878705a60b5465b92391fd2156c2ac85571cba0d1407c9097055e1d243a786d90fb2026c313859e8a4f0c84522807b034f06940a2407b80520c8435986ad0d6e0c640b485ed146a05141208cb30d661ab435b85ed1726293409f807b191a443c3bd8aa50ee2422a03dc13f090603fc79a819b0ec21da43e391310e521eec6d384f918b636ec2588437080e00bc03d85270faa1bca0a2c029063a2f8c0a2831d17b1051604f8145063a2fda0a2c6b30d5a1adc18e8319064205a40a285ed179d051618e8321063205145af8a13027e3cd429b91ff0ec1051618e8319064205a40d38145027e284a0d3c5ef0ede120c34d899b0dda)) (q (ReplayFast.packedGroup 6 0x25ac4dc82270cf6123c6f98e2510f60c94177833702120e5c7c38dc903aa009a4a7cb8d22d62e644d9909519e239a44a78cba8aeb18e42ba49ef99d22ce45cc8b1f17d518e62e385cd056e0cec31c81d7158918e64d884dd0c721b3c2e382b7067616e442f804313de26cc54088c290bf2e344d883cd0796171c2e682b70b72217c54e8a7522ea27520ebc5610cf6123c712887b072e075a4d8c2b712df482c93848c38d9e37cc712854b0212230a42fcac50d8f158454046398b9a0adc2dc834b0ac22a045668a6522ae2a743378ceb09ae4dea2bac5cd14862a344758a7c8697171c1a543759c9637ca15bc3750ac20adc2ba8c1306ea158415b85b90aea4cb40ed8639176a2a5416987610ed61d8c3b688250f0a45a41948c408c730dd42b082b70b7215d418e85610c2616241bc932d03b618e45118e3b25561b3c2a583bf13623cbc9a146398a2203fc79a87690f7612c42418c1a8aeb16e499681db0b9a28a471d42b7856e304c15b85cd155513be5b3901712dd0ade27782b70a06306a15bc2b709de20e43e085b9176a1b1c62044ef89a218e215bc63909a220e41ba85610b720adc2ba92e509dd15d626887c10ec21dac89886a70aea1b3c2a5885f1363199430892611273108460b8a5c8aeb19f460889b115e201cc12e8574907330e43038af889df13bc8e686010d62184442f831f09a21f04353876b0efe0b5407a8171027a20e449c8af09073152c41c8d9c927319f46088073267615d215bc63906ea16e426882b703b61f0461c8af9166a288a15bc4d10f8247343008611056e24e451146398c72076c71d463986ea16e48e686110c0213bc1bc8d9f197e291c31c4b4f8a22143c5164b4d8ec21db483c4b358c0e1b5258fc22711d524d6337869924e63a3452a80f5208231b490f8934963b19bc38f4b0d85aa04ac5944b0b8c3a0aa2580c4dd09a2265a57ec1ed25fe1d7488a882f0ec2186428b811f0eda2d342cf4aeb99ba16da363c3290d8d2b5e1cb89bc95a31a7434c8adc95770c844944ab1872a4982552caab0b863282022c041008a05da54bca8d0b862fba547ca870b864632543ccf30c0a31c2540c3a324c1299634c8f110f812976367900e949f184c82f4a49a6a2458c6484a478a1e3162521ca430b9a30e45b5822715f1290e87c8a74947b41ac7084a3596e61b12519ca970a26272a4e4c50f139128a62688aaa944f170c67b458d8b1a196c25b4a1d943a1d2e3a58abc941f285c5074a1d8b8633542668ca09437170c66a8a591c36328250cc69915a1283e5078aaa942f285c2e18ca10a12335250bcabd0a122aaa50acfeb14e928466798607167d283e55e92f313a917062e08a950b8630ca2e0c5cd0b822b2a502ccfb0c0a31ea122c4d70489278e00a83a9140a16e46d786650676162432d86550c9e278a505c39f26fd282619d85b90b1201446e14a05867616e42c8858b0752370a293c5630a4d26a64d484cd132d280e1c789bc9403075413a49ff8c12438a4fecbe70b862a1a4fbcab70b8633324fac13b00724b0a4f9d323004d27c6014827a8ad30e9425c84b70726392a1d2c4910926392c1d284bc8acf15a42b349ef8cb6384c25c45678cb6159c72584b88e2709d4389827893db17342e38ac890bf134442f447f8cd6140428c847e93c7385c25d49e19ff2152a4ebc0f522d627468209220939f142c2848c48938f1a5c856499d8d2e1a6467649498606267248fc4951e1d215e4a4891f14390ade42b82b717f92676432881b0ec621ce4398c2c9307308c2858c0493030bc47dd497986624ef24bbc50309062a6c16a4829905230a2378c2d50a2e1bc43b0482989b6260a413c3210f9302340b9471f89aa1c7a0bac175187d0a2628c91b282eb0c0c0ba8b6b18820cac432881b0ef225dc17e417586060a2418f8b6b105231041958865103a209c8fa8901027a03d457c8175011a306c3e485b3180d20a618f8c310656209c48a91f485130be46168865103620643b187790eda2dac33782fd05f60b94171813d051225e440690ef08762ed43759161018220a24bcc66f23aa123407a844915f9253e09f8507129d25de511813f18350866367821892d303fc8ea4807900e4f5a4a7c82b2262200a16fcf2305be479a363c6730f2a1b1c3b7883d0a2e0b8c17286c50406047c30c859e90cb19bc34045a390ca30b217cc5a305f22d3a2d1c3250b4508f60ea823c8e934a143a4466d8a9e19b468049498a0e144c5ff491f8a0a2862439d1bb15291f263e488731805237e46f891f0806100472f491f9f46103473048df9cc63ebc2038fa491874a1c7f888c193d644da45ac2d5116303d48204805864220121b1c36304e9228606680568b6b06440b8404399fa36f408684bd0a96151c021842113c616d244dc5e106063802439c609180d21a63018c3890cb182c57c48619a06088242fc5030a1e2ffa42bc5110a1e2862429d2870a9121061a282230556457a31ccedb0c7236c227bc50f070a13dc31b8639227e484240ac1e90a9e4c4494b457596162db22b7c5750ade4a8227ec321011a29040ba83e309f9203e91d8988900b1854046827a8fef3f647ea84f31e491f263048c2c8f831a5c6204387982a0e1c61747bd8c2210b23c6c69b20151d661c984b68eab0c24875475381ea475239fc6cf063e0d6a38fc0fd1d19) (ReplayFast.packedGroup 6 0x1c7c26a8a830e3e136c26e83210cde01d453f8a850eea21441c748c3847a1dd41c7c6e10d02269c43d838f17d9204e11a88c28bdf0b4c03a85ef0dd64e5440945ef94e617bc53d4a1795864e5459b485f90be32624e0cc9923762aa23a6cf3513311c7e38f807512fe256c337867f10321db440d876313820ca4375c66f05a61bac10b93d68e3f1c7c4b780750cde19fc40c876d10361d8c95e874c8e3f25bc337871f179d283e368919a941709ec964827c939f46948c08176918f04440848dc289db471460482308743273c64540358cde19fc40d87e7239e410c3fc860310321db43bc87630d3236c497f84ed00690e3e46388191fe6206c3fc83bd071e0e845f393912759282609e844889ef01d46588cb909ee315a4b2c5070a0a28c2157c2af06e626623a6ccad161a266238fc71f12fd1b963038ae88dc318145e144ed8c063fb440c86990cde12746d844eb97924bfc5714035806a3b5c2a886990cde0b540f08dcd05ce0d8406c86e10dba1d3437284eb09da25946d4910f051a45c22fec6030bf927f662585b31905264e30289928bfb4ac42a8923503b60de42fe49f78aae4c420ecc493046a07624e4ca5514da279a293c5610a4d18d633e817489ef133427b4463818a118a226c635089903a621980e8936326a46f0475583221d524d4c5631561260e2488bc092f31ab401b803902ed253e1418b9e928710c496b49358d3e4a223ebc6970fad14a63018e208a47142429440078096001a0c3c1870a4519063058640889b1a8422640e9830203a2497c69d2035230e9d993bc8bfb20142fe8a4090270c9456e44b580da006c05580ad263d011e00c808b008e262a1d9c04707650dae330836b096a3cba122c67d0489097603a914304b912762a890ed093a1d123decc9b261629523d7c075158118e66ce80e3226d13f616f84efa12a0bc21ccc37909f9094e67489351935075e6548b8317a647ac58d40759352075c1de81d7073201d450584ef0c721a6433781d70b7228743d78e3b04a62a3a3d7ca17143a36c2277c67d09de4d540eb45c38d621acc13a458d8a06291a277c1d7073201d41de858d212a19bc2e18aa509de2a5a2e1c5b908da0e6c40986110f7a023460c8a0889df13bc1948cbf0b862a3c2ddc50f1056407480d8ff3043a28d22c6c39900ea32fc84a81d70d9e137c2a58451077a2a942e18a8f0a1e414473c879901ea129c038c7a11b3a01c420b44ef944e2b5212ecca5195a2c5c12e8b808733230c1cc87af03ae0ef46f984ef0b1a03d426d92708733075c3d788c3073219f43ba8df3077a03d465f906920a2141416a87611fe61db449785bb1292250c08f8b291991252628b92431991250e42d8544925f479c28b8cc919824cac65e48c383ae21443d7488192663b5c49347af83ae0ef43d742cb84ce0b2a3d7caa5163a230a2e1ca9d0b8631c231ccacd0b8633ca1ccc601244211b41cc851c8b1b34744d94169962e47ac5c0407582d21ebc4a781d700ea18e41cc8369a0d60da20b4c1d70f5e32fc03a81690732260c300851da0d610920b4c67d00ea253c0eb87af0fd616e40b4851d197e19bc91089b10f2a2b143b78785103616320b4c16911011ebe4a487af154a14444e448c3936e170c4ad47af9292253c0eb867d25f62a944e48f350ed61ebc51e8a8e8f5f32fc35345c198b21814660458d99e20ca48b444df8d9e455217cc359099a33643028c6480eb0be40eb8075073616e493085651026184449785c105f2075c03a846d12f101d631c80748827104c51c850f1455104e28885131895103e5a788c280eb0be403a892f11ca32fc0eb839f0b7238142c680f5128501d60eb892f13ee11444728cbf0d4e1dac3cc87a110561db4298866f078a39e482882d305ce0dcc03a8a3b145a296c253840f07ca291203acf3501ee2c5c47a8c4d09be077c8ba80750f5e461420949f7997e239473c933f197e239473c86a70ed63cd458b93950e95260e4c1905093c71a5c50c492f83ae0be44a785b90c2622042368cbf077a2a3c552892f139327542e18a5885f3075c17c83cf10f50be617c81d7129e11b491089c90b922aac49789d49393326c4978a549363172456689d5153a1544289915b1605253e0eb89a9077a21444a749a983ae19f49aa498381ea0a824bcd2a7129f286c5074949877a075a461cc4d0a2628ea414c6971051217e3048c4a90531a643dc8f3514bd1c265768b5a8d8f120c78e45bb93fa16ec2e48a888b83278c0fb4575a66a26a2277cab913ed0dd618b8978869728cc28889c885f31a5c34c92b91339075e0eb85c0856f048c29341d78b72075c17c8561265a0adc6a986131b5e139c19d837485f30d2c11ec67d1291075e277834b0cfa217c4a482b70cce0cec33d848f03ae425419b82f905de372411e8a431f0d13be42f85b9056e0d2c33e89490d8e0cec27781d7118513be1a585b9056e1c2442f867d12921b1c4c18073212a25bc4148df301ea0b543b0876b22622094277825d0ae9217e1a585b9056e19f44a486c710ae1c2615b834b0f8220e444a457595de1414579434b856e0cec2dc85cd0b8e0d2c4d884dd158a184c6a98daf06ea256a11bc615046d0d2e2ba82b70676075c1a546398c724bdc51646398a26141c62c45758c72171c15b86670cfa0cec2ba84dd129e217c84a870912fe))) (q (q (ReplayFast.packedGroup 6 0x21bc5318751256e2ca430f836081ef28ec3378681104a1e2c40c876d1fe6206c3b188f5195a1d4495b8b290c3e03dc1b0c61d24050b368e8920f01ea0e620afc2cd04a619bc0de80750d02206c3b1869906c2057c56089bb24a5057e337868110361de43ba8b811476057c88742cd859a0d86129866f00ea1a0440d876306c23cd492a43618cde1a0424c881b0d3240943de866f0d02206434c849c859b094c01881bd00ea1a640088129059a494c1b08ac10cde01d4340881b0ec60e3e0b382d4859b00a424784b9264621ec25a839327220b3206fc779064a443c0bd87790cde443c2f582e501be120c46443618cde1a04412878b10321db47f9881b0ec6217451f82d50ea24adc9848b28806b148c01a8b8f23d62caa01ac66f00ea128c01a42f983022c2a0dec03100ea06f417c8361270e1b9434c866f0d02206c3b188b9119e2f3a1b0c66f0eea1a0440d876311724bfc3a642f9837a004484a8075179e19bc3728699204a140c5ec41bd806201d40de938704a619bc340881b0ec6252a129c03100ea07c633788b123a906f603a81f10cde1a0440d87630eea1d348768bcf037a128c254927083e300c40088075212a07c4046866f179e2fac8bc90ed047a0de418a41f18062004484a80750cde04a40f8825309463a3a129c66f00ea1a0440d87f90022425401885fd04a507c6337868110321db4173881b0ec605645e48bc723aa0b4c1b0838e837b1a643378681204a206c30187630e9906c62ab861b08dd00c633780750d02206c3b186990062230c2078ac10c0a257a018c66f037a01d434088250f1620647f980310a6200440948159212a07c44b38c7b256e490c3a8861f0c3a239c47481b083e3056433780750d0220943c588191fe614c434c8359158211a495b92430ea2187c30e818111ea23cc4ae41b1818206c20dec8c300ea330c275414381ea19bc03a91d4825b2c448f5812c8063050c018869900ea230c97882f91581050e008909500621a6433780750d02206c40c8763028606f4268896718020ef416a8c61093627da0dec66f00ea1a0440e8c470c0a16cc63f414380ea004401890950cde1a0440d8699099a18f41ac8794806300c40a186990cde01d44b792f111d636d493989670c0e276a0a1c011212a00c403981590dc23fb440d87630d3204a403a81f10ad606f416a81431fda206c3bc860715fe2b64192910f0bd623442419192837b1a6430289671582142c0de8b7a83e301d448e8971074100c6018866f12de4bc44a6403180ea004484a80310aba259c5fa81db0c261a64337867d0c7a2eac6da81f1244631622aec0750d320d640a1c63d158100c6008909500521b847f688250f16206c3bc876300ea0e844b3897117ea0b540ed803101f2050c30092ee8287180c47088e302b23fb440d877710321a643378c5509061d142ae855f0bd21b646d3872302f6050a4b8c9670d3219bc291803518bd259e34c896687431a649a28ac1006a0e82370c6e1269a1a64337807512e11b8600890950d3219bc03a867f103625cc37087950a46143c5de49738d322f1c5dc86050a1640924b8c6e11b6925b63098665141d128e34c8603094643b2475c07515fe40922f5c66f11d617ac53849678c0a143c560495f86b23cd4516495d818227ea4a9c67d0bbd253634c8db10c0a0d649398a2c8e6f44ec6b9827c8dd7177c6a941f18bd20bb47d841bd97ea19bc340881b0ec60b5401888190eda1de458f8325221e23ac37582e501b606f40f887370205128e2519024859b043418c8c81059a392a4a5ca131e6a2f3a1d2c8671b060e949c748cfa6164e544e248b993b23cd4571474d941a3cd45e445778d3215442bb871f998a1d12275c66f0d321b8481242cd859a08d48318e2f0c61129630891cb26250e3e337867f10361fe43b186990c0617f429184ea836306044fd4011802206c44dc41e18cde1a6481240118362230c008866f0d321c7c03a81e10d02206c40c87631fe626641c786071582129416a438f92be25b495b861b077a259a0f0c1b1118600444ae860712f619bc34c807512fa140c81241b18e3e01d4337868110361d8c467412d80e62dea008c38f0e3e01d409688c30cde1a0440d876317ea0b540ed801112a2184c3a6867d129625341b6849b253a254a008c66f0d02206c3b182d517ea00c440c876d05ce1fe434c86030aa23b5c87681e106c24c2c560881101ee141c008412d871e1c7c03a88c303621354337868110321db440d876323aa45340968b29147d06c626a866f0362281a1c7c0750e3e0e3c4b989710cde1a0440d876305aa22d440e8699117212944c98ac0917326341ac85b313290d86018868110361fe434c85511dae43b40f0881101b20d8445c890492e319bc03a8681104a1e2c40c876d10361de43b187e7103a0c8416982d5116a076c07a92d1097212f41bc90431366184c1d492ef03b225c44ba84938c0a16ca0ecc4930cbe076411a8203257e1dea4b9c71f071e230c34c84d50cde01d434088190eda206c3b182d5116a04b41ac8b2908d22b02467c13105a9230e03a87758cde13a654f8680871f25fc337871f00ea13541c784e916a62f4c8ea8681065604b446744e98e3e1374274866f00ea269c5f5438f8e3e13545e7838f0e3e136c26e84e9064219bc03a88c30cde2f7c4b99280871f) (ReplayFast.packedGroup 6 0x81c651440f81fe228c714867e83c3230c20780750e5232941ac81e08e5319bc03a88b50d02206c3b18f350e5122d6461840f116a01d445c48b5916a296a45cc66f12d122d603a81e0916303fc54d8f3491332c5c79a89e6912f2aac79a89d4912719bc84e939490bf449c9ca445f88be31ea42ecf431ebe085c7c74849954216cc55a482983c62fd23fccb3109ae2be2258c4cd09610b2e1658ad28f7b119c216439387262b323adc06d00d2028c05689168db31b648c046e18106152a0a3c741028e09e2165c75b17ed010602082ca8bf31b842fc47b791ca18f43db47238e462b123dccc710c1233923dbcb8d0f5d1d461e885e08e9b0afc4f0445b870a116a391c6091539183653a860d15391b86280850b153100d601a85070a222a8a36cd33d00a91b1667c860319dd14ee241878c870f14ec1c344a9895231e231dd20f189918de31b92da8c6b18d42888507161d18d64ee850313bd17a67c48cb30a063242187cee10bd106566138c53032a0c3a19ec30d067a0c340c890628947128c5a4445f86560ca45a8442b8d7210b4215845f019e351a2fec0b5259917be24a925c8bd732b49478ca48bd32e5c1928be48b1b19cc3628e0b107d15be34b890e8abb38f413a44278bae05e4213453b8a76157464e455f9fbe0ca4424455d86fe0e0c637453b87020e0c62744f789ee26fa27fc6cb0d1d13de2e389b289d715fc81e838518e112d663284cd189912c626a89ae89530e14655449b893625aa251c60b19dd126e30589b288df3544139437d8d56003c993837c882b350437c4399965a0f0c1cc84c88827108422f8c76880b26cc1c18998874b325448f8026874328949808ebc873302cc44943938c062b121aac35518710df621683f881a310fc0684361819e01721aad29318810be698d91490a89097622a8c7884a702d4896424586b60d548eb82991ad506fe1e8887a837b4aac1228c1282d316343db4035939a140c4e540318b5e201414a8d50802300440b48031006a01d433791d501ea1a0440d876305a6076c8f88897194900d60188075002219bc8ea80f50d0220746f986a5113227f2008c03100ea2fd401a81e30cde475400888c313a603fc5544035806201d4337803523aa03d400889e501fe06fa008c031006a05a4337801100ea094c0de86811036206441287630ef21db43c585ef0cde01d434088250f1620643b68ff310361ddc8ea80f517ea076c8f88129063605c465f813d15824ea43cf83330906369c95b8b290ea213fc07c8067050e480a0decae70cde01d4340881b0ec606f2129c075006a239465f8ac0837b4e5454541698cde05a403a868110361d8c01a803123aa03d40de825300ea19bc8ea80f50d02206c3b1848d13ca3cd40df41bd837a01d4337868110361d8c40e8a1700ea12341108b07164624742d9425394a63cd46f98c98837f37cc58a41bd8cde01d4340881b0ec61de440c876d104a1e2c2f7416980622fa4018803515ce057e03a848c81ef01b40349086806b03dc01a80310cde004403a815f074a4a648ea415f806200d433780750d02475440d87631186057c07f89c082bf294c33780750d02206c3b191bb13a503de33780750d02206c3b180350062230c20980f71e6a0d6433780750d02206c3b18829158104b689d827c81ef00c401a8a5a81bf18fc25840358cde01d4340881b0ec622d401a866f00ea1a0400880df006214c4412878b10323fcc0ac8129126224cc67d92b724861d44660843b01820a1c29089fa81bf037c3098031006a19bc03a8681103620943c58779064219f45fa81db25de25b45d040df8022425401880f71896037c63184cd18d615bc20a84f681bf00c407b8011212a037c62540f780224254018866f00ea1a0440d87e7103a03dc6678c8f0c120e14287863a81ef004401a803101ee425442f86091246249426686a10c0219bc03a8681104a1e2c40d87770ef21d8c1908bf505aa03e408081db25de13dc24184151b9a0df420281bf0dba369c87286da81ef142c00890950cde01d407b84cd0f72409207bc50b2739037e6318c6b1c3e13da01acbf3006300440de803500624e1c06f812900ea03da06fc0df0062004401a938702be06f40948531025a19bc03a8681104a1e2c40c876d1fe6206c3b1869902d2140c81286070f3e227c3a892b71652187c825930705a905a63378681104a1e2c40c8ff3164a242466489070ea24adc921861f05660be2096c0750cde1a04412878b10321db47f988f5162e32b46428bf50ea24adc921861b2096148483c82b323b5037e0188011006a4e1c0af81bd025205a403981590cde01d434088190eda206c096860727422b7c26680de82d301cc33780750d02206c3bc8168806b057c01a916b0cde01d4340881b0d322b043ba89c90f7a14440ebc48d162d04b633780750d02206c3bc869902d2148c5c991eb166100d60eb8699037a057c8b5807500622b0409685030022425401a866f0d0220647f989490a8a11b431a917909a227ba0ebc69902be45ac03a8031158204b42818221197504b6008815f006242543378c9b0442097201ac69922d601d4560866f0d02206c3bc8073006a01cc33780750d02206c3bc812d0a76075a0afc075002204a40de815f00624e1c12980f781ee19bc34088250f1620643b68ff310361d8c16a8f3501f2)) (q (ReplayFast.packedGroup 6 0x24e2018c67d00fa1b3c01881630cce105c430804305e207620dec32b0aed01f601881630ad601cc8b5807d10ca0de440d87e7208615fc536826f03d20d2c56e407d806212f407a85d08063105c0ff861502c6023489b807d0caa191c0188da5068e457a018c07d0c9e191c32a865b02c6105c0ff9041011a44dc071806b0c2a075c18f867d0ad60d3c11582bf0692201401882350296123420a81bd0112119c27643498b92385a03ec163082e07fc04691372082185433e856b00fa369443c915f100a0d241a385c91baa1d444c5407d82c6105c0ff9041011a44dc071806b0c2a075c18f867d0ad601f40a5848d082a0224291822b057e06f43de8467071a204c276448d811a1854820913701c6123420ad2c112c2262a03ec163082e07fc0468615208244dc071806b0482075c1ff831f0682056433e856b093a04a4291822b057e02642f793390bb2399c7d0817f0176105403e45efa34603b48dc82308a47023489b90410c2a0c7c6b6852306a2404408584c903264282246d041091a383c2f0434f8c2a0d3c291d15f0b5e07246c8449d9a4e046400b8a0a891b04e47dd41ff83ae15ac8b5816300e62e34337848d0a45042e32692788113042c04441d782c63c8c367841703ae023430a913723ce064c8c783f322820afc04141d7882e15ac0ff87eb08da08f426881d683ff058c342881b103207fc5c68a6d0ad645ac3378adf162e2d0c24e88ee882f105c0b445c9804a49ea2bbc2d5122a0bf21a5d16710321db440d87790cd60cac1a5866d100e0bea25bc701138605c2245c19310a50fa60fc816882c7004403a8162869715441a5868082c7058c5fa81e915a909be2468b4682c717bc2bb83e90c2a058c245866704ae1724137448b8bde180c8b3881b0aa21d8c3358695112d058e245866b0bde43b41bc857722ce0fa4301881b0ef21d8c34b929f2616058c2e4831d0d9e400425b41639702200c0b182d4891717bc301848a8bdf459c40d876323762b322bbc56b22d624042f7916710361d8c3f388190cd615dc44c45ef9202459c40d8763237629ca2e4c5c90a02141c52645c99966143452243e98ad615e42e483e9153915e62a6841783b62fd21f4c579082e144c304854d03b6111c1f444178af2144c304854d03b6105a2bcd2f50a9a076c2bc45c1834a33422a6c1690021124633185ee852f12443ac4243852e090a285c503164113f634d8d6089d30d7c4a143f587fe0fd215bc561056d136e0bb80e3183d12d625e8aaa89671344207449383c62ce20b4c07502d10d2e876881b10320de48514169869605a42498b8515a9124e3048c7a869705a40808cf082d304041a59221096a12cc0b48492896b4884668816918d912ce6918abc88d30ef4672434b869613f48b3881b0d2e12cc25a8469092512d66918aaa896704049108c6d253e143c64d44698a1e11a2249cd231539122e33589d52502296a234c6090f290d2e335810109d20d2c8b3881b0ec611363748a54869748845c2834b253d105e226863720490fa694d8cf087b72684169436d89ae242a122c65b118e12ea0f3cbab001d078631c88c083b31b3c18f824482d3142c94f4101820205a43378075197e17e48c6902482d3078433281690c26004482f8e3723ce1fac32a8441053e4cb41ed8478836744ac56b4169820219bc03a868110361d8c16a80f51be619bc340881d0c1a21240b4929e8203078403a8101002206cc0ec81e70c2638dc45a807503ce1af444483a9073e19bc340881d07d2136c26b90951311079e33781e70ea638120f3c66f10be1fe20ecc1b303c20044080866f00ea19f433f88190eda079c3098e37116a1af444483a903b201d4337867f10323fcc40e83e906da316463d88a316e90ea614f88c72105076635e88890cca0e7c1cb83a92722076420b858124b1105e4448d5313790fa666c8cb3092631921b6c66f0cfe206c3bc850b07d1079e337867f103a224c0398ad111ca2cc44888b088367078400884fd02030404234861317560784008866f00ea19941b6829f0cb61954327856114ba45dc25a8a49025206cc47a8ca5190a32841f28681253a1224245820710323cb43b681e703ba2dfa1b6ccbf02d204042348613002201d493b81bd06da06cc1ac8ac08367133466c8cb325be3352080c1e1002211a430986651c6e22d452e834102b232fc03a866f0cfe206c309824102020de414f854d0ac2105c408410180ea19bc33f881b0f6a04040d9441780ea19bc33f88210fc2105c2418cad1012313220bccc9198206c465e41b38c763162080c0750cde19fc40d87b50f6e170431e88230fc620843f0879d101246c4259920f020232cc66081b1197a0db460d85e7121606cc20b480980ea19bc33f88210fc232946488c85036211fc650836d101117061ac920f0b8122d632a829f1ae24cb23dbccc9241e32b21f4cb8d0cde475473c80f5089204f41f48803140914ee3028cfa88d311a445a87b688d3004403a853b272a1d843b587c7104a479c8b3851708d114ee8f3851711ca2d0c5848b17164a05a41f2853a8a472c5c2918b30916b0784008807500e6479c28b88b5272a1d843b587c7104a459c234cc7b195a11a467d86c7199122d60f080730022479c28b866f00ea1a0440d877716862c2458b8b2502d21b1a27ec67d09f9228e1958e5c8e53) (q (ReplayFast.packedGroup 6 0x41b47b144af82ca10566a4907e867f029405380a327220cfa209c15902ba0ed63188f06873747f474f429f9a7e34f435d427b864a0bea12fc9d503e7256c0d08abc812b195482a8613012a16241cd913b0d5a016474480a70d7e09e204ac09503e6161c12f829e83e71ab432c86550c9a195c30982f507361cda04ac65520aa1ab4044861303e609ec04a8d7309e90a7e8358d7c83e7184c37e85870a3902263328321011a022482087c901c607cc6f188b30a46307c56d80b101660df411f858083e7410419087c901c601ac0f988050ff20e548358a4083e707cc354904106421f24071806b0cca0a7c3fc83951482465c18592c521510a7e82083210f92038c03580890b5e2ccc6e1829f072a009c11a83b483e71aa482083210f92038c03586650ca2194c327905503e626c414f868707363c3c2ef43b5a32a27aa0f9c1f320820c843e480e300d61fe41ca8a41076a4b144f543b5a0820c843e480e300d61fe44d4868703e602240a583b50da107ce32790550ca6410419087c901c60224402915f03e646542768d590c7227aa044c0891e46410419087c901c61fe4257858706de29021d4c69f258a2d02044cf230cca02341908613100a0ea482087c901c610540448dc30b1e0e6c1ca8c17004e297411a89eb08264b142144415a0820c843e480e3011a184c20a44af9e4626a419085772082038c3e4426f890603fc4544161852e0c640b0826f27690bee82080f505aa1d843b191310f0a210417d42fd864e023425787850ec61de416a92b505f912be8ae82ab0f9216bc09e8e8a88170b5c8bd87690afa037e3dd80de88131a5c9a442f58cca163c355866080e31fb407a8070841703f410584ae855b0bd47594225806e09b4818910508da44ea0efc6f90812102c21b8067017636246b281ad03be0894156900281e7196c32e80f285df19f401882ee8b47057473345a1808a07da286ca77158e078c59d4317803208f634f913b00b202a406790c106f903ee07d8c3f00ea310407d8c3f047a03ec61f916710361d8c9728317144603ec61f916710361d8c08091f501ea410457c939515290ed611982351666020c276431781f630fc18b854d03b60ed45fa431781f630fc18b8c1301fe0ed48fa8c40876b03ec03a8c3e862f0c5c9c38c2c86ab423c16a431782b203ec0b18c3e81f7310418b8c2501f60d543b08ff31cba306a1aac35510e50c5e90c85b906aa30b461c90af152903ee1aa8c2d1882198c194832b176a2dac36683170d3e168407d807310c2213207dcc3906aa30b46208329176a168457c81ed06562dac18b867311b61f04511850d184a168c60986d501f6262417483b48dab15440f682d714f21c7c3b045a381fe0b5c3b387dd0f7a473a286c355185a168457c81ed0b461f04286901a8b4316845118c4106522ed454a8355185a46ec3b581e906562dac34f83170d9a1f0443486d50d4e304c11b88568b4331041948bb5152a0d5461691bb21021b341958b6b0cc6218460386090b66306a1aac3550b421ff62e787188b4316845da8c330ffa203c62086cb10be3092407c355223d1ff662083290ff916862d0880e8ffb224c3f445a18b4230941aa81a91d222ed23f4c67305c61fa43fe45a1a47a0d564448c33152a081c41c81db108a0d5462088891866168461c4845908a262444482d701fa228c6094839908a0bac4448c33152a081c4c4883915f2184c6208c3906aa16848a68a231c6e01722d0c5570ce61d9c3f085a0908b22246198c4105d22a545da87430dde21141aa92b69073310441c898905d22a545da82b1112f078c5ce4839911230cc62088970ece1dac3f088a7182620e461292190b7222d454a483984821f0428488390d4d22d60d88c38914f04a444488a3891e19e443d84b9072e0e6244bd2bd05aa482c6094893840e2a52444c6770b9e1a3462086b10d9a1b2c4538bb5184a076c88a885f8a32306a10fc207272a0ac410f48558b9e4862429c7631e6921260ed816890270cac6b748098bde2faa403cb2505622aca3fcc1f503e6009a216c6b108591f9e2dc880a8f7b16e490c41bb8376253c10b93668c6f18dc0bb47b794d23b540f18ae4852b09ec13e829521e11d661ef8dfc8ea71acc35882c5232a478413d47518b9e4cb22e0cbeb0b822952380d31d162508ee039823a80df01a403784288dd312fc82c46e580ea499236fc337001d1b2633286de8d7316fc2a7859c8d2b130c25f904e8cdb1f7c86d463d816a46fa31dc855240918e614c877a8c6f1b2488e43a387464c4a306d1f1020117be56282b1167116066ac915e8aef354c01381f513610e36827838c87530e8c1d444a587461292122c581048915763728bf28a47184462844bb94ae03fc64f44b1963203fc4f4434b8c160d2a24ec1e925b912360f681e914e9119e3058a7487770eec4c1435b8d621ae41ad41ff883e07fa222c111088a12ea20fc1111ac5105e26991b08763143c22d4089863e02221cecc7d070a32ba12eccdf04ba30fa1c6c1d50ab90d3e29e8f5686971a5c98b4349a276016401e842c868f44ec45b8315819e10b215fc2352651022e045839d062909be32f932283ff280c90641f1807a0ec20ecc7630ef215da0ebc031002105360a69062820b12c49e5403180ea00c203ec14d020a05c2018c41702c607c40184043883e) (ReplayFast.packedGroup 6 0x2ec0608f651c9e3d74034803701da42c41368193032e3dac6af813b216a08947958591234a3d8423d85730542129c4cb403f9ed2000c7b6844f00f23d7c0bf8f6720d63d8c03380071d3e03ac024917f0fca448c396803f1c9e01a4064815b1e0e064c05b829b1eba0d0c0da85310a7a1c5c7b240c982fe41ac7b1806722fe448c3f2872d007e393c884878f01d627ec39e8b910a623d747b28e2d21620f747b580db1ec100fe0bf80071d3e03ac0b2800d1b121cf40d682411eba0d04697400380063d8401f8e4f216a003201fc0031ec23da4003800b87a60322001cf6720d63d8c0038e9f01d60de4253800b0096000c77280e51c9e038c01f84011eca12f41eb88d4807f41ac7b1835f000e3a7c01980eb07121e44387810302b2056c01f40e5880e47ca005d06b1ec6019c03c8f5f02fe0a4c0038e9f0016038c72780bb080e4d948bf40e3878a44ea005cf6700f23d7c0038e9f094e0de400580c3017603047b28e4f1eba00dc858826d1ed60f5c37f8f2b0b2212f460740dba0d63d8c1af80071d3e129c019838b071215cc1ff80411e55002e8358f6300ce05fc149835f000e3a7c253803301d644248bf8da30e1a1e3c88c872d07120ffc2038e4f006e3604049815904821cf44828f5d0016096c1618f5a80f3001c74f8f6701b63d842538f6920d63d8c075804900f23db46878d211c9e01ac20391f301ae3c1a03cc0071d3e036c7b080331ed206640248079088242ec7ad906b1ec60a3407186d300d601a4783816f17e2393c4238407103d038e8358f631eb617cc7b080491eba038c1f086fd1e56425c3a7815723f20702071cf671ec23dac1e583d701f5036e85a8079801a393c7b38f650a7a030c7b480d3009201a46908f6d033241ac7b1844b00f202dc85d827f05323d6c7ae84630f5613a43e18f610c4a0d9c1e98d1a81a7001c1e280c9807a469203cd06b0092343c0cc90bb22b100360038e9f02ca01e47b28f61001a0f1c7b3400d9eca3d8407580071d3e3d9c62186f70e1a02fc2538905001a04ba01ec4c5027500be772817d000e3a7c06a804b02ca02ec015806701d601246ca907f095e1c54879905b0a62448c1fd873123fa040c1ff840709323d8401e83dd075a11dc1ae8f6903be1b72003c0071dca03a4017887b022900fe9528f06800f034c064800701d200bc7b280c31ec20a0401f80e31e0e14c407582770e3a1eb423240c98092001c06980e7005e00fc0728023002a006c010811f1b26365c21f83d72046416482e80c9247a0e942d88f6b0992393c86b8075187615848ac85410a5a4e1431486e1046605d201fc0e701ca008c0748f611ece364c6cb83c5078e0f2c01f40d381d200bc01c91d88193038477280e31e0e060c06980070a6203ac1029138807f3d947b5843f20b100be7b38007005e393c06480eb00f23d8401f8f6502d63c1c0bd853102b2030c0d787350f5a0f1c06d906d08ba10047b140db886213b2064c079007e0da4003403f805e393c0b58f0702da00fc0ac8007009210fc1eb805702663b9423c80db0a62364c6cb841b08463d8c8188f6909e610dc0c3402f805e3d8403cc04923c900be05d8049019200bc0ac81210df201e41ff840709d904860ac80070a6203ac39988d2800f001c1eb815c800f001c7b080e987a60572003cf671eca05741e2804902623da400380c982423b92003c181018610cc29a80eb04ca03a40038f0701b609dc5b4871d02b21eb4140845c800f03ac07180c90502054422e8191000e0cb47af40c982b205ac0648e4e84cb030c07587b10fa61ea439a845d067e234a098c12704ca04c478380e3248904c67b2815d1ece14f41e2813101d609dc38e87c507b20ef42718a1d1ed509960be8f651ece03ac0ac8b910e5e448c6218e4f02d60994783433f82b20a0602483ff081a18a472741cf969a0b52098c13102bb01240e74131837e21ec1cf83bd10164bec7b540eb825201240758ee5025635e474f412f881a29ba075c0491ece04c40908e9e819310348628c42813b03ac6a54049814a031c727804902b205940ae83b51d3d01260638e4f019e3d940648f61081a3d9c29e8049067e02e462186f90df61ccc3d6845d013a2e440978127898a3b92064c33f07a603ea024c0cf1eca3da402485351ecd01267b48127009241ac7b14049819e3d9421980c90f4a478c8918049019a3d72024c0cf1eca364c6cb8285050e0a047af8f6d1eb6031c727840320763cac0e483eb1ec201241e6839a87d70fac62184f302b21d5478343cd8152028c1b383d3004e0f0c82e85ad0fbd032619f80cf1eca02e422e84031c9e03249c98f5c824f049c0638e4e824f033c7b28f6908660cfc05c8061024e3b94025818b0799049e7b4818100c2033c7b28433067e02e409383cd8fca1e8c28e845c824f0cfc06783cd00a63d9c2a2884b0262049c74f43cd8a8a236219fc0cf1eca02a46c98d97078a3d9c1e383cd1ec23dac06680c706ce06147ae8e4f1eda14f414384131ed20cfc0c0905908c213040258ee48827033c7b28f67019a3d741e68f6b078e3d840c28f6d050e10d429e80c71c9e018405c80a5098a3b94025812f02fa12bc4fd84131d3d0cfe0678f651ece0f1c7b0803d06ce028c9c8853d019a151419f822b061e3d7a230c0cf1eca10cc03080b908c214761ff840309db))))) (q (q (q (ReplayFast.packedGroup 6 0x66c55e81a112b648ec0a1cad301a7050c069411d83362af408689d5034a2a32086c10d159a33ac56a8697033617e48d780d2821b034c07a819b157a04344ad82d50ed6209480b8ad3023a2aac0cd8abd12b606a454686cd10f61d643fa411d821a256c0cd8abd0dda2aca086c19b157a034c07a811d021a2aac88d8ad30bd229f434e82d50ec21d8c898878524762a34192827b1fd241441a2824714e9047606980f503362af408e8a8d15aa0b5419487611fe63974559411d833608e418d869f029e2b4c56a81a30e9604746ed41a3833608e434f831b029e2b4c0698abd021a256c533811d90361d8c7cf80d39be6034c56980111556066c0698ad30e9619bc341881b0eee1ed455e8e1b13aa0c7c56a81b71565034e069923b0346034c3668ad50cc6066c2f48aab157a256c07e84cf001a1fd43928ac51a7616e4565854f023a0d2c54e8a751166097a069c19b157a2a340e181a301a62b2c2e98a8d15aa00340e08ac515fa410453a40d38346034c0068ac481a72aac2a78ad503be41045468885110629d4233848d01a5077e2b58a8d153a1c8c10241c3834a27520d1c1a303362af455580fb099617a456a819b157a48ec54680fb110a220c0ce81ab15660ca433985191ace0a2488a91ab0fd2114c12786e683472aac0cd8abd01f6132c4ad80fd13362aca0cdc20103462acc0ef8a8d15a627544428ad50406066c07a825a83472b540ef8a8d156619cc19486cb04022754442819b155637cc2a380f50de1066e33983290d2e120c1378f3501fe1d843b181cf1fe6070c3c2819b0346424c95b83450a3e165c8ce42c38a0a1b1a0bdc6cb02f50af60bf873c80fb0c6c03e42778a0a09da159c5031ab50a9e2b087508543140c6cc429b86a21d32149c62b084d0a3615382f8851704e48a342818a2222c213bc60515f5096e6f98aaa84070b542e887611fe61db49218203256d08061008ad4840716e428b86190ce60ca483c82e50406047c2ca859f159508060ef8a8d04020ca40ac853100222b4c80c8517248646ac47c883d02fa03043b188d324120b52112c00d01f5077e12d81df212a08920efc1df04b508961128aaa84b7275412d89e3044a2aac6f980f51566141c8284225893209dc569923b044a256a13fc2e905bd09de13b85031565077e0ef895a84ef096c4f186e515a909961bf80fa844b077c08b822484b70e4c12d80eb1429096e5668a15012a33aa112cdf315560dcc16a87670ed21f743dd92190b722acc8e884d301f61554006855315962b1457b8a9c83bf04a40ef87411b39077e07a82251556096c56981df09aa1eec8e88ab284b704a431d9218844b1b3c0948e250db108061008aab044a490c535883c840306a41008abc844b145c0d48abd10f642d42a24201956604a42818201121a2b4a100c3411ce9077e4118ad309aa3fb20e0cad5001a1c8c54e8ac5110a1a5c19481df1596155455e85f913fe40743b7883d018207020efc697068200343918a9d158a077c10282eb04022aaa102c593065219cc34b85bb0761080684a89d50a2622520efc00d0e462a74562923d101617e42dc905108b6444c07a83790969070695b9243088e41e421d818123b506d62f484b3192106be2ab86d681cf1ed43bb80e6833f18144664197872239420c8c77d15a9063e4d48576830f469402e8dfd0629060e64885e90706105a0bdc6cd061d05d667f832717ed05b66f8810082cf26449ae400d8baa00320aec5a31e3500d631a8829006904ee2b1858e8263199496c412fa4fe2b240f18b3c824f18b44d081a50f6d048635d864b0619046614b89f2822b144420741038f7e361a079c569077500fe065803e81db469431b40eb8cca293a074c4df0021039e24182cc81cb04fc40140e382ce1d1a06dc0e301b6039456288291671039607180db091a2fd2071c07501b70b1416581f90a1a0bb479c40d7a7423362069d2ff0ec21db432084470eba2e74417911520f20a44159818b087614cc15440c9826e04e40a040c3824604ea03cc7291559012601c81390231003600687f50d9a202c17583d30d62202c2c48137208900361db83b910161fd435486cd24321994262800d0d2a14bc40b83d30076492c055819301e6009a006c7f50d620f4c2c8400b814e0a6c685400786122d82001c0030016003489d8e4e8007000c0058f650a72030c8358f63086e001c74f83c507a63d84019835f080211743d3878f225e3d9a01fc423057a3fc2017c4071a29002e7b390b51ec241ac7b180071d3e129c001800b1e0e0f5c01792a5031e12f401f83cb1ed60c6c8588176807f000c7b38537181a48f416f80111829002e06b815b09e621ac8fd8e2680073da48358f63000610c47b2800707ae002c7b084c5005f001c74f8f67094e41ac7b180eb1dca04ec06a91a501ca393a005c03d0401000e7b48003001600340698e4e8017000c7b4906b1ec6038c72784c5005d000e0018f6d00f23d7c7b38f6920d63d8c0038e9f0092364c6cb80c901b600fc142828b1eba156c0cf8193032e3cac783813b01ae056c00582c704023dac7b0857306be21ac1c587930e21002e0038e9f1ed2000c7b6804900f23d7c06480db007e0a2c2ad81931e0e056c06b817f1ece3d94006870b1c9e002c7b040db9ed2012c09340c99ed2113c7b380071d3e03ac6c98d970186) (ReplayFast.packedGroup 6 0x1d8c393800700c2227c9ca80d280c3001c031806105a60b540ed80f5020202248f8886f1b7623d2003c06911960194003889e80cb0194034811c80cb018403282b103c60942003c00700c6019c0308085122621d403588f71b4e1f443958dba80d724f4036808512421b2c003806b061902160368919127a1b2c04d806700ca02b440087ff0efe1f3c05b808501c2141c96a40e1927a198c034806300ce019446288ff1c12494445785131a062372042c613127a1b2c05688010efe198c0348dbf010902de03180671206141c43884fa815b2204499893d00ce01942ff8855125501b604d81a500d9026e003886e810b018c03288bb1c12232a036c0691195001e49e8069000e018c0338919119625044848ddd0a321f3c4219242800f01b419080070d960444042400780ce0184032869f2206001c68880ad1a2d001e8818adb0d3e02348cf8007047e003c05a83f880db1b2c033806100ca01b4881914f1a2236b486b809b0a9101b6034806d240a0f8490c406d8d9602dc95d8db324320384364858510f601b2070d2190b7202dc95d8db300c2019407083ff0a1e23f4478888f11ae0e046e240e191d21b2c331892710c2227c07088ba816f0c6c80c851700c6019405b888d1116229433982fe816f018c03280b7115622fc4d5887e81c3018c03280b7a4ea078c10040ada58e0ea2042c663257622cc6d9806d91ea143c474406ba47e440a034c03f1279002e034854500d2002c9c3887b271a02ac7128df310b603841cb93870c26015c014848f0cce40ac2638131071a03dc1514069801600a49c3887b058e4e3405583970c2638946f98057091e199c59684c30ac20e343ef80f7004d002e035861510f60b1c005834d08320fcc2a2400b858e015c0358df300da02b429686310052389414b806903f605842958085016e02ac11b861500222c9c149800b0ace3cfa005c67b1be60b1c33387df0226419c00540ad80d621ec210854480db02ac03586150052199c2149031002201b2055c69f0dbd01b603586150852015c712887b058e00a442d854724564a94354811900da02ac056931f0269046603582970c2a0b1c247866702320b2c19b8b27052619ec82782be80d70b1c47e405780520b1c84a806b091e111402b41138052123c333867b110e0b440e58a0080af015c0638172822300fc0e0887b212a37cc247867906ce0424014806b088a0b1c333830d1236044c1658e1703aa20140b382a7036d01ae247866700d637cc088810902d606cc33c887b182e0d9c18680271c2e1ac415f41b39be6044484a82c7114200a46f9816b09de01ac0888109036633741158011060e0c5c34f8b271b910c5e0358df30222042466e867b02d6123c3338887062e0b440e5856c862f01ac08883bf27210c1e43c8337060e221a115c22b06b6287a0d9c87b1be6044416381b31fee0d9c8158231075d06ce84a8c2700d60b1c29386eb03650c5636886bc861b00a411b82c7125223f217cc20719a90ba68c5827c85b319e41e882eb0d21006e00e801b02250b2e013939126610b1e1e9887a857f07544f842af8bb6202a089c0272242044a144c4f701f5091e15f807284171b147848089274d06fe29b834e83430a7491882748307045c0b7c7410c6d00fe0a781bf0d9a19dc34685d3007e3a44174818301f606844a28dfd00ba460402d84e706c2029c00b8289041a05bc10b8eaf1d560f1c75641a18d9a19dc34685cf1d220ba407a8df312a1060e0df803f1d220ba433b86cd0d1a173c2e98247030616e407d8383215e32920c1ce9105d216e407d82af058e07a40c18a3b09a6082a0c1ce9103d20ba40d082d90ed21eec31d8182858f25544cc84050a22037a151d39105a1083e0f481e3160906fe16581be8123085492382a30ef5023e0478091005213d20dfce9105d2017402d80a9144105be7518ea5078e3a8203fc50f03d218241c2840a807f00fc3668725063e3a4417489ce807f00fc36686790d1a3a44174807f02de176c45180fb136e328463884d306fe03f4287931882df01fc36686790d1a16e474882e9204e06fc4db8ce519421ee40f480fd22f613aa03fc6cd0cf21a342dc807f204e33948578cf280ff1b3433c868d02de176a01fc2cb0b263a4417486cd0cf21a342ed88a305f201fc0b7803f25820e620b7c31f0d9a0b1c364403f8b260b1c01f86630b2619e416386cd0d1a176c0b7852709921984596807324d905be74882e9184e1d040b7407f85960be42c98495061a3a4436686790d1a176c18f86570d92125c32f865b05d2228c331807f0cda0dac419858f225227ac03984bf23cd01fe3668e910b26125418686790d1a176c18f86570d92125c174807f007f479c295803e80ff1d04107403f863e1fac95d8d9d08f201fc01f430d81660f0a17cc5930d9a19e434685db058e2aea172c761059b19d43c0859c85971b341ec87f4858f3a4418b831f05d241ac00784b7215508f64bc823c85133a6474e83c71d3509ee2de80fa84df34841ab425f862e2d1212dd115065246ac10b87e8848f1d648c084bc847303f4124420584aa334a101c9a90b9107ce41882d483bf153c8dd81e90b7e454a0e1c51101fe037e0f482d90af6037c3b441c1a1b23fd203dc07b020106de12188a28347076c07a860c833704344ea819b03e5053e08e810d13aa)) (q (ReplayFast.packedGroup 6 0x554062841d00a61adc35786b50291031607d80530cca198c1a589ad060637a41e38dfa80a71994331889b07b2198c700866525f6014c0908dc11c02191c32185b70e76361c10e814e80a71ad435b8185018a19940fc803b1b0a192409082e907de190c26481850d6a1adc062866503f200ec6c281c9028e04e402980c8818b03b43df80c501920f6470040c581da032406283d30f7e19943318d871bce15cc67740ed81920f6435b866701da060c35a81210d6e040c13e80c50cca198c18341038e8203b606480c5030a048433286b70d5e198c35a81391a4a34ac14f821d158e15cc1e98d308193048435b86b5130a04b489d8185019204e406286b702ee03b40828103018a1994331850c820b04846928d2b049a0022076c0fb0cca198c3338b3b163212c41c188371a61032606281850242199435b86630cce1ad427391a501da09f44ab835b060d03163338619018a145c064817f09b204140b784e0820b031406480f5020a014e0298185026e048435b86af0cc60504125826e82ff0414062818502421adc3578663067609446908946820b032406285170c32199407d87bf020a2afc4f6410581921efc09086650cc6370470085dd227626142c985a71a32361c0dd8da08193061433286b70d5e198c35a80c901f6041409c8d3909a205fc2f0829e82ff199433385c71935041635a84e7030e1532064c0c50a2e199c0c286190d6e1abc35a80c906b634e40bf8075053e13641f0854b020905fe0c280c906b6031409086b70d5e198c09b805302fe0cec6908357028105fe0c280c906b61adc35786b507b20a7a064c0c5030a048435b86af0cc64c6c1ab80c902df1adc333816e818b061406286670d6e05bc321864906b903161a683d7030a0d6c1a683490cce1864090835105de0d7c6e08dff1bea0314219924d192203f407f886314a205fc349435f8cce129c6fb8c9085df0d6c321864905de0d7609b84c885df34e4332866705de15d21a8c35107a61efc698435b8cce04e408b43518cca37d492681d719a10d361a486670cca03ec0b08351069a20dc6f3434d8cce05843328df5249a0f24648838303690d263578546830b06141ec93411ba906161a4834d1baa0d446e781851ba10d460678442869f41fc6c691fc869b03ec1a58dcb079637421a5c6650cce20da1a4cd5d07ae055633286630bc2198c3328154830b06141ec8dcb062f0f1c07d42c1891a124a0a4c7bf053d048633282c103f2048418b86630cce0d2c0a4850d00621c041de834886970d2c18b43498cca198c07d85e10606134470042c186860d3409082c11a1a199433185e106060d3c7c1936108fa37ec12e86b506910d3e1e08316869b0484686831700ea0d0c1a683c11f050d3633186650bc203ec333936102c238021a5c6650cc60ef41814343877a0c5a0a4c6650cc64cdc6c5412182420d0c31e86b50d6e03dc8ca8148824318f418b866305da371c33286470d6e191435786b500222c9c090829d0e0e4ce21a1d1950cc60bb433281f91af61edc6b4812f0652371a19fc3ff23f90c5e33286630bb2199433192fb062e198c31581451c0d0c9e674861b19e10c5e03a862b1c0e0c5c33281d719c90c5e33283170c360c960eb8cf0862f19940eb8ce8860f143469242ffa2762fc208cc7950d4e20f408c42fd8c164d1a06cc6a70ed61e5441e876f0ce2153c70192b705aa2ca420480d90c461884095811283bf1a940ef42d183d246b20d1cbf50346174202ec5e90f5d01060d986cf15760864020805c857f0c8417e42bd858a3ce20dac1b51495057e58b815f1935058626881608383070456f42a9909e2c5a151c8150d42077a14bc69b074d078e103814e81af035c2668332839708ac0f181ca85271a6c900428f8bd201d48b58ac084cf099c0b44285a45e05a2130c31f09b644da128c05305e108de52a8115193508be6f98b008457181c44c420d8cfa2602100c18b01c1046695b924308760ca43c5876b0dde0d1416990790182060408c41e78cbe314a0bfc17f050a0af439980b683c336bc72585650b1207442c541cb93ca045458a41c18c0e2e820d9c09501d5068621a815c82d72bd41be4167863e29740b88adb0b41058626b8c90800f001c5c3415d800e27ea0a9c007269d04d600382a88263001c9864119800e476a089c00724050446003919881c3001c84c40d3800e08ba05bc0071ac902b6003917e8137001c8044085851e2e4a036d22903410176309809503cd013e4038bd8807b03fc1ea4035806a4092017c0fd10d9000689d8e67005e029405c80cf019a3edc7cc806d0252013c02e8133007a3bb47dd853d1cce00040ac863102b900060be8d7511a600045ab405d805e01b402780cd019e44ec7338eb500ba054c6c486f721e6021483f8eec810b399c75a8d890df21ccc7db8fbb115a06042628fbe80db00bc0668f990152029c89d8e6700b6139c00b80191e9a0f0c2c981bb041a000a02ecf991cce00f6120824d117a460c7a6402f807a3efc02c80391bca017489d81291f563ad47dd8e67030214dc68a802f07fe41b47d9403d80b200e401e805c80d70ba4390406984c24872033c4d301f50196367913709160782031c08d1b3901863098d0901d5001e003806106820042030c00700c219bc3408075000d01864658061000e00c449340619036) (q (ReplayFast.packedGroup 6 0x33bc67c8c79029e143c0f4807f00e2439a022c5b906f201840c140278fd6009c30980eb0caa08b2013c05123ce145c3f584df08d611cc84a827f1e460c7c0c181d7050a05a42e4804503d6009c0e681c700d22d14114864d06460a3419389590b6e43bc6734069863e011479186cf01ca0234034826906ea098410c4183895233ba028c1590a620d0416f87eb08e60f3c094889100a204dc6828ec31df241fc86f809682ff1a5c3c691c30add05be010874882db03fc6f7416780ea13620b1c61501c905867d48fa309e63c5a0afc0ff162d014e029816682b7014c374415780a61a520aac05308dd052602985a8828f014c52e413580a6378a098c05304ad04b60298934822b014c974411380a64bf2086c0531fad040e02987de81f3014c90d40e580a6417a064c05303a902de02990e8811b014c138406380a6198202ec0fb033600bc0ed85cd17e900d603a81a3000100be0008101005e00d40b683a310ce091201ac001020200bc044807501f600d42f4807302c21a1440d8b8d00220c7c6ec879f03820cac0ec404386661e5201ac053002204043088a5d0cae193432a865905ea010c3f5402f800204040178d3512a60e8a018c66f0cfe20843f0811514b6296453185570c361662017c001020203ec01784d10cfa1844965837900ea1a1440d87b5241e00f2017c14f01f6000403a8101005e1a64008866f0d02206c3b1803102c206cc11580348063000403a80fb020200bc34c866f0d02208c3f188191fe6206c3bb8763002232b4479939505aa2c5c0d98c9100ba018c01e402f994a01d4268811514b500ae21d815c8003004407d802b00020234018802f136a2c7464f402f80622c0434b866b005e265c24d8db10157140c01e402f80622c047f6881b005e057a046c001006219f407d896f09ba08bc07a82890ba1018e28c90470a02146472e91c708fe0db4197832d0a7e116409880b702ae439436d8ddd09f2179424483ec8057018c018802b01f6023406480ab1591032607d80c90056018c04680fb09ae2a7c6ed40c981f600ac031808d00622adc055c5cd0ee90236018808d156e17340da408d82c200c40468aa70b9a08da046c0311c362952031c06302d2139c000c67d06060002031c67d00c602ac8204063805600c433e8c2106061784106402b8056011c03a80c922ce206c3b1808d01ca03d403140e580a61a7c02386cf063a05dc1388168811b00ac03a80c9008e1b3c18e808d01ea05dc9af826704320c8c12990ef0a2e150a046c02b00ea03248b3881b0ec6011c031c84905ad011e02986cf063a1854069806311660234413804715b607f450540c9806233c2015c6cf063a00c403a802b0cde2fd48ea81db01ea12ec064854c805701d4367831d006200ac02780d3200200f48b385d110361d8c3bc80e501ea12e45be404f80ea15e2015c0750062294c8b3881b10323fcc2bc87790cd61b3c06989f9007a203472b832b264217c427840018cfa02ac027812922764a440008137005502ae09c83030bc20002027c03101f6135c02780f5027204cc4fa87eb156e17342e8404f81f637cc2688031193500ae1a08e7b1dfe3b3c0158165017605f468981ad04821cbc1f49123067d00f601e803f020500f65ec812d0156013c66480f9007a044c06c810d212a04d4154410d809e3324055811301b2043407c412d8156040c0278cc901f21b2c08980d9021b04342f441138c162c92055c103009e332407c803d0226051c09680ab065204a40ac8531203217d428b82d3237646ac47c87e90182234c39c9372828f044c081804f19920ca433980f9007a153c0ef812d028e40642fa90950a2e0b543eb849f1909051e2f48dbd202a17e2096c6cb0155044e0278cc901b204b402740d98d2e0362086d095007902ae84a85e8809f00f407c90951976040c1128cc91976013c0558329068200f41e28c85099604346538b250112316423a85e70a4a3f244c38de4815732cc027c103068200f480c80ab0a2e013c8d540ab811248142ac8485015503e64d281a901f233240818cb30d9617d44dd40f981f2044c64240f981f23322089c1030d9626940898cc8826b17d497f41138bea4af207ecca7029d03e62f4832901fa06a44ca80f90ede1e1441e8b2920f20d1492182830a3614dc08980dd01aa21da07cc3290d2e00f40ac87630f2a0b4c16a80f501f204d41a2824f12c641044c78605134504d60d5819d0f0e1e0c3c487711fe61f8c5949079256e490c5b4853f0522038207ec32911f632444cf92bd01fa1d843b181cf1fe61e1495b9243068a0a440c0843b018204d2090c43b040104161f884108207331c0088cc70062331c664807522ce206c3b18cbb095600f466380890202076c66480ed80ea47da01ec105198e03b43658103007a33241948673148a2b3c2fa838e807b048401e804f17b233245928897029d048608280ed02421b2c663412180a604843008dbe824300f45ec8121020a331a090c121197604b63018cc0824330746648a451712053c65e8301040e056c0e74111870603ea082c03d0021040e01e8bd881b3036408c40ed9966291401e81a517b1034e0298d028193400425c403d807e00f46638163197500f601f8cc7148a01d40d1803d190903163ec87c301a6044402682e08137060404d40538686199433189ad0606) (ReplayFast.packedGroup 6 0x1f6191803d0126009c009802f00020c6c05985b5104e442c07a818701da0fdc9c882cb062601f4084805304460bcc1d980e502c206d4106804481db0c6c049910b104e00f40138013005e0094011800b165e0edc02283ab02f2175c1fc87f681cb01d403881ab0a0a0922049c03d00a603b4049807700f6146401780010aa219cc07240ed904e01ec017800100ee04f4029855100ae146434b80690ce6120c842907481cb025c1f284fd0906015c034402f8d3e01740448171007a039418a807700a603b40d68145005e025a076c09700a601a41f283bd033a064c28c807a81cb00f40b880530d32022402e831b02b214c410c8221012e14143cc87a100ee187c30e80e500160ef403480ed04ca148411c827703d60572110c613012e14141f286990b661e6441590810f9e1f6c2fb85fb0c7e088c7fe82d3027a076c188916f06c5086601e817100a6022402e81ad028a08640d7c699035e14146dc42198aae1a6403a86710016401405d41cd80ea02ec3388503138d05c60b8803c8327099415987cd04ed05c602b8089004e07340ce805303260de40b84193833a11d4029809700d209940c941cd839a08361de81ac839b164c0a2802700a6022402e809700ee00be1f281cd005e21f20c9c3e507ea0dbc7e94171812e0f9413b879b0f8e01dc03d928b00d103b6865806881970bec06b40bf81da072c3b240bd8202414201bc0bf017a3ab200ad20b002a00fc0d14015a3ce03d418f81710326367436786690fd600541ab8e23028e00dc13640159b3a1fac06586cf0cd20c7c0b88193004e3c8c198820d08da3fc400a89ea841b44ec6ce420b9cc63e4c1268f468403077c0a740938a02141404940fb86f603ea0f5c45701f5077e2e280fa83b3172c07d415b879603ea079c4cb01f502de05b815a803f007c079414d86360532003c04b000d075e34e8d7683ab009c00541cd8aae19c434b81af09061fc43fd41cb807a141c03f41c9a0c2014a0e0c45501f50536167814c836b19d436040f3804a03ca000c00119dd06c600089be82eb00040ba41ad800233d20d5c001073906a60008a7683470004934419d800209720cdc0010951061e0008c74830b000425141838002255a0a2c001028905ae0008bb682d300045934167800236da080c001274d03b600093a481d3000436240e7800224fa072c0011275035e0008bf6817700046274097800231e2049c00118cd02360008a2e80ff0004530407b8002337a03bc00119fd01d60008c7c80e30004657406b80022e9a034c001195501960008f0880c30004110936919dd0176000820a80a7000467c405180022d22027c611072a04ea021c32719c900ae0608287005500d629b911480630b3c629402f8a323242016d13b0dfe01aa008cb3f05622fba000c0010022214401a401180220ef4021802e802300442f4807500622e34028802d14222b02016c04f0022000403a802c80a3013c0188011000201d40a78051005b0224016405180ea219441088190fc21db40298b4300a2204c5a54053971a19bc2f4807500a62e84812914b0f3d014e2f48607158101460d88ae080630004028803101120404021c1db00a500c603a8011005b219440d8763008601d401884cd005901460088075029e219440d876300e617a403a805d0f2a035c0e5805080bb1d8c34b807080a701d45fa404380ea219441087e1029e17ac652826b19410106054869f02d5004602180e90086000402080610c220044017805d0d9e0c7c14580528083010c0009387008201843cf814f00ca01a440d87630f2a01c634c9395168d01a603a886480cb01d4032881b10c90196351879f14c64c2c6564061808600040d980108087000408081db008200f465f80430022009c4b28c7b008214ec80d404380860004080867d00220c7c36780931b3a018409c82de80c30bc46a24043808200f44b288ed197e1eba020c069008201d48b3881b0ec61a5c000814f00ca4e5403091f5008603fc4f340658082000401e86a500ea459c40d87630a060a4c0324069800200440d9810103b603b2032c061147501060278001007a4e1c0328e11254e11b41f180410a2e1512032c0010112184403a916710361d8c008802f24ce014a020c07522ce206c3bb8167056617aa000c325008201d48b3881b00ca00040eb8a5303ae214c64c4001858e0002032c041000201d48b3881b03ae29543b1925b089a347c63640418022000402080270d9e45541f4404183ae0004008899d00820fa468f828e8083075c674803d03ae33440eb800100ea0c948b3881b0022053c941832300d22e64123804102d231b403281fd19ae197c20f8c9a8083075c0208d1f193501a60eb914b08d1019640e832103ae14649a5850b00ae32641f28c4880c30b4c0ed807a80a3035c71d40479c7e1d6a020c501099a039a016cf351499009e016803f004e0bc439f402d805a3c8c16f91e70a5a0a6a016c027063e273a013c27f212a009c0208047005a01160008386805b01040139095008e0eac367827f025214c4120831f02b20d0418185e1012e1cbc891913b1b3a39cc05d8077005a0a2c7a94041804e184c075808902620194020808104a611e4819402784fe1fac23591e7004e16e403a80450c2603ac1bb8229077a0512022c27f0fd6137c84a802700ea011410584511956)))) (q (q (ReplayFast.packedGroup 6 0x129c2f5405180362a4a027c1df19ed011e9c882350ef500fe0098191057900be0178507007900be0178c9b029e32b40098bcf065200fc3ae91a9042e163201fc013179e096c2f5800110aa020c648402f805e32440a78001243216e424e8ca4805f004c0d28bce803f044406f4015a47a0002009c03f0001003e0e08b30801724744d0901a8003006c03b8069000217a400f807b0ce600f428c848302fe014a000c01300d2002c00a86cf000206cc3088051026201ac017831f0d92479c83e901100a6042c32c803d044e25dc1aa8379064614ac17a800f216e0ff2017c00b00fe1844098806b0366014400a82d50ec200f4898813f00c10006009800100161b3c00a8069007a25dc8aa81108027004c005831d048201a404b850f003e01dc34b86a70efe1dac0178071037a01aa017c01f005d004e03480970a1e007c03b8697009d002e009800b0396007c0d192b300a9004e023800b80ae002c009405780d205a402b80d701fa014202bc16900d6007c06580970a1e4acc07a8a0903ad009e103858c803f0194074802700ba01fc034803d003e01ac09f817502d9007e0808027003d015600f806a804f040404a816300ba01fc034860100aa4a9c01382bb06f20d1c965405580a601dc04a816300f600a402e807f00d21804315816b035a053c0368f35040e1d847f9932b0a6e3de2013c02700f5013e3a3908100a24e540a74045803617a2018c713038e170a017c1cb0346414200fc01f01d2002c0e5800101ae036403b401f805e1a7c18c89290da2015c1768045003e0ef41db90230a89007e02280570026002c0e580290036145c01e852d0d36120c0188297027a314c1678053201a007c04b86b10a82022c03783b7059500c6032801300521804073852d008a015c00580550036022c018814100e6048c16580e9009e065c0ed814501ae1d7403b40458026002c02a8067008a01cc17f807e803f002c0e5869f1252034c074801f20a101ce0618150808b006c009802900ae0154033803d09060112018c11b24ae00c2022c00b06ca03d402286b101ee00e492b81a6808b002c0e5869f1252034c022805280cf11c409289f480ab004c005801b00ae060c08b81b100aa019c15640558026002c00d80570306045c1798d2d0362004c00581cb005201cc02a808b00ca302a039ceb308e61514740809d0329015e00980530d3e03ac000801502c6006c8f38517007a066c15087b300fa025a022c001008a0c0c61b402f803601a2009c01b00d2015c009802f00e600f402986990c221ac402e85030f321f3c2a385170586025a03ec7c70585015e00d80478346072c0b380bc803f02ec07f808c8037006c00f82c70606006c03e8057008d01f600d801f030a2f2c00081a9155d011e43d83790396007c0e48000803f37cc00f82c72301007e00f801b020e21ec1cb804701ce1fe2023c01b003e42549c381db01ea059c05f401f858e006c252801b003e072c07a806502ce414200fc2c7212a460200dcdf3003601f4247932300b5006e03e801b007e020400f86cb11fa151c069830d0a560cdc12f401f807e006c040801f008e041c087848f1b7a19e41df81330992021c04f80f910f5021e24786790266132401f801b0102007c02383bf1c960f04083810f1b7a0b2c19b8b45022a032429780b1014a46540478154803f043c2478dbd00fa006c33c8087003e0ce46a682ae810f01f400d88fc81030204365926f10f5020600d848f1b7a00fc09380808107146401e4081803607e4087807d007e04cc09c80591016261c2f6893680fb21ec03e83df101501f609c803f05b221ea00dc01b00fa06da00dc07d0cf230742e78561077e1ac435486b31be646442c4858b0036074203ec679007e01f460e85cf0ac21ac435486b31be607842c580f710b101f643d8397091e37cc33c824302660ce203acbc30c0a2fca030d33b00a500be34f8061028e00ba030c0d700e201dc1948ca70285004e00580730026018403a807680271a7c0a3801280eb00f4038800100ea014c34b860b03da406c2819233017501d600580750d3e185c0a3407580a61414000807100fa01d40f2811c80fb0de41c2887b00d101d62a886970c1620ea030c6b100160182038c00b00a100be0058072804f03cc034401381b6002e029807d0126009c0058dd3029635a48af802f0002180c01e807701ae025c28280d88017024c013800b00e21dec1118233005e0004049802700fa00f4074807500a6052c09e8013125a02042818068810315446fc83e3012e020c1184071807a01c403ac48300d101c6017807d061600f409e800100ea014c3e586030aa23ff404b880503b61a6c16987470ec2140c3a2867300e101d6017807d061600f409e80012102014c2a882d3125a076c4028e3900e901f60178001063600f403e83110446014c2a8882701661fec8408f9f089101f6413809300fa009c0cc831b03ce024c03e8087005e000401380530aa203a401e801301da0534040822301661f6c34d80690a0620aa043c199004e0c6c043870501ca314a076c093005e009c0748323007a004c16580ed077e014c0d68145035e0732076c1d5012503961828d6904e50206010810903fe05ba03ec8270126009c18d8173010217f403e84790a8902ce0cf809680fb024c18d910b00fa009c00983b703f5) (ReplayFast.packedGroup 6 0x17d479a401d82220a0200cc25b0a2e02f200bc08304b5005603b80028023070404a400f8022053a005c0732275000e05d86b10d66002c007829d000601b40848031021a2ddc04c4003801600e40e9800b008e00f40018015001e039c00d85e90d2e00e48b5874721020f6c28c8213016a14bc03d85b900923e5a007c0b1001600e42d582128017002c1ec80388017009400b80bb0d661aa43588039002a027c00d913b087a0064216800b01ee1f541748279005a22dc01d8583014e08fc096802301d60c2c0b9871b17e203b2005c00b000f00ec00381f68017006c00a80bb0d6200e421e8019003a0704007800b00d6053c1588f90803b005405d86b1007210f400c913b085a0074084814f04b2083c18b8f44803b005405d86b1007210f400c913b085a18ac029801c804b00dc01c40178176005c0868032802f016c0a780e7008e339402382ab000602040f48b9c8007053c0128017008e042c086807b017600a4358803f0006081c67b403f96ee444200bc14f00be006c6568017021233c40f481111e9201447d34017802a338401280d100321fbc05d86b1021a005a012c03f016601f404e80710142006c35986b102120094020403f99ee00e40a7805900ea0a94042803f002a018a01fc215007e02ea042d229042a048c2e180ba807f1acc3588073006200fa031cf9b1f2a018c67040758426016a031c01b01e617aa02fc01b002a009202dc14f00b3081c001403f83f204bc01f405398e631ec30d8c7080933efc03981f9022612347a5404780fa02ca020cf95227600b47a4827d091a044a019c0cd0dfe44ec08a402599c203cc6564021865201aa00ecfbd062e3eb200bcff720521092005c26503823242004c0f101de018a003d07300be033c004801b000e009400b801d2722014c2f480c7008202a405383c3016e00dc03f803d01961a6c023824703f2030c093842b1eaa06fc0054009814e029406380cf0082001c00d8009004a005c00e939100a6017c05483c3029201fc01b80cb008e091c0fc80c30e06049c215818901d9002601080cf002e014c08d80cb048d001e02c80a5014e022c02f801b018e033c05c81b9004a008400b805b025202140248137023a01fc0f885ed242a01d406b80f900123bc4736803302fa03541a780fb000d03e618b8ef31d7639bc206834e81af3f0c7e28eb71ede39ac7778fc7009a0a440b2817d0a7a068203ac0d700ea152c07c80f31dee0b6c7b9411d815200941e140858176016602f801b018e033406780250d621acc05080a305d217a400c8059021207c4216891d010a1a74353876b07b607040a78095161204c417e8c6c80b3033c02f80a30032006c05085e9019a1acc06386b105d20294053808b0bb6084c0998059029e096408e885c8267005c00e80211b860284358858f085a076c04288e5125d017e05480250786005c02d80210152029c012801d013a017c3178aea81db29340e08a2c8187009400b801d272202940538021018603b411d8150823b047407980d681bf1fbc670407581ae044406f4013802601d2093c013024d010600980408023004c00841318026117a000c8550001049660e80008247004c0c8411d82f6000208bc2a70001045600987528227004c404410f80261702086c0130c79042e009919482131ff4000410780261572080c013176503de00980f681f3004c18740ed80260cf2075c491000103a62ac800081cf1b0c00040e5802630f206fc0131ced036e009870881af004c2af40d3a36a0002065c013130d03262aa80008187004c62940bfa3da000205ed019000102ee88f800081671c6400040af8d1a0002051c68b000102863658000813f19e4000409d8cee000204bc013179d02560098bc28127004c509408f80260cda046c01317d5022e0098334810f004c5f9408180262fba03fc5cf000101f62e9800080f7004c162407780260baa039c5d5000101c6347800080df004c574406b80262f8a034c01317f1019e0098b5e80cb1fd400040598b0e2a4a004c00900ca3b2c01bc00106ce35c40548d570b9e006c0f84009800200640328ecb1d7e17b475180671d5a0a0c89d8009006e0134344806900b6016409b80a71d0605f4035837106de3b141d0806f1d9a1694319406f9a6e368c21c86f305ba40ec12081131d3501ae000801900ca3b2c02d81371d06016405480a5014604a42f68ea300ce3ab4141913b001200dc3448d37242a0f0c76685930b9e06ec74d81f9245e07f4014810d02ae05dc0c682630e060f9c7f28e9280d3019c75680651d9617b4751803b1d36085c0a74067802600640328ecb0bda3a8c4a280cd026e3a0c164829905b63ae2032c06700ca3afa033c0671d123ab2033c0651d7e053c10d80af1d4501960ad8ec8801b003400040618d2e20ac3b683291ade046202ec02f146d015e0178a3a80ab48640004053a40a000201cc80b0001006600c803907b23eda01cc7e7000100660008013003219dc3fe868f0d621acc89d802d052a000400980190ffa19dc34786b10d6600b47a3913b09fe3ed416289a1041603cc00d8b16805b00b40fc401980720064000911f0d6202a41e1902902760aba01cc0011fee006c7da923d223e202c358882d0142109489d835311be3ee42f580f304aa318a00cc01b1f6a379402c8fa5003200e48d08eb11f72)) (q (ReplayFast.packedGroup 6 0x2c1608b9c803b02ac008401b829e004400180010b7204440f4801b0d4a0b442bf401b803e275c5484011806600840a7800b003200042dc8045093a004200ac0151575005e00a8134802700549b4401180363292003c01b1941000e00d800700ba002c52a801101e6000c66840118036295402e8f350ed21eec3b0876d1fe603fc28884ad090200c46784007800216e4005814f000e04440e1802b14c5002e046814f000216e48578086800b002c009808d0036001400b83210026025c0a78593001a184c044806d040e08f4074801108ea008c0354017829e004c00085b9040e006c04b8093010e3cd42ab82e48027053c00e801314c600540028321002e003411e8928804703cc7ba40218036326a00ec14f003600042dc802f01fe081c79a81cf0ec233ec2ab82cc802f00740058cf0800b00140a780010b72164c01d4005829e001410390c9000216e400b859b0aae021a00bc005040e4324037400b8036002c04b8017003b004c0a74017801600ca00ac0290001002e0a7854f0b7e07a400582a3040e07a433a84a123921fcc35c4013800a081c864400980fa0002003c01b00ad000e00e803c8003006c0018001029e0024003802b012d001e00380030002053c004802b00aa01aa003c00300021424004814f0d2e00ac01b4003800607e400680068003006c000800303b60024016802102b2004c0468c6d19360b4c5ce882f222a009428787690ec600e429b87bb01b9004e00980d30c9a03a2009c003002a006c2f4800303b6002434b82d30ec21dac3b686a7002e004a010c0010006008404e80d3002a043a010c01b0006076c16987610eda000402b8b4f002e024c07f800303b60b4c3b0876d002e002434b80130ec9005e0a7800900c21d0c5434015803607d430980bf06ce00341d640018036005400b80570c2a000c10181db0042024c16980ff0a221d847f9876d004602fc00092a706f201ac07993188047006c00181f51aa6053c004808104220014103881321f6019c1918319276a18ac92b8ea68043006c00a805700060ffc120814f03b6002401686970ce6096c3ae82d3173a20bc28b818108760a1c3b090810182012c01180ad0e8e183c2f18745090e038200bc14f0012023412d8517017a043a00ac00303b6002401681590112023488a80830049000e00a8003029e07641de814f0b7e00240158080802b008400a8021013a034c0a78009011a005c6684021829e0084004803519ca00140134035800600d401f8080806b00240a780210006096c28b8ca700460184300858b0c9e034c01a91a9043a1d7201ac009000a081459f8a87034a022452c4023803602f42f4402180060084011801b00121a5c0a7808d007e020400081170bd200d201fc00d0401008e00d80210006002434b856b029e46ec0ec85bf2102020406485e901ca1d1a010c329001100568e686b100c9000e02a800302b2005401180210036053c2f480090d2e023401bc1011521008e00d814f0bd2002434b8023006a045c6a980810c56084410380051ef500d608393dd00dd008e0018159002a00860a78017001100560a78009005a00840358025194e07a45988cd1022e189c17c858c8007006c0048003192200840a7806b149a03fc65381cf006e2cc417c811719a1000e00d8015029e17a403286b10006043c0f4849d1eb2008c0d280868047002401a80928007162c00680030a4d002665f801b00aa17a4004814f19e207a4781901a80130154020814f001200fc006809f008200246a980150422010c30980af0d6603dc0c782b70045010e00d8ce101be11d47f08f7701e601e2011c01b00824cb40ed8613245a00242f482d30ed61a9c011801b0c2602bc35980f719c2063c06f84751fc203cc1ac4023803641dc011913b265d0026309809d0ac2049408b80bf0d521acc1b380f70ff20024081844919c201a40d28a628083006c0a780550bd22d2c3cf93dc807f0034027403b80d233dc10f8b4a807303043b7883d165241e495b92430506048201bc32905aa073c3b087631fe61db43c292b724862ca41a2800508760a1c0c580c102a6031429486248067006c656401f83b2007a018c09f1652490c08f916480230044035402b83d21d741948005237607a412d8761173a10ec3b68181050e030483c80c5043642bc312400583c60012005c42f05a5001600586230d2e00c419490790056073c3b787710b7e1d8c3c382d3068a15c407180048017002c018c61b010d002e19480fd0c3618843118593029e081c04383290e861dbc3b887630ef21e1c169834503b6077410e8043056a0aac12d83290302073c00a81290016006c44e815f01060572005c61300620bdc0488319126209d413e80ad21fe1b6c019830900163c2a019c00b1ee100c64988ba10f2e4c82016c129002900ae2a783290ce20b8c3b987e10b39000e09b80028053028c00140058a9e00a40f780c1005607b419486730d2e00b4026800505ce07cc2c6876f0ee6186c3ce88110fc20ae437a859d0eae1d7c37185710ae609ec8f187ad01b214cc24f84e50a2a0714082402d8182026c014402b830210ec28d92b7107a20fc3b1877105aa2ca4095841480530ca488a92430fd223e40f6883d041205f4060876305aa458441a9314804b4454417875d173a0604025802a803b120c050801d19e2) (q (ReplayFast.packedGroup 3 0x53c0158ce480070034000c005000600040a7807f000e020400c8cf6800f001c009808f0006000403f800501b6005c00180011bbe01fc00280810006000403f8005003a003c00a801a800f000c000807f000a001c0798cd4803b000c000807f029e46a412d803d0a32189a009c0170d2e000c022800100fe001400e8013150e0464040401d8006000403f80050102006e52c81a519a9005e001800100fe00460028cf6800732fc0a780030016006c00e801101ea33c40308329194e274459c4011803600740088003001633c400b85ef003d005e00b802118d9005e00b82bf173100861ff82652442092200fccf1029e) (ReplayFast.packedGroup 0 0x800900060014008800b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32941 : (runProg 6 (evenMask 217) (s32941,get4 s32941 0) p32941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h16 h26 h27 h28 h30 h56 h64 h68 h80 h84 h90 h91 h99 h107 h108 h109 h110 h117 h120 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s32941 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3809,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4978 u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1925,Z5656,Z1925,Z1925⟩,⟨Z2772,(R Z6694 u108 108),Z2772,Z2772⟩⟩,⟨⟨Z287,(R Z4140 u84 84),Z287,Z287⟩,⟨(R u7 Z1132 7),(R Z5116 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,(R Z5762 u109 109),Z2083,Z2083⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7043 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z460 26),(R Z4628 u109 109),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R Z1472 u25 25) u30 30),(R Z5260 u109 109),(R (R Z1472 u25 25) u30 30),(R (R Z1472 u25 25) u30 30)⟩,⟨(R u62 Z2351 62),Z6030,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3385,Z7290,Z3385,Z3385⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4838,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1724,(R (R Z5548 u56 56) u120 120),Z1724,Z1724⟩,⟨Z2589,Z6380,Z2589,Z2589⟩,⟨Z3613,Z7638,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z996 u4 4) u28 28),Z4996,(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z1963,Z5687,Z1963,Z1963⟩,⟨Z2842,(R Z6897 u108 108),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4244 u56 56) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R (R Z5147 u84 84) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2145,(R (R Z5780 u56 56) u120 120),Z2145,Z2145⟩,⟨(R u62 Z3181 62),Z7099,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4671 u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u126 Z1546 126),(R Z5287 u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2417,Z6104,Z2417,Z2417⟩,⟨Z3443,Z7367,Z3443,Z3443⟩⟩,⟨⟨(R u16 Z771 16),(R Z4877 u109 109),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1753,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1753,Z1753⟩,⟨(R Z2639 u35 35),(R Z6434 u108 108),(R Z2639 u35 35),(R Z2639 u35 35)⟩,⟨Z3677,(R Z7739 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,(R Z5029 u109 109),Z1076,Z1076⟩,⟨(R u71 Z2012 71),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u57 (R Z2948 u25 25) 57) u58 58),Z6924,(R (R u57 (R Z2948 u25 25) 57) u58 58),(R (R u57 (R Z2948 u25 25) 57) u58 58)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4429,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1222,(R Z5178 u84 84),Z1222,Z1222⟩,⟨(R u107 (R u99 Z2230 99) 107),(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨Z3231,(R Z7148 u108 108),Z3231,Z3231⟩⟩,⟨⟨Z615,(R (R (R Z4727 u56 56) u120 120) u127 127),Z615,Z615⟩,⟨Z1606,(R Z5306 u127 127),Z1606,Z1606⟩,⟨Z2488,Z6168,Z2488,Z2488⟩,⟨Z3505,Z7520,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4902 u56 56) u120 120) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 (R u99 Z1808 99) 107),Z5603,(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨Z2674,(R Z6518 u108 108),Z2674,Z2674⟩,⟨Z3726,(R Z7768 u28 28),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4092 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1109,(R (R Z5054 u56 56) u120 120),Z1109,Z1109⟩,⟨(R Z2054 u56 56),Z5733,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2964 121),(R Z6995 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4529,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u27 (R Z1362 u25 25) 27) u28 28),(R Z5234 u127 127),(R (R u27 (R Z1362 u25 25) 27) u28 28),(R (R u27 (R Z1362 u25 25) 27) u28 28)⟩,⟨(R Z2265 u43 43),(R (R (R Z5851 u56 56) u120 120) u127 127),(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3325,Z7204,Z3325,Z3325⟩⟩,⟨⟨Z657,Z4774,Z657,Z657⟩,⟨(R u1 Z1668 1),Z5519,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2535 121),Z6240,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,(R Z7589 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u26 Z873 26),Z4930,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u68 Z1863 68),(R Z5634 u117 117),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6592,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3760,(R Z7844 u108 108),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3824,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u27 Z935 27),(R Z4983 u109 109),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1933,Z5661,Z1933,Z1933⟩,⟨(R u62 Z2789 62),Z6712,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z291,(R (R Z4188 u84 84) u127 127),Z291,Z291⟩,⟨(R u7 Z1141 7),(R Z5122 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2100 57),(R (R Z5767 u109 109) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3106,Z7054,Z3106,Z3106⟩⟩,⟨⟨Z473,(R (R (R Z4639 u56 56) u109 109) u120 120),Z473,Z473⟩,⟨Z1487,(R (R Z5265 u56 56) u120 120),Z1487,Z1487⟩,⟨(R u62 Z2360 62),Z6040,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3412,(R Z7328 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4846 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1734,(R (R (R Z5563 u56 56) u109 109) u120 120),Z1734,Z1734⟩,⟨Z2607,Z6392,Z2607,Z2607⟩,⟨Z3618,(R (R Z7648 u28 28) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨Z1038,Z5005,Z1038,Z1038⟩,⟨(R Z1974 u110 110),(R Z5692 u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2850 u56 56),Z6901,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z322 71),Z4369,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1177,(R (R Z5153 u84 84) u117 117),Z1177,Z1177⟩,⟨Z2154,(R (R Z5785 u117 117) u127 127),Z2154,Z2154⟩,⟨(R u126 Z3195 126),(R Z7114 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z546,(R (R Z4684 u56 56) u120 120),Z546,Z546⟩,⟨(R u27 Z1560 27),(R (R Z5291 u109 109) u127 127),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2427 u43 43),Z6122,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3456,(R Z7394 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u16 Z777 16),Z4883,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1758,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1758,Z1758⟩,⟨(R u99 Z2647 99),Z6452,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3692,(R Z7745 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3984,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,(R (R Z5035 u109 109) u127 127),Z1082,Z1082⟩,⟨(R u71 Z2019 71),Z5711,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2952 121),(R Z6955 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4453 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5182 u84 84) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R u107 Z2238 107) u108 108),(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R Z3235 u64 64),(R Z7163 u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z625,Z4737,Z625,Z625⟩,⟨Z1637,(R (R Z5310 u56 56) u120 120),Z1637,Z1637⟩,⟨(R (R Z2504 u80 80) u110 110),Z6184,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3521,(R (R Z7527 u28 28) u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z843 65),(R Z4910 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1830,Z5611,Z1830,Z1830⟩,⟨Z2681,(R Z6536 u28 28),Z2681,Z2681⟩,⟨Z3735,(R Z7787 u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4104,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1115,(R Z5060 u84 84),Z1115,Z1115⟩,⟨Z2058,(R Z5737 u127 127),Z2058,Z2058⟩,⟨Z3018,(R Z7000 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4543 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1439,(R (R Z5244 u56 56) u120 120),Z1439,Z1439⟩,⟨Z2299,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2299,Z2299⟩,⟨Z3331,(R Z7244 u108 108),Z3331,Z3331⟩⟩,⟨⟨(R Z677 u30 30),(R Z4780 u117 117),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1692 65),(R Z5528 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),(R Z6256 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3569,(R Z7594 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u26 Z879 26),Z4935,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1888,(R Z5639 u117 117),Z1888,Z1888⟩,⟨Z2725,Z6622,Z2725,Z2725⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3835,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z4987 u117 117),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1947,(R Z5668 u117 117),Z1947,Z1947⟩,⟨(R u126 Z2815 126),Z6888,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z295,(R Z4221 u109 109),Z295,Z295⟩,⟨(R u7 Z1148 7),(R Z5131 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),(R (R Z5771 u56 56) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3121 u108 108),Z7059,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z484,(R Z4644 u109 109),Z484,Z484⟩,⟨Z1497,Z5270,Z1497,Z1497⟩,⟨(R u62 Z2367 62),Z6056,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3420,Z7334,Z3420,Z3420⟩⟩,⟨⟨(R u71 Z745 71),Z4853,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1741,(R Z5568 u117 117),Z1741,Z1741⟩,⟨Z2612,Z6408,Z2612,Z2612⟩,⟨Z3637,(R Z7689 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3876,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1049,(R Z5011 u127 127),Z1049,Z1049⟩,⟨(R u7 Z1981 7),(R Z5697 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6913 u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4392 u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1193,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1193,Z1193⟩,⟨(R Z2161 u58 58),(R (R Z5819 u109 109) u117 117),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u126 Z3201 126),(R Z7132 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u16 Z559 16),(R (R (R Z4709 u56 56) u117 117) u120 120),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨Z1581,(R (R Z5295 u56 56) u120 120),Z1581,Z1581⟩,⟨Z2454,Z6138,Z2454,Z2454⟩,⟨Z3471,Z7504,Z3471,Z3471⟩⟩,⟨⟨(R u16 Z781 16),(R Z4890 u117 117),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1762,Z5592,Z1762,Z1762⟩,⟨(R u99 Z2656 99),(R Z6480 u108 108),(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3706,(R (R Z7755 u28 28) u108 108),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),(R Z4052 u84 84),(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R Z1097 u30 30),(R Z5041 u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2030,(R Z5716 u127 127),Z2030,Z2030⟩,⟨(R u121 Z2956 121),(R Z6972 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4468 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5189 u84 84) u117 117) u127 127),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2256,(R (R Z5840 u56 56) u120 120),Z2256,Z2256⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7169 u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z647 u109 109),Z4745,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1650,Z5510,Z1650,Z1650⟩,⟨(R u57 Z2512 57),Z6200,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3531,Z7536,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z851 65),(R Z4916 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1847 99),Z5615,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2695,(R (R Z6554 u28 28) u108 108),Z2695,Z2695⟩,⟨Z3741,Z7796,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4112 u56 56) u120 120),Z247,Z247⟩,⟨Z1121,(R Z5067 u84 84),Z1121,Z1121⟩,⟨Z2071,(R (R Z5744 u56 56) u120 120),Z2071,Z2071⟩,⟨(R u57 Z3029 57),Z7011,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4567,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z5248,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2308,(R (R (R Z5861 u56 56) u120 120) u127 127),Z2308,Z2308⟩,⟨Z3341,Z7260,Z3341,Z3341⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z4815,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5537,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2573,Z6276,Z2573,Z2573⟩,⟨Z3575,Z7603,Z3575,Z3575⟩⟩,⟨⟨Z887,Z4968,Z887,Z887⟩,⟨Z1897,(R Z5646 u127 127),Z1897,Z1897⟩,⟨Z2732,Z6664,Z2732,Z2732⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z974,Z4991,Z974,Z974⟩,⟨Z1951,(R (R Z5683 u109 109) u117 117),Z1951,Z1951⟩,⟨Z2825,Z6892,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z310 7),(R Z4239 u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1163 71),(R (R Z5140 u84 84) u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2136,(R Z5775 u117 117),Z2136,Z2136⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7087,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4663 u56 56) u120 120),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u126 Z1535 126),Z5275,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2404,(R Z6086 u108 108),Z2404,Z2404⟩,⟨Z3427,(R (R Z7358 u28 28) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4865 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1749,(R (R Z5574 u56 56) u120 120),Z1749,Z1749⟩,⟨(R Z2634 u35 35),Z6416,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3670,(R Z7695 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3880,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1072 u117 117),(R Z5017 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1993 7),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),Z6920,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z334,(R Z4408 u117 117),Z334,Z334⟩,⟨(R Z1205 u56 56),(R Z5173 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2185 u108 108) u110 110),(R (R Z5824 u109 109) u117 117),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨(R u126 Z3208 126),Z7140,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4720 u117 117) u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5300 u56 56) u120 120),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u16 Z2463 16),(R Z6154 u108 108),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3498,(R Z7512 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z811,(R (R (R Z4898 u56 56) u117 117) u120 120),Z811,Z811⟩,⟨(R u107 (R u99 Z1796 99) 107),Z5598,(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨Z2666,(R Z6496 u28 28),Z2666,Z2666⟩,⟨Z3712,(R Z7762 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z4072,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1104,(R (R Z5048 u56 56) u120 120),Z1104,Z1104⟩,⟨Z2048,(R (R (R Z5729 u56 56) u109 109) u120 120),Z2048,Z2048⟩,⟨(R u121 Z2960 121),(R Z6988 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4485,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5224,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2260,(R (R (R Z5847 u56 56) u117 117) u120 120),Z2260,Z2260⟩,⟨Z3321,(R Z7184 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z652,(R Z4750 u127 127),Z652,Z652⟩,⟨(R Z1657 u80 80),Z5515,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u57 Z2521 57),(R Z6220 u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3547,(R Z7562 u108 108),Z3547,Z3547⟩⟩,⟨⟨Z859,Z4924,Z859,Z859⟩,⟨(R u99 (R u68 Z1854 68) 99),(R (R (R Z5629 u56 56) u109 109) u120 120),(R u99 (R u68 Z1854 68) 99),(R u99 (R u68 Z1854 68) 99)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6572,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3754,Z7815,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z269,(R Z4121 u84 84),Z269,Z269⟩,⟨Z1126,(R (R Z5072 u84 84) u127 127),Z1126,Z1126⟩,⟨(R Z2079 u120 120),(R (R Z5750 u56 56) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7030,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4588 u127 127),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1461,(R (R Z5255 u56 56) u120 120),Z1461,Z1461⟩,⟨Z2318,(R (R (R Z5869 u56 56) u117 117) u120 120),Z2318,Z2318⟩,⟨Z3376,Z7270,Z3376,Z3376⟩⟩,⟨⟨Z705,(R (R Z4823 u56 56) u120 120),Z705,Z705⟩,⟨Z1712,(R Z5543 u109 109),Z1712,Z1712⟩,⟨(R Z2582 u58 58),Z6360,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3591,(R Z7629 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4973,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R (R Z5651 u56 56) u120 120) u127 127),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2741,Z6680,Z2741,Z2741⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3811,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z917,Z4979,Z917,Z917⟩,⟨Z1928,Z5657,Z1928,Z1928⟩,⟨(R u62 Z2777 62),(R Z6700 u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z288,(R (R (R Z4177 u56 56) u84 84) u120 120),Z288,Z288⟩,⟨(R u7 Z1135 7),(R Z5117 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),(R (R Z5764 u109 109) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7048,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z462,(R (R Z4635 u109 109) u117 117),Z462,Z462⟩,⟨Z1475,Z5261,Z1475,Z1475⟩,⟨(R u62 Z2354 62),Z6032,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3386,Z7308,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),(R Z4841 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1726,(R Z5550 u127 127),Z1726,Z1726⟩,⟨Z2590,Z6382,Z2590,Z2590⟩,⟨Z3614,(R Z7639 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R (R Z4999 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1966,(R Z5689 u117 117),Z1966,Z1966⟩,⟨Z2843,Z6898,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z318 71),Z4248,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R (R Z5149 u84 84) u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2147,(R Z5782 u127 127),Z2147,Z2147⟩,⟨(R u62 Z3182 62),Z7102,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4677 u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1553,(R (R Z5288 u109 109) u117 117),Z1553,Z1553⟩,⟨(R Z2423 u43 43),Z6108,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3445,Z7369,Z3445,Z3445⟩⟩,⟨⟨(R u16 Z772 16),(R (R Z4879 u109 109) u117 117),(R u16 Z772 16),(R u16 Z772 16)⟩,⟨Z1755,(R Z5582 u117 117),Z1755,Z1755⟩,⟨(R u99 Z2642 99),(R Z6436 u108 108),(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3689,(R Z7742 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,(R (R Z5032 u109 109) u117 117),Z1077,Z1077⟩,⟨(R u71 Z2013 71),(R Z5707 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2949 121),(R Z6928 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4431,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R Z1229 u84 84),(R (R Z5179 u84 84) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 (R u99 Z2232 99) 107),(R (R Z5833 u109 109) u117 117),(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨(R Z3232 u64 64),Z7150,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z620,(R (R (R Z4728 u56 56) u120 120) u127 127),Z620,Z620⟩,⟨(R u16 Z1614 16),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6172,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3512,(R Z7522 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u1 Z827 1),(R Z4904 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R Z5605 u56 56) u120 120),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2675,Z6524,Z2675,Z2675⟩,⟨Z3729,Z7771,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4093,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1110,(R (R (R Z5055 u56 56) u120 120) u127 127),Z1110,Z1110⟩,⟨(R Z2055 u56 56),(R Z5734 u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6996 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4531,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),Z5237,(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R u27 (R Z1363 u25 25) 27) u28 28)⟩,⟨(R Z2267 u43 43),(R Z5852 u127 127),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3326,(R Z7205 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z659,(R Z4776 u109 109),Z659,Z659⟩,⟨(R u1 Z1677 1),(R Z5520 u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2541 121),Z6244,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3564,(R Z7591 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u26 Z875 26),Z4931,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1871,(R (R Z5635 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2720,Z6596,Z2720,Z2720⟩,⟨Z3762,Z7848,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z940,Z4984,Z940,Z940⟩,⟨Z1934,(R Z5664 u109 109),Z1934,Z1934⟩,⟨(R u62 Z2790 62),Z6884,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z292,Z4199,Z292,Z292⟩,⟨(R u7 Z1143 7),(R (R Z5123 u84 84) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2102 57),Z5768,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3115,Z7055,Z3115,Z3115⟩⟩,⟨⟨Z477,(R (R (R Z4640 u56 56) u109 109) u120 120),Z477,Z477⟩,⟨Z1490,Z5266,Z1490,Z1490⟩,⟨(R u62 Z2362 62),Z6046,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3413,Z7330,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z723 7),(R Z4848 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1736,(R Z5564 u109 109),Z1736,Z1736⟩,⟨Z2608,Z6394,Z2608,Z2608⟩,⟨Z3619,(R Z7650 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1044,(R Z5008 u117 117),Z1044,Z1044⟩,⟨(R Z1975 u110 110),Z5693,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6903,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),Z4371,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1182,Z1182⟩,⟨(R Z2157 u58 58),(R (R Z5786 u56 56) u120 120),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u126 Z3197 126),Z7120,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u16 Z547 16),(R (R Z4699 u56 56) u120 120),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R u27 Z1566 27),Z5292,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u107 Z2432 107),Z6126,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3458,(R Z7491 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u16 Z778 16),(R Z4885 u117 117),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1759,(R Z5586 u127 127),Z1759,Z1759⟩,⟨(R u99 Z2649 99),Z6460,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3694,(R Z7746 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4021,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1086,Z5036,Z1086,Z1086⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5713 u117 117),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2953 121),Z6957,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4459 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5184 u56 56) u84 84) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2253,(R (R Z5837 u109 109) u127 127),Z2253,Z2253⟩,⟨(R u126 Z3302 126),Z7165,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z628,Z4739,Z628,Z628⟩,⟨Z1639,(R (R (R Z5311 u56 56) u120 120) u127 127),Z1639,Z1639⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),Z6188,(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3522,(R Z7528 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z845 65),(R Z4911 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1832,Z5612,Z1832,Z1832⟩,⟨Z2682,(R Z6538 u28 28),Z2682,Z2682⟩,⟨Z3737,Z7788,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4105 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1116,(R Z5063 u84 84),Z1116,Z1116⟩,⟨Z2061,(R Z5739 u117 117),Z2061,Z2061⟩,⟨(R u57 Z3019 57),Z7001,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4544 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z5245,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2300,(R Z5858 u117 117),Z2300,Z2300⟩,⟨Z3333,(R (R Z7253 u28 28) u108 108),Z3333,Z3333⟩⟩,⟨⟨Z683,(R (R Z4781 u56 56) u120 120),Z683,Z683⟩,⟨(R u65 Z1694 65),(R (R Z5529 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,Z6260,Z2560,Z2560⟩,⟨Z3570,(R Z7595 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u26 Z881 26),(R Z4936 u127 127),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1893,(R (R Z5640 u56 56) u120 120),Z1893,Z1893⟩,⟨Z2726,Z6628,Z2726,Z2726⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3837,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R Z4988 u56 56) u120 120),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1948,(R (R Z5669 u56 56) u120 120),Z1948,Z1948⟩,⟨(R u126 Z2816 126),Z6889,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z296,(R Z4224 u109 109),Z296,Z296⟩,⟨(R u7 Z1149 7),(R Z5132 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),Z5772,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3123 u108 108),Z7063,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4647 u109 109) u127 127),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1498,Z5271,Z1498,Z1498⟩,⟨(R u62 Z2368 62),Z6060,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3422,(R Z7349 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4856 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1743,(R (R Z5569 u56 56) u120 120),Z1743,Z1743⟩,⟨Z2613,(R Z6410 u28 28),Z2613,Z2613⟩,⟨Z3641,(R Z7692 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3877,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1051,(R Z5013 u109 109),Z1051,Z1051⟩,⟨(R u7 Z1986 7),(R (R Z5699 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6915,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4400,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1196,(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),Z1196,Z1196⟩,⟨(R Z2162 u58 58),(R (R (R Z5820 u56 56) u109 109) u120 120),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u126 Z3203 126),(R (R Z7133 u28 28) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1582,Z5296,Z1582,Z1582⟩,⟨(R u16 Z2458 16),Z6146,(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3472,Z7507,Z3472,Z3472⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4891 u56 56) u120 120),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1763,(R Z5594 u117 117),Z1763,Z1763⟩,⟨(R u99 Z2658 99),Z6484,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3707,(R Z7757 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z4056,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R Z1098 u30 30),(R Z5043 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2035,(R Z5725 u109 109),Z2035,Z2035⟩,⟨(R u121 Z2957 121),Z6976,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,Z4469,Z387,Z387⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R Z5190 u56 56) u84 84) u120 120),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2257,(R Z5843 u117 117),Z2257,Z2257⟩,⟨Z3318,Z7172,Z3318,Z3318⟩⟩,⟨⟨(R Z649 u109 109),Z4746,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R Z1653 u80 80),Z5511,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u57 Z2515 57),Z6204,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3534,Z7544,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4917 u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 (R u68 Z1848 68) 99),(R Z5616 u127 127),(R u99 (R u68 Z1848 68) 99),(R u99 (R u68 Z1848 68) 99)⟩,⟨Z2700,(R Z6560 u28 28),Z2700,Z2700⟩,⟨Z3747,Z7803,Z3747,Z3747⟩⟩⟩,⟨⟨⟨Z263,Z4116,Z263,Z263⟩,⟨Z1123,(R (R Z5069 u84 84) u117 117),Z1123,Z1123⟩,⟨Z2074,(R (R (R Z5747 u56 56) u117 117) u120 120),Z2074,Z2074⟩,⟨(R u57 (R u27 Z3031 27) 57),Z7014,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨Z436,(R (R Z4577 u56 56) u120 120),Z436,Z436⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5250 u109 109),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2310,(R (R (R Z5863 u56 56) u117 117) u120 120),Z2310,Z2310⟩,⟨Z3372,(R Z7261 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z4816,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5538 u117 117),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2576,Z6284,Z2576,Z2576⟩,⟨Z3577,(R Z7608 u108 108),Z3577,Z3577⟩⟩,⟨⟨Z897,Z4969,Z897,Z897⟩,⟨Z1898,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1898,Z1898⟩,⟨Z2735,Z6672,Z2735,Z2735⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z977,Z4992,Z977,Z977⟩,⟨Z1954,(R (R (R Z5684 u56 56) u109 109) u120 120),Z1954,Z1954⟩,⟨Z2836,Z6893,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z313 7),(R Z4240 u117 117),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u71 Z1165 71),(R Z5141 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2140,(R (R Z5776 u56 56) u120 120),Z2140,Z2140⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7090,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4664 u56 56) u120 120),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u126 Z1536 126),(R Z5276 u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2409,Z6092,Z2409,Z2409⟩,⟨Z3428,(R Z7360 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u16 Z761 16),Z4866,(R u16 Z761 16),(R u16 Z761 16)⟩,⟨Z1750,(R Z5576 u127 127),Z1750,Z1750⟩,⟨Z2635,Z6420,Z2635,Z2635⟩,⟨Z3671,(R Z7696 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3881,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1073 u117 117),(R (R Z5018 u56 56) u120 120),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1997 7),(R Z5703 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2942 57),Z6921,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R Z4411 u56 56) u120 120),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R Z1206 u56 56),(R (R Z5174 u84 84) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2187 u110 110),(R (R (R Z5825 u56 56) u109 109) u120 120),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7141 u108 108),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R Z4721 u56 56) u120 120),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R Z1603 u127 127),Z5301,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u16 Z2467 16),(R Z6156 u108 108),(R u16 Z2467 16),(R u16 Z2467 16)⟩,⟨Z3500,Z7514,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z814 1),(R Z4899 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1797 99),(R Z5600 u109 109),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2668,Z6500,Z2668,Z2668⟩,⟨Z3713,(R (R Z7764 u28 28) u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u67 67) 68) u84 84),Z4081,(R (R u68 (R Z191 u67 67) 68) u84 84),(R (R u68 (R Z191 u67 67) 68) u84 84)⟩,⟨Z1105,(R (R (R Z5051 u56 56) u117 117) u120 120),Z1105,Z1105⟩,⟨(R Z2051 u56 56),(R Z5730 u109 109),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u121 Z2961 121),Z6990,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4504 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u27 Z1358 27),(R Z5227 u109 109),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2261,(R Z5848 u117 117),Z2261,Z2261⟩,⟨Z3322,Z7185,Z3322,Z3322⟩⟩,⟨⟨(R u16 Z653 16),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R Z1658 u80 80),Z5516,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u57 Z2522 57),Z6224,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3548,(R Z7568 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z864,Z4926,Z864,Z864⟩,⟨Z1856,(R Z5630 u109 109),Z1856,Z1856⟩,⟨(R (R Z2715 u84 84) u120 120),Z6580,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3756,Z7817,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z270,(R Z4123 u84 84),Z270,Z270⟩,⟨Z1127,(R (R Z5111 u84 84) u117 117),Z1127,Z1127⟩,⟨(R Z2080 u120 120),(R (R (R Z5751 u56 56) u120 120) u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7032 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4621 u109 109),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R (R Z1469 u25 25) u30 30),Z5256,(R (R Z1469 u25 25) u30 30),(R (R Z1469 u25 25) u30 30)⟩,⟨Z2319,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z2319,Z2319⟩,⟨Z3380,Z7281,Z3380,Z3380⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4828,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1713,Z5544,Z1713,Z1713⟩,⟨(R Z2584 u58 58),(R Z6362 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3593,Z7632,Z3593,Z3593⟩⟩,⟨⟨(R Z913 u84 84),(R Z4975 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5652 u127 127),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2743,Z6682,Z2743,Z2743⟩,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3818,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z919 27),Z4980,(R u27 Z919 27),(R u27 Z919 27)⟩,⟨Z1930,(R Z5659 u117 117),Z1930,Z1930⟩,⟨(R u62 Z2780 62),Z6708,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z289,(R (R (R Z4179 u56 56) u84 84) u120 120),Z289,Z289⟩,⟨(R u7 Z1137 7),(R Z5120 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2091 57),(R (R (R Z5765 u56 56) u109 109) u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7049 u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z467,(R (R Z4636 u109 109) u117 117),Z467,Z467⟩,⟨Z1484,Z5262,Z1484,Z1484⟩,⟨(R u62 Z2356 62),Z6036,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3388,Z7309,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),Z4843,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,(R Z5559 u109 109),Z1729,Z1729⟩,⟨Z2598,Z6384,Z2598,Z2598⟩,⟨Z3615,Z7641,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3864,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1024,Z5000,Z1024,Z1024⟩,⟨(R Z1971 u110 110),(R (R Z5690 u56 56) u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2848 u56 56),Z6899,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4251 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),(R Z5150 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2149,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2149,Z2149⟩,⟨(R u62 Z3191 62),(R Z7103 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4679 u117 117),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u27 Z1554 27),(R (R (R Z5289 u56 56) u109 109) u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2425,Z6114,Z2425,Z2425⟩,⟨Z3446,Z7375,Z3446,Z3446⟩⟩,⟨⟨(R u16 Z774 16),(R (R (R Z4880 u56 56) u109 109) u120 120),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1756,(R (R Z5583 u117 117) u127 127),Z1756,Z1756⟩,⟨(R u99 Z2645 99),Z6440,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3690,(R Z7743 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,(R (R (R Z5033 u56 56) u109 109) u120 120),Z1079,Z1079⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5709 u109 109),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2950 121),(R Z6949 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4439 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5180 u56 56) u84 84) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u107 (R u99 Z2233 99) 107),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨(R Z3233 u64 64),Z7158,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z621,(R Z4732 u127 127),Z621,Z621⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5308 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),Z6178,(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3517,(R Z7523 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z830 1),(R Z4908 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1818,(R Z5609 u109 109),Z1818,Z1818⟩,⟨Z2676,Z6532,Z2676,Z2676⟩,⟨Z3732,(R Z7772 u108 108),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4096,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1113,(R Z5056 u127 127),Z1113,Z1113⟩,⟨(R Z2056 u56 56),(R (R Z5735 u56 56) u120 120),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6997 u28 28) u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4540 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),Z5241,(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩,⟨Z2296,(R (R Z5854 u56 56) u120 120),Z2296,Z2296⟩,⟨Z3327,(R Z7217 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u16 Z663 16),Z4777,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u1 Z1678 1),Z5522,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2542 121),Z6248,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3566,(R Z7592 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z877,(R Z4933 u117 117),Z877,Z877⟩,⟨Z1879,(R Z5637 u127 127),Z1879,Z1879⟩,⟨Z2722,Z6600,Z2722,Z2722⟩,⟨Z3763,(R Z7849 u108 108),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z4985,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1937,Z5665,Z1937,Z1937⟩,⟨(R u62 Z2792 62),Z6885,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z293,Z4203,Z293,Z293⟩,⟨(R u7 Z1145 7),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2105 u43 43),Z5769,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R Z3118 u108 108),Z7056,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z479,(R Z4641 u109 109),Z479,Z479⟩,⟨Z1495,(R Z5267 u127 127),Z1495,Z1495⟩,⟨(R u62 Z2364 62),Z6048,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3415,Z7332,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z725 7),Z4849,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1739,(R (R Z5565 u109 109) u127 127),Z1739,Z1739⟩,⟨Z2610,Z6400,Z2610,Z2610⟩,⟨Z3620,(R Z7651 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1046,(R (R Z5009 u56 56) u120 120),Z1046,Z1046⟩,⟨(R Z1976 u110 110),(R (R Z5695 u56 56) u120 120),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6905,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4380,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1184,(R (R Z5156 u84 84) u127 127),Z1184,Z1184⟩,⟨(R Z2159 u58 58),(R (R (R Z5787 u56 56) u120 120) u127 127),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u126 Z3199 126),Z7123,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z550,(R (R Z4700 u56 56) u120 120),Z550,Z550⟩,⟨(R u27 Z1571 27),Z5293,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u107 Z2434 107),(R Z6131 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3469,Z7495,Z3469,Z3469⟩⟩,⟨⟨(R u16 Z779 16),(R (R Z4886 u56 56) u120 120),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1760,Z5588,Z1760,Z1760⟩,⟨(R u99 Z2651 99),Z6472,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3696,(R Z7747 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4028,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R (R Z5039 u56 56) u120 120),Z1088,Z1088⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R Z5714 u56 56) u120 120),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2954 121),Z6958,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R Z4460 u56 56) u120 120),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u121 Z1279 121),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2254,Z5838,Z2254,Z2254⟩,⟨(R u126 Z3303 126),Z7166,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z631,Z4741,Z631,Z631⟩,⟨Z1641,(R Z5312 u127 127),Z1641,Z1641⟩,⟨Z2507,Z6192,Z2507,Z2507⟩,⟨Z3524,(R Z7529 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4913 u84 84) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1835,(R Z5613 u117 117),Z1835,Z1835⟩,⟨Z2686,(R Z6548 u28 28),Z2686,Z2686⟩,⟨Z3738,(R Z7791 u108 108),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4108 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1118,(R (R Z5065 u84 84) u109 109),Z1118,Z1118⟩,⟨Z2067,(R (R Z5740 u56 56) u120 120),Z2067,Z2067⟩,⟨(R u57 Z3020 57),Z7004,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4552 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5246 u127 127),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2302,(R (R Z5859 u117 117) u127 127),Z2302,Z2302⟩,⟨Z3337,(R Z7255 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z695,(R Z4783 u127 127),Z695,Z695⟩,⟨(R u65 Z1695 65),Z5530,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2567,Z6264,Z2567,Z2567⟩,⟨Z3572,(R Z7596 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u26 Z882 26),Z4966,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1894,(R Z5642 u127 127),Z1894,Z1894⟩,⟨Z2729,Z6656,Z2729,Z2729⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3841,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z969 u67 67) u91 91),Z4989,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1949,Z5670,Z1949,Z1949⟩,⟨(R u126 Z2818 126),Z6890,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z298,Z4228,Z298,Z298⟩,⟨(R u71 Z1158 71),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5773 u127 127),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3124,(R Z7064 u108 108),Z3124,Z3124⟩⟩,⟨⟨Z488,(R (R Z4648 u109 109) u127 127),Z488,Z488⟩,⟨Z1499,(R Z5273 u117 117),Z1499,Z1499⟩,⟨Z2370,Z6068,Z2370,Z2370⟩,⟨Z3424,(R Z7353 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z748 71),(R Z4860 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1744,Z5570,Z1744,Z1744⟩,⟨Z2620,(R Z6411 u28 28),Z2620,Z2620⟩,⟨Z3663,(R (R Z7693 u28 28) u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1054,Z5014,Z1054,Z1054⟩,⟨(R u7 Z1987 7),Z5700,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2938 57),Z6918,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4404,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1199,(R (R (R Z5171 u84 84) u109 109) u127 127),Z1199,Z1199⟩,⟨Z2171,(R Z5821 u109 109),Z2171,Z2171⟩,⟨(R u126 Z3204 126),(R Z7135 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z575,(R (R (R Z4712 u56 56) u117 117) u120 120),Z575,Z575⟩,⟨(R Z1600 u91 91),(R Z5297 u127 127),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2459,Z6148,Z2459,Z2459⟩,⟨Z3475,(R Z7508 u108 108),Z3475,Z3475⟩⟩,⟨⟨(R u16 Z783 16),(R Z4893 u127 127),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1764,(R (R Z5595 u56 56) u120 120),Z1764,Z1764⟩,⟨(R u99 Z2659 99),Z6488,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3708,(R (R Z7759 u28 28) u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u67 67) 68) u84 84),Z4069,(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R u68 (R Z188 u67 67) 68) u84 84)⟩,⟨(R Z1101 u30 30),(R (R Z5044 u56 56) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2041,(R Z5726 u109 109),Z2041,Z2041⟩,⟨(R u121 Z2958 121),(R Z6978 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4473,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2258,(R (R Z5844 u56 56) u120 120),Z2258,Z2258⟩,⟨Z3319,(R Z7178 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4748 u56 56) u120 120),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1655 u80 80),(R Z5513 u109 109),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u57 Z2516 57),Z6212,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3545,(R Z7557 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1850 99),(R Z5625 u109 109),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2706,(R Z6562 u28 28),Z2706,Z2706⟩,⟨Z3750,Z7806,Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z267,(R Z4119 u127 127),Z267,Z267⟩,⟨Z1124,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1124,Z1124⟩,⟨(R Z2077 u120 120),(R Z5748 u117 117),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 (R u27 Z3033 27) 57),Z7022,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨Z440,(R (R Z4579 u56 56) u120 120),Z440,Z440⟩,⟨(R (R Z1446 u84 84) u90 90),Z5251,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2313,(R (R Z5866 u56 56) u120 120),Z2313,Z2313⟩,⟨Z3373,Z7262,Z3373,Z3373⟩⟩,⟨⟨(R Z703 u110 110),(R Z4818 u109 109),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1703 65),(R (R Z5539 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2579,Z6292,Z2579,Z2579⟩,⟨Z3579,(R Z7623 u108 108),Z3579,Z3579⟩⟩,⟨⟨Z909,(R Z4971 u109 109),Z909,Z909⟩,⟨(R Z1919 u109 109),(R (R Z5649 u117 117) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2738,(R Z6674 u108 108),Z2738,Z2738⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z983,(R Z4994 u109 109),Z983,Z983⟩,⟨Z1957,(R Z5685 u109 109),Z1957,Z1957⟩,⟨Z2839,Z6895,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4241 u56 56) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2141,Z5777,Z2141,Z2141⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7091 u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z492 u90 90),Z4665,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u126 Z1541 126),(R Z5285 u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2411,Z6094,Z2411,Z2411⟩,⟨Z3430,Z7364,Z3430,Z3430⟩⟩,⟨⟨(R u16 Z768 16),(R Z4867 u127 127),(R u16 Z768 16),(R u16 Z768 16)⟩,⟨Z1751,(R Z5577 u117 117),Z1751,Z1751⟩,⟨(R Z2637 u35 35),Z6428,(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3672,Z7707,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3882,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1074 u117 117),Z5019,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2007 71),(R (R Z5704 u117 117) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2943 57),(R Z6922 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4412 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1207 u56 56),(R (R (R Z5175 u56 56) u84 84) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2188 u108 108) u110 110),(R (R (R Z5829 u56 56) u109 109) u120 120),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3228,Z7146,Z3228,Z3228⟩⟩,⟨⟨Z599,(R (R Z4723 u56 56) u120 120),Z599,Z599⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5302 u127 127),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u16 Z2472 16),Z6162,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3501,Z7517,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4900 u117 117) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 (R u99 Z1799 99) 107),Z5601,(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨Z2669,Z6512,Z2669,Z2669⟩,⟨Z3715,(R (R Z7765 u28 28) u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z192 u67 67) 68) u84 84),Z4083,(R (R u68 (R Z192 u67 67) 68) u84 84),(R (R u68 (R Z192 u67 67) 68) u84 84)⟩,⟨Z1107,(R Z5052 u117 117),Z1107,Z1107⟩,⟨Z2052,(R (R Z5731 u109 109) u127 127),Z2052,Z2052⟩,⟨(R u121 Z2962 121),(R Z6992 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4523 u109 109),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u27 Z1359 27),(R Z5231 u117 117),(R u27 Z1359 27),(R u27 Z1359 27)⟩,⟨Z2262,(R (R Z5849 u117 117) u127 127),Z2262,Z2262⟩,⟨Z3323,Z7186,Z3323,Z3323⟩⟩,⟨⟨(R u16 Z654 16),Z4771,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1659,(R Z5517 u117 117),Z1659,Z1659⟩,⟨(R u57 Z2524 57),Z6226,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3550,(R Z7578 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u26 Z866 26),Z4927,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u68 Z1857 68),(R (R Z5631 u109 109) u127 127),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2716 u84 84),Z6584,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3757,Z7834,Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z271,(R Z4124 u84 84),Z271,Z271⟩,⟨Z1128,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1128,Z1128⟩,⟨(R Z2081 u120 120),(R Z5752 u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3071,Z7036,Z3071,Z3071⟩⟩,⟨⟨(R u26 Z456 26),(R Z4624 u109 109),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R Z1470 u25 25) u30 30),(R Z5257 u127 127),(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨Z2320,(R (R Z5871 u117 117) u127 127),Z2320,Z2320⟩,⟨Z3382,Z7285,Z3382,Z3382⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z4830 u109 109),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1717,Z5545,Z1717,Z1717⟩,⟨(R Z2585 u58 58),Z6368,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3595,(R Z7633 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4976 u56 56) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5653,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2744,Z6688,Z2744,Z2744⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u27 Z926 27),Z4981,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1931,(R (R Z5660 u56 56) u120 120),Z1931,Z1931⟩,⟨(R u62 Z2781 62),Z6710,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z290,(R (R (R Z4180 u56 56) u84 84) u120 120),Z290,Z290⟩,⟨(R u7 Z1139 7),(R Z5121 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2093 57),(R Z5766 u109 109),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3102,Z7051,Z3102,Z3102⟩⟩,⟨⟨Z470,(R (R (R Z4637 u56 56) u109 109) u120 120),Z470,Z470⟩,⟨Z1485,(R Z5264 u117 117),Z1485,Z1485⟩,⟨(R u62 Z2358 62),Z6038,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3390,(R Z7322 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),(R Z4845 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1732,(R (R Z5562 u109 109) u117 117),Z1732,Z1732⟩,⟨Z2602,(R Z6386 u108 108),Z2602,Z2602⟩,⟨Z3616,(R Z7643 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3866,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1032,Z5002,Z1032,Z1032⟩,⟨(R Z1972 u110 110),Z5691,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2849 u56 56),Z6900,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4252 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R Z5151 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2151,(R Z5784 u117 117),Z2151,Z2151⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7106,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R (R Z4683 u56 56) u120 120),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨Z1557,(R Z5290 u109 109),Z1557,Z1557⟩,⟨(R Z2426 u43 43),Z6120,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3452,(R Z7384 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u16 Z775 16),(R (R Z4882 u109 109) u127 127),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1757,(R (R Z5584 u56 56) u120 120),Z1757,Z1757⟩,⟨Z2646,Z6448,Z2646,Z2646⟩,⟨Z3691,(R (R Z7744 u28 28) u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3898,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1080,(R Z5034 u109 109),Z1080,Z1080⟩,⟨(R u71 Z2018 71),Z5710,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2951 121),Z6950,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z4448,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5181 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u107 (R u99 Z2235 99) 107),(R (R (R Z5835 u56 56) u109 109) u120 120),(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,⟨(R Z3234 u64 64),(R Z7159 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z623,(R Z4733 u84 84),Z623,Z623⟩,⟨Z1634,(R (R Z5309 u117 117) u127 127),Z1634,Z1634⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),Z6180,(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3519,(R Z7526 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z840 65),(R Z4909 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1829,Z5610,Z1829,Z1829⟩,⟨Z2680,(R Z6534 u28 28),Z2680,Z2680⟩,⟨Z3733,Z7775,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4100,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,(R Z5059 u84 84),Z1114,Z1114⟩,⟨Z2057,Z5736,Z2057,Z2057⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6999 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4541 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),(R Z5243 u117 117),(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R u27 (R Z1365 u25 25) 27) u28 28)⟩,⟨Z2297,(R Z5856 u127 127),Z2297,Z2297⟩,⟨Z3328,Z7227,Z3328,Z3328⟩⟩,⟨⟨(R u16 Z665 16),Z4779,(R u16 Z665 16),(R u16 Z665 16)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5525,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u121 Z2547 121),Z6252,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,(R (R Z7593 u28 28) u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u26 Z878 26),(R (R Z4934 u56 56) u120 120),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1885,Z5638,Z1885,Z1885⟩,⟨Z2723,(R Z6614 u108 108),Z2723,Z2723⟩,⟨Z3776,(R Z7851 u108 108),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3833,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z966 u67 67) u84 84),Z4986,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1945,Z5666,Z1945,Z1945⟩,⟨(R Z2795 u56 56),Z6887,(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨Z294,Z4215,Z294,Z294⟩,⟨(R u7 Z1146 7),(R Z5128 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5770 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z3120 u108 108),(R Z7058 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z481,(R Z4643 u109 109),Z481,Z481⟩,⟨Z1496,(R Z5269 u109 109),Z1496,Z1496⟩,⟨(R u62 Z2365 62),Z6052,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3417,(R Z7333 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z742 71),(R Z4851 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1740,Z5566,Z1740,Z1740⟩,⟨Z2611,Z6404,Z2611,Z2611⟩,⟨Z3635,(R Z7688 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1047,Z5010,Z1047,Z1047⟩,⟨Z1977,Z5696,Z1977,Z1977⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6906,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4391 u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1187,(R (R Z5165 u84 84) u109 109),Z1187,Z1187⟩,⟨(R Z2160 u58 58),(R Z5788 u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3200 126),(R Z7124 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u16 Z553 16),(R Z4708 u127 127),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨(R u27 Z1572 27),(R Z5294 u117 117),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6136,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3470,(R Z7502 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u16 Z780 16),(R Z4888 u127 127),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1761,(R Z5590 u109 109),Z1761,Z1761⟩,⟨(R u99 Z2655 99),Z6476,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3703,(R Z7754 u28 28),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u68 Z178 68),(R Z4036 u117 117),(R u68 Z178 68),(R u68 Z178 68)⟩,⟨Z1089,Z5040,Z1089,Z1089⟩,⟨(R u71 Z2023 71),Z5715,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2955 121),(R Z6961 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z4464,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u121 Z1280 121),(R (R Z5188 u84 84) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2255,(R Z5839 u117 117),Z2255,Z2255⟩,⟨(R u126 Z3306 126),(R Z7168 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z646,Z4744,Z646,Z646⟩,⟨Z1643,Z5509,Z1643,Z1643⟩,⟨(R u57 Z2509 57),(R Z6196 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3525,(R Z7535 u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z849 65),(R Z4915 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1845 99),(R (R Z5614 u56 56) u120 120),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2694,(R Z6550 u28 28),Z2694,Z2694⟩,⟨Z3739,(R Z7792 u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4111 u56 56) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1119,(R Z5066 u84 84),Z1119,Z1119⟩,⟨Z2069,Z5741,Z2069,Z2069⟩,⟨(R u57 (R u27 Z3022 27) 57),(R Z7005 u108 108),(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4564,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1443 u90 90) u91 91),Z5247,(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2304,(R (R Z5860 u56 56) u120 120),Z2304,Z2304⟩,⟨Z3339,Z7257,Z3339,Z3339⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z4814,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5531 u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2572,Z6272,Z2572,Z2572⟩,⟨Z3574,Z7597,Z3574,Z3574⟩⟩,⟨⟨(R u26 Z884 26),Z4967,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1895,(R (R Z5644 u56 56) u120 120),Z1895,Z1895⟩,⟨Z2731,(R Z6660 u108 108),Z2731,Z2731⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z971,(R Z4990 u127 127),Z971,Z971⟩,⟨Z1950,(R Z5671 u127 127),Z1950,Z1950⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6891 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4237 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),(R Z5138 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5774,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7067,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z489 u90 90),(R Z4660 u117 117),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u126 Z1530 126),(R (R Z5274 u56 56) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2401,Z6080,Z2401,Z2401⟩,⟨Z3425,(R Z7354 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z749 71),Z4862,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1746,(R Z5571 u127 127),Z1746,Z1746⟩,⟨Z2626,(R Z6412 u28 28),Z2626,Z2626⟩,⟨Z3666,(R Z7694 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3879,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1070,Z5015,Z1070,Z1070⟩,⟨(R u7 Z1992 7),(R Z5701 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),Z6919,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4405 u117 117),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1203,(R Z5172 u84 84),Z1203,Z1203⟩,⟨(R (R Z2183 u108 108) u110 110),(R (R Z5822 u109 109) u127 127),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R u126 Z3206 126),Z7137,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4716 u117 117),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5299 u117 117),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u16 Z2461 16),Z6152,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3493,Z7510,Z3493,Z3493⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4895 u56 56) u120 120),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u107 (R u99 Z1793 99) 107),(R Z5597 u127 127),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨Z2661,Z6492,Z2661,Z2661⟩,⟨Z3710,(R Z7761 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z4071,(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨Z1103,(R Z5046 u127 127),Z1103,Z1103⟩,⟨Z2043,(R (R Z5728 u109 109) u117 117),Z2043,Z2043⟩,⟨(R u121 Z2959 121),Z6980,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4475,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z5222,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨Z2259,Z5845,Z2259,Z2259⟩,⟨Z3320,Z7179,Z3320,Z3320⟩⟩,⟨⟨(R Z651 u109 109),Z4749,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1656 u80 80),Z5514,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u57 Z2518 57),Z6216,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3546,Z7558,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4920 u84 84) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 (R u68 Z1851 68) 99),(R Z5626 u109 109),(R u99 (R u68 Z1851 68) 99),(R u99 (R u68 Z1851 68) 99)⟩,⟨(R Z2713 u120 120),(R Z6568 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3752,(R Z7808 u108 108),Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z268,(R Z4120 u127 127),Z268,Z268⟩,⟨Z1125,(R Z5071 u84 84),Z1125,Z1125⟩,⟨Z2078,(R (R Z5749 u117 117) u127 127),Z2078,Z2078⟩,⟨(R u121 Z3046 121),Z7026,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4587 u127 127),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1447,(R Z5254 u117 117),Z1447,Z1447⟩,⟨Z2316,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2316,Z2316⟩,⟨Z3375,(R Z7268 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z4822 u117 117),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u65 Z1704 65),(R Z5541 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2581 u58 58),Z6356,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3589,Z7625,Z3589,Z3589⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4972,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),(R (R Z5650 u56 56) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2740,Z6678,Z2740,Z2740⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z992 u28 28),Z4995,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1962,(R (R Z5686 u109 109) u127 127),Z1962,Z1962⟩,⟨Z2840,Z6896,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4243 u56 56) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),(R Z5146 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2143,(R Z5778 u127 127),Z2143,Z2143⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7097 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z493,Z4667,Z493,Z493⟩,⟨(R u126 Z1542 126),(R Z5286 u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2415,Z6100,Z2415,Z2415⟩,⟨Z3441,(R Z7366 u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u16 Z769 16),(R Z4876 u109 109),(R u16 Z769 16),(R u16 Z769 16)⟩,⟨Z1752,(R Z5580 u127 127),Z1752,Z1752⟩,⟨(R Z2638 u35 35),Z6432,(R Z2638 u35 35),(R Z2638 u35 35)⟩,⟨Z3675,(R (R Z7737 u28 28) u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1075 u117 117),(R Z5020 u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z5705 u56 56) u120 120),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u57 Z2945 57),Z6923,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4419 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1210,(R Z5176 u84 84),Z1210,Z1210⟩,⟨(R u107 (R u99 Z2226 99) 107),(R Z5830 u109 109),(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨Z3229,Z7147,Z3229,Z3229⟩⟩,⟨⟨Z609,(R (R Z4724 u56 56) u120 120),Z609,Z609⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5304 u56 56) u120 120),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R Z2475 u64 64),Z6164,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3503,(R Z7518 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4901 u56 56) u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u107 (R u99 Z1805 99) 107),Z5602,(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨Z2670,Z6516,Z2670,Z2670⟩,⟨Z3725,(R Z7766 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z194,Z4084,Z194,Z194⟩,⟨Z1108,(R (R Z5053 u117 117) u127 127),Z1108,Z1108⟩,⟨(R Z2053 u56 56),Z5732,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2963 121),(R Z6993 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4524 u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u27 Z1360 27),(R (R Z5232 u56 56) u120 120),(R u27 Z1360 27),(R u27 Z1360 27)⟩,⟨(R Z2264 u43 43),(R (R Z5850 u56 56) u120 120),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3324,Z7203,Z3324,Z3324⟩⟩,⟨⟨(R u16 Z656 16),Z4772,(R u16 Z656 16),(R u16 Z656 16)⟩,⟨(R u1 Z1666 1),(R (R Z5518 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2525 57),Z6232,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3551,(R Z7588 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R u26 Z869 26),(R Z4929 u109 109),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u68 Z1860 68),Z5632,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6588 u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3759,Z7841,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z284,(R Z4135 u84 84),Z284,Z284⟩,⟨Z1129,(R Z5115 u84 84),Z1129,Z1129⟩,⟨(R Z2082 u120 120),(R Z5761 u109 109),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7037,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4627 u109 109),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1471 u30 30),Z5258,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2321,(R (R (R Z5872 u56 56) u120 120) u127 127),Z2321,Z2321⟩,⟨Z3384,(R Z7288 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R Z4835 u56 56) u120 120),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1723,(R Z5547 u117 117),Z1723,Z1723⟩,⟨(R Z2586 u58 58),Z6370,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3596,Z7635,Z3596,Z3596⟩⟩,⟨⟨(R Z915 u90 90),Z4977,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1924,(R Z5655 u109 109),Z1924,Z1924⟩,⟨Z2745,(R Z6690 u108 108),Z2745,Z2745⟩,Z3808⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32941 ok32941)
