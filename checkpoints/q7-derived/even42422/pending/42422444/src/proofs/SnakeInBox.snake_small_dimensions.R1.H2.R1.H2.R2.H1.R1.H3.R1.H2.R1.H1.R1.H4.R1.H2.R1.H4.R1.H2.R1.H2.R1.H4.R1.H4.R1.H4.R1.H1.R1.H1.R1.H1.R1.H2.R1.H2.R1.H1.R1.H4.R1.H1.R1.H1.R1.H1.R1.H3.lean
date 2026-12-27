import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s33502 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359103) (lf 7305766427282834440228) (lf 90117)) (node (lf 15101075617) (lf 15301689444) (lf 15101075617) (lf 15101075617)) (node (lf 114912455614661) (lf 137998104707084) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315497005) (lf 6272640657369000624136) (lf 7315497005) (lf 7315497005))) (node (node (lf 13490004101) (lf 105557411659787) (lf 130857454469224) (lf 13490004101)) (node (lf 103915728511141) (lf 981894675969933364) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040730831) (lf 1130514567479771162) (lf 16040730831) (lf 16040730831)) (node (lf 2056429) (lf 891789696731103244) (lf 2056429) (lf 2056429))) (node (node (lf 10805715085) (lf 123154362876000) (lf 10805715085) (lf 10805715085)) (node (lf 105015911276699) (lf 7822338327135587500096) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909840411) (lf 1103489672254357546) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440925) (lf 8559982885914686996500) (lf 3440925) (lf 3440925))) (node (node (lf 6862900449933387776138) (lf 112161729380396) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235375299) (lf 8486484175180238897236) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076773038304034852) (lf 134703731114058) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3490125) (lf 1071947981114359834) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1138823) (lf 864776899690758172) (lf 909818390100131878) (lf 1138823)) (node (lf 1351717) (lf 864785693569187884) (lf 1351717) (lf 1351717)) (node (lf 50033081294923) (lf 1130517865075179532) (lf 50033081294923) (lf 50033081294923)) (node (lf 202317387923504) (lf 8560081958509419560968) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 81000834017446539126980612) (lf 954865384644313146) (lf 909835982286176326) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 1008926169741606964) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573325) (lf 1103492970118201376) (lf 123709085573325) (lf 123709085573325)) (node (lf 17248821441) (lf 1071944681639903244) (lf 17248821441) (lf 17248821441))) (node (node (lf 10403094675) (lf 10469851164) (lf 10403094675) (lf 10403094675)) (node (lf 4362592315) (lf 8486511185782886891584) (lf 4362592315) (lf 4362592315)) (node (lf 6510338127) (lf 1130514568956166192) (lf 6510338127) (lf 6510338127)) (node (lf 3162411) (lf 936830092259754004) (lf 3162411) (lf 3162411))) (node (node (lf 103914654638235) (lf 16643981364) (lf 103914654638235) (lf 103914654638235)) (node (lf 112713432342661) (lf 1035947768177016922) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407277777095) (lf 134706148212840) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473755) (lf 8560172040397571784730) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1409392645) (lf 12886007872) (lf 101166881636400) (lf 1409392645)) (node (lf 15503515811) (lf 9150539918246993887276) (lf 15503515811) (lf 15503515811)) (node (lf 59928820162635) (lf 1103492969312894996) (lf 59928820162635) (lf 59928820162635)) (node (lf 2056419) (lf 7453376393276635529224) (lf 2056419) (lf 2056419))) (node (node (lf 647185) (lf 954868683447631936) (lf 130855843070032) (lf 647185)) (node (lf 1532083) (lf 8412580091001303466042) (lf 1532083) (lf 1532083)) (node (lf 14295916739) (lf 1103490771363348516) (lf 14295916739) (lf 14295916739)) (node (lf 3211529) (lf 1071950179198124044) (lf 3211529) (lf 3211529))) (node (node (lf 14295474325) (lf 7822257242551085383708) (lf 14295474325) (lf 14295474325)) (node (lf 106115691421881) (lf 9150539933640156676168) (lf 106115691421881) (lf 106115691421881)) (node (lf 1585320401457315920) (lf 134705745166440) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391797) (lf 1044925280483049494) (lf 3391797) (lf 3391797))) (node (node (lf 2080595991) (lf 126456722931776) (lf 2080595991) (lf 2080595991)) (node (lf 12027628456416746422278) (lf 137997836271624) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7047274569) (lf 666607517547266056) (lf 7047274569) (lf 7047274569)) (node (lf 3457383) (lf 792721501253402656) (lf 3457383) (lf 3457383)))) (node (node (node (lf 7231862348606289805445) (lf 16644137080) (lf 909834889216999492) (lf 7231862348606289805445)) (node (lf 26941055131685) (lf 954865381221548084) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 138002668584982) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147495) (lf 5903624713299868942348) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302663) (lf 112159515033676) (lf 1302663) (lf 1302663)) (node (lf 12752191654) (lf 954865382698156090) (lf 12752191654) (lf 12752191654)) (node (lf 1098995421161226388) (lf 1130511269750145062) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195157) (lf 7674737324360576057356) (lf 3195157) (lf 3195157))) (node (node (lf 12349341832) (lf 9150485866255372320796) (lf 12349341832) (lf 12349341832)) (node (lf 9445602264933595545760) (lf 8412697194487219961932) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7181492323) (lf 138001863344196) (lf 7181492323) (lf 7181492323)) (node (lf 3473729) (lf 936857579513495574) (lf 3473729) (lf 3473729))) (node (node (lf 10625756950164884652048) (lf 119860995244116) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 48933703852103) (lf 1103490769484300296) (lf 48933703852103) (lf 48933703852103)) (node (lf 59930564976683) (lf 6051252706886319079432) (lf 59930564976683) (lf 59930564976683)) (node (lf 3375481) (lf 909815091565248544) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 155659) (lf 3473791) (lf 936838888352776228) (lf 155659)) (node (lf 2885984291) (lf 16643981418) (lf 2885984291) (lf 2885984291)) (node (lf 114912455614601) (lf 1130491476795719692) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307430383788) (lf 7674593206973476683784) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 106507) (lf 119852807651339) (lf 936853182003937342) (lf 106507)) (node (lf 103915460010125) (lf 954875276826345524) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972615) (lf 1103472079396962336) (lf 14966972615) (lf 14966972615)) (node (lf 2105533) (lf 130851279126540) (lf 2105533) (lf 2105533))) (node (node (lf 11879456905) (lf 1117018061242564708) (lf 11879456905) (lf 11879456905)) (node (lf 9224227824150620029082) (lf 918839884214009920) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1558295504352788506) (lf 1130517867088445482) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178785) (lf 765693306419363860) (lf 3178785) (lf 3178785))) (node (node (lf 8043618172539877081226) (lf 125355869110316) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55530505183301) (lf 1008922871877861460) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474179749) (lf 138004682850378) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375445) (lf 8191120065332397817882) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1204363) (lf 954848891969896476) (lf 999890383050309670) (lf 1204363)) (node (lf 125905692565637) (lf 900814490588217388) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979607107) (lf 138004682342412) (lf 58829979607107) (lf 58829979607107)) (node (lf 958547) (lf 101164197281800) (lf 958547) (lf 958547))) (node (node (lf 112710479126669) (lf 1008908577555300359) (lf 8560226107782356140102) (lf 112710479126669)) (node (lf 4362477585) (lf 1117012562409111604) (lf 4362477585) (lf 4362477585)) (node (lf 123709085556881) (lf 134700912541728) (lf 123709085556881) (lf 123709085556881)) (node (lf 3219847) (lf 6494001588452941152268) (lf 3219847) (lf 3219847))) (node (node (lf 14161240211) (lf 864776894657495068) (lf 14161240211) (lf 14161240211)) (node (lf 11732417495893935505438) (lf 1026926275271098432) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123710025195727) (lf 1130525564072607792) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309867) (lf 130851816538132) (lf 3309867) (lf 3309867))) (node (node (lf 103914654638221) (lf 119859250413626) (lf 103914654638221) (lf 103914654638221)) (node (lf 125908377247941) (lf 1026943867457142880) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143526567) (lf 5903588682303826657288) (lf 131407143526567) (lf 131407143526567)) (node (lf 3277151) (lf 936833390794637338) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630683653) (lf 13690830859) (lf 882802289893998640) (lf 4630683653)) (node (lf 58827831894059) (lf 9150566939844758159404) (lf 58827831894059) (lf 58827831894059)) (node (lf 59928551661581) (lf 1103509461987557396) (lf 59928551661581) (lf 59928551661581)) (node (lf 1859763) (lf 8560181037701221892104) (lf 1859763) (lf 1859763))) (node (node (lf 253959) (lf 1026926277217255488) (lf 130857453813848) (lf 253959)) (node (lf 12550824083) (lf 7822320309438543102010) (lf 12550824083) (lf 12550824083)) (node (lf 1728659) (lf 1103496268921569316) (lf 1728659) (lf 1728659)) (node (lf 3326217) (lf 882806691430170636) (lf 3326217) (lf 3326217))) (node (node (lf 1252017190627065862) (lf 8486340029205837201436) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 106115691323553) (lf 8486511190180933402696) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345490641) (lf 1130512370872401982) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359035) (lf 891809487940616214) (lf 3359035) (lf 3359035))) (node (node (lf 6375596055) (lf 116561655005256) (lf 6375596055) (lf 6375596055)) (node (lf 12027736546106338197510) (lf 1103472077786349576) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500738633) (lf 792708304429301768) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457387) (lf 101165807894560) (lf 3457387) (lf 3457387)))) (node (node (node (lf 319495) (lf 864785695515344940) (lf 108863999901766) (lf 319495)) (node (lf 11068532859376786292772) (lf 1035930175722176564) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1062962225558880396) (lf 134705744510998) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13872496543863466164312) (lf 6493920523659648335884) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1187857) (lf 1117009264881107028) (lf 1187857) (lf 1187857)) (node (lf 16711688377) (lf 981886980462428218) (lf 16711688377) (lf 16711688377)) (node (lf 1818834) (lf 1130514568285077542) (lf 1818834) (lf 1818834)) (node (lf 3211543) (lf 1071965572361142284) (lf 3211543) (lf 3211543))) (node (node (lf 50031738724379) (lf 9150503880653881835548) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 8412724216084984234060) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 1130514570432561222) (lf 15369789635) (lf 15369789635)) (node (lf 3227973) (lf 111056580591638) (lf 3227973) (lf 3227973))) (node (node (lf 106113677910173) (lf 14227947604) (lf 106113677910173) (lf 106113677910173)) (node (lf 48933166964745) (lf 1103496267042521096) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630362445917274154) (lf 7305631303900850290696) (lf 1630362445917274154) (lf 1630362445917274154)) (node (lf 3473785) (lf 999887084515426336) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548883) (lf 10470088732) (lf 130854233096230) (lf 548883)) (node (lf 12013838499) (lf 981879282806980652) (lf 12013838499) (lf 12013838499)) (node (lf 128106595131529) (lf 1103478675124649996) (lf 128106595131529) (lf 128106595131529)) (node (lf 1958094) (lf 7305676339897124077576) (lf 1958094) (lf 1958094))) (node (node (lf 1155211) (lf 136347495333899) (lf 891820484265033796) (lf 1155211)) (node (lf 8707655931444491223180) (lf 1035940071326974004) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 101165808132128) (lf 1712209) (lf 1712209)) (node (lf 1153058959936815292) (lf 7453178237092054122508) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 14027202705) (lf 10469408796) (lf 14027202705) (lf 14027202705)) (node (lf 12953559227) (lf 8412670166292385923136) (lf 12953559227) (lf 12953559227)) (node (lf 120410684874907) (lf 1130531061228175402) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178789) (lf 882786896731209748) (lf 3178789) (lf 3178789))) (node (node (lf 15944730714125) (lf 12885426228) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681115941660810297348) (lf 1035944469642133588) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003056068993060733092) (lf 1130531063778312272) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3490133) (lf 909828290133966874) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597587) (lf 1116978478555529244) (lf 792726998811541546) (lf 1597587)) (node (lf 125355399856260) (lf 8265060173910305767468) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410416439491) (lf 1103472078591655956) (lf 120410416439491) (lf 120410416439491)) (node (lf 811091) (lf 8560145008904202862600) (lf 811091) (lf 811091))) (node (node (lf 112711552966797) (lf 102263910383674) (lf 8560289158177139441734) (lf 112711552966797)) (node (lf 12886352044) (lf 125351439925300) (lf 12886352044) (lf 12886352044)) (node (lf 941365585509941392) (lf 1103473179177041956) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3285391) (lf 747674509863337996) (lf 3285391) (lf 3285391))) (node (node (lf 29139004465157) (lf 981870486713958428) (lf 29139004465157) (lf 29139004465157)) (node (lf 12819325087) (lf 7822338331533634011208) (lf 12819325087) (lf 12819325087)) (node (lf 14967070927) (lf 138004682637360) (lf 14967070927) (lf 14967070927)) (node (lf 3506477) (lf 999883785980035094) (lf 3506477) (lf 3506477))) (node (node (lf 846764701413228684) (lf 12483117114) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8412670172896167502018) (lf 9150621013826612281444) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1071984270166999206) (lf 6493884492663606050824) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3440993) (lf 130852219191322) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074084997) (lf 15301959780) (lf 8560181059691454447664) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 9150593961442522431532) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12249124497688531337228) (lf 137999446966294) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 991349) (lf 936823495189987336) (lf 991349) (lf 991349))) (node (node (lf 647215) (lf 1116998269764829248) (lf 647215) (lf 647215)) (node (lf 1387172460461588500) (lf 9150485882748046737466) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 48933972369429) (lf 1103509463061299236) (lf 48933972369429) (lf 48933972369429)) (node (lf 3260685) (lf 7453340366678639755276) (lf 3260685) (lf 3260685))) (node (node (lf 10805747849) (lf 7527136358968959959068) (lf 10805747849) (lf 10805747849)) (node (lf 106115557171361) (lf 9150611991234194735176) (lf 106115557171361) (lf 106115557171361)) (node (lf 140752589668560) (lf 138001460691006) (lf 140752589668560) (lf 140752589668560)) (node (lf 3522875) (lf 127555697704982) (lf 3522875) (lf 3522875))) (node (node (lf 14966595743) (lf 13422641224) (lf 14966595743) (lf 14966595743)) (node (lf 15503777987) (lf 1130496974085505032) (lf 15503777987) (lf 15503777987)) (node (lf 136904835915977) (lf 74772696449032) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375473) (lf 855771896036704288) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1630343) (lf 981879282806915083) (lf 936859785516154954) (lf 1630343)) (node (lf 97318390292645) (lf 954868679756480564) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 1130491477735243802) (lf 5436465223) (lf 5436465223)) (node (lf 141303956185273) (lf 7305577262904345001996) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5435957261) (lf 1026940568519524363) (lf 5435957261) (lf 5435957261)) (node (lf 1414164371814629418) (lf 7527172407557188288576) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332287332425) (lf 1130525563401519142) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326231) (lf 999876089399148556) (lf 3326231) (lf 3326231))) (node (node (lf 85232590957989897410068490) (lf 981870487788011548) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13356277955) (lf 8486529206778466173004) (lf 13356277955) (lf 13356277955)) (node (lf 1035953273856082082) (lf 1103503967784779846) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3227975) (lf 122052099637270) (lf 3227975) (lf 3227975))) (node (node (lf 10805813393) (lf 126458467762266) (lf 10805813393) (lf 10805813393)) (node (lf 44535120437257) (lf 1103503963624030216) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742821) (lf 6272631650169745866760) (lf 7315742821) (lf 7315742821)) (node (lf 3219847) (lf 747687704002871332) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 837755301658050588) (lf 7674737338654227218470) (lf 1138821)) (node (lf 15235080355) (lf 7084387488397454164012) (lf 15235080355) (lf 15235080355)) (node (lf 1044945627757707400) (lf 1103490769752735756) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315529777) (lf 7231916385199915925512) (lf 7315529777) (lf 7315529777))) (node (node (lf 1155085) (lf 864793392365174842) (lf 936856480538820676) (lf 1155085)) (node (lf 3288719403) (lf 1008922871206674484) (lf 3288719403) (lf 3288719403)) (node (lf 6510223437) (lf 1103489671583268896) (lf 6510223437) (lf 6510223437)) (node (lf 210014640521278) (lf 6272613637970259607564) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1812111379) (lf 116558702215196) (lf 1812111379) (lf 1812111379)) (node (lf 12953559197) (lf 8265123235300205346880) (lf 12953559197) (lf 12953559197)) (node (lf 1126020317460381850) (lf 1103489672657010736) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3227943) (lf 8191246162823429537812) (lf 3227943) (lf 3227943))) (node (node (lf 1279038238836817932) (lf 15033172020) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125907840311491) (lf 1008926170412744794) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 134705744511064) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342681) (lf 7674701303260138422298) (lf 3342681) (lf 3342681)))) (node (node (node (lf 872488965) (lf 11543085067) (lf 891806190613872682) (lf 872488965)) (node (lf 1324083581831888902) (lf 8043735273822407524396) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 981896882577490058) (lf 1103478675661520916) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056437) (lf 7674728314962298044424) (lf 2056437) (lf 2056437))) (node (node (lf 7527046286980775231620) (lf 900825487650652224) (lf 130855440416842) (lf 7527046286980775231620)) (node (lf 1466419) (lf 7527136375461634375738) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1130500274499485732) (lf 1728595) (lf 1728595)) (node (lf 3482023) (lf 828755799320117260) (lf 3482023) (lf 3482023))) (node (node (lf 10537312403) (lf 1116978477548339228) (lf 10537312403) (lf 10537312403)) (node (lf 175926223028272) (lf 9150503904843137646664) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690018385) (lf 138001998348358) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244337) (lf 87966836064278) (lf 3244337) (lf 3244337))) (node (node (lf 2214846491) (lf 116561118134336) (lf 2214846491) (lf 2214846491)) (node (lf 8412670172895966150788) (lf 1103458883646619656) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274597) (lf 630578720528236552) (lf 7047274597) (lf 7047274597)) (node (lf 3391845) (lf 747685504979615776) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221601413) (lf 868363) (lf 1044931877553242160) (lf 13221601413)) (node (lf 102266125508746) (lf 1116987273641803820) (lf 102266125508746) (lf 102266125508746)) (node (lf 112713566560397) (lf 138000520839190) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040053) (lf 1044909887320686600) (lf 2040053) (lf 2040053))) (node (node (lf 1302673) (lf 981896878281670732) (lf 1302673) (lf 1302673)) (node (lf 12819259559) (lf 918836585679126586) (lf 12819259559) (lf 12819259559)) (node (lf 12544308434414017740820) (lf 1103478676869480486) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3244303) (lf 8191237151226128269324) (lf 3244303) (lf 3244303))) (node (node (lf 101165808386184) (lf 8486367050803601473564) (lf 101165808386184) (lf 101165808386184)) (node (lf 141300197695649) (lf 8265096220299510841420) (lf 141300197695649) (lf 141300197695649)) (node (lf 140752589553824) (lf 1103490773510832196) (lf 140752589553824) (lf 140752589553824)) (node (lf 3350935) (lf 891820483057057814) (lf 3350935) (lf 3350935))) (node (node (lf 999903581619609754) (lf 123158993305676) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 44535120453701) (lf 138001058430984) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108541542600) (lf 7674539163777948139528) (lf 128108541542600) (lf 128108541542600)) (node (lf 3482023) (lf 8191237162221244547104) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205138888510980100) (lf 1116987274916986924) (lf 1044949475108126800) (lf 9740205138888510980100)) (node (lf 103915460059301) (lf 105560230330420) (lf 103915460059301) (lf 103915460059301)) (node (lf 6375989319) (lf 138001058578458) (lf 6375989319) (lf 6375989319)) (node (lf 2056411) (lf 8191020978444014092300) (lf 2056411) (lf 2056411))) (node (node (lf 3288604689) (lf 1026943869403299936) (lf 3288604689) (lf 3288604689)) (node (lf 105016045559979) (lf 8412616123096857378880) (lf 105016045559979) (lf 105016045559979)) (node (lf 1549291054346960968) (lf 1103478677137915946) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3293467) (lf 81369766215700) (lf 3293467) (lf 3293467))) (node (node (lf 120407060603027) (lf 1116978477548781596) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624729795) (lf 9150621000632472748108) (lf 13624729795) (lf 13624729795)) (node (lf 59930162274341) (lf 134706147934278) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195211) (lf 1071944682579427354) (lf 3195211) (lf 3195211))) (node (node (lf 123705863938193) (lf 126458870415456) (lf 123705863938193) (lf 123705863938193)) (node (lf 57730333810761) (lf 134706147426312) (lf 57730333810761) (lf 57730333810761)) (node (lf 893005) (lf 7453223270889304653832) (lf 893005) (lf 893005)) (node (lf 3441021) (lf 7305703376888051138596) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 7674737337554715590692) (lf 155653)) (node (lf 8265006124671624773776) (lf 136354743648356) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 128106595147973) (lf 1103466580496564236) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676941) (lf 6494001586253917896712) (lf 15906676941) (lf 15906676941))) (node (node (lf 13490069641) (lf 105562444922932) (lf 891817185730150462) (lf 13490069641)) (node (lf 97318390243469) (lf 1008916274136809524) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 1130517866014703642) (lf 13893198023) (lf 13893198023)) (node (lf 2056381) (lf 909804095509020684) (lf 2056381) (lf 2056381))) (node (node (lf 11879456909) (lf 123152416636939) (lf 11879456909) (lf 11879456909)) (node (lf 105015911211163) (lf 8043699256020504772672) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297154224275530) (lf 1103490771766001706) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3473693) (lf 7010483405318030360596) (lf 3473693) (lf 3473693))) (node (node (lf 8043492070650799079562) (lf 116559775957036) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8338874188302428700867) (lf 981901274113589332) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474425509) (lf 1130525565817438282) (lf 128108474425509) (lf 128108474425509)) (node (lf 3178833) (lf 828755800259641370) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1204359) (lf 900805696441352220) (lf 1071967773129261094) (lf 1204359)) (node (lf 55528894341157) (lf 9150449846254446313516) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829174317131) (lf 1130525561656688652) (lf 58829174317131) (lf 58829174317131)) (node (lf 1657384043480219696) (lf 882806691161735176) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 81000834017453136398098442) (lf 981886982408585274) (lf 8560199086184591867974) (lf 81000834017453136398098442)) (node (lf 4228243495) (lf 1026940568519524404) (lf 4228243495) (lf 4228243495)) (node (lf 123709085573321) (lf 1130514567882424352) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303889002688) (lf 738667310608580620) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 12013707411) (lf 136349911810076) (lf 12013707411) (lf 12013707411)) (node (lf 4362592303) (lf 1008911876761583680) (lf 4362592303) (lf 4362592303)) (node (lf 6376087631) (lf 1103496269726875696) (lf 6376087631) (lf 6376087631)) (node (lf 3195179) (lf 8560226080294565445652) (lf 3195179) (lf 3195179))) (node (node (lf 86322065875085) (lf 105565599039546) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377215173) (lf 9150621008329054142554) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407277777063) (lf 138004683096168) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490139) (lf 8560181047596826542106) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483134469) (lf 12885426187) (lf 130854233178160) (lf 2483134469)) (node (lf 126455045701766) (lf 8265123224305089069100) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535388921869) (lf 1130514567077117972) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056403) (lf 7674737322161552801800) (lf 2056403) (lf 2056403))) (node (node (lf 253963) (lf 981890277923356683) (lf 1071984268622495824) (lf 253963)) (node (lf 1466531) (lf 8486367067296275890234) (lf 1466531) (lf 1466531)) (node (lf 14295916691) (lf 1130512369127571492) (lf 14295916691) (lf 14295916691)) (node (lf 3227913) (lf 7305703363693911605260) (lf 3227913) (lf 3227913))) (node (node (lf 14295408773) (lf 8043618171436002656284) (lf 14295408773) (lf 14295408773)) (node (lf 106115691421873) (lf 8265123239698251857992) (lf 106115691421873) (lf 106115691421873)) (node (lf 1585320401457315872) (lf 16846274744) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3424565) (lf 91265370996758) (lf 3424565) (lf 3424565))) (node (node (lf 4228112411) (lf 12885770304) (lf 4228112411) (lf 4228112411)) (node (lf 98531217785703672605851654) (lf 1130488177992351752) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 8191020976244990836744) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359083) (lf 855785095008075808) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1105927) (lf 94561490010123) (lf 936856486981271620) (lf 1105927)) (node (lf 26941055131661) (lf 981886979388424244) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062963875027697860) (lf 16442392598) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 974951) (lf 6051198665889813790732) (lf 974951) (lf 974951))) (node (node (lf 1695879) (lf 981901276059746388) (lf 1695879) (lf 1695879)) (node (lf 12752142502) (lf 9150539925943575281722) (lf 12752142502) (lf 12752142502)) (node (lf 134154714382484) (lf 1103490771497566246) (lf 134154714382484) (lf 134154714382484)) (node (lf 3227925) (lf 891789697939456012) (lf 3227925) (lf 3227925))) (node (node (lf 101165808386184) (lf 7822338307344378200092) (lf 101165808386184) (lf 101165808386184)) (node (lf 9445602264933595480224) (lf 8486484170782192386124) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7181459523) (lf 1103509465208782916) (lf 7181459523) (lf 7181459523)) (node (lf 3506497) (lf 108857557303318) (lf 3506497) (lf 3506497))) (node (node (lf 87046201075363972919820304) (lf 123159530176596) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57729796874311) (lf 1130512367248523272) (lf 57729796874311) (lf 57729796874311)) (node (lf 58830516477995) (lf 6493974564656153624584) (lf 58830516477995) (lf 58830516477995)) (node (lf 3408249) (lf 936836689329520672) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 286731) (lf 3506559) (lf 999889283538681892) (lf 286731)) (node (lf 2886000675) (lf 900814488306352172) (lf 2886000675) (lf 2886000675)) (node (lf 128106595147913) (lf 1103472078054785036) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040902862) (lf 747672310840082440) (lf 16040902862) (lf 16040902862))) (node (node (lf 221195) (lf 123154362794036) (lf 8191291221909447508030) (lf 221195)) (node (lf 130303739076749) (lf 981896874993221684) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714439) (lf 1130496975696117792) (lf 16040714439) (lf 16040714439)) (node (lf 2007277) (lf 6272586616372495335436) (lf 2007277) (lf 2007277))) (node (node (lf 14026940553) (lf 136348502524010) (lf 14026940553) (lf 14026940553)) (node (lf 9224227824150619963546) (lf 9150503900445091135552) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245066955) (lf 138000118513706) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211553) (lf 792714904183635988) (lf 3211553) (lf 3211553))) (node (node (lf 1286173) (lf 126455380754476) (lf 1286173) (lf 1286173)) (node (lf 55531042054213) (lf 9150593983432754987092) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497435301) (lf 134704133767248) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391829) (lf 7305703371390492999706) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335435) (lf 954848888546885643) (lf 1044926379995103270) (lf 1335435)) (node (lf 94569074278532) (lf 9150485875051465343020) (lf 94569074278532) (lf 94569074278532)) (node (lf 99739700883462732043010058) (lf 137998641578004) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974947) (lf 130854232850440) (lf 974947) (lf 974947))) (node (node (lf 112711552868493) (lf 1026922978950807610) (lf 1071971073811677254) (lf 112711552868493)) (node (lf 11215908654132681342992) (lf 1035951066443415604) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085524113) (lf 1130525562998865952) (lf 123709085524113) (lf 123709085524113)) (node (lf 3227907) (lf 7231871351402665394188) (lf 3227907) (lf 3227907))) (node (node (lf 945853788618653843) (lf 900805692213329948) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 12953575611) (lf 9150611986836148224064) (lf 12953575611) (lf 12953575611)) (node (lf 123710025195679) (lf 1103509463866605616) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391789) (lf 1071984264595963924) (lf 3391789) (lf 3391789))) (node (node (lf 103914386137229) (lf 123157785346106) (lf 103914386137229) (lf 103914386137229)) (node (lf 117111747289221) (lf 9150612004428334268512) (lf 117111747289221) (lf 117111747289221)) (node (lf 127008828350631) (lf 6051162634893771505672) (lf 127008828350631) (lf 127008828350631)) (node (lf 3318163) (lf 1071971070858887194) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 14228217940) (lf 7674737344151785357360) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 8412724198492798189612) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12249124497688531386436) (lf 1130531059751780372) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1728691) (lf 1071965572092706824) (lf 1728691) (lf 1728691))) (node (node (lf 385031) (lf 1026926277485690944) (lf 385031) (lf 385031)) (node (lf 1387172460461703204) (lf 8265042167208377647162) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14698569923) (lf 1130517866685792292) (lf 14698569923) (lf 14698569923)) (node (lf 3178765) (lf 909828289194442764) (lf 3178765) (lf 3178765))) (node (node (lf 1252017190627065862) (lf 837755299711893532) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 141300197744817) (lf 1008916274808094792) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025113761) (lf 1130514569895690302) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391803) (lf 96762929217558) (lf 3391803) (lf 3391803))) (node (node (lf 6375858207) (lf 123158724870216) (lf 6375858207) (lf 6375858207)) (node (lf 13490512067) (lf 1130493675550572552) (lf 13490512067) (lf 13490512067)) (node (lf 8121032777) (lf 882780298318888968) (lf 8121032777) (lf 8121032777)) (node (lf 3506539) (lf 1044936279357980704) (lf 3506539) (lf 3506539)))) (node (node (node (lf 581639) (lf 918828891312324652) (lf 999907981276201030) (lf 581639)) (node (lf 11068532859376786292748) (lf 1116994970222805044) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1062963875027648652) (lf 138004279394326) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1693419988264583272) (lf 828743704692031500) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1140957193) (lf 1117009265149542484) (lf 1140957193) (lf 1140957193)) (node (lf 1531963) (lf 9150566947541339553850) (lf 1531963) (lf 1531963)) (node (lf 1720518) (lf 1103496269055787046) (lf 1720518) (lf 1720518)) (node (lf 3227927) (lf 7674755338759085572108) (lf 3227927) (lf 3227927))) (node (node (lf 85231410240267290920763402) (lf 8043735265026314502172) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4765294659) (lf 8486511192379956658252) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 1103496271203270726) (lf 15369789603) (lf 15369789603)) (node (lf 3342661) (lf 1044946171204288534) (lf 3342661) (lf 3342661))) (node (node (lf 123705863954589) (lf 136353669906516) (lf 123705863954589) (lf 123705863954589)) (node (lf 57729259986953) (lf 1130517864806744072) (lf 57729259986953) (lf 57729259986953)) (node (lf 13355929156955920744490) (lf 720650713075810312) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3506553) (lf 1044923081460219936) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548899) (lf 10469212171) (lf 855775194571587622) (lf 548899)) (node (lf 15235063971) (lf 1008900880973856812) (lf 15235063971) (lf 15235063971)) (node (lf 128107132035209) (lf 1130500272888872972) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040902862) (lf 765686709349597192) (lf 16040902862) (lf 16040902862))) (node (node (lf 1269899) (lf 136348770959412) (lf 8560181070686570725444) (lf 1269899)) (node (lf 8707709976289488486540) (lf 112157300195380) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465225) (lf 134702523744288) (lf 5436465225) (lf 5436465225)) (node (lf 7986733119) (lf 693631314334793740) (lf 7986733119) (lf 7986733119))) (node (node (lf 7674638256168252833928) (lf 102265050841116) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685107373) (lf 8486457142587358347328) (lf 12685107373) (lf 12685107373)) (node (lf 1126021967331868874) (lf 138004682588202) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3195173) (lf 8191237155624174780436) (lf 3195173) (lf 3195173))) (node (node (lf 18143888187405) (lf 13422362676) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111478853827) (lf 1117009263874359380) (lf 117111478853827) (lf 117111478853827)) (node (lf 9003074083391570215076) (lf 134706148016208) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3539285) (lf 936849887898239002) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597603) (lf 1116978478823964700) (lf 8560081977201117233194) (lf 1597603)) (node (lf 1026915284114751620) (lf 8412634126500250615852) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8043708269824413548682) (lf 1103473178103300116) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811059) (lf 1071961174046130184) (lf 811059) (lf 811059))) (node (node (lf 6346382602072256233604) (lf 1116994970222804999) (lf 1071984267951407174) (lf 6346382602072256233604)) (node (lf 11879678096) (lf 1117018059967332404) (lf 11879678096) (lf 11879678096)) (node (lf 1008921229322190992) (lf 1130494776941264932) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293443) (lf 8560036924712169029644) (lf 3293443) (lf 3293443))) (node (node (lf 46732801187861) (lf 1008892084880834588) (lf 46732801187861) (lf 46732801187861)) (node (lf 105565935583390) (lf 8043699260418551283784) (lf 105565935583390) (lf 105565935583390)) (node (lf 14967070879) (lf 138001461477438) (lf 14967070879) (lf 14967070879)) (node (lf 3522861) (lf 1044919782924828694) (lf 3522861) (lf 3522861))) (node (node (lf 846763051944411276) (lf 136351925076026) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 7822338331541218279556) (lf 1117018059967381604) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1044962122311188646) (lf 7231754255613330292744) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3490145) (lf 738678305724858400) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221568645) (lf 15436144742) (lf 909823887658270768) (lf 13221568645)) (node (lf 102815948431523) (lf 1026915280154820652) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724082885) (lf 134701180551190) (lf 114912724082885) (lf 114912724082885)) (node (lf 958565) (lf 8560226073697495678984) (lf 958565) (lf 958565))) (node (node (lf 81605370723245044590002182) (lf 1116998270033264704) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819308723) (lf 7822338323837052616762) (lf 12819308723) (lf 12819308723)) (node (lf 48933972254741) (lf 134706147655716) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293453) (lf 855760900920426508) (lf 3293453) (lf 3293453))) (node (node (lf 12416458901) (lf 7822284264148849655836) (lf 12416458901) (lf 12416458901)) (node (lf 106115557105825) (lf 9150620998433449492552) (lf 106115557105825) (lf 106115557105825)) (node (lf 123709957996704) (lf 1130525565012131902) (lf 123709957996704) (lf 123709957996704)) (node (lf 3244351) (lf 104459510726678) (lf 3244351) (lf 3244351))) (node (node (lf 12819095707) (lf 136352864600136) (lf 12819095707) (lf 12819095707)) (node (lf 15503843527) (lf 1103478674856214536) (lf 15503843527) (lf 15503843527)) (node (lf 136904835899593) (lf 1044909887320145928) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408241) (lf 8191210140623480274976) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1122313) (lf 1008900880973791243) (lf 111063023157322) (lf 1122313)) (node (lf 103915728511147) (lf 981890277923356724) (lf 103915728511147) (lf 103915728511147)) (node (lf 6376005711) (lf 1130494776270176282) (lf 6376005711) (lf 6376005711)) (node (lf 140754200461544) (lf 7453151215494289850380) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 2214731785) (lf 119853881704459) (lf 2214731785) (lf 2214731785)) (node (lf 1414164371814629402) (lf 7822320312737077985344) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526963769429) (lf 1103509463195516966) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195163) (lf 1044912086343942156) (lf 3195163) (lf 3195163))) (node (node (lf 87421711769747) (lf 9150593952646429409308) (lf 87421711769747) (lf 87421711769747)) (node (lf 13624713411) (lf 1026932872340865100) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 1130525565549002822) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 127550328864790) (lf 3260743) (lf 3260743))) (node (node (lf 12953329821) (lf 14630600794) (lf 12953329821) (lf 12953329821)) (node (lf 57730333745221) (lf 1130525561388253192) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742797) (lf 6493992579054663139336) (lf 7315742797) (lf 7315742797)) (node (lf 3375485) (lf 828755800930730020) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1204357) (lf 837755296490422283) (lf 891803991590617126) (lf 1204357)) (node (lf 12013887651) (lf 8043618180232095678508) (lf 12013887651) (lf 12013887651)) (node (lf 1044949476249747592) (lf 1130512367516958732) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7047094321) (lf 7305703361494888349704) (lf 7047094321) (lf 7047094321))) (node (node (lf 42334217805837) (lf 900822189384204346) (lf 999906875724726340) (lf 42334217805837)) (node (lf 3288719399) (lf 1026937269984591924) (lf 3288719399) (lf 3288719399)) (node (lf 6510223433) (lf 1130511269347491872) (lf 6510223433) (lf 6510223433)) (node (lf 25636356158) (lf 828750301761896460) (lf 25636356158) (lf 25636356158))) (node (node (lf 1812127763) (lf 119857237147676) (lf 1812127763) (lf 1812127763)) (node (lf 12684992669) (lf 8412697187890150195264) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956382669815962) (lf 1103490772168654896) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260711) (lf 8560181044298291658772) (lf 3260711) (lf 3260711))) (node (node (lf 1279039888305586188) (lf 15301640244) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125908377182403) (lf 9150593986731289870426) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400238713586335782) (lf 16443621464) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3359067) (lf 855768597501820954) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409359877) (lf 11543863340) (lf 909820589123387434) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 8265096202707324796972) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 981897982089117834) (lf 1130507970007253012) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007267) (lf 882780299661443080) (lf 2007267) (lf 2007267))) (node (node (lf 139275) (lf 918839882200645643) (lf 1071984268219842634) (lf 139275)) (node (lf 3959857203) (lf 7822284280641524072506) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 1103486373316771876) (lf 6107603027) (lf 6107603027)) (node (lf 3514795) (lf 7453250294686092181516) (lf 3514795) (lf 3514795))) (node (node (lf 14295408787) (lf 7084387479601361141788) (lf 14295408787) (lf 14295408787)) (node (lf 175926223028256) (lf 8043735289215570313288) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690018337) (lf 134704134553680) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260721) (lf 999887084514967574) (lf 3260721) (lf 3260721))) (node (node (lf 2214846487) (lf 119859653066816) (lf 2214846487) (lf 2214846487)) (node (lf 8412670172896167501956) (lf 1130480481410842632) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500755045) (lf 1071933686255026184) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424613) (lf 765699903489130528) (lf 3424613) (lf 3424613)))) (node (node (node (lf 11074183301) (lf 1138794) (lf 130853695586352) (lf 11074183301)) (node (lf 837764100167843978) (lf 864793387331960884) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306155323589) (lf 138001460477974) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007269) (lf 1071984263790657544) (lf 2007269) (lf 2007269))) (node (node (lf 1695889) (lf 1008918475777507404) (lf 1695889) (lf 1695889)) (node (lf 104465954128038) (lf 9150503897146556252218) (lf 104465954128038) (lf 104465954128038)) (node (lf 117112149942421) (lf 1130500274633703462) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260687) (lf 8560172032700990390284) (lf 3260687) (lf 3260687))) (node (node (lf 10738630792) (lf 864776897476165660) (lf 10738630792) (lf 10738630792)) (node (lf 141300197630113) (lf 954875278302806092) (lf 141300197630113) (lf 141300197630113)) (node (lf 1859683) (lf 1130512371275055172) (lf 1859683) (lf 1859683)) (node (lf 3375425) (lf 107758045659158) (lf 3375425) (lf 3375425))) (node (node (lf 1318945) (lf 125358016593996) (lf 1318945) (lf 1318945)) (node (lf 48933166964805) (lf 1103486371437723656) (lf 48933166964805) (lf 48933166964805)) (node (lf 136355080093896) (lf 693629115311538184) (lf 136355080093896) (lf 136355080093896)) (node (lf 3359091) (lf 8560172043696106668064) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1188989884648439812) (lf 102263641554996) (lf 130855843856464) (lf 1188989884648439812)) (node (lf 95119232770189) (lf 1116998268757737524) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 1130507970409906202) (lf 14027448523) (lf 14027448523)) (node (lf 2056379) (lf 8559955859918876213260) (lf 2056379) (lf 2056379))) (node (node (lf 5436088337) (lf 1026943867054456843) (lf 5436088337) (lf 5436088337)) (node (lf 105016045559963) (lf 8486403099391829803072) (lf 105016045559963) (lf 105016045559963)) (node (lf 1549304248956297288) (lf 1130500274902138922) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3326235) (lf 1044916484389912596) (lf 3326235) (lf 3326235))) (node (node (lf 120409073885339) (lf 102266124582956) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161600707) (lf 1117004865827848268) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280644) (lf 138004682817606) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3342667) (lf 7305649328194964455450) (lf 3342667) (lf 3342667))) (node (node (lf 123708011454621) (lf 15033253984) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933703852041) (lf 138004682309640) (lf 48933703852041) (lf 48933703852041)) (node (lf 892973) (lf 7674584199774221926408) (lf 892973) (lf 892973)) (node (lf 3473789) (lf 792723700276658212) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 286725) (lf 3408255) (lf 891802892078989348) (lf 286725)) (node (lf 1335331) (lf 15435907174) (lf 1335331) (lf 1335331)) (node (lf 110514274869385) (lf 1130488178260787212) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676909) (lf 7231871349203642138632) (lf 15906676909) (lf 15906676909))) (node (node (lf 900799099506311300) (lf 109960223064116) (lf 8560181067388035842110) (lf 900799099506311300)) (node (lf 130304007577765) (lf 109958276907060) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972619) (lf 1130531060154433562) (lf 14966972619) (lf 14966972619)) (node (lf 2105589) (lf 76971719704588) (lf 2105589) (lf 2105589))) (node (node (lf 14026940557) (lf 125351439925259) (lf 14026940557) (lf 14026940557)) (node (lf 102816351084699) (lf 8265060184905422045248) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558297154224275482) (lf 1130512369530224682) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3490077) (lf 720657310145576980) (lf 3490077) (lf 3490077))) (node (node (lf 8043618172539944263818) (lf 119858310889516) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1613893) (lf 9150566961834990714964) (lf 1613893) (lf 1613893)) (node (lf 130307497681093) (lf 1103509465611436106) (lf 130307497681093) (lf 130307497681093)) (node (lf 3244369) (lf 7674611231267590848538) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335431) (lf 900805696709787676) (lf 936839987864404006) (lf 1335431)) (node (lf 10773348923200854310916) (lf 7527172396562072010796) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979623499) (lf 1103509461450686476) (lf 58829979623499) (lf 58829979623499)) (node (lf 974965) (lf 891813890416492552) (lf 974965) (lf 974965))) (node (node (lf 81000834017453136196747268) (lf 981886979388424203) (lf 1071967775276744774) (lf 81000834017453136196747268)) (node (lf 1450033) (lf 1035947767908483124) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 1130517866417356832) (lf 123709085556937) (lf 123709085556937)) (node (lf 3187075) (lf 8560027917512914272268) (lf 3187075) (lf 3187075))) (node (node (lf 14161191059) (lf 9150359765465805717532) (lf 14161191059) (lf 14161191059)) (node (lf 4362592287) (lf 9150593972437638709312) (lf 4362592287) (lf 4362592287)) (node (lf 12913153249393756454942) (lf 1130517867491098672) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244331) (lf 999880487445659668) (lf 3244331) (lf 3244331))) (node (node (lf 103914386186389) (lf 109963645616186) (lf 103914386186389) (lf 103914386186389)) (node (lf 117111478853765) (lf 1117012562409242714) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108608413863) (lf 5460866824533992112136) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539291) (lf 7674755346455666966554) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630618117) (lf 13422878792) (lf 7305766433879904206896) (lf 4630618117)) (node (lf 1400875) (lf 8412697176895033917484) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 1130517865612050452) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056371) (lf 891787498916200456) (lf 2056371) (lf 2056371))) (node (node (lf 385035) (lf 981890281211904064) (lf 1044957166320730200) (lf 385035)) (node (lf 1466515) (lf 864793390150582330) (lf 1466515) (lf 1466515)) (node (lf 1794259) (lf 1103492970386636836) (lf 1794259) (lf 1794259)) (node (lf 3260681) (lf 792710506137124876) (lf 3260681) (lf 3260681))) (node (node (lf 117108525670533) (lf 8264979100320919928860) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115691389105) (lf 9150566955237920948296) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457250336) (lf 1130511271360757822) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3506485) (lf 93464394285078) (lf 3506485) (lf 3506485))) (node (node (lf 6375596059) (lf 136352327729216) (lf 6375596059) (lf 6375596059)) (node (lf 12027736542807803314182) (lf 1103469878763061256) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8121032805) (lf 720650709317632008) (lf 8121032805) (lf 8121032805)) (node (lf 3391851) (lf 891813892027105312) (lf 3391851) (lf 3391851)))) (node (node (node (lf 73735) (lf 837764097751072812) (lf 107764488273988) (lf 73735)) (node (lf 24741897609229) (lf 1008908577555300404) (lf 24741897609229) (lf 24741897609229)) (node (lf 936861435992506508) (lf 16845045782) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2039929) (lf 6124985642184786214924) (lf 2039929) (lf 2039929))) (node (node (lf 1695903) (lf 1008922873824018516) (lf 1695903) (lf 1695903)) (node (lf 1581241) (lf 8265123232001670463546) (lf 1581241) (lf 1581241)) (node (lf 14967005383) (lf 1130512369261789222) (lf 14967005383) (lf 14967005383)) (node (lf 3326229) (lf 8191246158425383026700) (lf 3326229) (lf 3326229))) (node (node (lf 1269787) (lf 8412634117704157593628) (lf 1269787) (lf 1269787)) (node (lf 9445602264933327044768) (lf 981896876067078220) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7181459491) (lf 134706147917892) (lf 7181459491) (lf 7181459491)) (node (lf 3522881) (lf 999907975236206614) (lf 3522881) (lf 3522881))) (node (node (lf 10625756967207516225552) (lf 125358553464916) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 44535120453641) (lf 1103492968507588616) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630362445917470794) (lf 828750301493461000) (lf 1630362445917470794) (lf 1630362445917470794)) (node (lf 3424633) (lf 8560226086891635212320) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548875) (lf 3539327) (lf 7305703377987562766374) (lf 548875)) (node (lf 11208532131) (lf 918828887084269612) (lf 11208532131) (lf 11208532131)) (node (lf 128107132035269) (lf 1130494775330652172) (lf 128107132035269) (lf 128107132035269)) (node (lf 1958118) (lf 8560036922513145774088) (lf 1958118) (lf 1958118))) (node (node (lf 352267) (lf 123154631229492) (lf 999903577189843006) (lf 352267)) (node (lf 6936768500368374268044) (lf 1008918473160097844) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040845519) (lf 1103478676466827296) (lf 16040845519) (lf 16040845519)) (node (lf 2007229) (lf 828747003226963980) (lf 2007229) (lf 2007229))) (node (node (lf 11879587985) (lf 136347495776267) (lf 11879587985) (lf 11879587985)) (node (lf 9224218816401005428890) (lf 8043735284817523802176) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245066907) (lf 1130525563669954602) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244321) (lf 101165002588180) (lf 3244321) (lf 3244321))) (node (node (lf 18143888236565) (lf 11543593004) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042086981) (lf 1026937270387376212) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041039229124) (lf 1130525566220091472) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3424597) (lf 792718202718519322) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597579) (lf 981870486713761803) (lf 828759099868315690) (lf 1597579)) (node (lf 125355869642914) (lf 7822338316140471222316) (lf 125355869642914) (lf 125355869642914)) (node (lf 120410416455883) (lf 1130488178797658132) (lf 120410416455883) (lf 120410416455883)) (node (lf 974931) (lf 7305766411889671651336) (lf 974931) (lf 974931))) (node (node (lf 95118293049477) (lf 102263641948218) (lf 999907975236354118) (lf 95118293049477)) (node (lf 106114751766673) (lf 123152416636980) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229322191048) (lf 1103509462792863776) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3252619) (lf 7305658327697637818380) (lf 3252619) (lf 3252619))) (node (node (lf 1220629) (lf 918820090991247388) (lf 1220629) (lf 1220629)) (node (lf 106115691405471) (lf 9150620994035402981440) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101321423) (lf 130853695823920) (lf 15101321423) (lf 15101321423)) (node (lf 3440941) (lf 855768595756695574) (lf 3440941) (lf 3440941))) (node (node (lf 720662262378037388) (lf 125356808634426) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125907840311429) (lf 9150621011627589025888) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143297191) (lf 6124949611188743929864) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342687) (lf 999883785980543002) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9463472261) (lf 15033491552) (lf 891809489148756016) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 8486511174787770613804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249124497688531386380) (lf 138004682407956) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1126034062429536434) (lf 909801897425715208) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 385055) (lf 105562176831552) (lf 385055) (lf 385055)) (node (lf 1387172460461703188) (lf 8412616119798322495546) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14698569875) (lf 134701180977188) (lf 14698569875) (lf 14698569875)) (node (lf 3195149) (lf 936849886958714892) (lf 3195149) (lf 3195149))) (node (node (lf 152833659912198) (lf 9150422815860589019164) (lf 152833659912198) (lf 152833659912198)) (node (lf 141300197744801) (lf 9150593976835685220424) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345490593) (lf 1130517868430622782) (lf 141302345490593) (lf 141302345490593)) (node (lf 3440955) (lf 1044931877552914454) (lf 3440955) (lf 3440955))) (node (node (lf 10805829787) (lf 125357748158536) (lf 10805829787) (lf 10805829787)) (node (lf 13893181639) (lf 1103473177297993736) (lf 13893181639) (lf 13893181639)) (node (lf 136904835916005) (lf 891787497707847688) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539307) (lf 130854233047072) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1122439) (lf 954857688062918700) (lf 1044943977549987910) (lf 1122439)) (node (lf 11068532857727317475340) (lf 900825483422728244) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1695823) (lf 16846274582) (lf 1695823) (lf 1695823)) (node (lf 1693419988264583256) (lf 7010429357724455305228) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2214731789) (lf 1008926172358901850) (lf 2214731789) (lf 2214731789)) (node (lf 34638576115755) (lf 9150593969139103825978) (lf 34638576115755) (lf 34638576115755)) (node (lf 1818822) (lf 1130517866820010022) (lf 1818822) (lf 1818822)) (node (lf 3277079) (lf 909804096448970764) (lf 3277079) (lf 3277079))) (node (node (lf 85232590831888008332066826) (lf 8265123215508996046876) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033730115) (lf 1008918473831350348) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 1130517868967493702) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 114355115524118) (lf 3162439) (lf 3162439))) (node (node (lf 12953329823) (lf 123159932829786) (lf 12953329823) (lf 12953329823)) (node (lf 48933703852101) (lf 134699301928968) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941613) (lf 8560009900915381501960) (lf 1941613) (lf 1941613)) (node (lf 3539321) (lf 1071984265401270304) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 774704900767711243) (lf 7305793449980110340134) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 94565113954348) (lf 11476983971) (lf 11476983971)) (node (lf 1044949476249747652) (lf 134702523580428) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040902862) (lf 1071950178929688584) (lf 16040902862) (lf 16040902862))) (node (node (lf 1400971) (lf 864793392096739386) (lf 909834882774548548) (lf 1400971)) (node (lf 8707709974640019669132) (lf 1117004865827602484) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 138001058627616) (lf 53331750395977) (lf 53331750395977)) (node (lf 25636552798) (lf 8559982881516640485388) (lf 25636552798) (lf 25636552798))) (node (node (lf 1204243) (lf 105563585773596) (lf 1204243) (lf 1204243)) (node (lf 12685107357) (lf 954868681233039424) (lf 12685107357) (lf 12685107357)) (node (lf 1126021967331868826) (lf 134702523875376) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3162407) (lf 7674737328758622568468) (lf 3162407) (lf 3162407))) (node (node (lf 1279039888305635348) (lf 14227767348) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125907571876035) (lf 8412724223781565628506) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003074085041038983332) (lf 138004682899536) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178841) (lf 101165405241370) (lf 3178841) (lf 3178841)))) (node (node (node (lf 7158066364012550996100) (lf 11543085063) (lf 1044936280029069354) (lf 7158066364012550996100)) (node (lf 125355869642884) (lf 918828889097732140) (lf 125355869642884) (lf 125355869642884)) (node (lf 927853687049044106) (lf 1130494775867523092) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 679987) (lf 7305793433487435923464) (lf 679987) (lf 679987))) (node (node (lf 7526974222789667537028) (lf 1116994971229945914) (lf 8560226109981379395658) (lf 7526974222789667537028)) (node (lf 105564995944592) (lf 136347495776308) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229322158224) (lf 1103475378200330276) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3318163) (lf 1071947980174835724) (lf 3318163) (lf 3318163))) (node (node (lf 10182981046450943836164) (lf 1026906483658752028) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1581121) (lf 8265060189303468556360) (lf 1581121) (lf 1581121)) (node (lf 1008928926708908190) (lf 134703329247300) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178801) (lf 130852218683414) (lf 3178801) (lf 3178801))) (node (node (lf 846764701413179532) (lf 109964048269376) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 8412634141899923931268) (lf 137997837049864) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1071983720075411622) (lf 7305541231908302716936) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3514795) (lf 8560027928508030550048) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 15435874315) (lf 936845485422542896) (lf 10000375941)) (node (lf 837764100167843978) (lf 9150611975841031946284) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306155323595) (lf 137999715434518) (lf 130306155323595) (lf 130306155323595)) (node (lf 958549) (lf 1071971069650927624) (lf 958549) (lf 958549))) (node (node (lf 1187979) (lf 918844280247222279) (lf 1187979) (lf 1187979)) (node (lf 12416606375) (lf 8265060181606887161914) (lf 12416606375) (lf 12416606375)) (node (lf 12544308436063486623812) (lf 138004682539044) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3162383) (lf 8560145011103226118156) (lf 3162383) (lf 3162383))) (node (node (lf 12416360585) (lf 8043645193033766928412) (lf 12416360585) (lf 12416360585)) (node (lf 106115288670369) (lf 1117002666804592712) (lf 106115288670369) (lf 106115288670369)) (node (lf 140752589668512) (lf 1130531062570352702) (lf 140752589668512) (lf 140752589668512)) (node (lf 3277119) (lf 999903577189629974) (lf 3277119) (lf 3277119))) (node (node (lf 14966579355) (lf 116561923440716) (lf 14966579355) (lf 14966579355)) (node (lf 8486430125394151096454) (lf 1130500272620437512) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020816129425608) (lf 6493947543058389352456) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3441009) (lf 7305793446681575456800) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1188959098322862084) (lf 94565113888779) (lf 114361558040656) (lf 1188959098322862084)) (node (lf 97318390292621) (lf 1008911876090232884) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 1130496975293464602) (lf 5302214727) (lf 5302214727)) (node (lf 140754200461496) (lf 7674512144379207122956) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 3288473609) (lf 1117012562409111559) (lf 3288473609) (lf 3288473609)) (node (lf 1414164371814563866) (lf 8043681241621995257920) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 66526426865737) (lf 134706147672102) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244315) (lf 130851279667212) (lf 3244315) (lf 3244315))) (node (node (lf 102815008792731) (lf 1026906484061798428) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161584323) (lf 9150611993433217990732) (lf 14161584323) (lf 14161584323)) (node (lf 59930430971941) (lf 1103509465343000646) (lf 59930430971941) (lf 59930430971941)) (node (lf 3293511) (lf 7010483408616565243930) (lf 3293511) (lf 3293511))) (node (node (lf 15100813469) (lf 136354072559706) (lf 15100813469) (lf 15100813469)) (node (lf 48933166948361) (lf 1103509461182251016) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742765) (lf 7231862342004387381256) (lf 7315742765) (lf 7315742765)) (node (lf 3391869) (lf 7305676355290286866468) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1335429) (lf 837755301926486044) (lf 8191246172719034187814) (lf 1335429)) (node (lf 15235113123) (lf 837764095804915756) (lf 15235113123) (lf 15235113123)) (node (lf 1044949476249731208) (lf 1103492968776024076) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 202317388120144) (lf 7453277314084833198088) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 80999653353768227677749252) (lf 918836583665713163) (lf 130855037763652) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 116555346772020) (lf 4228259887) (lf 4228259887)) (node (lf 101553310987325458780586000) (lf 1103490771094913056) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17249018081) (lf 7010483400919983849484) (lf 17249018081) (lf 17249018081))) (node (node (lf 3422773267) (lf 123155772080156) (lf 3422773267) (lf 3422773267)) (node (lf 864795044787617948) (lf 981890278997311552) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1826911) (lf 1130512369932877872) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 7674755343157132083220) (lf 3309863) (lf 3309863))) (node (node (lf 88521223397525) (lf 15435874356) (lf 88521223397525) (lf 88521223397525)) (node (lf 117111747322053) (lf 1026940568922259546) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108608643271) (lf 16846274648) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391835) (lf 8191210137324945391642) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483101701) (lf 425995) (lf 999892582073565226) (lf 2483101701)) (node (lf 1324114368157466630) (lf 8412670155297269645356) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1679437) (lf 1103489670777962516) (lf 1679437) (lf 1679437)) (node (lf 2007251) (lf 8560172030501967134728) (lf 2007251) (lf 2007251))) (node (node (lf 253969) (lf 918839886428602432) (lf 999913472794493008) (lf 253969)) (node (lf 3557187619) (lf 8043645209526441345082) (lf 3557187619) (lf 3557187619)) (node (lf 1745107) (lf 1130507971080994852) (lf 1745107) (lf 1745107)) (node (lf 3383707) (lf 765688908372852748) (lf 3383707) (lf 3383707))) (node (node (lf 117108525670547) (lf 7379535384781250838556) (lf 117108525670547) (lf 117108525670547)) (node (lf 1441187619047604256) (lf 8265096218100487585864) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332689952801) (lf 138002669437008) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309873) (lf 891802890870751254) (lf 3309873) (lf 3309873))) (node (node (lf 4228128799) (lf 123158187999296) (lf 4228128799) (lf 4228128799)) (node (lf 1630279) (lf 1103463281693196296) (lf 1630279) (lf 1630279)) (node (lf 57731273498697) (lf 7305577260705321746440) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457381) (lf 828759099197227040) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221666949) (lf 16644104312) (lf 909831590682116158) (lf 13221666949)) (node (lf 102266058326154) (lf 900822184887795764) (lf 102266058326154) (lf 102266058326154)) (node (lf 114912724033677) (lf 138001997414422) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007253) (lf 666609712141336588) (lf 2007253) (lf 2007253))) (node (node (lf 1302667) (lf 1008918473160097803) (lf 1302667) (lf 1302667)) (node (lf 12752191666) (lf 8043735281518988918842) (lf 12752191666) (lf 12752191666)) (node (lf 134154714497220) (lf 1130507971215212582) (lf 134154714497220) (lf 134154714497220)) (node (lf 3293455) (lf 1071964472849498124) (lf 3293455) (lf 3293455))) (node (node (lf 12349341844) (lf 9150449837458353291292) (lf 12349341844) (lf 12349341844)) (node (lf 7121298999747529801888) (lf 9150539935839179931724) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 6913040483) (lf 1103496271069052996) (lf 6913040483) (lf 6913040483)) (node (lf 3408193) (lf 999906875724562454) (lf 3408193) (lf 3408193))) (node (node (lf 53330676293661) (lf 13691076684) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729259987013) (lf 1130507969201946632) (lf 57729259987013) (lf 57729259987013)) (node (lf 136355080077512) (lf 8559982879317617229832) (lf 136355080077512) (lf 136355080077512)) (node (lf 3424627) (lf 891800693055733792) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1188989885118226438) (lf 102263909990452) (lf 122058139484248) (lf 1188989885118226438)) (node (lf 103915460059277) (lf 918844280247222324) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448519) (lf 1130512368456482842) (lf 14027448519) (lf 14027448519)) (node (lf 25502318700) (lf 1071938084570038284) (lf 25502318700) (lf 25502318700))) (node (node (lf 5436219409) (lf 1026943869671735392) (lf 5436219409) (lf 5436219409)) (node (lf 103916399583387) (lf 900825485704495168) (lf 103916399583387) (lf 103916399583387)) (node (lf 1794139) (lf 138001058709546) (lf 1794139) (lf 1794139)) (node (lf 3375389) (lf 7010456383720266088468) (lf 3375389) (lf 3375389))) (node (node (lf 120409073901723) (lf 105564659515436) (lf 120409073901723) (lf 120409073901723)) (node (lf 15235342531) (lf 8265123246295321624660) (lf 15235342531) (lf 15235342531)) (node (lf 107598678076773038304280612) (lf 1103496271471706186) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375437) (lf 738675007189975066) (lf 3375437) (lf 3375437))) (node (node (lf 12953329809) (lf 136354475212896) (lf 12953329809) (lf 12953329809)) (node (lf 57729796874249) (lf 1103463281961631756) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693645) (lf 738665111585325064) (lf 7315693645) (lf 7315693645)) (node (lf 3506557) (lf 8560081973902582349860) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 548869) (lf 3441023) (lf 909817290588504100) (lf 548869)) (node (lf 2617548835) (lf 136354877866086) (lf 2617548835) (lf 2617548835)) (node (lf 128107132035271) (lf 1103469879031496716) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906480301) (lf 7305658325498614562824) (lf 15906480301) (lf 15906480301))) (node (node (lf 1138699) (lf 116557292929076) (lf 909831584239665214) (lf 1138699)) (node (lf 103915728511117) (lf 1117002666804314164) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714443) (lf 138004682457114) (lf 16040714443) (lf 16040714443)) (node (lf 2105581) (lf 1044912086343401484) (lf 2105581) (lf 2105581))) (node (node (lf 10805715081) (lf 1117018060974129252) (lf 10805715081) (lf 10805715081)) (node (lf 9224227824150620029098) (lf 8412634137495366893632) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1558297154224209946) (lf 1130514568553513002) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522845) (lf 738671708655091732) (lf 3522845) (lf 3522845))) (node (node (lf 8043618171440365453450) (lf 123156845821996) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 46734412161093) (lf 8412724220483030745172) (lf 46734412161093) (lf 46734412161093)) (node (lf 125909316706469) (lf 134706147967050) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342673) (lf 765696604954247194) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597575) (lf 918820090991050763) (lf 1071971071664193574) (lf 1597575)) (node (lf 125905692565667) (lf 8265042159511796252716) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979639883) (lf 134706147459084) (lf 58829979639883) (lf 58829979639883)) (node (lf 958563) (lf 936849886690279432) (lf 958563) (lf 958563))) (node (node (lf 95118293082253) (lf 981886982677020730) (lf 936857580050448454) (lf 95118293082253)) (node (lf 4362477613) (lf 119853881704500) (lf 4362477613) (lf 4362477613)) (node (lf 114912724066449) (lf 87968782680096) (lf 114912724066449) (lf 114912724066449)) (node (lf 3195139) (lf 6272640659568023879692) (lf 3195139) (lf 3195139))) (node (node (lf 12013756563) (lf 837755296490618908) (lf 12013756563) (lf 12013756563)) (node (lf 4228341807) (lf 8486529200181396406336) (lf 4228341807) (lf 4228341807)) (node (lf 15101321435) (lf 134701986283568) (lf 15101321435) (lf 15101321435)) (node (lf 3260715) (lf 1044916484390453268) (lf 3260715) (lf 3260715))) (node (node (lf 88521223348365) (lf 116560715481146) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907571875973) (lf 8486529217773582450784) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526599) (lf 630578716099051528) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244383) (lf 909811793030365210) (lf 3244383) (lf 3244383)))) (node (node (node (lf 2483200005) (lf 13422911560) (lf 7305793455477668479024) (lf 2483200005)) (node (lf 58827831877675) (lf 981879283881033772) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388872717) (lf 134700107235348) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 8191246156226359771144) (lf 1859795) (lf 1859795))) (node (node (lf 647179) (lf 1008911876090232843) (lf 130856782643288) (lf 647179)) (node (lf 12550824099) (lf 9150449853951027707962) (lf 12550824099) (lf 12550824099)) (node (lf 1728707) (lf 1130514568150859812) (lf 1728707) (lf 1728707)) (node (lf 3293449) (lf 8560081960708442816524) (lf 3293449) (lf 3293449))) (node (node (lf 954848892909928580) (lf 8412553052910864777244) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691389089) (lf 8412724213885960978504) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401054597152) (lf 1103490773108179006) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3522869) (lf 1044928579017981974) (lf 3522869) (lf 3522869))) (node (node (lf 4228112407) (lf 112163608428616) (lf 4228112407) (lf 4228112407)) (node (lf 12027736546106405347334) (lf 1130491476527284232) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7047258185) (lf 738665108095549448) (lf 7047258185) (lf 7047258185)) (node (lf 3441003) (lf 936849888300892192) (lf 3441003) (lf 3441003)))) (node (node (node (lf 188423) (lf 837764092583575563) (lf 936857586492899398) (lf 188423)) (node (lf 26941055082509) (lf 1026922976333217844) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062963875027697804) (lf 138003608223766) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 66528440295513) (lf 6272559594774731063308) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 927828394321723526) (lf 116555346771979) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 2039993) (lf 8412697184591615311930) (lf 2039993) (lf 2039993)) (node (lf 14899888326) (lf 1103492970520854566) (lf 14899888326) (lf 14899888326)) (node (lf 3162391) (lf 8560181039900245147660) (lf 3162391) (lf 3162391))) (node (node (lf 50029725442067) (lf 918820093004709916) (lf 50029725442067) (lf 50029725442067)) (node (lf 9445602263833815416992) (lf 9150566957436944203852) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15504023779) (lf 138004682801220) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 1044943972181000214) (lf 3547567) (lf 3547567))) (node (node (lf 10805829789) (lf 126458065109076) (lf 10805829789) (lf 10805829789)) (node (lf 57730333745223) (lf 1130514566271811592) (lf 57730333745223) (lf 57730333745223)) (node (lf 1630362445917470762) (lf 7231844327605877866504) (lf 1630362445917470762) (lf 1630362445917470762)) (node (lf 3449251) (lf 1071971071261540384) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286739) (lf 94567060045835) (lf 792724799788285990) (lf 286739)) (node (lf 11476967587) (lf 954857684640104492) (lf 11476967587) (lf 11476967587)) (node (lf 114912455598217) (lf 1130496974353940492) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040902862) (lf 6494019600652427411464) (lf 16040902862) (lf 16040902862))) (node (node (lf 614411) (lf 136348502523956) (lf 7674737355146901635140) (lf 614411)) (node (lf 8707709976289488486564) (lf 1026932871938015284) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297862) (lf 1130500274231050272) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941693) (lf 7010456379322219577356) (lf 1941693) (lf 1941693))) (node (node (lf 14027071633) (lf 94568469331996) (lf 14027071633) (lf 14027071633)) (node (lf 9224227823600260169882) (lf 8265096213702441074752) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245001371) (lf 1103509463463952426) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277089) (lf 8560145015501272629268) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236557) (lf 136350985551916) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926681079912863791333380) (lf 9150611997831264501844) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041039229092) (lf 1103509466014089296) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473749) (lf 1071953478672580634) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1335443) (lf 85769020735499) (lf 7305703380186586021930) (lf 1335443)) (node (lf 1026915284114751620) (lf 8043699245025388494892) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410282221763) (lf 1130491477332590612) (lf 120410282221763) (lf 120410282221763)) (node (lf 974899) (lf 855758701897170952) (lf 974899) (lf 974899))) (node (node (lf 112710479093893) (lf 102261695397899) (lf 1044943972181147718) (lf 112710479093893)) (node (lf 105564995944592) (lf 1117015860944044084) (lf 105564995944592) (lf 105564995944592)) (node (lf 8265082710607389065360) (lf 138004682506272) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3260675) (lf 7453232280287582666764) (lf 3260675) (lf 3260675))) (node (node (lf 29139004465171) (lf 954848888547082268) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953575583) (lf 1116998268758081600) (lf 12953575583) (lf 12953575583)) (node (lf 15101321375) (lf 134706147754032) (lf 15101321375) (lf 15101321375)) (node (lf 3457325) (lf 84668301131798) (lf 3457325) (lf 3457325))) (node (node (lf 846764701413228692) (lf 126456320278586) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 125908377182341) (lf 1117015860944126048) (lf 125908377182341) (lf 125908377182341)) (node (lf 1071984270166999238) (lf 6272523563778688778248) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3408225) (lf 1044919782925336602) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000343173) (lf 15301927012) (lf 8191246178216592326704) (lf 10000343173)) (node (lf 90068884532267570048622602) (lf 1008900881645305900) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12249124496039062568972) (lf 137999044263958) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007157) (lf 8560199052099731406856) (lf 2007157) (lf 2007157))) (node (node (lf 647199) (lf 105560230330379) (lf 647199) (lf 647199)) (node (lf 11363716796102272647188) (lf 900822187169611834) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1744981) (lf 1103503965503078436) (lf 1744981) (lf 1744981)) (node (lf 3244301) (lf 101164465717260) (lf 3244301) (lf 3244301))) (node (node (lf 152834129715206) (lf 7379562406379015110684) (lf 152834129715206) (lf 152834129715206)) (node (lf 106115557171377) (lf 8486529204579442917448) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345375905) (lf 134702925807678) (lf 141302345375905) (lf 141302345375905)) (node (lf 3473723) (lf 12348751894) (lf 3473723) (lf 3473723))) (node (node (lf 12819112095) (lf 126457259802696) (lf 12819112095) (lf 12819112095)) (node (lf 15503794375) (lf 1130494775062216712) (lf 15503794375) (lf 15503794375)) (node (lf 128108608659657) (lf 936823494652641288) (lf 128108608659657) (lf 128108608659657)) (node (lf 3285391) (lf 7674701306558673305632) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1368199) (lf 954857684640038923) (lf 130855172767814) (lf 1368199)) (node (lf 11068532859376786243596) (lf 918839882200645684) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5436465227) (lf 1103469879971020826) (lf 5436465227) (lf 5436465227)) (node (lf 1693419988130267224) (lf 7231790286609372577804) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 3288473613) (lf 1008926169741606923) (lf 3288473613) (lf 3288473613)) (node (lf 34638576050203) (lf 9150620990736868098106) (lf 34638576050203) (lf 34638576050203)) (node (lf 14899888326) (lf 134701315194918) (lf 14899888326) (lf 14899888326)) (node (lf 3293463) (lf 1071967771384430604) (lf 3293463) (lf 3293463))) (node (node (lf 85232590957989897477251082) (lf 8412697168098940895260) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5033746499) (lf 9150593979034708475980) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 134703462678598) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 1044949469739221014) (lf 3211591) (lf 3211591))) (node (node (lf 15100813471) (lf 125358956118106) (lf 15100813471) (lf 15100813471)) (node (lf 57729796874309) (lf 137997836812296) (lf 57729796874309) (lf 57729796874309)) (node (lf 893035) (lf 1071944681371467784) (lf 893035) (lf 893035)) (node (lf 3187075) (lf 7305658340891777351716) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 85765396856843) (lf 882796792335859750) (lf 1106053)) (node (lf 12013854883) (lf 1116987273641361452) (lf 12013854883) (lf 12013854883)) (node (lf 8560226109437932765320) (lf 1130507969470382092) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315726385) (lf 7010555456314998652936) (lf 7315726385) (lf 7315726385))) (node (node (lf 1663115) (lf 864793387331960843) (lf 8560199085085080240196) (lf 1663115)) (node (lf 8707709976289488437388) (lf 981901273039798324) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436448841) (lf 1130507970812559392) (lf 5436448841) (lf 5436448841)) (node (lf 25636552766) (lf 1071941383104970764) (lf 25636552766) (lf 25636552766))) (node (node (lf 1543675923) (lf 109961632350236) (lf 1543675923) (lf 1543675923)) (node (lf 12953559213) (lf 9150539929242110165056) (lf 12953559213) (lf 12953559213)) (node (lf 1126021967331803290) (lf 1130507971886301232) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3211559) (lf 891794095985967124) (lf 3211559) (lf 3211559))) (node (node (lf 1279039888305635340) (lf 14630469684) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 117111747289283) (lf 8486511200076538052698) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892455) (lf 134705073340504) (lf 1892455) (lf 1892455)) (node (lf 3277145) (lf 1044936278955327514) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1089541) (lf 11543830572) (lf 882798991359115306) (lf 1089541)) (node (lf 1368103) (lf 9150503889449974857772) (lf 1368103) (lf 1368103)) (node (lf 981897982156300426) (lf 1103475377126588436) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 13651122103079349665842) (lf 7453367386077380771848) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 7527046280383705464964) (lf 1116994971498381370) (lf 1071971074080112714) (lf 7527046280383705464964)) (node (lf 12886352016) (lf 7379562422871689527354) (lf 12886352016) (lf 12886352016)) (node (lf 1008921229187940496) (lf 1103478676735262756) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3449251) (lf 6494019602851450667020) (lf 3449251) (lf 3449251))) (node (node (lf 10182981059645083369476) (lf 1035913683047710748) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35738356162593) (lf 918844282260521032) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843297) (lf 134703463465030) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 936836688792256534) (lf 3211569) (lf 3211569))) (node (node (lf 1302559) (lf 112163071557696) (lf 1302559) (lf 1302559)) (node (lf 8412670170696942895236) (lf 138001997799494) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 7453115184498247565320) (lf 1908841) (lf 1908841)) (node (lf 3539297) (lf 828753601639006240) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11074117765) (lf 15436177510) (lf 999895880608448560) (lf 11074117765)) (node (lf 94569476931722) (lf 1035922479409578028) (lf 94569476931722) (lf 94569476931722)) (node (lf 114912724082829) (lf 138000118136854) (lf 114912724082829) (lf 114912724082829)) (node (lf 958517) (lf 999873890375893000) (lf 958517) (lf 958517))) (node (node (lf 1187975) (lf 981896874993221643) (lf 1187975) (lf 1187975)) (node (lf 12819308711) (lf 8412634134196832010298) (lf 12819308711) (lf 12819308711)) (node (lf 12544308436063486623764) (lf 1130496976098770982) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3211535) (lf 882782498684698636) (lf 3211535) (lf 3211535))) (node (node (lf 12416458889) (lf 8412580074508629049372) (lf 12416458889) (lf 12416458889)) (node (lf 141300197695665) (lf 8043735291414593568844) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564843680) (lf 138004682752062) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3309887) (lf 1044939574134423574) (lf 3309887) (lf 3309887))) (node (node (lf 14966841503) (lf 119860458373196) (lf 14966841503) (lf 14966841503)) (node (lf 1646665) (lf 134702523547656) (lf 1646665) (lf 1646665)) (node (lf 136355080093924) (lf 7305604282303086018568) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457393) (lf 882793493800976416) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9740205138888510980100) (lf 94567328989228) (lf 999913478834339920) (lf 9740205138888510980100)) (node (lf 130304007577771) (lf 1026926274868150324) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989323) (lf 1130500273828397082) (lf 6375989323) (lf 6375989323)) (node (lf 136905574121656) (lf 666609716570521612) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 5435957257) (lf 1117012563415990362) (lf 5435957257) (lf 5435957257)) (node (lf 1414162721943142426) (lf 8265042170506912530496) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526963769417) (lf 138004682555430) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277083) (lf 1071984264059093004) (lf 3277083) (lf 3277083))) (node (node (lf 102814874558611) (lf 9150611967044938924060) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235326147) (lf 1035940071595622476) (lf 15235326147) (lf 15235326147)) (node (lf 57731139018789) (lf 1130531063107223622) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342663) (lf 720660608680460314) (lf 3342663) (lf 3342663))) (node (node (lf 106113677893777) (lf 125359358771296) (lf 106113677893777) (lf 106113677893777)) (node (lf 57729259970569) (lf 1130531058946473992) (lf 57729259970569) (lf 57729259970569)) (node (lf 893029) (lf 7305649318299359805448) (lf 893029) (lf 893029)) (node (lf 3416479) (lf 8560054952304818077732) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597573) (lf 864776894657298443) (lf 8560181054193896308774) (lf 1597573)) (node (lf 8338730055520019054755) (lf 8043645201829859950636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 1103496267310956556) (lf 1663051) (lf 1663051)) (node (lf 202317388120112) (lf 792708307113869320) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 81000833945388945089052676) (lf 918836587893719098) (lf 8560289157077627813956) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 1117009263874179124) (lf 3154468903) (lf 3154468903)) (node (lf 114912858317001) (lf 1130512368859136032) (lf 114912858317001) (lf 114912858317001)) (node (lf 17249018049) (lf 720652912099065868) (lf 17249018049) (lf 17249018049))) (node (node (lf 5570256915) (lf 125354795368476) (lf 5570256915) (lf 5570256915)) (node (lf 1564735) (lf 9150566950839874437184) (lf 1564735) (lf 1564735)) (node (lf 6510338139) (lf 1103492971191943216) (lf 6510338139) (lf 6510338139)) (node (lf 3326247) (lf 909808494495481876) (lf 3326247) (lf 3326247))) (node (node (lf 88521223397517) (lf 868404) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907840344261) (lf 9150612001129799385178) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608643239) (lf 138004683014238) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440987) (lf 8560145018799807512602) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630585349) (lf 12482723851) (lf 936849889374634032) (lf 4630585349)) (node (lf 1324114368627269638) (lf 954857686116761644) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 44535388921925) (lf 1103490770289606676) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007219) (lf 1071964472581062664) (lf 2007219) (lf 2007219))) (node (node (lf 385041) (lf 954868683179196480) (lf 1044949469739286608) (lf 385041)) (node (lf 3557187603) (lf 8265006138411358617658) (lf 3557187603) (lf 3557187603)) (node (lf 14698586323) (lf 1103489671851704356) (lf 14698586323) (lf 14698586323)) (node (lf 3178761) (lf 8560054939110678544396) (lf 3178761) (lf 3178761))) (node (node (lf 10537312389) (lf 7527109337371195686940) (lf 10537312389) (lf 10537312389)) (node (lf 175926222913568) (lf 954873079279550536) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332287299617) (lf 16443179096) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375413) (lf 90165859352598) (lf 3375413) (lf 3375413))) (node (node (lf 6375612447) (lf 125357211287616) (lf 6375612447) (lf 6375612447)) (node (lf 56630151028807) (lf 1130484879457419272) (lf 56630151028807) (lf 56630151028807)) (node (lf 8121032807) (lf 7674512142180183867400) (lf 8121032807) (lf 8121032807)) (node (lf 3506533) (lf 7305703374689027883040) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221798021) (lf 16643981323) (lf 1044939579503476798) (lf 13221798021)) (node (lf 1417261) (lf 918836583665713204) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 138002265882646) (lf 130306155323533) (lf 130306155323533)) (node (lf 991351) (lf 5682263784414951669772) (lf 991351) (lf 991351))) (node (node (lf 1695883) (lf 112157300195339) (lf 1695883) (lf 1695883)) (node (lf 12349489318) (lf 8265096210403906191418) (lf 12349489318) (lf 12349489318)) (node (lf 134154714497172) (lf 1103489671985922086) (lf 134154714497172) (lf 134154714497172)) (node (lf 3178773) (lf 7453376395475658784780) (lf 3178773) (lf 3178773))) (node (node (lf 12349243528) (lf 8265042150715703230492) (lf 12349243528) (lf 12349243528)) (node (lf 9445602264933595545776) (lf 8265123241897275113548) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7181475939) (lf 134703328460868) (lf 7181475939) (lf 7181475939)) (node (lf 3440961) (lf 1044942872669356054) (lf 3440961) (lf 3440961))) (node (node (lf 10625612834976808796176) (lf 136353133035596) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 40136939708425) (lf 1103489669972656136) (lf 40136939708425) (lf 40136939708425)) (node (lf 59930565173291) (lf 1071941382836535304) (lf 59930565173291) (lf 59930565173291)) (node (lf 3252619) (lf 8560181050895361425440) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9731907717) (lf 105562176487476) (lf 15973417048) (lf 9731907717)) (node (lf 130303739125901) (lf 954873077803057204) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966989007) (lf 909811794976522266) (lf 14966989007) (lf 14966989007)) (node (lf 2105595) (lf 765688905285681164) (lf 2105595) (lf 2105595))) (node (node (lf 9731940489) (lf 1035951068658057312) (lf 9731940489) (lf 9731940489)) (node (lf 105015911276715) (lf 9150485886046581620800) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909905995) (lf 1130507971483648042) (lf 52232909905995) (lf 52232909905995)) (node (lf 3391773) (lf 693635712381304852) (lf 3391773) (lf 3391773))) (node (node (lf 120409073868947) (lf 109962706092076) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161633475) (lf 8412697198885266473044) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076771388835266596) (lf 1130517869235929162) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457357) (lf 747682206444732442) (lf 3457357) (lf 3457357))) (node (node (lf 15100813457) (lf 126459138850916) (lf 15100813457) (lf 15100813457)) (node (lf 57730333745161) (lf 1130484879725854732) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693613) (lf 8560027915313891016712) (lf 7315693613) (lf 7315693613)) (node (lf 3539325) (lf 936849888569327652) (lf 3539325) (lf 3539325)))))))
set_option maxRecDepth 524288 in
private def p33502 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x344c14c825f0cf61cd41558335066547ee0cf91cea3f346f465781571a8547de2e78230a27b0aac89e8238a3eb1fbc38a51bd83b61aa406182830d0619fc33d833305ca0d9a354cc29018647c48f08caf01da02248de81d703a6367c6368c87031e046c03391ad02921b9c37486a50d521c2437981e10a3e05b28dec0c323e219ec8de8332a3e71fc437951f18d061a048f7c67b05260a5c8f4c09523d1469e06186830d0219ec06a80d906660ab48d3829323db0a5c8f4c20f04b9469e061867b01b20ccc1568d31066a036c06a825f0d0619fc33c80ab020a040407f84371b2a32bc1b38bfb1b1246b416b8065011e33dc14d91a6a21b10f433c913f08b2115c6bd8d671b2a01ac238836b07b247a46cf84850a6a14dc88651eb8fde1db28f4c47100d607148f3c0d323cb1b6435687710781478e3f886d6a3c3073c33d91df86920cca061c0c31a85477635291db8e1207828cac6830cfe19ec8ca51d983be475e06991a90e11473e33d86792393024c0c251a3a346063c0488c28a307191403782de818719ec24980c31a620d1419980d9055d124e33d81cf2305030e8dd8d130186098466a82631852015c04882990cf619e465791ad239e2fec249818b016603640c282d7190e31b467b811b04164722249c06501f246b414c808d0926075c0e98d9f18da321c8cf91d58236474e06986d923a31ab4375814a89270a64046867b06660b5c19a8cf70416124a8e7c05701221a0c07f822b016600bc0aa81af239b074c8c3449381f246b403481df0e121c3435286ad0daa1c5436180d3047601f403a8597077e124c01f8d7b1b2a43fc6b351cb8236472603481490472471e37687cf0e3547160a4807523871b9c8e0c7ef0d7d46fe38586e18fe21b828dec3451a8546ee33d91b9812a09628dbc457086d462e08a811b2315448604b9120a36b1ad438e40c38cf2190c4c280c303ae074c6cf8c870a0236248d2d13f09dd030e33d80c3066520ee40288358fee1f12061cd43066a263433d897b107608d46898249106a20e433c898501860d1c1a28caf1a62469c07c8d95235611b48cf8427234a367c6c48535095210da8d9c71d01a61ad436e42358cf60962061c0c3235e321a116c22d003a08d2061d1ad195e06dc06180bd0cf619e40498185033a062c0cf8c4d1852010404e86cd0d521cdc8d68caf036e033405e867b06660cd41a482ab1a61032606680c92363082c11c51af838231b28d6c1bb18d946ae15580d30e6a46a63f786d4a34f19e407e82ab0e6a1a9436a80d308de11c48ce51a58cf619e407c82ab0e6a1cec35286b10daa1c3c069919f1b3e14d429b81e30316468c0c28c86a347062c0c6818f189a30a48d0c0550165467e33c847908ee46766bd913f1b11466e0eb91998c8613a28cbc06f041a090a3ebc61f0d731ae43eb519582120d9c1995193a1ae19a28c8c01f006608aa8c7c05321f9463628e84e8a317461c64351898cc6200634b86bd90021af43f9c7f30cf9461e33d8679230b024c0c45183868e0cca86dc65f21b5460616b8d42a2ff190c275517d85ca0b0c16e514789ee126c2e59146873b19741ce84dca2c7458c3a4517b842e0864326514d8632453235dc6bb0fd545e6054846aa2ef19842e18668a2eb05a40ca51738fc21af440091718cbe1a628b7c7e30e831fdc3a0516d842600d28b5c6bd0eb545a62a0878b0fee1eba8b3c1dd06751d0e32e84bd0282137a35bc74306761adc3af51659002458e401873ea2c30b34892c67d224a1d0a8afc6510cd9457634f865905d219d23eec7dd0c6d1e363f3878c8f371e6c40186fca2b71e248acc8030f35455e33d830906160b1c12b5151a2a219328aac70122a71f9c3a15151805e00c42b8514f815207e40d8514d83ee02a40d8514b86321a428a4c6950c3a200440187d0a28f19a42a084b78fca1f9c3d844ad895a036c25b5145803600c41d951438422083c89d5141a27602541078256a2170de4885513f812e120c1bc843a96e32dc42dc85c516f12dc65ba85bf16e144d689a8e5107c6391289ad1351ca60f9c721513d8e2a1fbc39a430d8cf60c4c186513b8cf60c3289cc0d901b614d289bc3170d2144d61fc83e11c9144ce3e786eca26301c4241912f87aa44b62ce864ca257037c0718034a253194c2c091278cfa1eec892c7e70ff1084e10882130c99448e04b8bf32243121421d511f891a039a88ec64709d12b1e06b80e10405288e5118313158d446e0368413010944662a5911788fe12d288ac06d02120212889c06d08220212888c10d221f0d5415b510d878212743b687ef0f05442e04b84830865442633f8558a20f153c34851058a921a42881c47f096a036429a510197ce14045f950f7812e0dcc87b50ff88fa01c4200837107a943d623e90f4a1fb01b4085840f010943ee0e8854b08fe14d287cc06d08fa10241ea50f788a611ec21950f5881212d2879c67d06721fd43fb875ca1e30c6c34850ef884a17cc876c50321d719f43cd90e990061fca12ac21504a9439e2f984250bd11ee63fb87b8a1cb1804134c26921c719f439787d90ff543863038690a1bf109428450dd824a04a40d744a3894612ac07350db8cd6436634b90d78fc243564018800a1a704a40c150d18982130c01a50cf8bf60a9c31150cd8bf2112a865c2a70bf609a2334c6510cd1) (ReplayFast.packedGroup 6 0xfc1fb8076a56b18448cf527781e64ad290dc335056d48462d186148d631f940e680730d6248440799231191d48460db9277238b0a8c617c065185e1eac38e8239001e00148e246b183aa06dc06e80650cf649dc15186b1257230bc3d5871d236208e490d8d0c985f019436386ef24211ac693b82a3039a06dc03280f301d6302492c92a7185e322c08b86b123614ae693b82a3036e039403292b90f9e1b6c38d8239047e002c2cb80d30c2a467a93bc1d3039a06dc032925b192e03cc93b8074a5731bb40db92b780ca053a95ac611195d4ace08b814aa56311dc06952af82d647a694892090de9478e00a80d323c61a9a394c7ab0e5132e633d8cb923d233ea956d2ad190d4a5e1079296a55b0bbc68947698fbe1da2955c20f05251dde3ac8776a5530d1415b52a7812219ec13a8258a54b11b4951c61119ed46de8db80d2a543015c13d929f841e08aa94ec6d701a54a6e04a91aca53349b419f52978cf60254138825aa47b48f40ef529585de05aa949c6c30d9d4a4608d8148a51f0bbc125528d8cf64a2e0e98332a5130234125479d8ca21e72943d187024206d2942c32106711a663178698a50704b40ad52818c8a056492582dca49b493430a474b8fee1d2a93fc06501e606ec932527da4121c3293dc0d9056d49e608682b6a4ef1afc3f786e7029d1b4e39487ab0da549d60818283055d489e04881030506489a939d1e118ed49c60f981aea4df08042ac526d8dba1d7a935c535091213aa934c66b24cf19f43f187f70fe949960ef91d10e19495e32184e6a48f034c8d4d1a900ed216e00d804d036a061a3f2c0e50c2231b235dc6bb0f2112de25b85428f3b197c33547498ab214d2291c7f70f39061633d8523136206144e1832103b60cec936875c830b148c3a4818518f60d1c63c41858a4619e442d867b039a07cc0c247498c8a0c7c17282dc8dbb1f9c3f2466d8dba034a291c67b13621a0c33f8523063e0c8493345238cf626c492b85230cda31c40e992468cdb19fc93782e7133e282432b865f24ca1d243a888030ece1f84406866d22e214ec28e926aa4af49a440287f70e96495a3c5c7f70f1549be934880524db1fdc3a59264a4d319e44f9867f24d228248b8851d0a3e49ae2aa89faa4d318e433f867490b3195c15d82cc8a471a0c33f8523054a2164933c9c324c70b941b0516b85760bca42cc67b136245ac92b4523992e1a0c33f83631a2e270c1538d1701f231ec62d81bb0cf227cc42c86830d0226349318cff05260a6492c8c3b022e49943a88767101a148a932c67b24ae26c2291c69b0a4648e2931c85b0c8a28868d682e2943b19ec50e8321144149861a28c78a2d70ce48b58748a4bf4864305c5970c15497615d82ca846b024c11a5259812619e433d9258a4b7024c33c867b007200ec60b8c3b24b304840d18186a4af0bcc15d899ea4ab12043085249a49246028cac0d9020e4652880d10117854926322924905be183432185ad09de494e2468610a4a31204073524f85320a6c66b524d8b5a13ba925c12123994686106822a985b036406e91a0980b492c6168bff031a3012616c193031e30b2925cc2f18e2064460452478cf6491a8b1c65722c5492633d919b248f0b94199522f994606ec62f51638576458a627d22f189e06e462847218fde1c82922c03900e9470604a867b04ba08148e052438072027a902d205236149063ef8718a47f03d40778bbaa47b1c34361c7df0d8548b6034922ca477019c0a5523980ce474a91bc0fd01a5458e165916305e548d64018748a46719e404b913f086e306c22b8d6ca46303e407a8bc6a45f06ec0e08c70a45b00ec03a50e98c8a124c16f47db8fe21b3231bc6370cfa43a43ed522b8d7a1a62914c105244f015c05952258fe21c8a902d2050e31488e0349218a40706e40c780d3013e46de36a87ef0d951c56341804d009e06ca35ac47b236d1a9638a871d0d4a1ad435f87752405488636c80d28d5b034c36a86d90d4a1ab435f87712407480c03c521f81a60f0c36c921d8fbe1dc290dc20504b94866105823aa36f024433c91b6a42f00bc12e521580d219ec11c91b1040a097467d5213a3f6323a908c07500060522907c05122351cde15586cd0fe21cda906c097241711ec0735207a40e034a904c7df0dd5481e37592058fbe1b6239ec6b50e79480e00383c2a403022c0468c74a3ff1fbc37351d580ce47528e5c067007a03cc03a80d3235346a435f46f78f9e1bda8d6c67b042a09728c0d18101851cd6104808d08ba115c6b38d8900960db400a46a9881613aa061c73519aa33dc10380690186097c33d86a9017a03340db91ad195e478469883331a870cd489e46a999ee030c3548d431a6209d4689829f0e6a335410391ff03a631b48e58c868d631c6c35886ed029147fe33d864523f30ccc8d3c34505bd350e39a8cd519ee081c354809101861a0c340867b054a0a3c12e802f239a321c04591a7238203e465784931a85469e33d86a90122097401291a708da467c07381d71b3d470614d8069237b034c36c86ad0e3208e239ac6a9018609ec1418d131a62023414c8735036e075c0e981cf1b3e31b46438caf233e019c07c91d4a317470438a47358d5246f465791fb190e47e45fd80650e6a1a943738c6d231647f60e081488e6b1aa406182831a6247e45fd80f504f6)) (q (ReplayFast.packedGroup 6 0x11ec0888cc7998e10ea967c679259e44fc92b4d57a302355a963c0651af64b1c6b352d580720282967c50123523622957c0db056d4a9603291b0a52b03d423a86aca4cb11bc032836f24c949de032926587ca0f0a926d1b123d21a9290dc0d30db21f7c3b883c323d3165c30651d181ea03ac60951a98c22468e321848b09dd467613192ae998f009c0734cc3890e184262ac67b012a09740198679090e10ea616c10101cd1ac6032867b1a0e35fc04a91ad01ee09741f28ce9041e0a8c663827b81a600f48d4416782ce07448cc41d998521ad46ca4167a4ee09ec35880e518aa059c63e92a3259d059e62a86b104f64a6c90081b701ca01940b381d9039e074439a919d01a61b5c3f886f319864a8c6898c6d185a355a661cc5d1a0a3524616c11b18030bbc0b841d9a54a07640eb81670d6209ec94d9201036e01946008c6d1aae046c17791e902e1306e003807698034a9413d8283a536344a0ecc27b03b24a940728c5523021cd20ecd2a504f631548ce81670d624a6c90081b700ca034c8c086d70fe21c8c3799201036e07640b78d1305de355a0ecc1b701b2344c6578d5723460bbc12f8171001e092a0b3cc5502ce07449528d9f0a02466a0b3cc5504f606dc07281d903ae059c3a982832546355c1778c6d00ca4932141c1d718aa1ac413d929b240206dc0328c5d23d20a0a3a9d29b1a0a4a8c68947358e6a0a846a492a31aad1cd694d8cff1a0a4a8c966428398ba34146a4811b2529059e60092a5195e09ec94d8c551a261d4c358920101b201940b3424f8fbe1bac9624167831e03440b381690cf6466c8d18c2908de109c210825f0506365456c824f19aa1cd439287df0d5530060ec81d704f64a6c60d8c0118574b346ab4c0183b2075c60d86b104f64a6c90081b700ca034c36b86d90fe21f7c39186eb195e059c0b4818b0ea61ac413d929b240206dc0c6818f258a30ac60092271859306e0c58c550ea61ac413d929b240206dc07292a3193e31746828d49031e0a8460d92272396330a0ecc6b103b2460413d86b103b20b5c62a80e5254634e28cec0e50cf218448cf8d73257647428cdc6792339315662a81d72591315690d9264985b315c6008c55185a08248cd52c580ca052a90dc27b25364a9468992a5259e0bbc358827b2536480496281b700ca4b3406986db0f9e1d543a980d925364b3490d8328a5a7036415952d1855e0cd419452cf8d62321a966c2a11a254b2e28e92c9877a495a963c03f07be01da962d2a5077a09ec94d86b1036e019423c84712586321c68991811b3e365435a8d5703a230a41778caf18da063c92647538ea603943088d308853063c49e425185420bbc008801302e210a4128475381ca18443a946ad87d60194356475384f64a6c8c092430ea61ac490081b701ca037403286791aae321c65792ad03a231b46cf811b233e034c36b86d90fe21f7c379877102e214046c4913f087635ec1b4837307820f7c6b351d1a27e360a3a9c0e50c2246043a983371aad1d4e13d80e50c22460494d92431aae09ec94d86b1255a321c0db8065065231b43a9811b23a14b0e6bd84751b114af636a80d2a55f0cdc1778a18a4874b0414e8cfea36733dc1518d568fcb46cc11d427b8fca09ec921919903a2075c64b526581ca18446ab52438c8a0c7c171519b84be092a13dd19b04f533863089180986b019495e427b99c203cc35881b700ca09ec95a8c3518f6345c08d929124fe1b9c0c5818f0fde490c60b86bf00ee489c01e8cbc986b09ec0db80f3238909ee3588ce101e606dc0328c7319ba046c948926524fe1bac606818b031a1f7c61a8753185a09ec66b82a105de0ca2952c0e50c2109ee12f8065254e09ec66d8cb3053a00f415580750e731b0c39c52658d6231cc0458ce101e606dc06e80650cf6063c0ef924d0e1e0bbc3e78cd70da2096412f80390139493608d808b255d49160c59264a4870f5c9228d4d248635141fa8d50a48b0fec6a852438d6231ec08d808b01e606dc07280d900ca052c37387ef0d961c2492281e10a6e12bc21e845d2486305a922c0d901ba06340c78c3b182e015422e80b480fb019403e4ce1866a03cc35881b700ca33849228c7301164a4437386ed0fde1f3c35f86db254a034c9268cb3257b00f403a524d81e6036406e806500ea00dc01c8c0d244e02cc66d827b249d491635881b701b24ad492282b718ed49160db92b5249a03cc03292910dce1fbc35f927b248a304a95ac0f3053630ba94bcd13252e3352670cce10d06076c35881b1249b01940db924d25221b9c3f786bf0dda1f3c38d80f3036e03940328c2f00ea0a6c14f8005007a32e411e92a70b2e1854689524d81e61ac40db8c2f05360a7c63b92a718e9338634181db0d6206c40c580f3036e039406e80650cf231cc045811b25221b9c37587ef0fbe1afc37a816d249a33a489f84370d6a11646728ced19c20f9401f8076a49b19142808cf103ae0b8a358c6b103aa039494d92bd257e4ad492652bf8cf2190c046808f234a341a926c1d5257e4a6c0728643249a344a960c2a10532345a95fc1d503a606dc07280650c864b0495f80d3054249346ab52bf8fca06dc03292bf0db14b060e6927781ca49da95fc7df0dd6053a95ec1d501ca18446cf52bb81ca11d46b98d9f254716b430a46b18d62039495152b980ca) (q (ReplayFast.packedGroup 6 0x34c36b87f10de61b543f786bf03b2059403c80031aae4ab40b840c3818646ca1e4c6810d06092406f867b04f6344c12c825d041e0a5c019808b00ca034c36a86d90fde1f7c35f877107924b746c443c9877a19e421c8459258d09ee1f2824902ce019433d848d04f603340e2832719e234a419983350792493468643c981be19ec12e8259040a097c89e427b849209ec12283c90e6b493c14f8cda879309ec243808b00ca034c36c87df0e320f249528ce88793022c03283c884f719ec13d848701be0f94124808b00ca1cd412e820f0ea622b414d8ce9196600f403c86bf0fde1db497a48ad849201946908cb906de00f403c86bf0fde1db41e0475381be19ec1f2816706660cd439a825904be019406986d90fbe1c648d580df242a336a39accfb19ae0a6c8f492968d630bbc4d4427b890e037c1f282490116019433d86b10ea60974107873519ba345c65e829b04f51cd61f282490116019496c87348d63121c124808b00ca4b0435880d28ea7121c124808b00ca33ec67f829d0e6b4bcc069424982ce47e4037824908da1cd43a986111aae467c0ec81670cf219ec6cf82ef1af6229c96f47358e6a11b41de8475115a4b5c30892c2915b22b46bf473588da11c4237919b254622b46b4424984921cd40e18c4f23c248cc193473584924a9c39a811f19c11cd6953824923f2022c0328735023f047c240848b1ad9300606992fd0dad0476177811c849309240e181c1189e478462d424998020c7c1248d5a980309248fc808b00ca300439ac73501a61b643ef86eb25dd342e03292e2980309248fc929b011601941f286111856034c6ab86d90fbe1dc436b87f10de647e40ec808b02ce019445683c11a1600446004249a3f2092416b8d67230234e62458d38a4fb49f40f24d67849246043aac643077a123427742498eaa09240e1832709123522124c2491aae47e494d82491856022c03280d31ace1d563aa92cb8386070462d47558492355c8fc929b049230ac045806501a61b6c3e787550dae1fc439186f32596036c0ec930505de05c4007824b04be4b42982d29b1a1a1214685c6d90fbe1dc494d8d0b1a0d09268fc929b03b2022c03286790cf61234243848b064e09246a48bb71a0a35cc6b482ef0542047657480d30bc2178c34986d70fe21bcc08e8170864f070c0e28d528493022c032832701a6092498282a11a654c168fc929b049233f2193c249090e0f949798d328493121c24680db23f24a6c045806504921ac4069910f192e0a846454249892247e494d81d90116019433f81db0aae1ac406982490a7a354c1508d0c849319e433d8ae5173209241938cfe8d6347a436c87df0ee21b5c3f886f324ca49dc3588d4aa3f3059c322867b23f24ba2981c1670cf60ccc1a291e119294c0614f91b0a5ff044497d411f9af611f46ca411d823e047431b52fd8fe21de2976c0d30db21f7c37592eca5f702540734437812e10da97bc06507ca4bda6cec3fb1b394be60b8800300ed4a5e03280d30daa1fbc35f8079000a1f926b3c6d70fe21c8c37981c30116466c94b82510dae1fc43bc86f3038611b406d80df03b2022c8cd929708560bbc21e843f088605bc6b38c290316016405a52f787820da41b791a91b114bd68f492649837019460d52f380ca1b5c36c87f10fbe1bcc3b883c10d63070c0ec808b00220dbc0b882ef0d614bc692991809ab718446ab41d983b2355c6ad8610a5b719e496d4c1b98360f0296dcd4d21f6325a953c3bd22fd313e0b28c4ea46719e487d91e11a9946a633c9183812e10ea886d18301cd356e0ec91a9091a355a1e4c0d30db21f7c3b883e506de0f020ecd1a903b203cc07b83c91ab5358603780e69ab719e43088d9521f632ba510cc21254e3422210cd13254e30a21e4c1d901ee4b948d441d98792076421044298c22466a210d1a9090a184420f919a83b310848d483c914420bbc150847103b2121430841d9812e19e48d4848508760dcc0b38535086e022c0b286830cf6359c88681d91b2a0f7c87d84a5195e06c421444218cf246a40b383c9090a14d429b809708760dcc1b48437087a44fc51082a10386022c03280d30daa1b643f787df0d961e0c3b884211ab600fc4568d1d1ac248cc13180a09ac30fc424e48ad812e19e421d8373004e10dc34092d701ce040c235442180ca0f041f483df1ac10f2651081c3079211b496d84211ad222b49518d88915b317c1508c2f19d110868d48a21079219e40b3846d0a6a0bbc33d846f0842109c56c88ad116218446ca84a901cd4ba632282e2a5b70ef423a847125b64b0a1e4c3c914420a8404581c300ca034c36c87df0dd646a497492ef8c224bb6032929118d94bae0e1808b23a94ba6244848d1af54b9e06d82b28f8b1f143fb88050d290f268d483c925c3494c6c443c994420a8404581c300ca034c36c87df0ee21b5c3f887230de646a412892e100ca4b941e083c907d2165c30a8d9ca5cb11fc2468d94a5c3019497052e3a522315a685d29b06de01941e083e91a154b861f283c0a5bf19e433f84890a6a039c088810d0ab128868d49253063e1914689809514414b761b792dd07d2367296ec06507814a5e36a87ef0d7e30d494b52dba4aa35fa96cc29d0546336a967c0650cf63394682809504ba081411d46b1a4aa1ac28d4d1a9259e367a96bc0970cf2) (ReplayFast.packedGroup 6 0x19ec1778ae50a7a32ba066c079178e03ec5f540c98a0214f42924079823e052403c816f023d01e603c811f2302047c0b3867b066643a419a92530cf219ec0498167031204548e7818b023a032493f81c91955032662881bf18cd01e68fc811d017a033408f807902ce019433d8c7318ee032404a91bb04ba097c19982051a85032603c8c81023a108463a80c90e3a184430687ab0902122c2cb87751906499463e411d823e04740b7ccc32301047608f811d0293059c33d82d706661a0c33f8149239e05bc0f9836682df052408f807323c24a020a4c16f0841047608f8645023a05243bc91a72519052607a80f3023e01e49398c70823b047c0b386790c8a19ec08e8333066a052404991cf031243a416f818b005e04541a2825d0e6a1ac20a4c67b023e059c199807918e60a6c9308c76823b047c8c0811d030a19e433d809302ce062408a802f239e062c08f8065066643a412e83350d62023406986d50db21fbc3ef87090dd6077c0a48c50830b47e408f831f00f231dc639818508da356a0c2c0791902023c03280d323821b6463a87df0e3246c208fc07902ce19e433d818518f6024c0c48031023e352c21d84871aad047e03c818518b631ec33c867b0126059c0c48115023e1de4047827b19ba4a6c3b68d57084e093c0e492531aa5093e032824f01a5109e23684752546352213dc08f00f2061462d8c7b0cf219ec04981670312048461d91cf0316047c3bc925b245a1b043f886cd04f607240dd8d53192e4b6c8fd8c170886027a13dc11f030a01e462d8c7b0cf219ec04981670312048461d8779245a1afc3f786e7022a4b120c2c679030a44fc8bf418582de1d540b781852536108433c867b0126059c0c48115023e1de496692a700ca09ec62f8d07011a093c069846d085109ee0b781852536108433c867b0126059c0c48121022a047c3bc92cd00ca01cc047849301a611dc2378d9f1b2a43ec0ad424f849e1b620c2c16f0eaa047c0b791b308421de4451816f2366047c2108079030a1ab46988477084e11bc13d8d948d5b023c33c867b0126059c0c481150ef2019435648ad866e077a453c97d064225ea31bc1c7185d13fe27f8636914733a46178c5e8ef3059c07980f5242647423b6d2c1248633ea08fc16f1aae05bc08f816708420c9e34186790cf60c9a358cc5724fe322a08fc6b125ca4b2408f46b182de108433d80df0cf2059c0c4802f04ba04543588755838e31b2358d2cd01ee11b40328d13011a1ab606984938db21f7c3758065029231b2210c079190d05be0b78610864f024c8e78189004604840738103021a06d2124d1eb0d7d07660499217031101e60b3807901d203cc07a80f703b209248e88c8f1a4a02448c0848109264432124c1d900f203cc98141d98492355c33d867903b21ac403c80f5049234c403c80eb0842092692a807901ee03ac07a80e903b2059c33c867b1a4a35346108a2105de024445180e702df12348d1407980f205bc8c040c3866e2af203cc0c3049207640b7919f1a6201e413dc6830cf219fc6ab8d9f21f60d8c6578337137501e603c8d9482df030c08ec46d0c21030e08e918100f2030c0b7829924aa022c630824b8236070491c416f818601e408e925502ce19ec199833500ca342404a91ad23760974676825f040a0a6c89e411d8d5a355c3aa86ad00f209ec04580650186092408e929b2486034c36b87f10e461bcc0ec86790cf60bbc453817102de003c08c818b0496097c13182611b2a31346148cd500b60c9a3aac07904f6022c03280c30492047494d924301a61b643ef86eb1a151ab603c827b011601940618249023a4a6c92180d30dae1fc439186f30eaa1db46a684810c2a4a8c2cb85a31a921ab46aa476d80f2076404586790cf60bbc453817102de003c08c818b0496097c131826124aa31146108ccb0c22016c06d80b28eab4a6c68484810c2a4a8c2cb85a31a0a1ab4688475380060f260328074864f0414059411d80f2047413d91b301160194976411d80f2047413dc1c303724b6c193411d823a09ec12492c10186076404580650cf219ec06986d70fe21bcc39183c919ba0bbc453817102de003c0c5824b04be098c1308c0d245232ca1e4c6d90fbe1c64240806524bd09ee03c81d90cf219ec3588d4c823b495403c867b19da34246a682a3012a09740e182050791030e1248d31049201e492a8d2480f301e4236847108de10a203cc11d2302047403c929b1856022c03281d90186355c0e180d30dae1fc43bc87230de61b543f786bf04f501e6965811d2366022c03280d30daa1fbc35f8cf70ea6367403c4753800a0f260458065237909ee0b2919b1a264ab4128827b092e10aa08ec0c3023a0f2430882d71a710f2612483c90c22022c032848d091633946b9829b038a470406992051a090476061824903b2022c03286790cf61d4c3aa929b0c22490c246848709160c9c5db8d691ae6352408e8d048eab030c308808b00ca1234245832719ca352415180d30db21f7c38c91e919ca019490c92ce8ea709241e4cd1d09161842061c75323021d4c8d7875301864a6c1e440c38ea6030c045806523661d548d780d28eab1b643ef877125ed1d4e30880c38eaa46bc061929b0eaa46041e4cc2b0ea509ee0ec808b00ca4be2061c27b235e09ec06183c9048a1d4e1f2808b00ca)))) (q (q (ReplayFast.packedGroup 6 0x1b404246778cb219da33ac6590ce90c3e33d830e861719ec18543078cf60c1a3b6c09321a5060e04981828303024c0c041878126061a28dc6790a35033620f80cc89ff025427f475780a244523a4c10b241d1cd603c8bf28e5f01e45f7472380f22faa38ec07917cd1c6603c8be28e2b01e45ea470980f22f3a379c07917951bb603c8bc68dd701e45e046db80f22f0a36bc07917ed1b36301869080eb48f403a46938fb21cba2f1c0f52459124e22f91068843181c1474365853a03e419b82aa86bb1a8418b90e085071c943ef86eb04a3070c0349290831314d4262851882971eac3ab411f86ca1a241ae40cd8c8a033416f40d38eb21dea066c0c30cf60d1493d83328187030c12840c9811203bc13380430139030e06680c300f203240ab8be717ba023c0e691cf033a062c8fd80790cf22f545e0923f17762efc14e8067038e010408f809d0d9a1fc436b869301a62fac23b90fb17e5047e03c825f04c608d45e840c9819a030c03c92e925361db40648c5b17ba352c64b8d1700ce06ec0aa808f01f230ec08b8d51023e07540c491d2823f030c62d8c97019a345c07c8d4b011e01e45ee82830376019c94d876d00de024c34191cf031606d436a80ff1a9a021487e840907ae1c246a28d4901a60db48f240c9819a030c03c8643023e2f9c6908ca302aa03e419b80c918be310c08b8067194648bc2f1411f819a4ba494d876d0cfe1a0c1b180c3023e05540a581d52331062623b92ba8297030c066867f0d060d8c94d876d023e1bcc0e38067050601bc04986790cf6473c0c481b5022a03fc04283d70e1210840a586ed0f9e1b6c3b9849321fa102464d8c9f06da0f02384c06f08da039a210c0c3239e062c066867f0d060d8c94d876d023e1bcc0e38067011e108407c833723b110860618683239e06d407f86790cf6024c0c48115011e033494d876d1a6201bc073848108423492379c08f019a4a6c3b680c30e2a1bcc23a87088e2b01ac384cc5d114631b208fc08f00f22f549188bc1178e019c0e38337023e2efc08b870903aa2fcc23b91d28e1301e45e080670bc749148e7411f80f22f445ea8bb50d0619e4340867b24b204845dd8293230e098c50e8a1f03aa28642f085e3023e2fca36ac0f9011e1a4c29f91dd0da9124e047849301a6349407c8ca48de7314462c81bd01f20cdc06986d50fde1c240f281df18ca14ec0c58c6703aa473a066c645019a444416e40cd819a34cc03c86ad17b9033632280cd05b91b9e14a86d982060ada066c0cd0d5b04242ab463980620ee2066d2e9018601e45f380cd17f5155e17282b6819b01e45e381bd011e4a6c03780930cf219ec4519255023a03342cb861504860394017818889ff19ec12e442780f22f62141c04f01261a0c33c867b10b503260ea84e88187030c64092e92536321c4518c7d06de11d463d8c75054201e45e1920124aa04746418c8507c60324638815718f1032603581bd01f6486a061c0c91a6603243bc80c28193030c064815704a3191416e40c981920bbc33c867b029226a403c9253220104762d1860c81934ba4061807925362f440ab8cfc81874ba494d92011152030c6a58d5724aa109c64b81b91a2e03e494d876d1146352403580d30db61f3c3d48d4d0c2212340648d52818719fc34188a906c64ba494d80c31a42328c683833705de4b8437340c38cfe1a0c454836325d201bc0618251023a042c14182ef09fe1c6221dc20d046110a6106822e823b4ba4454867f0d060d8c061929b04a2344c17784ff023a01bc31c86790c821a0421d808522fe122420584050ab219cc231858d0a6a0f3c06e8243041a0a3c05b8428887719e433f80d901b61d2208ec43b023a0bbc6948cab066e1cd2128d25504a113fe33c86810cf6013c026871500a6301423489431296109449f4251a5d2228c454867f0d060d8c06181c325361db4900806f0c22037c06d80e5091a1ab421d85570e3a013427f86d70db21fc43ef86f30e461dc4128860d2536228c2ab806f0b2e168c51083d70109288657283c31ada186c6bb40c3a536030c9298148915322a45104b71879e13aa454d25311512b9623a846f1ad9033603c8bd1019a2fac5f18bf7054211bc035836f07c6487a55fc0d30db61f3c3d48524915322a4510c14902120adc341867f24c522a697488a324ad155e33f85570cf601ac6828d731ada327c177853d1151228e24592a28ef301e40ab8bdc8eab01b402880848e6b19e433d8abd0a02367a38cc71922fd096604a86830d0219ec8f682588e3b01e433c867f0cf62f546478d2901fe140407384810aae349429e8b1906422b9238cc40901091b9e33c867b157a19fc6c1851f0aaa2afa358c6db01a51ab634186810cf60a4c0d886ad05de1ac437385011956467461146e78cf219ec55e8a1b066e098c60446b18cf219ec6478c131a52063c28089428d5b19e467d8c0f191634340c783370a022552061c0790cf219ec5e88bd5178e440417780c28d2711bc91b44ff892634946528d8d01f24ac2249c46f01a603f407d8c8e887719fc2ab867919f6322c6868d09066e140429e8b18885336546148da308862dc208ec5010239108607d923885db102c042427b8222093e23e80e6830b04440b7c47f01cd059e8db80a0829301e45fd411f8d260bb427f411d9b3e19fc2ab8d950cf2) (ReplayFast.packedGroup 6 0x1fe21ddd101089d0ec61d8801f0775188e3fc86b90c4546de08280b6a367016422c91b186e60eca8d7c7910ff546b628f8542a34f12fc26f4d5b8be2356a8d1c78b0f7215ec31884d4a33f12fc27042f586420bd28cec089011a35fa8cdc6dd0ca246662fc86b2a27b17e46a8513582f606ca898c3a309c544be3fc87c30bd5448e323858f0b1a017c1ba83b2a23712f426f51198752164a3a6c74d22a6216288ac1fb06c1444e18f8308a21b1c143fd51018f5a1df22a0c7af0a8143f61c284dca1f705ec28a50f58ad600d2874c51f0a0d434e3cf90cd8f1a135a824c65f22bd411e1cf846a8f631ebc3d8878b0dba135c316915e9f3b12647aac5f908993cc61c2857a9e5b05142704da38ad615a401a4d9f82f6367626285149b2b023c04685e98bde17a26c6c3130d2136260fc81eb01cd360e0a084de9aff0a9c1354d73826606626b6c7c30ff135a63f982bb246a0bda6b3c2bb05ed354604780891aa1356e047808d1a89355636e87c69aa7499c8af4d51893211326a6c08b0112352e0ee81969a931e7c36e915e9a8b157c2f54d438976142269cc77f0e0534ce0348775243a46d4910800b047530b60488c2c9a63006c1154d298d1e118a692c0590169348602d82309a3b34840e08d1c9a43348479681c91f3934860e381c303963cc263ec10f18f934760e281c31ea9345e3ed876e9a270dbc1f58d0882df0744087816e8d97010403380ed1a261fd48ff86ca9a27064c04e4d118cb608c2685c03f01ea0fdc03b4329853a0cdc336814b065134261e18d05849201da67fccfd209a0fd48234cfd87be0fa48244cfb809a02d267bc4810c1d33c629884c50a2533b630384688edb14343b64ce981b61842385c09d0e160782672c10919c3014c8894075866e06f403a4cdd838e48ea66dc4c50a4e144a66bc121039a06740c04cd581e2011422380a0999704441594cbd807a01da2d3c5a70c9932e62b8864c86fb0df41bd864c996709448e38238995f0d1464f4cab86ee0eca1a9c35b06a61a42652c47d07a9328e25e84dc981b081c6068c34993f044415b4c9b88060f5264bc34f0d21323e8ff91da99170ccc642c31518f1320e21e809e98fb152c1014c7b85de070c0b54c79858244ea63bc1d7030931ce0eb911e873b12f41ce4c718a7e1272636c36b07811c2e3ed870a98cf0ddc1db4c65891a184a630c6e30d9d317e8e3823e98bb47d442d4c5b85760bc262cc10b2235315e01c83c898a300e45e34c4f8a7e0782626d23b238e08ea622c47d095d124e080849285170a2c14486909887076c0ad4c3ba46a1fca615c033076930a61ff807c98470fec03e4c21a28608aa5e0cbc10dbd305e5e1807c98270dc41ea4c0d8d7e47d411c4c0986d60f0a602c7650cf90a4624580e6851b0a44347828c97f717dc3da4bf786e2100c1db4bf3a24e15fa5f7c589076d2f6608d81b917b12f9e5f386ce97d71b0c03e4be78d860f225f1c10508ba02da5eec371076d2f663678bd5a41248ea5e8c5f7179f19f45e5c76506750dde1bb83750c99118602b828b08c202da5e3c3c923861eaa5e1c6bf178347fc91d4bbf8d7a1a525ddc40b0ea92ede3c087fa892712d424984b0976b216c38d91330f55059e04481668fcb01a43f24ae581da480a510c071225d287604792948d4b01ac3524a198376472a4a1c3792261200e046928e8fff147495f47fd85464baa3fbc5b722691fd60dd92b285db01c4176427b80e209ea3f8c1bb25891fbe0dd92b48fcf11c493b47df81124b523eec05b04551f6633c912280f7019403d407780ca01da2bfc6530afd05ae045816a847301a411c40a181120282052c08901490936046824c82db022c0b64171811605c21e2c06b07890f0e03583c2813b022404e43c180d60f021e3c06b078d08f6034823c847701a411d423f80d208fa0a6c0670299053e033814e8857023c215409f8112027a051c08901451f3e24c90cc859f195c16742cd8cae0b32168c65705a1136632a84d889af195426b42cb8cae0b2a335c6510cd519be328866e89ab195426a45818ca616022bdc6530af515f6329857c8f931f9c3ee47bb8fce1eea3dac7f70fe91cae3fb872a8dff1fdc37f46ab8fbe1aaa371c7df0dc51d9e3f792bc8ecb1d9c3b247518ece1d423a3c7670e8d1cce3b387328e0f1d9c38347b38f6a1eca3d1c7b50f451e463da87908f031ed43c047058f6a1c123e1c7d90f911f063ec87c08eff1f643bf47bd8fb21ef23d6c8030f851d663ac87ac8f331d643cc47878eb21e1a3b5c7590ed51ea63e787a88f2f1f3c3cb470f8f9e1c3a353c7f10d4d1c4e3f887128cfb1ffc33e47fb8ffa19f23fac7f50cf91fe63fd867c8d671fe433e40158d660052357c6af00291aae35580148d4f1a9c00a407581e6019403a48a985de070c150832890b701a498047ab8236019c8fe477b8cae49723bcc10b21e91dc608791188867025c21940b9812202e205bc091016d163e32d858e886b025c21a4439812e10e2121c06f0485097604a825c84af025412b4255812a095212dc09504b50c2633d83088ce7196433944df8cba137a28ac6790a29145e33c85168a3319e428c45138cf2144a1eac07107a902d604880b481670244059458d8cb616322cac65b0b29164632d85908b27196c2c944e38cba138a26ec65d09b9138632e84e0810b)) (q (ReplayFast.packedGroup 6 0x2196070833300da219443483211c65233603682a7112a23341238e14a767038433d833301854ec601380170cba196c1db53af88b612c29d6c26302cd4eae071806f00da009c8d493a9819a1c729c3c2c10611115607180d708aa12c280cc027002e0edc30183b2a0070f5c2ee4f1980e201bc80d938720313c5680283fb200536fe6df83fb07fa42ba6dfd0a707fe42a26decdbf00e201b46de8f191e2a0fec78b4f1980e236fc78c93a9272936fe9d2884d1b7e0fa41f28f251e424ea60368dc38a96056a6dfc06d1b864ea41eb93691b7d4ea6036815b0a9636fe6e083e11b7d4e9e3b9921d22664884004923aa74b14dc9be53a38ace163a572c04315c94e8632384ea9cab184c72a539f8bba176c2b38592a73b143c29a539b877e08ea9ccc5891a414e5e3a082d0a72b0f5c9b44bef804e005c5f75393835602ca9b5c58926d531860c98c60a723197c34a538f8546481a9c6c607016211aa9c5c3a90bb94e26190917098c3027c63081349a13004c0028d089a2f345c04f538780e201bc03683e107f6381a9c2c07109d54e0e0389381897a13aa9bfcc9f20ad4df692e937b81c603840388535098a13aa9bcc33926ef1d944064233802e009430186070465480e18d9202a6eb1d04166537381ae0ada9b8c6050b294dbe038806f26db159c2d9536b802e0094118536981c6035c25a4c1b8d8a1dcc1f28c1aa6cf0df487c536585361f92352c6a504754d8e12e825726c30b049afc31306114d761b583db07814d6e1e180d104754d6689583d4a6af122c1ea46f984ee0aca369c0db0c251b461b984328a1b14348c2416b85de098c368816b0006003c36946d18df21bdc39486d11006001404e5355862a1a420b8c50102e11b4e14c86d28cdb019c0e4866ca6a704040cf80b2a6a3131c1c0864c99e310b4678534f81fe02120d2c1a523d94d362a8925d09454d2e18d81b1036a04848c253498ff21f0c2f253478f861e82902c31124094d16036820102b54d0e03782430056039a3cdc7e30f7215ea0cbc5050f36065a9a0c67b06221a4299fc6610cd14cf6300844aa67712f432651378d4244da99cc38b266f157c2bd47938c5a18bc3c953358c5e19aa999c1cf25f54cc62f7851f266218c431687c50bc94cc628f85ef242e4cb28d1c5f709e2171c1c591a2a63b159c98e51b18b1e163402f91b0a65f180404d87f90efe11428dec5f70abe46f42f2532d8a3e140a995c5610bc94ca618d860701620a4a993c395074e00d231cc01b0c7102e602c80b8a607195c98147d58f761f52992c5bf10ad4c8e34f8672a643159c98fc3cf0b654c762e7858ca637224c0998832a633099c75c5317812e024c28b531589364b7a989d24d0a854c461008366a61f12942ac530d825a1362985c79109a9238630088e0a6131ed43f1866e90ef0b343a387ed22bd21ae43585f310ed4c1e32d86050d214c16048809505260a343028f74a5f30c64048809325f121462e28850a383470433e5303a24a1dea980c7e30e821dea97ec55f0af94be60fd81b0a5ef16dc2c748e18bea238297ac4250bc94bce2128502a5df12ec26b52ed812e024c976479389ae0b343a38792a5db12fc28c52eb8632024404981f303614b96015822aa5c7147428252e1856e0a3296fc7f90d72187296ec7c30e9d1f5e3eb87f8a5b71fe43de857aa5b31f0c2f352d78526035415b4d1388ea344a95ec5670c993dd600c802b04613c0e6b685e69dfb1fe435c86209d3b02440498efd257a3c0c0c88e9c9dfb3bf47ba52d5896a119a968c2bb22c14b3e28f8504a59b025c04992cb898a1462964c03900ee4a4c3ef52c783e60d82962c091012607d40d852c381aa0aca960c6b90ff1433686686b2a57f46bc26a4efd9dfa064c74752bd831a063c73652bb83223a7a95cc21504852f0e5e192b8a56b016405b49d593ca27541c489c8a56712f426e84e909d6122464d51898bea4622178c5f5048e1fcc91a82f0a563086c10e864ca55b193410e913aa36f46dc18d80b499370dc464d42af821a0d5415752a79b3a460a952c08f08ee1d9a951c2a30396488294bc0ef01f236a294ac1d306060602948c6630d2d4a3e08681cf01cd4a36086928183a2039a93fc271041e096a8fdc5f723f549de25d85048aff157c2bf5273a5f6039c049913aa4cf110c21f8e6ea4c70a9c87952618c3e497e35c87e8a4bb01c42764d0588e20f9468283c6a4b7140421546d384c61b4a92cc29905363a9a369c09d0da64a2292bc6f70da2027a927c4bb21dd49363d987fa990703ac01c8c7d0a9612bc0c58c82a48b045c08d8e5ea487049c8c2523f86da1a9c360523d8eba0cea5eac117032207045ea86f502d548de02f8034a46708241329288a46315b4326522f855a0c5c30380ab052548b62c986030c0a02e2914c0db0486007404251cb8906472a903c1bb240e053a90fc30304b5486e2f39219863e091418352178f46202c3d087c30bca48563158694a4270ccc1808c8aa41f454c3af520586560b041835203816206d24cdc9a10b8a266a8fed1fd06cd480686a8694a293126c8a451fd98ee15628fdc55d0af947e634f8690a3db04840c051e98d3a19ca8f2c5f70fe5477626e86470b19476e3e185e8a3b312fc26e51d18caa1fe28e7c1050965472e1bc83d4a3831c1c0cc51bd8af61eec3e351bb8cae) (q (ReplayFast.packedGroup 6 0xcdc809854906260bec1ee8f7f031e3ac22a4c0e100de06945e38f7e88bf152c0a9907c88ab06ac15a83e91b7a152421e84530a9e117412f845f08aa023c776454f8a9220dc6de83d700da058443488408a930f5c2ab445f85360fa4012843d08a6115474f8eed273211d450c8ea288ab03d401c8ae4869f0f5c1ef83e908b60efc22a834e88b74ec46af445587d20f7c03c83d701c6035c0378063004a1a44466909b1eb6405c67e854b08aa03d414d8fd7096242540dd843d0c0e117c23a82571dae153c81b434f87d20f7c1f2807907ae362c84c86912706406215acdbd26fa06ac1df8071056a0d3c1fd873720cd0d3e038873720d10ad66de937d035615241df807907ae01c4037854b08b641a47b1901b1fba35bc0798daf215e0fdc84888cd0d2233fc0388025069e36c4802803d00e201bc80d80d707921afc36091f50e260ad4103825f04e6089481c85bd1b670a7c9114db185021f726d7c1ab00e2116c9be8dbd0a92152c7ee80f3274a36c4848803f079201c47b1854b1fba06ec079806f1b5e406a6d8c07108b63d8c9be8dbd035615242a58fdd037603cc037901b274a00949cc9005186a36be362870f03ca0cd464f8cff8fde413222dd37d1b7a06ac2a4854b00da116c0b0455781c6035c258445b83560ffc9be8dbd0a92152c038845b0aae3f7a466c0e301ae4eba2abc0711ece01bc80f87ef20a2035c2ab445b83560fd49be8dbd0a92152c1df807907ae038c06b80710962116c7ea8d59119a33fc64f8da9869e438415948cd80e23d6403787ef2029153e01c93ac88b7035c1eb80e3096210f49be8dbd035615242a583bf00f200949d8939908b61174348854f10d2233418d883710830a9c4204c51854e22fa466c3d71b7a008c00b8147075223325f3c0f500e201bc7f78ead007a099c572cbe70fbd233617385dc90d3008c00b831905d24e2c0a3454f80f21a4407080710a9e4d041a781a51e923efc7618f8b01e631422a7c07126e63efc7618ff901e600e461a86c10fb61f7c04f825f04ca062c0c7902f063a0bf47c54549877e01c483581530aa90efe03886a1077e153c4348549193e413a434c07126e6412c1fd904c8a9f1a841f283e90a9e15249b990548a9f4dfc85e43bf87ae038c06b806f00c6009407a886907ca0f7c1f583e9119a2b9484d90bd1ee243149cc854f0962402c7f4843d08ba00f40dd83bf1de12b962a685491fc61fbc7b648cda0521524812486980e201bc434901d0a923c62434c29b119a03d40388ae50fde21a2572c3ff0c6e1a74408885c919b01c47b18f6507f615247b04869a15a15347ee41aba6fa36f40d5834100e201b43fb87370d3a2174432c65f0f3a48043f04811a2e61e7239bc1530ab10d06038806d1c4a38a41f08e2683574df492e806d0a9605841eb80e301ae06ac25842339bae0c4c0c041aba6fa36f492e93a5068208cc0d543bf8536081c13383be87bb035c00b9392877f059c05083bf0d9e490411d423380e201b45f68be107b62f7a0d5c233087a152c2a48dab07ae035c038806d00c600940d58e451ba237ac6fe8e3b0376012c1ee8e590e6e1a4422a860708be393415982571b7211d470f8daf01da23340b347378d1e20420d5c2330a9615246d583d700e201b40d58e3507e6392439b881185ce4e7a407c34f193d1cde036807101ae0094303845f0566095c6da8e1b119a20da0d5c3d701ae01bc03683db07ce38146e58de71bea38f410381bb03561a4422a86030c0e117c71b85d9056636cc04784750b2e38640769364835701b46e581bb1bea035c012873703160c6c0d58319062a0ad412d8db31c3203b446680430e151cde01180171be108ce6d58023002e009411987dd1a22441418d8ca3028d0d069be8dbd24ba36ac1eb845b276244141a08023002e00943ee8d2106360ea40a34341a74a36f49be925d087a114c22e845b07ae4ec41a0873701ae203c15b807100da21a2407cdbd26fa497421e845308ba116c1eb93b1068236ac882854b01c2008c00b8811062a051c4078527030520461a082a5274a36f49be925d087a114c22e845b07ae4ec439b8dab220a152c07081a510ca203e037806d252e018c0a08811101e382c6f58e4d1b7237f46ed829b011e11d4572481180e201b46f48db51bae063c408480f80de01b41f38dd31c1a37b47278ddd053606ec047847523a91cde2a585491b564d044078da90e6d36ae038917e9b53009489b87dc901f01c4036880f220a0d3c434ce211c360f9c70f434187ae4ec422d845d08a610f49be8dbd24ba152c2a493a501c201c4037806d004a4e6443493410e6e203c8828341069e069470b8e1b1c06378c6e48e1d1b62375423a80ed0ff9203e03693ab0e291cde19a82a50e6e0c5c14b47379b5601b494b807100c6009412d880f1b5236bc39b8df71b8e37846fc81bb1b6e11d48eb473780861cdc0504db7837607926d7c06f00da0a6c14c8e009b5301b494b807100de018c6da8da91b6e369c92c81bb08ea46aa6d5c06d004a097c12d88cd1b5609846d748699b7a0f5c9d8845b08a64df492e8023002e4ecc8828869062a37c69c1814690d336f41eb93b108b64df492e84532766441464f80252732117443448cd84c6099c6f84869a7062196071806d0046005c01281470636096c3088865119a36c46f982651c1d) (ReplayFast.packedGroup 6 0x1260248071013e06841eb82b510524da204fc1a10092069409683d700e2009c00b86df0dc6028482683fb07fe412c8288ac700e201b438c84931d8603ac21e809f0d8230d49b58ff8813f03ac038806f201a00ec3ed809f26d6062c0c88ff91f160bf460640a187ae1b8c9d881a1034a0124038806d0e3203d4050822f09263c6414d936b181a3c5218ec0d7004e005c05a83b303160c72117c07100da1c641eb80e301ae005c2308dbf077e12bc8db9106814308bc08b80f5025a0f5c07180e101ae01c40378063014236fc38988cd0ea60ffc80f90a30536178c35f86c123fe1f6c66e9085068e320c2ab90b08ea703d407180e101ae01c4037806320361d4c850829b0bc60d1c35f86c10fb6320c2ab90ac919b009c00b845321ee469c1d947139dce0ffc77140a1845e03d401d83d700e2233478c85e30d7e1b048ff87db0e264dac78a80a11dc20fec77140a1840e009c00b80a104ce10f41128573076923360968027002e2334563d11b07652336229843d01ea00ec1e486bf0d8247fc3ed936b17ce0a6c0508771158d02860388025013e02840c8883704be098c4668f7b243e3fd2563c07100c63b9476f855783924a92117c0f5007601c4036871907ae005c0128f6307f60ffc7b083c91ece1b043ed84931d02155c21e80a104be099c1178f3c89274ec407180d7002e124c22e91b691c7072491d48cd80e23cf480088a1822e3372371c1a1009201c442086e290db0a9c19f4841a72a20a62a5925c8ea703d4038806f1ec6406c8418637853618da1dfc3d700e236fc46683be8dc71b8c1fd83f5211d1b8e84883f1214d1b7e1aa93728d4f071c8e244619b7e11741df43518bee19f218ec4cf02690bf6038802305360a8c14f9045252a40ba157c1a5025a01b40ac409d8fb602720d0c1a903490126038806d034a38940248e448167023410586a6809301b403883d70092133c2698e35034206a480c806d00e22f8438c80b30d220d6456382338a9a4972059c06d00e2373408b806f1c0e038c070802306a22f1c91d86ef236a02cc6eb81810fea0bf47168e110546082c11d85970c2a392a059c06d00e2373408b923b0dd21f6c0138017076610f40378e0701ae022c1198db5236611740598e411c8609f4143846f1c36210407e91d4846701045ea8191014a0bac12f831c83430f5c02484cf004e005c038806d09a638d41d9843d203213c46e68117025a062c2308db5008208cc0d08dd70366070418d923b0dd21f6c04f80ef055d08ce03680711b6a04b46f481b501da08ca0d0c06d00e22f8438c81a10d22116c038806d1c8e15349be446187ae009c00b83b3203201bc038806d1c0e37345f08719236611740588e411c86023c23787531c360a6c07e9239037607046f493531bad01260368071025a03840118cfd0dbe36d40248dd70306067c0ad404980da01c40968cfd0dbe36d45f0871907ae035c00b8049016a02cc0d484610c0e01c4276911b11c605a445083130d220d642a68ac688c3446c41441a980da4a0a024c06d00e2373408b81c124761ba437086df1b6a04b40c581350092011c71a8df702b6035c230806d00e22f8438c8027002e06a4348835924ea386c88d8c51076602c443646df80da01c46e681170dbe375c0e08bc1192d1b7e020806d00e2373408b80e10046060c8c2818b026a1b7c37191ff0d9e337491d8e2d017a06ec181809d1bd2384412f8263055f0abc70d4cfd80e213b4293937c992f01040c881348feb038401187f4978f01b40388dcd01c2008c0e381c11c5a375c3fac1a105f60602119c06d00e237340dd80630466078438692090fe908ce038806d032636d407080d700e201b401180170316063411980b295cb191c2704a1980e201bc2d9484185362102434d25f0c39210614f8e0e906f099c050480f8ace16323fbc5250eb21bc23a9d37306af0d5c64b422f8b1208ba39bc20704711aee038864709dd16f618a81828a9f1d1c16845498c9613ba22fc6bb09a906960d2845b8a3a497222ac66b22de0b321eec0f505361d9c91c86bf0ea50d060388341056b0ad41f483e520e90ad683483fb20cd06ae038806d03561fdc15a83e11ca50efe1df909107fe424a1dfc3f507ee42ba0d5c3e903550ad6038806d0fee39620d5c3e507d642fa0d2cdbd26fa06ac1df82b507ca0fa40d283dd20ea44442ac43dd87ae0f7c1f4845b077e01e403683dd119a1a4422f880f02c10f7622d80e301ae419464f8da9096106960d582b507d20f946de937d077e069439b9074834b36f49be81ab056a0fa41ef806f08be06947eb8f5b202e1fbc67e434f84161f920d2cdbd26fa06ac15a83e908be0fac03781a51fd640ac7b987ef20b106966de937d03560ad41f4834f08be01bc01284551e723d2c7a1939905363cfc0d283dd1d0a099c41b41a587d201bc7a1820701e603840318313034a3cbc04581b9186a1afc8fa939b0ecd11566de937d03560ad41f4845f274a0f5c070806f004e005c0128455201e3f049cc80f303763fec01e8207186a1afc36086c50e421c4c38781e103ca0cd42a4825f062608940d285731f1a0ed40c7845d1d8915260c5806f201e0f7418e8ec505d6063c7c682fd20620a7c91944559b7a4df40d582b507d2117c9d2806f004a03d422a8fb9273206ec7f8803d07921b1438781e103ca))))) (q (q (q (ReplayFast.packedGroup 6 0x2127efc1651acd38462fb8e109fab00bc8c24fbf825a0b327adc39f2719129e25380e6804f009c7ad4f8b8cb21a743484f7b898e00d27b2d29922bd35162f88d449ec7079c0734f6182ea06c27adc0e323053d660998f429e93195c9684f4390b245bc3ce4f3d890e39226a8cd510c4e18a42f593470a1135463f9912f22b2354278cd0eb1a85087610e820f0b1d392612e8033230533fe54b8e491539201e2df8e4b19fe201a78ac4c900693b9627984f516953b8e2df933e9dc30e7c98e4edf89e6354a76bd15f1bc71f8c3a0878b1bc53b0e08784b49d5b4d448c1480f8b9a203a740d1af09b139660b2831f0f920ae49af4e558bde44ba729c8351ca31f4c30e4e4f89361872725c6630d2939269988a989c8f0cc416e4e45a72e1f8a721c4bb26593906264864c9c7b12ec6a1915b09a938e626484ee9c6f191c0954e35975e147c5d24d498cbe3522717c01f046138b615682969c4319648fc4c05980a0cf270ed17322bd386e10785929c3312942a84e17873e164a708c5c52611383e02f846a87430e842354e0d875a382e11485929c13454c1664e078ca2195454f4e05875a11aa701c5c51c031ed43f1879c9bf7019c9034df98642458a4b0c4f109e625826fbc4f109e62d526b6c5e90bde35b2411c017104535566aa85e89beb194c6ec4dbf8b8e36fa6f9c1dd032937c610a825c9bdb036412e802f030137a642c8a229bb317c46ec4de79e0a3c8429e8f249bc7135c6f0c635059937662af912e9baf195409991c09bab197c6a94dd38bee2eca6e7c4f109e62a1a6e6c5f70bde2ac20d4c1dd035105ae14e816a8e1703b43854dcb890e4a9a18ec0f3063901262dd8048983703dc60d4dc9898a13a26e3c0692545341607981e099f703dc6824cb3854632ca64bc10d19f52d4e2f88b528ea702443a941198232325a41bc043106d02ce03480b282e307140b84dbf8be24ce26dec65d267536de2f7921690070a844014c878ca2436a215c46f08550ad60ea82b48aff17c42bf4c818bde4caa63ec109056531d62dc91fa8fbf074463e42ed82120bb23ecc0eb0fbd01e603c87d898ab022c0478c81011a31d462a8c869b6b19e433d818700624724072918303a6030a286c1d50a1936c634e86749b5301349a7476d83aa1db241ec83d016e007412b4d518c6214225dbc17b0a2d21c60bd851510df192c89d4849811602346b3483d81b6095c0198434889b1224073426d907a195c2f68bb70bda1a1c41e826d109221bc044808f1b523544481844d092249ba437cda90a3a09b432b85ed0116023c044886f1b621fe43f9877f22b2113c2838385071a23cc8ec88e690df36dc6d4851d04da195c2f6808b011e02246de919d1b6a1fe43f9877f22b2113c2838385071a21c48ec886e9b7b195c2f690e29b6f36a44674849907a09b432b85ed011e02246db87f9109236a44818687092215426dbc26d0bda35443bf91ba9b6b21d46d8c605120936be045808f097212fc28488ee9b53023c04685e90bda195c6b648498efe1132136c6570bda023c046826d0c06237c6b685e884db09b432b85ed120a35b46ca426d84da20e4303884884db17b40468089044609b439986570cf9342616082da99ff1b743ce4cfd805e006c1184cfb86aa080a647c0f50d49320e32582de98a3470c03b4bef80a246825f3c36b07892f5624386148d4b34243524bc7891a2f060eb853496af016c0a34b53871a15fa5a7c5ef0bf217dc5b94ac78bf628fa487cb570c0228e2031c06325763dda414c5c7105123a62e385c10b962ec2466c5670b5d22fe4e9888f8b7e273a426c109056d210689d8271228120c64e688298b96280a3fac38d0716271a3eac5b90b8e17145a9479b96a216fc5a745818bee16043ea861e8a1b04a4286475380da03fc88f472fa38e053a389c207054608e2371c0ff19f51b7e0ea91ec8aaf19341bb84938ade00d2230c65f23261a52215c36d087e10aa22dc5a126ad0efe10a8256868304a42889184863b070464787aa85fb012c1f78577071d0ad6242939c834b243c48f8223122106862fe857a809319842ae879b0cd5005e1eb81a50092005c0d083e907ca3db49b48017009206940d083e900da0f947b6812d08b6370c7b841a180da37441f081a11b9d0abe25d84d484671a5486b915e845f081c9b241ab825a446a0d4d24d0a8d005e0d28049025a01bc00b83e907be0f949be81a90356409484c934526e6415407a829b26d630348044063832606347494017a6fa012403183db07c201b40d48e390356069409683d7045e08cc03680e3004e005c88d83b70b9a3952119c06d025a056c0fa911b106223a4099888e845f0f5c024806307b60f8403681a91c7201bc70481ab034a0f9c09680e100e2008c27a8cfd09da446c28e8bef02b64d140fa8dfb102222fc0c18207064632cc6ec41a9834a06860d4882926f9018e0d2812d00da056c0d08049034a0f5c03688411ca20f642388e3b055e08cc03181c7045e38ba031c11700da018c91d91d30dd2022404780010dc236e47268459063908ce03680fd046508be1eb806d0092210472883d91c760ad40d2812d0382376c3fa822e856b21040368e5109362132157c06f00da382c14d8233a222387a117c22f22364062117c06d17da1cbc119869083430d0442082ae814306ec04fc1172475) (ReplayFast.packedGroup 6 0x38028d9c4bb259d450e8a185f30bea28c28a1cb6d0c02293a2e1c6570e8628d433e87b50e8e1f8c1a685671c02170c4f350c596b217cc5c445c38b862722740c56b0ad24d021a6c5930b1a08842db933505950b1e18a93b90c0616342c7839922864d02071c315058e4ee430180e3073e164c61080af00b606ca071d3bb058e453418a93b90c064aec3a180e3098a33c428c84b51c0a30849da8593069a46cc0d84e058c0602bc70240e38c064eec96a82c7062a4ee495d874308c230842c9858f070a0e642ed93b5069a06bc09680e30972431490389eb0caa3a02862c603062a0b1c9dc84611842163c9da831f0b6e321a071c65b0cf64b4407142c7a776180c0bd8461058e431490244618c06007c05783ad1ff5117e9038657262a2d12163d3bd01261aec1638399073e0e142db817702f61d0c2ed80e30972117c6e7846109aa1e443f5866f1341118654b8a9f1532147c230445f8d76024c1cc817701c612e41cf83850e86117c90389eb210627f427889d288bf1aec049839902ee038c1cf874308be4a7c27984f51395117e25c838508be195c6ea8ac78bde2b1a9e1c53509ca12342da529f93c613dc4e442c78c060c542c9929f04560b1c18353c18cae2e9452491891745117e22f866ea77f36a40b146bb82ee05d40bd80930ad615a489586bb26814ef619593bb8d464aea9dcc6490ad646aa579caf3161d4ede33d864d26f60b229dac31506120c2c1638256a2af2e6c25d8b8a9b9f373c5438aaf09e22a7a6e7d1571b9e13dc53f5157950613d454c4af389ee2bca848c0dd22ad2ede3019091176d4b56048809701aa037c96a4021812600849cd50c5843a095a85fd0bf1fd614f486253b385920c1a9d8c02501cd038e32d9373244644ac03780710c2216d206bc093005646aa013c0d701c6009c25a8462911b22344459340a75f147c55353ad8ac2179a9d5c4990c391aee29a86baa74b172c4c953098ca24c229cec60115254e6e184830b012a0b229ccc093012a0c2a99ec78126794d0618a82c9006a422e0bb91aa9fa74d045cd4fcf9f9e422c29f8fd29f9f14ec29c8fcea0ab14f482a50899fa2422429e908c85930b1c1648034a72f024c04881b2a2c3195c8b053958936433a9c9c2a714b1406e317901a9ff73fec23451bf946a293c9318b22826b04d48df81e0a7171fcc8ac90dea6ff0ae49bf538786e610d29bfc65f10ed4de621292a2a6e7196c33d82c70ad619329a0c65716de29449a08b4ca6d710949984de19bc21412434c8690cdd4da62b0921b25214d962f785fb148d481e2f79206a6ab4d542f985f5146d4d5652c860116f54d3e316831f0bce141484dc24521354d262e68676946b17bc51a53458d7a4e42870c14121c14cee99d8504a6831fe4212877f092e4cf299fc2b905954cee0b28308a673183483d532da6f21a5a995c42521ce4a642f28245063e18c4185816521bd423e2c6908f0b294c2e2128d6d0ff21fcc12287c321aa0c1c18f9298a4c349843ce52d18592193295fc5bf0c39455e0eb91569dc3180c77052bb8cb6180c86b52a58b6e187a951c7f322b21fe43e1851f21d24cb40b286310c5a17ac9159193848a464a94cc5e50c561a5a19ec31f03b60cf26f9c1331be54a5e099854ea52b0b9c33b52758f6a1d7419f525f863e4e1a92cc2a70c4149362db8590a40f17ec52c4b919706481c5c852238cf600d41638556a43f0ea426e521786e610e251ac5f90bf628d2903c51f1c9547ee2fd85f714a547e61d48ca2a3af1e8c2fe87faa3ab07742a1516f8cf645ba8e9c223130d47062b7864ca36f088c4c751af877e0c1a8d5c257227538263288e08a34319446a9519d8b9226d28c9c31f061545be1608dbc9c13406c359862f1c112eb69958baca2b703e41175113a2e205948895125a65620ec948511f8cb219ec160864c9c37386c12b51078cae1ed2882d32b1076392a3dfd33726161efa87bc37f09cd43d68939336a1c307cc0da4e1b8ad6386a86dc5ff1dbd42863a390a0a1af19ec9aa4aaba2b21eb455550bd8bea1fea856c4bb2105429e2799092a14318bc165509b82ca0c2a84cc22320112aae9958aa51c862aaa6a2c2451a8942562ca858f075a43d2849c65f2035424618a842d02f621c428a86470c964504184859308b2095c0d880a9004a4cca847c6492281421626284eea107195495f40a9815207c40d8506ba4321a5a80fc661203d37661c685f30caa1fec3598dd90f021eec227826516a521c618a88708a9f153c33e50598ff21f0c9954a338be228ca506c5f50be62832828c48701cd0c4618882c106560c22827d04f0bfe17f451a504f94a618045b9504d84462d4a519c5f50be628ca825c09b0ff61e04227504589e640e60998ed6a06f07745e7503189e63b5e3c98ed6a05f1fec89282cd0f2218d426c502b8be617c45ba5025820a02d2800c1330f26400276fc65f1dbd407e2dd866a809317f4024501d9bc2136280dc6571aa5406633d82c12461405e1bc84830869405620a805308352f2e5e5880ca027060c63c500f858240361988306a013157c2f891270af940162af85f12691363633d8d8c9c93036c72450019c8a457a7fdd18308f611aa796c3ab1e59388618b8e209ff319443298ab299af335c2aa48b9802e22e27fad39f0b293fc6017825c9fdf03947244fe98216)) (q (ReplayFast.packedGroup 6 0x4d948d9851f0f46202c2fd8e4b14ad29363fd87a3236627ca472c60d05622c5451f82a72085236e1d3859084d73bf48ae88e511b6195c77e826b149a0c54587c2c122462cc2526d1431dfa0c542db85cd0f6a1fec3f987d3100a1e8c3d68a4d1b3e147472589f8949b187c5b5890194624cac521426b91ca450c18a88db0cae3bf45278b6d16461ed433e86b3100a1ccc3c682a7120233fc5278b23054e1d0c5c48b6d22860c549dc8657173212ec526824521ca09ac11080990b220e1498681b2949b195c8ab830a920316dc2e98623092e2d2a472cefd11b60c5447683150c06236c47282c1166123962308efd11b6195c48083150c0617bc3da87d311ca1acc3c6867d0e66201495d93b90b9a30842c98b19070a12ec26c93b5025a0c7c0d9929108b22c848c48a4c91cb17bc3a188e514762c3c16382a725492406527890116460a9c16385fb0b6e1f5a163c603062a423c1cf83ad25aa0b1a5b5c2a7137923b69dc84c5223d236e77e915d02f605dc0b280930cae3bf43a183150cf644bc8a187b50ff61fcc40287a30f5a497c5ac82c111b6290c476917716fa2e5a46dc2c10cae19ec25d90df1462236c8bb8b6b16fb17344878b7d22471a1c3394b7d8b9a159c407858f22464c9c1e7820d0b652d665be932b16b1497e5918a4f0cae450c153921b8f6a1f4c30f91bf8b6e4a52897cefd225e43aa8c4c2a7231144be8df86570bde1fec3d187b50fa64aec0b2912f1a86107c90d929491ff0c548bb82a72312159c47f8e80a437180c2db85d30ce2187424884670346067c9df51bf82f611840b280930cae2e645278901164612ec74082a70bf61ed433e87fb0fa61ccc3d18509083e46262fd86030c42187c24885b708ce163c04c822104dd44be0bd92bb252a2c665218b19054e173433882b10c1a410a875c74313c543163e987d1106a435434a869b0c56486a80dc68706cd3bf61a6831502f60b048d584c526e53b7e3da88050d35390e262864c9bef0a9c24c8efc896f1f4c31040e3896e038c9aa86570f6a20141a6817b062a33fe6cf851d24be1a6a5e3c4850869170e2e1913a896f0d346cf851d062a05ec9dc80e319fe2f1c51a84f30cae406c76b867d025a1d1c7e981b3035e01640ed84b721892f1e32b9143178d33fe32b8743145a2f1e3f990d52312367a5a4c2a724c11f0612285e6869b0d345a489968b371fa43e0859a96930d345a48ab501c62a542128aaf0e86386c70390ea975b159c8df4b4981c60d343a18e071692386c6fb4b799dbe2a725a4c31510df2ab45468e1b0a831fec3f987a321aa1eb4995434d81c60d342a0935510de195c18a87f30f5a29245d282c122ee2e8c2b385cf079e23342d984ed077e2f1c1834b43879e106a437cb49141212ec32b831516864d543fd87a3236605947218a3705820c24198913b077e4ee49aa87f30f5a196c33d917716f219349e1886e96871d0c9aa87f30f5a1fec3d1831516de2d0c21290ef02ca2eb428e886e96931d0c5a4454181c615044f68cff0e8627822a0c0e3069a150467f912ea18b19bc86282caa49b159c2c851bf879e16ba437d3b90b9e0f3c2d984e7077e21ba897c2c10cae450c3f987ad21aa1fec3d189fb09760c548df842521be059489d8245225e18cc18a91ab003a45840968fd2a37f0b0432b8a3122ee2dac1e784ed231314749c85177a312158490d5157863e46fa875c315254515062a087430cae28b46fbc7f321aa197c6fb45418e8628b432b8b590ff61fcc3d190d50f5a1d0c5c483152655112e25d8387092a112c15784250f164ebc2a0444b870e125426a844b0efe1e3a862c221249937de28f869499ff28d48534a2d945a18042f98a3e945b2d6c2fa8a2c954b43ac93b434d8e860d346e780e319fe37dc7038aa49c8710947214aa59c360b0433d87fb0f6a1e443d187e3166a2a945544b35862a12ec8d984d702ca04b48d5801d1fa52a965458a81070e45dc8418b351549386e506939d142937de5468a831542450c1c390ac99ff1d0c5a6ca89152e117e54e842519fd0d36071834d08bd2d0e5b791571736437c5d744b985ca2d0a22fc74316924d5432b82c1062a1fec3f987910f4643543d68b4d09720efc70d93b9228246ac00e8033076616442db845f09763f4c09684d71bee13c49958b389fa706bc0d98101016d386e160830305c512e69aa86570ff61e8c160867b22760c1c0b2831f23662d9c5a293c1070e13c448784b921052d369aa8b6f169a2ebc1c38fd296934d5432b8315170a2e2c5c9937916b92d0e90283bf0656342259dc4bb21bd170e70d825707f3007401983b2869b0b040718743062a0d342f685c307f12cd625c890e8b87195c6ea84f309ea3b9459a930b16850fe632b85c30cae0fe459d909307e62cf21a6c0e3069a195c16087430cf64a7c2db9123121e2d22598d3b92282163a487c65b25790d363a1834d070a195c07183150b860fe632b83f91676243c86284f7166217cc59f50c58a3e08ce32f82329677375427b8b3116764de459f43f98cae2d6451d8b3d16fa2e248629093084a1fec1fc933c8b87197c700879d121e43143f0851f24010d3607185c30cae1d0c51a867d0f6a4a7c3a387e30b6e0d3489185671691354e33e8747059618bc6a94b49946a195c6ea87f309e613d486a84e916921474725529f946a) (q (ReplayFast.packedGroup 6 0x2bee16091af1a112b1e2f8865314264012558c315005e422a555c5230a092a9e05781b49527025c6634623a2ba188a4e1c165035d23262e8867290772a0441d869a8c47009c18a8a15119221bc31189c315262a9c9b58a00954f147c5b98a8f0cae1ed43f9880522b21eb41608a53048a48542f34a9390de29145b08aa30cae37da4e1c31516522c1c58d93790cae29da4bec4251bb1188e3298027119221bc50a831512fa270c5448aab0ca619f43f987330e8e456431182232196091499f8a538a3e0c1c89d831f02ca48ac316c62d0a09188e1538a93093246fc31149c3804e2854464897d10de26143298a570932275a4bec86f12fa0c5454489c292fb194c4378b03163a29cc50f82230ff21ef42bf8b53070a328c58648c992fa009c18a8a83142a1d0c4648afb154e294c5488a3c954f2b1c5588b8d0cae1fcc8ac8aa6958f0a9c5488ac715352bee5228aa3054e2b1e32b921a9193232c32c831516522c6c4648a770a3e195c3da8a91100a2c4472584bd1946446c09e8145164e40649114a918a3e19543da8a91100a4852555c7f322b21d0c5538a3e9513194c3da87f3100a45643d68a8892fb25f43298027062a2a0c3da87f3100a45643d68a890e8627a4553d1b302ca0b041738b189513147c2af869b269e1a524beca15130a25f43298027062a2a0c50a867d15121ccc5538223153b432c12282c1060e0c7c9314a898ca640145098223132d25f60138a1513764df44be851f0e860c545418a89153a270a544c8c115112a76329855f1523147c3da87f3100a45643d6869b2366179c18f909a95132a0c5448a79162a088c1ce8ca315fa0e142e391289513194c32c831513720e7425e8ca3223604f40a283970592488c8628a8914da2bec2dc90989513171c7274a13883e0a9c329867d0e6609bc04c87f90f7a15fc1c28a1314ad2a163da875d10d92a0e2f791fa8b03171c2c04a818abe179a50ac17b142a131428c8a7fa02e13aa50ac17b0cb20c5496684c50a324df42178a7d142a0b2253ec67b255a46aa519c2e70ce9285609f80af0365117e22f8338942712442324a0da3463942505c38b0b8e12ec3df48ff8ff2157c96c48eda41e0b32253c49f094d22366a1888ba68e1792148c0710521221e3a18a3e910b0e2c856478f884a0e341578e3d0f1e05943e18d45227521be519904e8fa319548938b528f1349ac27445c38b1a017c1154027804e05ec18a88ed1df9125686c915e88bf1ae43b0434d82ca4b8a071c6511ba9009e071845f155a009c24a845f069a009c2e980e3146a2a4c24c932301c61d0c54e8655142a295c53c445f81c6117c5508027092a117c1a68a350e86009c07185d3152e2a2c32a84992646284452b8a7289ab0a9c4dd445f804e038c22f84d508c20d34301839f0ba616342b585691119135622f874301c60c5454c865510dd117e013845f092b0e7c2308603069a0c542e985c3211d117e1a6802701c61d0c5a685d3062a195450687f322b246cc0b28b0e8897121421b4027804e0d32135c4c70c99009e0718743004e16dc2e6845f0d3e4aec51a8b4d04d62a345568aa11506109424b8aab0fa21872135c44b275e2a4c542826b154d112e51a89970a3e12542258a910cc6452224ad36b14f9117e01385cd0b6e038c3a1845f155a29d454c8a130bde1954163445f8562183422f8a71158e283c53f849b054e34b4311445f8562183422f8a8114e61254508445f8562183428f845f142a2a1453c849589e20a9c82d445f8c1a117c27890c72206126c860445f8caa282c53685f5058f4b04472402781c61d0c8ae845f08c2180c96a8027073212545568a751532284c4458aa10bde195416382c90fe61ed433e816522b21eb43e987331a86107c47f4495a2ba117c2308603062a4b54013839901c61d0c24a8a0f153a29fc54b888714e22b1c24d82a70a3e0b248628620892b457422f860325aa009c1c280e30caa12545088a8114e64d9424d8a56892b12ec24a84f109aa1e248ac91b326fa059416344958caa038c4428a0b150a0b1c2fa851f02ca2a9222fc45f01c612545464541a2b2141224ac74308be038c544845f01c62a2c32a845f01c612542788e1b0fe61fec8ac879105822cd224ac0e314f9117e8ae80e30e860c5421e8e1b08be2ab454c8aa10caa150222fc43d1c36117c5088a97150229cc32a849514af1ed43e9925888bf117c21e8e1b0896295c542444b89e2112a52bc4250caa4a8a135c387092a13c48b482ae81c7038c8ae826a949b01640d946bba64e1632013c4610c06009c740858c84d709ac94a8efc8ce30b5c18345c38d761632135cefd0b86174c2db826b0cae28d43da87d30c3a126424d8af111ca28922e1cefd0ba60c5432d860325aa170c0bd8bb7277219c46108593073213149db4671815e38143b881b08b873bf495d86710b8617342db826b0e860c541608b310bde195c52687fb0f46295c8d9898494af195c3f987ad0ff61e8c8bb91b313e1293632b89830fe61eb43da87d322ee2c4c472c2a70c3d170e4728a4d1dfa0b9c18a817b0e863bf42e982c10b861a1c33a4a4d9dfa239451a85cd04d6195c3a187b5100a2e44526816505ce2c82472cefd062a23940bd88ec91cb09ac3a18efd0b9a4aec33888e514ae2cc60b28b21862a0b0458cd13b077e0b7a52bc657149a) (ReplayFast.packedGroup 6 0xd363dd8a830f1e0b0401387c10afe2714329867d0eca1fec3d184bb0582009c18a82a7069a124452b457f8afe2c7a3e0c6530d3a19cc2db909913221efe3fc867d0d721d9415390cf067e12440ed85588f7724244f5478f85822ab21a6c339067e0c7c0ed8309069a154a396c6531c05188e1c590f4833b05d40ce81a30b03128450540a98e8602a219ec487152502a650980a8865b0e343e040a98582194c01380a9065a0cf42c0862316f62e941c682af0f1a21bc359462381520cb42c08027067a21bc18a86230f1e277a311ca4916262d9a2c0c0a9065a009c4378b9316ba0cf45c28653062a4c2a19ec5271b3d0cb601383150cf618247c540a9804e28f452780a9065a16045c98ba5067a12944428b548b0302a41968a4f004e188c19e84a50b0212ec3df89d28c47194c0138a41153e0cf42528b410b8e426219ec33d004d160619e8491094a2d146df85c709af1ee4728433d8d4207ec2ac40a9949e194c01380a913d616045978ba509761acc3da87f3215a1e343ae9159070a0e2c26b8b55025a129431193930679188e25d81650a0a350c28e841f0aa6067c2324581931e02a44f58a4f004e188c2bf84bb11f115fe4f580a9004e2aa411182a70b022d14252857e8b030e2c2c0457f854e2aa41118a4f147e0264137872d0f764bf463a857f0b6e2e8c1c28b22947f009c33d81f51417154c2ac852d0d0e1a1475684668c47194c58f8a7b141612ec31184a52132420c1e785b7070a1052505cb1f14162bfa51ec027141f0b9c6d8497d83ea1562484c0270d3a19cc2db89830ca642644ca49018976434c28248fd862a05d484845418a821fca47ccac7210615dc51f4887a6ee1a5a3dfc38b0b8e1efa3e8c8050d2d1f061c58b38867b0c54184833d035d188e5978b2d0b7228fa250c4a90942039a013c2c1110e009c3e08ba9149617d43118bab0ca223e447e83150cf62ac43e8865d0f6a1fe440287c326d22e9c25e911b09ba05142ab47d18fa2221c01387c11752292c2fa86231756194418a8b8709ea197c5a387b50ff21fcc40287c322b24da45d383cf01522e5427684bb0a3a24049154907a68e437a3e8c887004e1f045d48a4b0bea188c0718baa8f83221c31180270f822ecc3e884f30e862e323e8c027110e1f043118bb30ca22a0c6ea47c185821d0c3e08887004e0c5405487d10bea28f452284f30976197c28f8b0e8fa3194407184f3147a2dfc85e865f0a3e1e8c9158a53063e1f423e0c2c1110e188c0138a551566195c2fa87c10cba241c48483150cf62ac44be8b9f26f21ed43fc8b75100a1f0c9b484bd141e2ec2544d2190671221e160888694730e7451748878e86221a518c64d092715b42494901863e4cea443c88713f628e4480888713c6261c2f8865304461acc8a987bb146128e648087c10be2424a507cf2d2032470401a497d8cba0c5425f817b14f924064cc8887862a24044be8a0f147213cc544851f110e197c32985ff16412c9e2e288649643088c91586b30ff60c7c8a987a306120b2c0b28b198c6a1412587d15f15231f8c3f0852321aa444c2824a0f9202194c51c84f3141e17fc544874316f1283e3a18a0e951317c44be83151511291e537839d14d928e64808a138ca63842508c65f1c3925f63a18901015228444be8a1309e62782509c5ff0ca63752508c6531422436c54b40a9862a05ec2628d9f235614642998531004a00cc21a80a924e525f65238a390be2429a480c7430f811f461df82e2865b0c5406b832c8f830b043e08623004e2eac5c78bb314aa17d418a87d115222e7a3e8c907062a05ec89d91ab0066367c26290910a62146497d80a908691f0616087d10c461f045878bae8fa3188c3e08a51155e088c5d78a4f12fa194c18a8b250fa22e6c480867d0fe61ccc8ac8b21048a284c89d47d18c461f045288aaf04462ebc527897d155a1f445b74afb862a0cac1728afa865b05ec8d5831502f600cc184832d1b3e131429885192762453421a4b0f949e481412288f78ca623fa3e0c97d0c46293c18a8b0f0f8229645488a488f830b043118a090c46293c4be8b0f062a2c643e08a9116cd1f0618a862312fa293c58786530fe61eb43da880526d2035c3fc87bd22b21f040b2817523662aa447b8ba3044642642bf85b7070a0e2c5a284a716470f3c20a4b218446432a3e0c623149e1f0258cc65326f22c4e3e8822315511f062af86530fe61eb418a87c12275284e0b28a131a852c3e1608623141205ec18a913b048a0c2418f8623149e367c28e883a955b0c5406b817b061246ac054833119e24ec254ec4c72461293e2ff85f114b125f63118b9312fa2e2c18a8a4f15122e12527c623062a05ec5c9897d0ca61fcc3d682c1227609145404a3f8bfe194c3da87f320121f4c3d6861f04c22a022ddc5bb13f128c62bf8a1589a60b424bec5ff0be228fa480cbaf173629444be8b6e8c47188c01389f722ba188c4808b23149e2ab418a82230bfe194c3fc8693153924065878a150ca6188c18a89011626290c518842520092c4e65183850be2194c18a87f30ff243548ac87ad0f7a15fc1118aa126562a32480c5f10ca61fcc86a91590f5a240432985f10ff21ef43f987ad22b243541608b1916262a848268b5e963317c45ac4b138be2194c98589d8961f457431189870c4626f456382231331)))) (q (q (ReplayFast.packedGroup 6 0x4b0632d8659236e196432d92ad257b20a44e952ad8c7a2dc2952c10501fe106a951c65b0cb246da94fc65b0cb219744f285c513d54a1e15d824705ed16d62d885b5079e177293ec65d21e149ce1bf850b230549ae28c86df0a25497e129830c98570074615524b8c0a163a70dce1b0069380e246928c972f07545cb42bd857a0b326e2c1c103723712012c0330056009400e8315276534861068d208e731ce461a4135822e06ec09a404d809a380a923cb5506e6030a918c4bd09d1488e88d805d09b942ee30185949dcb025477250a5854608fa4c0c265088a2602404c0eb00ed1a562f786950f86179494c86270d791a5640487f90c4a1a5a316c51f21aa45643168694a0471544087855498df19543da4c07a176408c2cc90a49807301c63781931805301e0c8818d180d486e00f8084a42b39dc77f818f1e0946de39d8a030b72281a4ffca03236e268239dc5c50b7e27fa0f1c1e30e1e1cea907d17b0485482e01683b4a3f70a6c11d51e1863206c28efc2150b46090a8e7c4fd03051ce639c82aaa39b28d489346db9b6a1b6a8d7c70f03c946963289344a3470dbc23a83c2a313036407284b0a2ef11ec9c351738d4215628b4c1d503014596046808b1d15457e0dd927d2475455e103823aa2ab0144118822b0c0a1632844c10b082612d46d484ad08f611a2627c0fb189d3f3e7e79088a29b159c2e6858e9a67044420480848fcb34cc1e1800d00261f92638c3e118e145261c085190a2a1644897c373178d148629086948703191c28a851907022f1a197c64b09d107b60f6832f023d44a626484eaa24f1944700457f8afe0d8c15292609ca7394c2f25121a2424692891c05f1595446622b91cea16f11dc23990b6991f0a6c647502b8bde17e44ee4b7ba0562ecc2fe8b7aa22705bc23e84e6a2070734049810f24151abe1b6804b0d5d43960e791dea1bf139495850db80ca491a86cc5a51935434e21f82fca19f11c49ae50c788ea0dbc1e050c58a7606fc68250c1820a11ec22b80b5003e10ca853d0a70eb9283624d85f7141942f607a8076a15b459442c50a78e9645aa0d0d1270341426e32482dea1331814849cae50b254246171864b09d5423e2d68242983711c460d4ced816233b2540c5f1150138363038e0ca11717c499b505b8c0644623a9c1d70ea520de07788369b3b18146ce4ff98cae3fe25acc67b16b135ee33c8d7b2302415689f80c2a09f01a49c74329837a0ca2826c067274d31860208c60a05b0fc401f8076a01f1c6c36283c92013001411d4ff38116092a7f3c2ad01cd3f5609988589ec701741d94ee5821e4942555c16915552e268aa885891db23b45914b3f9dca2cfc27b8b889e5b17bc2fc8b7a9dfb45cc3374ead84ba0a52716c0a71c593a066ed8f9b1efe47147974e5186424cb2727c091012e11a271ec093012e146270ec4eb166a13a270dcac71c81381e2748c8b8c960b72010c3150126025406e8c8b0041380e07f80b69bef15a41cd858c82d703bc0b54dd98b2a163c2b483b29bab47840614dbf897613626d5c1d70665130e25f84c32309367e19981cf03a606c26cec56b044e163a10ec21d04b935a60bc8139036535169668b21006934c601a8177273534b616082de99ff04e40954cf18456083416f4cc796462b2263ac5271b39155e25e8556980b0aec5ca4be38126025489d4bb78d1206d25d8d02d26323fca5d7cfd504b52e9e8c281b09597025c5654b9783ae0c225c8c67917212e5619082f2972749240614b91958e390a3ddc1790f752e1e348928703612df60c4851696f341547e045c38c9208442e14b7383a646125b5c02f1a612b7e6d581b1036a024c5ac8121249601740618acb86e600d2564cac9159613d456f4ac989e62b225b0c4390ad20dcc2c94b5f8a7614e47f34b59806600bc33c9185239a03945aad1a901852d4e1bf84328d6f1adc1654b4d8cae381a5a3c24305bd2d160cf81a302c52ce67c683371eed2cd624483d4966305cc0954b2386420cea590c4cd02f22c845e385189643144c28a843502f244aa589c03d19f52c3e563864c95f700ec03b4ac989ee2b2257bcb1706422b8a579c1d709d92bbe06c8332958f0b0c563486f80de21ba528c05917c528ae5158a5109e22902563c2c5006912be23f84ae908b005c42244958cbe125255ac6950d36198c577832116590f7603483dc95634c9c556c4c9058a1932549d0d1006a04f426f4a79836a06cc0f3918494b313a427684c707a9294e05884669497192c16d4a3f8cae35a251eca3d15fe2c5c2788b24947b2bcc27a84f315ed28560fa855294272c7c28f8b249417048c092864c83e307c47b1490b839e0cca484c2e705b523e6980879c910b0c84948486f81c20ccc17047c1814e06c23dfcd8901ce029c9a547bb899a1452396c49b09322cca2c0c51d10c915fe18f8c86869b14bc2a9419d899610d206bcafb069a19743c783150582035c013867b223612f453e938303390d365418653069a15fc7018027141e29622bfca830e5a009c054878f15060d342bf87bb062a0b0406b86530cf60a9c3df890b156a088c3fc8693219609bc1228099201e0c1c18f8c0503b616023dfca830ca6009c34e86730b6e1efa3ddc65314f22cbc111869d0ce616dc359912922a628522bfc027141e2e4a1a6ca830e5a009c1a68a0f131d) (ReplayFast.packedGroup 6 0x31c49a68784930f0a6414d8e671cca477c73e47118786166473d434d807a4f8a112c215041a0a3473a847100d6097c9f08e6101f6089418b81b5069a0d14735434d842a399c0468217040a00bc736830727b60a840c0929d277a397a112c215041a21341464219805608347318987042a0074042840b1cf60864202859126823584737804b0812399c1028f3b04be08943888721069a073c0e68e6d1006397a1a6ce751cee398429f834d13ed3cee1068215003a398c4c38085081639ec10c84050b224d0463e8e671cc639a414682611311261e10a8221020e042c0848e69051a085473382611cee39d4730853f17fe2ff479d8553130d4f9630d8e68a7c703dc03b53e19cd6041c88753df82ae39aa9eec3e11ced4f6e0e38e5ca4e7121493953d985ae39aa1a7c08d069d45de2299176a7af06ec72e53d59cc2044c0de8c731cd94f4e6178e5ca7a30cdc73653cf87d239da1b2ce7d19d231ca0f1c365066e06f40f153cd8b9e18149cf53cb8806116a8f6c31b014e06d26c1c4df1b0647b279dc4e522f53cde79b85391e754f2658b895d026629ea9e3cac705b93c769e38f1d088a39d29e3c447087e39ca9e2cbdf262a2f929e1c65b08754f0608b9238a77f1ba49ded22510054eee0dd814ea773017c1dc52c981d64b229dbc055028d4b3e32e92cea62b016432d865d26294ed602e8146a62b0dcc98a53b1808e36629d7c047187d4b3e96789c8a74f4ae48cb8294a73b016496c539ba472413400883c0a72f07bc2aa4b7d8a6a2df40735393824e06029c7c18f0e154e2e084938780a602129bec5f3271548560ee917490c310042c6485190c221449be85b7242a037c1e7861111994df642385cb10c14de60999160a6ef180c9bb53258ff61c140ca5215a64a2182031c06324294dde1d48e4ea6d70a9c93ac65124e9222e1d18ca28a0710942f9888b0a052df633c80df01ba025c0498b7ca6bb024404a86870d120a52802c653200943c630390f0a4c717ec93148ed857623b29aac2b726094d3e0ee9274a69b487486352d58c064b541cf8e4ea6970b045f15347812a024c160830ca683398c2bb8e6e90c316dc94a8860a67f063c0f050958c064252722ce450f394cf6301858ca67704ec0af4ae587522b9482d53358be61ed298dc031099645a628c91690a2546f62358467070a107c8de52d18cf619e45744e0b8c0a0ebc705529f852a040c05a528f8ad6089c82d51a18bde4682443c321110e2c8a15fc2bf025e0b323ebc6510b7e1f5a853c321192f429c5914bd18d0a1562268cbf509a2363a425d2930fb116ee1f283f1263635d2268c3e51ae9011e94f85bb025a18f464b804702be1aa46a04047992e1344023812d0c7a212c96884eb079a2f42801c3cd09d5212e4258c971b9b196c32c863d266a13aa64cc0f701ea348a425c04702ae212c2dd8bf518d234ac01d811701ea373264bc0470b762a440ab8c5319322fd25e8c68d192e04349cb8bd0993300ec2dd804709a2212c63481171932363c07b8dcd80ee1afc8ff814c993318f427484eb09123b0a5e8c63f251e3584171484b89a2011c2dd863d07ae13ac27484891522055c4258bf507f63b0c6c74aab822e053211ec20704792a4632d86590bba3502425c65b0cb2400a327c471078d134602381ef03fe4a7c31e84e909d61224268865d1096039a268c63d09d2134402381f50b76160464c44d1808e07d494f81ff03de08040ed85bb0c7a13a4293863d09d2147431f868d0cb219743278a7114f624a453984d10f3a2a443f18aab14b5193e32c863d09d213ac244865b0c9e37345598bd10c7e1a3432c831f064229ac97d83069b9b1e743f1865b0c9e37343da4047825a011c0ad533784920f1a8e9d1d313ed326609986591245258631982ca92bf196c32c85d6895f101c2ee40a181e601da023c5bb0d0a18f402384d3095e25846b1918f18d215646c780a1037648243868c4f0316257c630c40509d5258631e86a918a5257e32c865d1b9e04cc4b0897309ea257a257c65b0cba18f46568c9900a62fdc27540478b76196c32c863d008e32b4275840b0bb9011e02393370a7e16ec31e84eb09d24cec6d48c53184a363c63480ed021612bc08b843d18c14cee20584091b1d314e32d86590bb904d632d80510462083c116868d0d1636a43ab8292808f16ec34285370ab2011c09a8cad0e92322209ac10b267a1d546d48085181600dc0768193026a314a023c6850ab214dc2dd865b0cb2011c99d933d1b52177461280ed032604d4634533d8b760f5c20984f90f2a47fc0508c68a677196c32c8cad0826177299bc65d13c54cd61e785d6a65b0924863532b83f61552991c63d0a6613a298dcd6300be4b6298cc29b1a5d2cf610391fa92bf2cf4099895ea62b11641dc52a58832106c9528d1788ba3492078c0f1218e110c68b530d8bee4b6e2ae92daa61703dc81653018d0a4bf60f7852f0aa943d62f890f4a2274b4494f863d2226039a971c05317b94b6632d865d17b94b4631e81d109d14b06296934c91d704b434686590cba4e5c98d88eaa53f18f49c245bba53e4b0427a84f30b764a7c32d865925a204cc4cd52d18cb6171448f52cf932604cc48b45bb8d0a4b3c4be865b139627dc95685baa59f04b431e84eb0cb61a3496781f5036a056c2048da8a59f272c4fb83cf0b75)) (q (ReplayFast.packedGroup 6 0x39d41f780f727be398473b853f093a1e143b482fd1cc61d5c9f242518026042c90d4013966a004c8c58e6480272cd40098e7b039b168473e401384ae073473a848927be3984070885100260a6c97f8e6880272cd42cb8e5d0376094473680f7069e3fcc73380131cbd095e9ef8e611cba06ec59a859701a23132128c72f21490736244806d01c2042c73e845b1cf6052e42880e681c307346d2814b07ae038473a80d91cee4e1c1f68e6e839b052c0708e7502fb0fec73b414b9cee038473a814b08e639e40eb8e6d1cba074473081d5248a03dc29f825122bd052e0708e7501ee06dc0e68e61029639b40e981d71cba491473c853d1cee48ec37887870f32127427d84f90bf231bc32f87d08297038473a80f702fa052c72e425181b20cd419b82b71cd1052e0a58e6501c239d407b800f8546003a0e6c0e11cea03dc0a58e65036e07340e78e5d1cbe4914736808b054648e207bc0f701f6310a0bec59702fa39c40708e75079236949ef8e6106f6102c2028e7b1cde39dc29f8e7d04a205f473880e11cea052c7328069036e095c13886b10ece1ea43c1849d087a442c27e85330a4a39e2138c17d1ce20de40a58e65054639b40e981d71b95095e0708e750296399403481b71ce63c741b6849d0f0a1e0c3b4876721a60a7c14d8e631cce39a4107827104ad0dee9ef8e6102fa39c40708e750296399407283d523960dc41bd8e7308ca023c9338e5d209e39b40e981d71cbe146c73c850116650f26953814b11523992128c08f04972f54739417d9cba39dc0708e7508e2052c732817d1cc24f7c0e681cf1b4a397c73680f70ff905f60708e7507c211c40a58e6500d206dc07d853f27761bc490487770f0e1e641e083c7093a13ec00685f924420a6c3eb40e182fa36949ef8e6101c21bc49dd8e5c81c31ddc070824b1cf605f46d2814b1cca0f5c204840f1ce239bc2cc8be681c305f46d280d9010a007c00d8755049639ec8c793411cde038406e9189212a27341f98e76849705f46d293df1cc2052c7328bff17fa0944734829b01f2092a128c41301ca03641598c9f096a0d748c4424b82fa369420982511cf20f741e4808b0012397c0e98e5d0e26092a128ce5d03aa397c0eb8e6d029639941288713a38e1c4a1eec47907ba39c2389ce6d029639940be8da50e921c4c73143c98296399403481b70d6244cc72e817d1b4a4f7c730814b1cca092c92281d3209e39b2125c1b7247505f66598e6d039e074c7308e5d248a05f489987f082fb05f473d8cb31cda075c73c8e5d03a649140e78e6101e631441258e7107ba397c045814b1cca01a40db86c5186a398c1e486b087bb11dc73e8dc71ce50f260a58e65053e0a6c1e4424b996639b40e98e5f0116073c73080f303ae39e472e9245029639940db847911c60f7412591331cd20a7c3628e67186a0f147314c5187ae1034737803f18a2238a659ccb31cb9371e1bc845a996706dc0a786ef236a052c73281b7238a1c4c42d80f51cc60f267338e69078b09c4665417d829639940be80f31cc207340e78e5d1cbe39b41e28cb30dde44cc00291b50d8a0f242cb90a482fb443c0a58e65036e05f4738859907d61f94454c2a31cda22a48e1807c82fb05f4739808f221e39dc0a58e6526c639e41ff807d0d7e1b0c8ff8dc7115239b20bec17d1cfa0f3c67b52a7829639940db93d282fb0de40a58e6526c603945ff8bfd2396165c9de8e6f007e0fdc03b86bf23ea36cc733913f254e13140be93e7a56209729dec0e501b24ef2887c0e501b203049b18e7908ee39cc88783d707ee39bc9dec4530961443e060910f0d7e01f29b1c14b1cca06dc0eb9362a21f47fc060814b1cca06dc88793639cda471472e510f839e074c7308e5d248a1fc263dc0f901ea310e73093df1b4925ee07a8c3487930f2403d80f707ee0fac73a8e6f21fe39c21e2c1cd078922a60e983c5a77a39720a5c14b1cf908662d2824282970f140a58c43041a0854733821701b239840e681cf1cbe0c3c7368e6b05de443c7338e631cd20a34130897a829703940a58219078a39f20a5d3df02ba397473093bb0dd21bbc8f9814b09da0b5416b93df1cc2075492288a9042a4d8a454c1d51cbe39b4733830f05de22a463d81dd0a5e26aa9f0c2b31cd10f1612185a31cf6423c7388597036e39dc1f38e5d029e1bc489987770d8a0f145f383c7000e39bc238807b1cea463c6d253db97ce39ba9dec7ab1cbd436e07b90daa4830dbc1e150f98812486c87c4c5f8c3639d2626cc5f029d003e0e380670016488491c9241001d002e004800b18994ade9f28e74a4ff39c48c5c5ad1cf937b68c58076981b470c95b450d83923972009c3030a1a01c40eb848925f603a45ff8bfd002639a4084927f1b4a398c6f68c0d1cc937b695c82d90dab16ac3264013860612240eb92fb002639cc2878e48802712240eb92fb1cee019c18186d5031637b2008c011002631323bac7730eea44cc8da923b001f003c11d52298816169491483d4a69b006404b80d510a239cc73d8085082639d420583651ce14bfe036810901cd4a760c58180a46f02341509220847f462c11f51df85360a7c73492ff1ccd3cee1bb923698e3186c73d4365a7ba03ec035846f011e01b46388e69130e4d3491081bd037e06e47368e791cbe024c1b24c7181f611bc67292671cee) (q (ReplayFast.packedGroup 6 0x3dc734825700e203140088e7b01c2399c046829f1b6646d40e680e708da122473c866d1cb907360e6885684e309c4734429189620d7425a425784ae184473e42858b4639f212bc0c51ce206fc6d28bff17fa09c473a8e7d05660adc2438e7324ca1ddc3648257007a398c14283571cd509c6008827a84af0f949f14225807a03a69968076818b165c3068e7c802306fc6d288510022165c12b8e6501d2465c1128e63007a09c473883eb1cfa01dc24386bf018a39ca138c1bf000e369212bc01110a203842cc8e7d052239c211ec23d002700f46f640119cd6004c95481bf1b4a01bc73280111cda0a8c0594013802639f2128c3eb0d4908960df80111b49004e42881bf1b4a03840098e7501ce121c739848b1ce249943bb86c907fa03dc0df807d1b4906fe112859705fa09440df8e6884a30bf473e82571cf6214403680e104a2095c638422584ae39ec17682711ce2095c73d82251cca166473e885100da03840df8e690c3609469288e74837f09c47388e7d04ae39ec42893df1cc201b4070801304a20adc73a80e71ce60cd407b847107c612341b78e79078606fc29e91af0ee508961388e711cfa095c73d885100da038412182fd01ce120473a82250c364f8217ec2571cf60bb6084810b256d09c612b8e7b1cfa0bb473482710216317a138ce7d091609c217cc10b21f1095e17c8e7d05fa39c4205825708b50bf617e8e69130e397417c8e7527be398407b8e77047311c40dd83e1047200349cd423987c208e217ed3df1cc24d3473e82f91cea4f7c73080e105da094473883651ce50be62db827b802e39f2128c48725fd08e60dd8250842b11c41ec8c0883bf39c4732829b00d603dc2368e7d090e12347398e79011e0dbc9ee91e7037e39849ef8da5218e1ddc364807c830b39f42438e73091a39e49ee836f011e01ac07b846d042a399c14c850d23cd001e003817d891639f2003c00701c24d0a074c0e11ac2001e0888e751cd60b5c72e80071cd9030663d8bea816739740e393d2802f39ec0598e690182005c0ad40c198b2104c00f845b05fa13b200bce7718f6120400b80c11cce1afc62e92111cc903069ef8da5090201f41fa83e91cde39c42d08c9a802f4f7c6d280e11dca01c400b8e7100fa09248638e7317aa165c8bb93da817b0dc49e540b39cf612045ff8bfd022233dc05984b11cd6044464f83570c0e0aca059c5a31cca0f046d2859707ae1034737803f1cd644446578e611cda03cc05082a30d7e02cc8fa91571cc5004672e885118f639a407b8e7501c209ec73883eb018202f405f80e91cf206140378e650b3200443ba83c281d339744288c7b1cd203dc73a80e104f639c41f580c102fa03a41e3806f0b3239920bec3eb0ee61ddc89986c911c6000c03d40e981c203a407b8e7501a721441bd40c5a3d6431a009c11124a10016002802b003200b404b88511ce639ec23a8e710b42101c9ac4005800a44a2005cc651cf9001672e80c5022a00142368489090611f473c8e731cea072404780f72471001600d8005001639d40098fe91b49004e0098e6918f600c400283d50b2e031473b81df22661b148078e650b4a30a473d4013801639d4011802901c204441bd400b806200141ea8597018a03dc0058e791cee004c6d281df07f61bbc89980d3236a1b14732900900ed002e07b8031000a0f542cb84c91cba031408a8bff17fa072423992390116002c72f8e65024e1b52002c0051cca034e01780d2800b0be46d281df22661b1437791b507ae031411c80051cd203040be42f983be1bc43c383d727be10242028e611cea39bc73b853f07ba0f2473482ed1cf900161eb80c5000a01da11cd0bd000b001411c41df9cba04540a6417d9cba031408a8031004600a40708bff17fa039c13d92ff01d2043473a8da51cc206ec91d92392266022c00086c51cbe01dc093812907ae0ff45108e7a81a7423c73e40c59cfa031401780d304ba399c15093d91cd9034e0148023018a00c400d802f17fe2ff416484c90486032e2d4864c818b39f43088e65053e399c017825d1cfa121c739848b1ce20dbc2468e79004605f473a829f1cce0a6c73482a31cda034406580c5022a00c400d802905d60b2418182f91cbe14040b886f50df64874069842b1cde210473182070d5600f46d28ce527ba1c420bece7d01c212048ef4007838e001c60680f702fa01da003c1c7000e000c01e923b1cc61bc48cb87770b2e1f9c93f40b38d8232bc203840d1cda39c473782a306d60f14733820b016604541e28e67195e39b4362870f0d7e1c840708c9f1996444419a825f1cc24a2440181bd05d6397c94e81de87931d643bb8e6f0792433c73843c987ae14fc07b84651cf211cc0df849d087a0f24885446598e239f41eb853f03b603dc248848b00e20a9420585a1193636940898e6f205a1b14364870f0f0e0f7404b93d518e64f440f243dd81ee12447398f1d08de1272176c48b01c24bfc00c885105da39ea1e4c4fd0a490f069ef8e6102220384036934d06f7494473e43698b2e0f1a17ec10b08fe09c69ef8e6100da03849a680e684a341341e040138026007c1288e7b18b2095e00f82ed1cd2261c9ef8e6101f20de4739808f06e239bc73a84651e3a11bc73b853f07da127446a878327ae1d9a128c01306f239cc1b88e6f06d2094473a8f1d08de) (ReplayFast.packedGroup 6 0x604474837d00362cd42b38c4d18ce2bbc25a8d29169d25a649f8951125a25a415d8c7498f70c6c4ba4c758cbe284443b8ad3026624fa638ca1114bd2b6e4b48b5d152a04cc56d4c5f8fc243549c44c5d94de297c54a83211df93166487871098a32c04537903912a1313634686830daa0b8a621c1dd0f0925d62fb85ef12e930a66e985f114051e163c2904897132e243ba494b8bde252c4cf4c098bde267a4b2c5271b91252e4a5813315c110be341868d06260c6c4b2839d085e2da6262911b18524e0493588db23952a3e262926b2235259618991a7025a1a246048c430bf20c4c4b28ad70be22b624b2c5f9151e0c6c18b85f7160e259447681dd16d12a3e54785f1133d2b6e54a896915b62c2c5c68b6e9887131418d831323b20e6c1d4911b24d62f1c6e44c29898a38f488d8841a7062ffa17dc31b06260c5c57782fb108234941464c23a15a4e22606c18d16452ea687f93a094230c845084b8d83ba23b24bac975133e2ea45d990451719302663a852719ad2ffe09d8143006922a60dc88a891cb17ec4724363858a0d8a11cc0fb047110be217931a97fb17bc2f34beb81ea01f24c3c02f130d2f5618c8e2c920f19ec48343438c06411a06bc57301ad02a62b980a882d7070c0b542fb86860bea1a6c3fd06992ebe350932a901300e44044b3388f64462590c06f25f507b617281ec804300b401043c5834e0f1258cc08922c92b7e25e9222956b041468b45578cba155a552d3911569295e18a8d3094a70c5c756483b8be220ea50ec6571aa528362f7929893ab17ec52b49c386f243da194c0f90651261e00d8b20920f1a0c56f48f781ea344a010c019004123a633c8e4291b70b0c8e0409f8fee027a080c1011a49235632886571551016e02d916c915303b499f4857860603645b98baf024247b2420c1d325f50d2e1a1834b0d211ff630184a5073e118a17dc2fb25151fd601387f18c0e435a3f3c5730bad0a0e18c82828faf4ae418347d58bf24eaa3e8c56724a616ba3d4c241043d1af635e8e4a837f1a8418c91fd037d15060b485408f3704b44e147998c0e36323c3c5fb0d651e169368b228f07174433b4775826606523b3c559231e056a397c603085e0e642344721890212d238dc5f712ad135e2fb84d721150b3e15d82ce8e270c540bd91aa8e23483c16f46fb884a241c2f246f58caa4332355c37109d51a9619582c105b919b63289268853f464414f8ac719e1188e4c184f30c46263c33685d112fd19b64c585b712fe174c4c485f70caa2fec3e988050c3a14e4725462389e2260a2bec6570ff219f43de874712c215f2309c39d157116f62f886228a37196c7068b908a1b0e7c85d44fba2e2201423cc74b0a462c64179446d88da11e44ed449d805e00cc1fc9095076d11e64ea846d070e2732236c7f513a90a0e17292c6835f11dc92d4055836201540d7420b84160a0c4014465824a3dea22fc52d0aa611f427644598b8e28321d2c3cb097a19741d2840508062b1c36b933b05be45ec01a442ba21a45d21eec12103050f2602a9024878b040405ac0550169002e474800a808b0114076818f24ae05b21e1cda30b210f062fc912686f717c447b43658cae43ca1b1d20506564ae4171435d8582391a1a7c5670b9e236a17ec31b035d0bb634492fc853f016c028815e850b0b5412082d7248e390479d427ba0be40d41778f9684e3117c30f42658b7a0c1a12bc09700de4142128c097090a4a02008c0111d8e3a941308ebe84971a1c347835e83bf27dc4ec89e3071a42720e6c2c1248506fe3508319222906162128db70a0d0016037800482fb1804825414b8bde4eb207bc6050b2503861c2841f19d9034e09c9202819f181c01340c58caa2a92060c60714a502ce22c9216802f0c641b14011802240cc1328ffc8023099c1318ff680171f543cd400788b24ad2001c00319d239f2002c20d1e75000e0018e71000a001c244850d1cf1001e00b8e75000639c403881bf1b4a001c0088e6518f6038497d8e670016165c6d991f50d7e308c73b400b800a39740e4800b1cf100160028e67012a000c738807101c2039c001817d1ce1001600b8e75000a000c73880070022399414d81bf1b4a31ec032808d069e48842cb86c3261639bc1b880b326ae39f2059c1bf1b4a001c1eb80c0802f000c738807101c211f473e814b002d001605980051ce902ce0628e79000e0044732829b18f606fc6d280b31cda000c738807108de39f4739809718e5001673e80c51cf2001c0088e65053631ec0df8da5016639b40018e7100e2001463940c5800639c403880e108e611dc73a920d1ce5000e06280cf000503160088e65018a39d40698007053606fc6d28c7b279e1a92069c59904f5000e0628e75077a001c0088e65053606fc6d28c7b1cba034c2cb8e7d002e16dc42883eb04a211e473c80031cda31cc9d08a188007429438d91f522661afc66e80032179034e73e80c51cea001c0088e65053606fc6d280170b32287412540c5802239940df8da5000e0a6c2388c7b07ca1a942cb8e7d077a077c3094011802239d4037827b01c2034a008c007054a00449f28e7a80230a140088e71000e038412181852685004673e85a501c2122c9a14007837e369473480111cf6095c0628e650b4a001a062ce6904ae01c407080c502fa4bea062c2711cea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11dc29240738d12008c9cb8555204601cc07780a502d63d3c14e8ff308ee41f20b5c0a500460114276913f20e50296077829d03861a2401193970aaa408c29b804502a6055c276847d02d605b4052913f1ed23934353902082db3dc472b8637205105ae077829d03860a94590828d041a423c89f90b9014a3c9481e819102d50296045850108ee2afc7f980651ba101ce14e8ef11d9e054c0ab80031d0a36e43d580f522663fcc36284770bc63bb477a82571d61008e05280231d9e152c011831b0d120f7c0b04023814a152c045820b008a0c6c0b6806503c2008c74f8f05218209f41448287276e2ad47f08fbb1f663f0408a8fd7041200f491f897a804714dc052816d037203cc0118e850f561bbc9049133236a1c3436281e500e63b141408c351d4501ce4bd83371d463b4c13c82d71d7a216c75840238a9605b4039852f0a5a056c105831b01224edc082802301cd0786039928282db02942a5853702da1a6422491330f56078234cc54b014a1c3490487ab06361a246e883df1d09112629b854b014a05b422481e19e7206e40c681e101f23a141438f4a88931c9c09680a50a9614bc29b831b0d1207040ad844907be0594189831704be3a7c03181e101f23b141398ebd10060ccc7694449838204b40b2853708923a7c03181e101f23b1413982811d7a08247514449825a056c18d868907bf1b8c9878da882db01140b687ab241244cc38683df089205546dc827d0512384c1048dfc8893000c13e82891e12082478343df87be05b40e0811b00ce022c34c81551e0a112407c81e08d330c6c6dc90c105122ad47268dfd0d5e38ea224c08b02ca0c6c03190c105122ad478f8f070d5e3c421efc3df02aa000c1438f0a87bf36e41438e1e814b152c1058537008a0c6c344825f0d3202940c781b911521c2c3868041007248243d5816d9df205546e840a58a96147479c87ab0dd244cc8f987db0dc21b1405281551bd61f64404843d07ae04647eb844507be3f848858fdc823345149da40a59e72070408d8ca7013205940318f050ece05b408c80411fae12ec0528449088a43b2105c31b0626097c65192310a96446c36f8adf0a6e082c0aa8f95194614dc56f911b2462152c1058155156a3b3c88d81552462152c29b86999e9e1eac904870d11523f22105cab50d1a1a0c53f820b2701169e0758c56841704ec25e807121fe0dc410585a7146225cc42890c884170584169869917fe45ec958820a8d33025416a820b8d323a147698ebd04163ac234cc699154a374479c8039271d2a963d592090e1a22a47e88fbb04163ee253fc161156a1b7c09d8f2f1eee3a4c0dd80ed270243fc0388a7f05a60b547404a7f897a1a3434189731f5e21445184973897a36f42ce84ea8d33070c0e08f52832b065438086fd22a645646f0451b884a29ba217cb4d0d66454c071851a808b259434c92cb06260c6c5698045098a13741b9868d0d062da41ce8a7e808b131428a814d062e0c6c022825f169a1acc8a9842f0a37146c511442f862e0c4c022814d0a3a2d342178af71dbd10be18b831306361314022814d0a3a097c2178973169a1ed440284f115b62b445b88aa495b72d345804973969a1acc8a98b8b155e2bb47ea8972885f2d342178adb16030c8476f4adb969a1acc56ad1530a352b4e32f8651098a1a6428a851d008a2efa546d17b05c51a660228dc90d3214748d24975813225a6152828c8d330c4c18d8dc90dbe14740b2814d062e011412f869892c70c843f9922b246a18bc5ca4699a34e1a62217caed1446253453581dd085d1a665a687b50d661fcc3fd880522a648d4382869915da288c4a68a6b1be62b8a34cc51b06421a645ca451ba792216453d450f83ba2c8a217c65726250bee3248710830304cc7a4414d8d1228ca022c68914663724293851d06260c6c21785f9062e01140a6818115b6197c17d850f160213cc582450f8b6e317c33542fb95a613cc56a418195b60bec0c08b0115a6310c4b142fb960a284456a41818b6e31748228968829b01140c08dc90a4e1474189831b085e17e42628e3d062e1a34347850f1b3a05349bd845711d20e040b28f2d05f61654110851b0ef213cc4b48c51200231c23bcc5ef16b5146e5828ad51bf22a3217dcdc90d1a23a41c084c50a4e4dec29886830b0e0bec90782e288af192416286ba829b1a0c347931d121e4dbc1629326808b146c6e480450b6e1602022c68d062e0c4c18d842f1b92149c299818118ce17e42628e3d09fa1a0c347825f18ea1f7c63d92cb08a6115c4ba85950b1a0a0411482790c9218341eb8c5926f613ac6d18779022a2f0c16b8c9b195e01149648e89029a2ed48998eab1d663aa43628d0a808b01146d68bb51b4d01166e28e3f008a37ba657ce1525923a9c74c8eb70fde39fa64dc60d1f023de47c78f350fde377a5e1cc9b195e36ec74b8e891d423b7407981b9178532be9648e3f1bde377c71981bd0089326e72d92c91ded31ee3ef86df2726056c9b384ea98eb0c6c2178dc90a4e06044ba868d0d061a24347839f0a1a0a2c2354c679dc225d228dc5ef1411143e6e48527085e31ea0c0cdc90a62149c189831b085e131471e83170d124dec51984eb03024b2c1bc850f0c9210d428d89748a1f472c3448a33098a1a0c4878974830314cc2988527098a1a34341850f2726) (ReplayFast.packedGroup 6 0x93c143851d05150a862e288308517008c344831305420a2a1e0c31b09d64e842648b5701ed0a8615091a4865f368c13e42a18bde17e456c91f9261e2b8427a8ace85172c9c4d6428785da0c4c18b814f03fe0a1a144c6491c6d0a1e127852d05da039a139c5b710c9093e17686890aa2408c92e824f09d9070e0ae8161009e051a0b5c33305b903b6341831701da05ac0e182790d1228cc88d812d19462b7c139825711a60a1a139c1c301da1a0c1398279857236f2139c3170d120c4c0768a3304be09e4511911b025a05ac8b08273158217242fe8613156d09e6428831701da1a243418a330386328c56f8279050f234413ecdbd032a2b1a13cc0ed223604b418b816b057645841398279073a09f4140c5fd136d09f62fc8b0684f346744df427390a216dc18b80ed1946446c4458d9d073622e45ff42578cbe11520e1c1c301da1a24341868d2702328c324911b097a43fc2ac81530e21093659a93a0838703b4651855b02d61a2418b831314660e1488d825f0ace04b40e18ac116520aec2f791608387195c09685f70ff219f43de87470af617146f4416b862e1a240768a3302d629ea0cac371270105ae0b585cb0b8a29b44458a7682d7449c1e085f714de47e453b40ed862e26e418b83130636011401180ed02d61954344855503b61544248868d0d0606548f485b709da0cbc203837d194a17340e18257049a268a12bc71b25bd070e32a899f14ee16f45364195862e0c4c18d8045004603b40b586890aaa076c12f81950386095c5118a7b279245d438091531fa9095e27a8ab714da09360b481331711065618b83130636011401180ed02d61a2412f8e190329082e6d182290b2908266ce86ba83c3101c43041958d12154434784ed223a101c20083cf0b1a1954344855503b615442488b4f0ff61fe438287a30d7207840ca895d257e25620cac1690329078651192bf158506563ba8d430a36267a0b5c68912aa2af453982bb14662c7c27a8af51c320782076c31700461a2451980ed008a0c6c0ca816b163e25545868a7309ea0aec57a84a503c32c0c2fc937882d706543448a33169a147418d831702d618d425d8b1712a605a40f08507268a0c5c3448a33162e065428e81e505ee1d44406939083cb178458a41e1862e1a245198b170a3a1e8c405939082d706543448a33169a147418d831702d62c5c53889530cbe0aec0b485410a0a1e7c3d287c90ea2359c2ef8b1482d706543448a33169a05ac07641c392ba13d44a7416b8a3a008c18d831702d6070c27a895d0a8207262f78b2e83870c6c18b894f0a8217bc57e416b808a147418b84a502d617e42f78b0882d7129418d83170a8205aa0cac68914662d3418b8313004603b428e804504be288c55e8abb09ea12ec55b84a5157243bc56240ed8d1215640ed80450a3a0c6c18b825f146603b40ca41b982d213ea0caca2312ba29ec58f93c902d20652076c6890ab214bc29681ff062e0c4c0a7831b01da039a0b5c95512b6493c4a840ed90a2220c41088991eb22302011c04506360c4c18b86890d1e0bb401185510ab214b40ff8a33029e03b48e48c2d01ce0944428882111322314469846702d24c2445e8fa908823e9a0a7c06f00e213ac199864b05c503b601186890aa214742ac81db01da1a2451980230ab207fc2a8852d05da0c4c18b814f025a054c437833301ce0b7443e937f116d053e3448a33008a0c4c01185590aa2147418d82ed2392446c0a7816b046629ac0b6c13315c505ae119894c829f3bfc77c8f210f5644cc0a78dc102ae3c320a7c6c518364c2c78b8f111e5201c405e8f2710a20ff47018beb1e1503b61908b23014b1d6c039d0d50d35018e02f858917ed008e189804506360bb48e480231f2a02941398313008a0c6c17691c9050e2c640118f8702220a0418b825f00c6439403940639e5e3a4c7be8043041214dc7bb845f066606ec38580ed1f36053c03182a10dd205546fd92250fb6376c740824d0fb2358421180971f4d01ce0118313008a0c6c17691c9014a09cc7c38f9b05420a1c58c8e93062e1f7c0a981571f5a3bfc79784ed1a3a376c4508067227e03ac90480731f4d0296189804506360bb48e480231e5e1a245198f8d041614dc18b868d0d06097c7ca816b014a05b46ed80f50e723df414581b91d26071c0a786e90fb61f642fc842e8373268c8b1899082db055c0aa8f771dfe03e408b915e82d70a7414d8f9b05ae3dfa052c313008a0c6c17691c900463cbc344825f014a376c0ab81550aaa3ddc59c8eff0d963e6c74987531f610296189804506360bb48e480231e5e3e3418b80f5014a3e6c16b8f7f0fde3ddc61787df03923eb2052c313008a0c6c17691c900463cbc0338317063e071c59c814f03fe1f7c9048fad09da0cbc23e82e3227e2c847d38f8708ee48da039c4772441008e03980230a6e011418b84ed227e327c82b9053014a3d2a039c68900464e5c1898317066601ca052c1c5037101ce34480230aaa14dc022831b04be01cc860827d051202940e1816b03c205b481e81b91e8907868058f3f0373140423b87f70f5505b610488030e4a1b0c904897b0f5637440ab8f4e82d740ec8038f6904124efc3d540a5a11a421c0e2850108ee14943d392090f563d4a039c0230a6e0114039908d038a3d4c27687ab227e1bc484387590a02)) (q (ReplayFast.packedGroup 6 0x6e40d481dd0336082e105833f1eca1d7431793748417382430b81dd1c1219bc3f587b3049d066e0ee8313037213dc0cd889b05da0e7444582a5113e22ac2fe92748337446c18984f702764e0c25e84dd03ba06e40d486510d06066c152833f0eba1d7c3a086dd059a0b4431787b50cd615d4105839d11162b5c99a89b084170174197419ba2360c4c27b813b270612f426e805d03ba06e40d486510d1a1a0c10591670eba1d7c37f87410dba066c16682d1013218bc11090370cd60a342ba833b065f0cbc566433b87262ffc91890df27010bb618980950122214444d828d073a222c110889f115617f42be420b863e12f426e911b0d1a1a0c17b41b983521944011804506260c5c3468683041606e45328a5b10f6298c43e81dd05da298425e911b0276137419d84f714ba0e74445839314be299c5ff85fd0f6a19f43ae8707067e066c02d92b112e90cee0ee842306761d8c3d983c12461108e43e887b07bd0f0628e91d485db077427987b1235906e601189990416011418d83170cca06a40dc8a7303ba0bb4918851d08450bb61058045062e06e453981dd00460f043c241b984160c5c0d4816905da077428f81b914e213cc48041b9862e06a410582ed0a3e0774441887f0d1a1a0c25e911b09ba06e41efc31f05ef050c25e938104fa0dc43248a8d17fd06e60dc820a85db05a4328917508561c0437e87070e0a1e348ac87b70ec60bb42878a710a3e150c283854509ee110452342ed89e64bba105c023063624cc10584f709e624ac4978ca3111624d41ce892d070a12f40248b71126d082e18d80451262008c4998313124e0c5c1054219a31e4222083c1070ea9082e1768928835306ac01180450636086418b81a905ee082c1e0caa109e62a5a105c99909e629c44978321041606e217bc317004608640d482f7078229d217bc2190352011418d831705ee29cc621893085ef0c5c02281a9043206ac17b831b07be24a40b48d4923650f7e17681a885ef2a5c1768a7084f7006490541e585ee0794874421984320c6c18b827b0266245213dc12d22360c5c4dc821987be04cc096911b08ee06a4022812d223611241ef86510266086413d44778046278a22ac5cf274511261ef8133025a446c2f789e887bf0f7c096911b063610bc2798918885f008c18d891c87bf06a41e0c32109290bbe2b380f685db147c508428783ba05aa13dd34f260619f451f82a504421c1c122828d0132352a127c6190a8d06a6096911b06260a1c13d86510352384453341a986260a1c18d89270046299413d8317049e194417686b303521b7424c849b1dc6297c52e8ee114d10bb6189831b12950a1e189831b050e04cc48942878626269a13dc3130636008c096911b134e13cc4a2813314c9093e096893b14b604cc88d8aba843305a44f0420b9532147c54b41ff880215420b6ca6b02da25320c6c7650c2e0ce20b5c169214d02962f78c6e80e714bc2744023849e008c29b804506360c4c18b868905da472403984cf2236328c9c1923127020dc429680a5256643fc1ea855907ae0e7420281ff09f202d419980e70f2a1e5c04a885123fe1b140b58e95101237720b5c7ab1eae0bbc7a340a58d1201cc918852d2702328c1b8911b02764e0c56f84bd0626011418d82ed239228cc12783170d1a1a0c1e788db006a025406a88510c220ccc6268649014a152c25891f90b6a0b54076d18f02c10296344855902a60b8410c827a80e701cc3448a33049e03b418d816b0a3a02945919285169a082c0c68963050e0c764d0813313d50a1e19086171021082e1908b4d1246204430b8ede814b0c84052418182d20a1a0b5c24f01da1a245198073008a0c6c2aa81db030205ac5a6820b050d0b4e1998e0684170c8419d820b0eb90a1e5c281331551082e0b487b5214e30220c0c6890aaa076c1908a33169a06044bc85ef179d0606344855503b605ae32f8886829f0cec936879c80e70c5c18982ed07be053c3448a330a3a011418d91c9049e03b429b868f064210bc2ac816b0846082c0c0864b058a0b4c275807308920a1c5ab831d080e4e7a143c15b1e1e102c3a4939e841700640148851028e0ccc4088e9d1065060618d804501da093c3448a3307be147418b831305da053c217816b0846156419091c90a6e0604039844904160a1c1e0831d863605549db84551eae38c47cf8ed5031e0c7222ac313062e0cca1e0c313062e0ccc7874287862e0c4c176814f0d1228cc25185dc84171a242ac852d0d1e082c14393a1078203dc3a4815a88934ed43b340738d121a3c2db84490ece01cc4cd820b84161632039c32100e511262db832106361a3c5ab93b7276a16544cd82bb059a1cfc3a092350eba316c942824512d10606344851d0a5a1a34341803109922ab40c083210a3a28cc5a68c23133e17bc76f418189d60c845198b4d03020f549878f2d1dbd06062b38923134227ac614818082d7070c162816a885f093c07683df0d1228cc28e80450636076c211c32111da0cec3ae875b0dfe43548b8828a87bf011418d86891466093c076868f0aa21554276911d03b60c84476833b0eba1d7c37f86dd05161e749d281e113350a2e5549175127101ce42c80730e7d093e3448a33049d0a1e346868309ca101c1be8a20849f0c4c12788b7050e17bc458428790a2449a127c3131366) (q (ReplayFast.packedGroup 6 0x42a46c88aab04621bc42c5839f0eee431c85a80971596115c06588cd0485027e106824307ae165c04f811b0de21ddc327411b817e16a405180512786083403687ab04622aac625811b1e01027e05f85a90146101402893c3041a01b46bb8f1b04620e542c5839f02363e8c0a881c1214611bc04f4151812e121c21984570515027e85790a3013e494c858411b872a024c9938129161d027e2808539013d0346356815c817f028c2028051119a0bdc2d784290c0e191c2b684df0771028e8c780a302aa41e2051c0a3024204540a88393037610141eb820d00a248ec904870d017e42bc7d1853f189e22a40c58ee701fe02d41cf8230817f04540dd923b0de21ddc106847106d2090a051c06d041a448c1c98151080a463c1eb80510676465c2cb80a3215242d423a80be8147028c043809302aa0e4c0a8840501f6046c83640a3a32e165c048809307260544202918f07ae034405f90a90146097c5f740bf878e1dcc89993ba814702fc77390a31f46110c0c78bd90145046e0dd8471047248e408d8fae824b04944878230872705547a8415182a205547e5433ba64e08c217bc2f7061d0cbe0288230861f014421d42f7919a101498e42f3a5e2030a176c5610a05015e02b8230859f195c94b426584ca0c3a145c06f006a090c266890e8197121c12186d1099a032a143d2290b4a00cc121428187ca323a13cc0d901ca12d2126c24d2239093e27a84f3144d07960f28fe50a7242fa105c06d00fe039a0f2c53b217d044608884b48393188c51d41c38d0e25f20dccbcb252106ae0ea8485230e00c48d441818162181c7fd416d82da2dd43008a5482db17fc2fe8a3682d7293c52a85f5176505a62fc87f2829b487c323905a808b059464b4023829a0c6c024892300460124022814d035606040b6831302d22bb40b58b8b057607220b5c1b9173505a60248045029a27d40b581690092053418989b282d706040b581ab03ba0124022814d06261dd438086fd22a645648d98fd515d505ae0b581c30626053402488b7116a12f40d581810cae05b43468683223613740cd82f711160c7c1279036838705340248045038627d20e4c19b2236222c09682ec8387060414381aa82d706ac0ee8049008a05340c08313170a05ac57141b982d2082c7ea41ab80460c5c4de81ab008a0c5c4dd41ab862e01240d5814d162e12f40b68b2d0302195c0dc8b2b0b7243f498641b9862e01240b681ab029a2c5c59681810cae222c57f85c10936072496f41ab8d1228cc26780490046011418d831704be288c4ae8169142649dc56a879e830305340c041a98ca62fea0cbc65321e9060601180450636012418983170d1e06045358939155205a453d8aaf03ba06a43d785450922126c24c8a87152a0e7454f84bb018a065c2fb8099208e2aca0d4ca6b12722aa40b48a7b155e077437f8523051649dc096911b153d06060118049008a2aa428f8aae82db01240118045029a05b45578aa90a3e01240a6831302da29ac0d48045155205a418b8a7b00462abc0ee818108f248f20c0ca6b064229ea0b6c02300920c6c022814d03520c5c347825f0cae05b45118b1f02d206049e48b170976284c93b879f0f46454c3c682cf25de13641108a3d08aa1fec2bc8b2a83030c5c024814d04be05b451181a9008a2c7c0b48023164a06042fb85f9165647e458541818cae18b43f9416d82da008c0248045029a06a418989b310b21cfc3a092350eba30140b4850f173505b60118049063601140a681a9062604b409981b903ba06ac0b68181214d06e688d8b8a83530c6c011891d063624440d4831b0092248a0d4c68906260c6c46486730b9a244c15d8917123e17dc22c9161035624620cdc4bd09ba4e040cd9230809306e402481a91e86172c0dc8049057606a418d868d0d0609e40f28281171a070c44582ed849e45820e1c4bd104620940e14281837206a402481e510b21d143828279008a0c6c176921505010bb60d481b904f20c6c8188918850340c442c87410eba143c4b541e584f206e402482bb03520c5c0f2916120620bb414085f716210bb62fb8af8850306e40d4804910b21cfc91a8045062e0c6c15d91610d1a1a0c651911b073a4e0c14089571636232c0b483df05e5070e9c0923104fa13741b888db1669048e0ae81c3005e13240918b71168d07960228317063609e40dc8049057606a48b081e5097a222c90f85f915e1079681888590e7e48d48ac82bb22c22c344a9816903c909e613c8023062e26f213cc0230092011413c842f02d227b213cc1b90352012442c820b8e7e48d460240498046012418989aa80930c4c02481a9037209e410584f3134d082e18d83131dae25040ee820a84f3012418981b903520c5c8188aba83370dc459a4049862606a40dc86830d1a0c5c0cd80491c12226444a82ed1586198443b8279223604ec0a18da3158217c456242ed8d061a3418b83130336226444a84bd11b609f625e911b27022ffc1b884dc8093226444a84bd09ee446c26e8ab7070a0e74445839315722b045ff804911b62b0a0cdc4bd06260c6c0dc81a90d1a1a0c0cd881d103209f427b911b09ba24f41c2839d11160e4c49f894717fe012446d894884fb206440e84bd1c12446c09d814309ba41243f18741059a0ae45189231270209f41bb8b351b46093e1ce8b4e8337) (ReplayFast.packedGroup 6 0x3fa2353c15d02c204fc04246998cba19e425f864c8ce71974226856c813b027420b43318662039a327c02305291306260844d10820eac2714057851e015c149463795be0ed4651461983ae039a2efc5c50cca46dc33286190bbd18b629390848c33071c296c8510b6e0f3c276852f0a5a039c22c80831685184e2fd936a8bfb0b1416f45f185ca06fa2efc5df13ed178e12085b28bbf177c33281c70e76266c42885b7079e1d0c27689e5274240c42d985af025a090424680d103e202040ad45df8cca071c2ef8665236e17861e793808bbf27944fb86651336411448f45c9898e166a00bc2a5002d170624c932e802f0c7c00b45bd8a3a48c22dcc31b0b6b02c40d840178d4207ec00b45ab8d424c420dfc1fb25f206fc5d74445a562096a21fc4450b56110c21f8ec88b5741842238eca888b3b34838844520c510be18d842e84c71b9c147406f80de098a145c06f051503c603780f0847301bc11c419180de0642068c06f01a109f6037827c80b701bc02d45a980de4a32104c06f0411115e0378456853f01bc14f41bf80de06fa1d2c06f07490f0e03783c284a301bc128449d80de1272142c06f050911960378464892701bc249459b80de28c22bcc06f1e7515d603791228adb01bc587455780de368a2a3c06f16f9151603793b28a8701bc7f3454180de440a29fc06f1a8914f60378a5683e301bc0f8453b80de155a292c06f1595146e0378b908a1f01bc54944a180de1282285c06f158d141603787be894f01bc25342c980de0b22281c06f212913ee037932689f301bc99944cf80de4bea258c06f1859128e0378d8882df01bc0b7447980de31ca23bc06f18ed039e03780e688b301bc251403580de00d2226c06f21a11126212900488830ce412282a5265110ee3038e20885f181c0588294885717dc51f4429a13e425c2808fa087bf176c2c7432d96820cb45a843c7862a44d205fc06f10e243ec12980be86d30c0c8e44071848216c2037c06f22ba217403883688653197c19443c18be64bd2146d1f50d7e42f2127c60524f901c6038925d27421474127406f80de0a34173885d06d3214c03884ed0a3a201a037c84500de173c9b7406f909e0a34173885d00de171464343298bee1714336406f80de0c7c171864b27090bae18d80b10c0e0a5a0d0c5fd0aba0682150cc8309d50a360378d2d10dd09ce2ae859a849f09cc50c420b83ee1f020f2c05d1499077e0948fd2834b174c1d186730d0e47720bfc56b041a163a0a8c04f010901fe8e9899880db071c6a04067850e028c1b4924d00ce19dc0e385ad2101019e0ab815505ca0b9c0338da90b5a028c1b48287249a21340e3828d00220f042718f2b02a2134c4c1406780ce008c1df406780da05fc03f82e705ca0b5c6d4815702aa028c1b4828700ce06941df41c785424af20d2c6871b5210a20a8cedb1fb61b2c7af40679be2190c31e86910df217b42d681b509c609149268ff90c960bac184876d0aaa06940f283bf0f32405c62290b704da019c3f987ad16be20a44188a811695019e0ef8fcf02a2379c5bc81c700ce045c14e8329247203f47f141e58bda0efc2aa8799188a079489389fc834b138c1df825f0f3211b476c8f5d1fb21b2c789406d82fe00640368483227e13a4299820a80db01b416b80c305aa1b520c3ca2b049e260a036c17f05ae01fc00d80191b52055c0aa80a306d20a1c926806d0d161a3431f81b507be10ac14a8307227e061c7fd83c71806069465f8cd1199a0fcc967442b9b520b941df868d0d1610a60518423909a0a5a1efc63f0d1a1a2c1ef842322d2144c5cb844c8847120c9918b2087bf0c1c8b490171b92149c88b846a82ff36a40ab815501460da4143806d010a035406c80db021604241ef84c905ae13a45638b55189a04ac36a868b17a20a5c2358535056a05fc8dc83c7008e362c6cc861b1a4d0f7e04280d500da090401a43c7986e31040018c3d130230c21b4c2870146014c202837106d2021406d815507aa446c1c9c3b70766180c9d1436980a610140428371080a014c96c806d01aa036c56383d505ba09042d58368814701b4028820d2786027404280d501b6465c1c982870b56028c1b88ac7050a08e48ca93c687833dcc7f58ef30d963c9a1c9c20d00a2027404280d5278601b41454369a32a08e219dc089011e3a42187c50b090a2d4a132c1cd04ca461217bc313060d0a2e27593a10c86192c11c409d813a465a131d0d109c108e61358e1a813b083402891f7013907069d0915483232ffc27041518a3a054429d8f3682a305447b6418f8d0e1562078c67901e1054629e8f3881e3193405fc4cd017d03465b884c71e2902fe2658034813b027410680a380a208c42b39154808301040c980f0813b08341218051041a01b4208809d10a21014051830f264e16a49e1917f1559028e10688cd0461027e4c782a7138902768c7809f1ede01441068231017e083412185a900a24f0c036809d012a4a6c558409d841a090c2cb80d102a20f5c20280a3013e3d9c238818f0126024477d8f6b1e9a3d1c7998e87248203f40208263032202743b7418f817e083404f8051278601b499382430b5231ac5564151998602fe10680bf048503460518405109a03441aa83490237322c27540cb85ca057204fc0a3080a463c1eb805127860834036809f1e46)))) (q (q (ReplayFast.packedGroup 6 0x3c62648e1c81c70e6c38640b98cb623a42b5853e813b1a848a5407199b6405c31640498bde17e45bb4005800a177c445818d0ace21442db827d2462494c0384005824a00140f080b901c6177c2c3856b0ad219042ad8647031a027432d88510b6e44748018073168e147417286e1009203c402dc08301cd012642887dd00b6012408940e3817200140c6809d024a177c32d88510b6e23a40bf85ed0d021a1c34786050b160964556864d053e1b8417982f903b607d40f780e30306199c8a085bf110e26ba17cc09d0ca2056c2aa80a305f10bce0aa8153083213942aa417f824a177c32d80b9000a063404e81e10ca221442db858d0dce017c1ca82e50dc214ec2f782f306ce076c0fa86e902fe0b8c18f8bce86cf14ec2f7809d0ca2056c8c780a30aa60be6171851d063e1254333922a85e717bc1108651025a153a12cc68f0d0e0b9410085ab03ff0d842aa84770ab102e62ef85b7000a063404e812503c2214405c86051b3a492c02485950dce156c32093a1223a13ec17284050a3a1b84089815b0a9a4c1a089c53b0bde1944096812104b244ec1228f02817300140c6809d024a07842ef865b0b6e02e43408687022607fc32393a10b0a1c44078815705f215620ffc68f0d0e1a044b2865b0b221934556876703ea08040f782f302ae07fc272854b083507fe34381ff09d90bce16f82dd2572404c4854113800a078409280b90d1e1a0417985df0cb6214409681130c8e44742ab87110a3a04841728a7d04b21b82089c00503c2049405c86870d02063404e85df0cb621442db8591155a4ed40fa81c30aaa117c255852f01cd02e6179809d031a25942ef85b70a7617bc428858f0b2a1b9c377864727422ea488e85570562400c03984050a3a02e414481650b7e279c06289f08173177c2db818d0a1a21440a981390172044c07342f3813a06344b285b70bbe196c00e83a701022d1c2c8859505ca191c88e868f0dc201cc078851d025a04fc1ee8a7d04b316fc61189ae824b00140f0818d0bbe21442db82b90c920b0c162845709f617b42c882210596454c32886b281e310746e184e8800b0014296809c800b4e941b38221013a177c32880050bda181407882e50e4a172c4bf89c9059e245c4ea8491038503c61b385df000a1814428829e800b0d9c2ef85670cb621442db858d00be049407891b1228a0ecc1b8936d05ae0b54061800481e316dc2ef836704b236742b3858d00be196c42883990a1600d40788aad09920a2c274913f05e509662db85670b1a017c11580710a361842092c3670bbe16dc2b3858d00be027412c8d9d024a0ecc1b8936d01461b2a092c05f0bbe21441cc850b024a00d212cc5670b1a017c2e18258831f063c9d14367813a14b41b343bfa7461a1c92685590aaa10043e8436786ce0b942ef85b727461a1c2b3924b249a027438d87250b9625fc30981db0ecd0d9e2ef85b72746180c34786870ace492c926809d077e0d9c15887250b9625fc15386cb208633a49c343bf8b6e4e8c34786810ace492c926865b10a20d3c1ca856d0a161c9c27d85fd141604a40ae8c8b077e44ec100890a8e4f090498f436784020d9c15981090d951c962e589b48e374e8c3018687249a04647b181f506e21f442aa46cb82c2057c0fa811883c316fc4ce409d813a06342ef81e1111616fc36589f88413181410446e18b7e27022d8c587047114ee2df8a04850b28d407141e1813a197c2df91a1140906362e5888e813b177c0f0818d0ace21442db83cf26da090404e84fb0fa238e204ec09d0b2106360c685df0b6e159c92582290c0a16346ce865b10a20a2c1e883d3006a142c142812505ae16c20c6c5df031a14ec2c585b719461b842ef85670b6e1c6c2d8c6110b611c6e29d8851031a4e94110868f0bda0efc38d829f05aa0b5c183930315911c6e9d282210bda2872386c567075e19ca29dc5df0b6e14ec370c3d30fa213b229dc5b70bbe493429d837506e21f44277453b8bbe06342db924d0d02159c32d8851155a1b841c9850b0a751b8630885df0b6e493402e8053075e159c0c6868f0bda199432885b1077e1b840ad815f03b60b9416b83070cfa1d940718cc714791b8616a815e831b177c2b385b72746163402f818d0456146e2b3817f00e2122c9b6418d8bbe16dc9d185670b1a196c0c688512322017c28583b30a360a145e09230831b21442ef865b0b6e159c2c693a300be0e6428582850dc20ea418f86650ca212543338a3d0d2e2014406818d0f691b8642885b72746159c2c6805f0a160b9412cc6e1045507862ef85670cca16dc38d870d0c0a16348c782591dc207842598ce9119909662db8567249608a4302858d1b3a1c6c32d885104f212b408884b508ba0e64087850b006a0964351879906660a1212cd22f05ca096450581588e1b16dc2ef871b0e1a3b842598ce917591c6e23e848111991c362db84ad0c064e8c2b3933d00be08ac0388ce90e411c2e09c815a824b0b7c051815f084e0492380d14309e628b237cc50b1b791bd632486e68ddf0b9437386490b86163a083c15f020e0572126c56904991ba62858035047213246da812a8dcf2d1c370c17f05bd0a1616e828505c51b7e2f9842520b11b5609986f48da30b043eb82e28d9713cc4f346c3a572465c14746bb86324382356cc8b241d013e0ae8161009e) (ReplayFast.packedGroup 6 0xe6c70e4109875e0e6c38d40b7823202dc02792d3021209348b74119809e1a849618ccb25ce15442d48558816f02dc0f0804f054a040e0029260809f040c027811908ee07b40a081f30a360bf208cc2e5028207cc35d804d02c5013e0818665009e181418b828f052e16ac9d180950286159c9e68e0b0736349455a8672809f040c0f6804f097204269c0881d202e2a3a081c1030c0a0c5c14b810917aa02b404287ea8213040c3028317052e1b8c0af8754820702dc332810306962cfc0c3802715921fac1728247009a46e45d841038cca02dc1ac8651009e2cfc6e7818715920b9415d824d05e20c7c08f824b03fa163c2c98ce102bd013e35082e50402013c2ac40b782320c6412780050cca056405b8605055a11dc7fa9387075e0e6c0818b6102120244285813d068e177a09ec65b0bb61b5c1ab86f4821318147fa82ad270e0a5416d85db0439040e3028ff507360ebc23b865b0cf214ec97684bf0fba15b205bc1190212056412792e7050a10dc09e8103256a02dc0a284e2827b4b4c97380272372196c09e81f7098607341938c5883ef4b4c97392c30cb60d6c8f081f7069237548a58d611496161426e413d86320d141aa91e1036a04f41324285a5860a1425f839b09b90a1638680b98a1602e2084c24f0232056435083190cb604241428605226e1c945b0834781860d142134285823207ec35087bf049d0566332824f050a04643028ff5055a4e1c002834705ca07cc0ac4347825a4c2409286691811046612783470ace0a1415680f71a4a4e1c08c82db8c0a0c5c14a80950ace03dc32d8e0b07360ecc2858df10d322d849d482da82330a1430283470ace03dc12782ad1a4a4e1c32d811907f213fc172835302b10d1e1278665068e0a143028317055a3fd42ed8d25075e492c6ce829504ba02541b1855686b30b9435243478cca0a1430283171032176c14a93a7043a0cac1728d08849f196c3fb856710420c641428605051e0a5c07b9305015a36a41ba8477073637c42858699242e0d2c25686eb049e109c6de424f86b20d1c061824e8dd7165c6de87150de61c7437687090e46023c375846f22b520863fb85670cb60a143028317051e0a5c07b93051a4a01640808ab506ea0e6c339c50b0d3245cc89c9230876719ec129867286eb0fe41d9825d06ea4062403c04f06cd1ea616187a88df3172401a864b07a213ba2c2c68107360ebc2c286f88b57181418b828f0b56201a40ec4bd0f1120662ed8ff500b237623fbc6650fee0a143028317051e201e2ed88039b3a097237ac6f50b1d1fde25c85aba40a094c19582c104860b8a1a5c31905ca16aa16dc34b06ae0b6a3f5c1f30fd5057e08c82e502bd1fae17281608d570dd435544778c0a0c6432d867b08ed1f7e51a86e88a1f0e9c1ca853c88ef49f49ae87df07360ebc2878253051e0d2c23b47df81ee152c84c47dd8c0a15ac2ab80ad14a51e4e09986698f26378c33447d7882205823e4c5f90cd918b6316899e8f83173c926414382020f14849410982124e1c042814309c51efe66585588f7b17bc2fc8b3709ee2db22d3c84b0b4d1ede95c8262891f123c3d9cdab05c5123e2a9848f094519c695c867083c3078427a8a2c8f63327c28880c08f5f129c23545f58bde17d22cec59d27411eae04a809101aa4b82016c02b005a15c23d3c4a10f2e12c42ac409b9246277c04d898e8f3f084c65c41a1871a06823cccbab12ee077459542c78bf60b1a3cbc4a108cd1e562f78f02870f4d44234432d870e0cb23c2c65317e51de62128d5087930f141e4855888cb11942744775946a4c223b9c55b1e611dbe9458dab0a291db632992da8ecf0f2c2764389a53e0a3a1c3c389070e2e3a3b1c8e110d50e1e1c3838b16e90e261c4838b16b90d6e1ad91e086fb0df4275473b8cf21a0406192470e751bae0dd86ea8ebf117413c8ba68b9339042e480348eb700c41db47598936125c4ec4755849a03da3a9c69f0ce91d1602e83b68e7711ac21b435fa4920d7a39cc9df084a27d2393c2471e0518c683790110b3242022bdc6550ff21ef41c5857b0c62420a392c679260d1c6e2ab86f88e1b0ebc0a2919e8aeb0bac994938d0182083c04a805f06e615d429e8ff08df7301460688588ddf12947ad46e9800a449a373c0950dc3024496b43a99b520a5a037cae507524a3c114806e8d970254048829480c3020403046af9b52339414b44c1a6ee4a3c260921e8ccf1094227462d8bde19b2309c603273e42ea300c5ef224d17d62fb8a008be717bc3da45df8ace36f22e1c589271916fe93c82ea8b7731bc4ca454b828a04f42ab4525a71a149406045458bde1aca126c567049902fe98b80be84170c5c105449d8056127226dc3d709b5140e0bf85028a7f173c990436983a60da229dc031130d05fe2b4817e8677022c19d44ff8d061a0427f82948a5f17bc729452d8be61bea03ac03d00e9127600e849c83c703e40f1451b8986360a26dc3fd0b7512ae0879112892b023c3574477a732151222bc05d07711076326837709b63d8a20dc0050cd9063633c92cd0319077e340864d1416077a1eec253043d0d9e350926e85f349545d642f38492468a12cc177006907be25d92f283c3078451285f3145107862fa8601166d0636262859a83074924923417f87324cf2092c5f90ef1044e01a855704d5)) (q (ReplayFast.packedGroup 6 0xe86343846a873713ac27684c522710dd601391b886d3024404b846686cf195c2f786950f6a1fcc40292350d36140460243638c06385a1b0c5fb04d20b1c11092f6869f196c36642478cae153a0b9c4e5042505460a8836713a205cc2db815113a6165c2f7879d24c21fa47e68865190e0a7435c85a10b46072c30e8fc51f6e11cc07e87e482e705444e980051f95054633b8db106d227346498c951396457433a86870d1217641b183750bee10f412f824702a2245c0b180b1069e02140b986af2406057c3a24151a2ba26d46489037063e381c1b08150848f211c1234375936a0ac44bf82a71f790da62e6860d1f990d9e2ed88bf1f950d8e4e589c7095a12647e343618a6e19dc3a99139136a13141b08aef0b3a447a1b0cfc306422694684859f223d0d5e4da81b9139d0d5600d875a86a74d4421940ed8ca603b21a7cde50b4e3a6a1a5c2c522a10d260028c86868f175c8db86d6864f327c994412584a6049218bc2b309f50bee242853485f349e414b40d382fe034c16942db89ba0e6c42042af87f20aba15bc65b0c8e19042b482b685a7367401a82290a050ade28587108567090c2fe42af8c0a15ac1138592855b191c705844c848f091c959428ba7020f2c42042018a7e09042e783cf0cb6405414541bfa582039a05bc201037e02da09ed207174a2e8c524813d15d50a16123819a847316342c7805f04710a063018b8684cb17ec2f7898c849f0e641d6850a81db195432b8a9a816f02dc07683668497290409989248313283c06f80dd012e024c519867f0d1206249a582d281c3135c070852e848f12f446d827c83ff0c844d241fd8cb21ab417041a18ca606820fbc31903e6058a0f6d2b10711078604a8091052505460b0815102b90096129802483bf0e740cd41cd815e383a0c8c0af0741061e949880882e7042c8bc4163827e2a9a0afc0331c5d056e42c879b22d505661168058828b194c2ff822304d1050e3f187ed0e821d2c3b286fa8283328c3b98dbc81db03b465140b7840202dc40340f1806203c2092c56f0f51006633c913f1baa030c2448bc10cfe1564341867b1b560d140ff88510c8a0b7c00c8d330dae101c6d885a50bb504661d29380819b17bc2bf40b58b9e0be2038c4710501018642b836880b30014024865f169e19b2027c5c51311012602780490fbe016432d85671c1603dc1cd80610c0a1eac5b0850b08aa492c8b785df0046030c3578aef084e1c7416b8743019a34948f8405980e201242b387df01ee181422a804f0cb6008c1fc8ead00b20dd41c4828f014e0ada039c31b0e4901c602485670fbe03dc30284552496013c32d867b05820c4c655841d0d5e016414b927902b5018633c92ed097e15b2024c073016a0c6c3028049009e050403887b70f560182038c073016a0c6c302804f0f6e01240a087ab00e219943518725074e0e542858119099204940b98cfe82330e9c1ca850b09f636742018118824b13243c441198f6613b205ac049111601c400280b50ee9012603987430cca01c4027800500e61a8c08c831b0e4a049433787e30f160122092c7bd224d012630293090092198409283851fe9049609282af234217e45b24119946a4c243328187169228f2038c04f00e6050c3ef831b258a046430280710f6e018607b86490c8e01842ab813916620512030c0ad027e0182038c31b258a07d41d3860d00e2485c0ac924b2742155c202870a82b30e9c1ca831b258a142c3028403081a1edc2474119862a07d4095815901ee155c09f811882b3181416083a709f6155c3db83dc82570c54160817702724374095414380e600140fa845f0b02296208cc31505fa06d40bb80ad0aad01ce039888b033601ca080c4bd032101ce08080730cca013c3ef865f000a008c33687bd024a0124351860502864c1c320859280e7013c33287df0046181400281190282449c09280490286164c32386490ad6090c039814586660b8a0a1c0050cc219ac3f188350f161d046048605070a0e9c80e8389026609143e4814b12cd05063ef8023000a1b4418f91270092198433587e121aa050208cc605049a0f7a080c0052612049460480490f2619842fc91a112cd02d632f815e809f013c05a83190202159c3e085cf069e11549258119004e46e43d492eb072a196c28581df09f5048e12082e28233173c0fd83be821b191c2a584e0820302d402781010c0a0b9432d87eb028a0562080c0b5009e07cc17283190cb61fac0a2808302b20acc80d40b5809e04041d1810d065604643ef8605055a03dc2b580b48233013c08083a3021a0cac002811923990406086804f02020d241a2812282030434195810102860466302831702320a3a0a2c6470c820bea080c2e5021a0cac02781010287050c0a2865f000a057e380866c828b043419580050eea181418b828f04ba15ac07b82e5021a0cac02780050eea04063028317052e0a3c08087d7100502d652980b522610436027814508aa1a3c34385cf0ace492c1728361021a092a0acc5930822163a0a2c2e505c245f41214143809e222c05b804e82834a44024410d821a0aca09ec5610e4d046607b856b04b902de17282010245013e332804f016e046430282ad1fea4e1c3f54119809e02dc63e87ea816f013c33280b70c0a0ab47fa8d25270e057c16d8118823f17bc9304119897a) (q (ReplayFast.packedGroup 6 0x2ebc0ed886d1389010602080b51685013694a850d009200446ce802326e2492c3028385074e0e8c27d855b0ace281c026809900b60e2429d80819e5a28244ef87390776179202dc0991e5a091450489df02961f2c3c0844f08a2107c39c849919b627f2026c6050046492c024855b1e5a0a5412289eb0caa3c0c5044041a52a01042868049009a004604a809100221814327401190a2024404a92c3002221e2026c0410a1a012494a804d080a0e8c276851d0fa22d3479686bd140d013602085910ad615a4323804d0102020c0aa84e920060714073404d808201342ca858f080a4e82026c0810082143402492950c0a013402d85910786191c2b49003225210d420481c080b74a54020850d0092016c29f8a07080a1834318405b8082020402d840f04020104040805b080a103c28686870106012494a8317042e0b74276847915e606fc4fe907b0932277a02dc5910f820ada020c0a300a203dc202858b0082025497280230dc20b94150404181ee0e541d1839f00b6028c29f9295076604f41eb8083081e1014020821d04a1010695a804102ae0a7a020c0a30082055414f4041940e0104603912f09d9010602089df03ee110c77485991d6904f6051853f0c1903de07b8051014600ac04a92e500461814370915505ca426a07bc05b014614fc02892950aae1134104888b027a01441158211169a102405184ed05c6147418f817301ee281a0b9c663146a2efa09ec65b252a0144051853f0106016c2268557041216344458415079a0f2c343868100a200d40b98551169a083c108868f146a084c262825101ce403410e813d0fe643547258e350a3e1b7c5b7421d946a0872128cb4d146a281c0028e00843b198420d405b843a016a020cfed218642cc79580411ded0876202912883ef409c2cc90aa838310fc4ef405b899200c401480a300a207041e6850b09d20b8c0eb805a838300bc0e041d381e6305a0e2c0dd03aa0a2401a41af8ed61b920c6c4fd230505e61ec847111c61bc43bb8c6c81f303e4456416f84ce169a0a4c43d076104e69498cd4823b194c8f241119896312434840e18abe02c48de849101c10306128816f0181041e0d982451fbd03de0028810815f02bc1d6846881a7180c32c8679101e159c1278e4281670c841b340ab8ac21e52034c64100e61814034817f249616341cf80ab244e11746d487150e46186c36b40ab8d0602ac9c591ee815719e45c99183090e0522034c67b01a601a4113825c80d319ec0698df100e636d462a86830cf2191432086430c0a123c1cf83990d5e1b6c034829727523cf40a440698cf637c43848069012a19e421e80b30156117413a80c30e3a1c8c38a846f01fa0a6c0a4845b08f21c6439a836f035e071460040d38c823834341867900e618140698295245a10840598ce501864ea418f811d1aad034e302858901ee181408380ab01a604442c4846325d2330c05181488223162423191810cf20cf2083c6050b1219e407281070062460c0698462820f18142c48e4f0766041c08886410c861ad41c183bd24aa35ea088c58908c60de48bf41078b12181407bc46b01a749543a4814880e7196c18d80b101a6041c90185b5024203dc3f890f100e60a045b98b5901ca1cec12e832681ef041c901831b0b6a048406980f7085e4ca41148227193e149207bc67f020e480c18d85b50242024c058865b01ee0ecc1cc872f19da4d441828fef248503de0839203063616d4090809301a60bac09c84610aae03dc1cc803504a6044209cc2eb0636041c2da867f01a6196c0bd87b127cd044693d9184820f034c058831b0c0a041c9c68369073204440d985bf076605dc7f89279265104463028107271a0e641b481390221041e0fa92d501a606340fb818d03ea4b546ce82d3031a02c418d8605027206cc0bb81791d5a06041cf810703ea4b5406980b1063618140a981b30b7e0ecc0e98177193e087499441f78b7e074e058831b0b120ecc6b48180831b07d406980b10636196c018817f073215a43978ced01ee11ec3a481d30d9a063435141d38cf629e40a98426831b034c2e98ec30b8616fa088c0d3076616fa069c1f3031a12d418d85b501a616249c68ced08f618140e982e90ba6388434f811106bd074e058818d096a480c18d85b502420ecc3978229044e034c2c48ced0b06196c0e986ef056a270a0e9cced063616d49018121271a11ec2ed81112652074c1488e49060a17220e9c67b1fde461a088c5430222074c3508282831b034c25a865b01620c6c302842f03e6480c2da812103ee155c2c9839f0732241c01a809d0876094c10d85db031a46143af8fef08cd034e06984b5812e035406f92f9018233b41cf84b481a707cc06944c384a6035a220c4250d29056e32b85f902d22f3c33e923503b6056a022c045025a216439f8741246a1d742208c5a808b02c418d92030366076c02244a78caa40ba0adc74702b5064630384a70322149225fc6571e0618cc8b044b98bea1ba2247c65b0b261a04326447788fe1862139c66104e6407a226c5572679092e1258a16883b075c26741138cb6044a1fcc67d214219b21efc2c107bb0b9c16e40e38cb619ec07182c11955040e2f781028247192c09143bf8eca1d1c3a886fa876708a41138034874b0a6c39b438f87b21b3c3b4921d06d608541c785970fcd) (ReplayFast.packedGroup 6 0x2346b6419b8e8602fc18d808b0112093c0f681ab1b3e3a3c0cd826c83571d0c12781ab03db022c04688dd1356278c2fc82f50caa30ea0cec8971092220205fc0bf0162022c047808d0426023c0f688d72662237a05fc1ff017e094405680b10116023c10b824f04ba09ec7d28f9906661dbc072819c84f7022c047808d0932227417a874f0f8617a446f425d8162097424c826d8642227212ec08b011e3e946618faa84a32ccc965424f8116023445d88970bf208c651f8880842f021c29d83810036132c88f40bf83fe02b405888dd0bf2085c11880bf07020c3c88f4231918e022c047808d0461085e46380870116023c63f85190a2e1334265851d0036258c4d541ff8116023c04681ff02f6085c4638231920626ac2f492dd05e9085e0bd80b10355061604588dd1206061447741ff8116023c04681ff0427240c47785e90f961e8c6a190ea83ff02c40ca81ed83da019c47941ed8116023c87487a10efe44f20efd10b0cb21524277835301ca0d020e9c9c3087106ae0ca819b8116023c044808d1f3a1df491a8067115e0bd446741958116023c04688bb11be17a499887cd11ae1d440bd82f5113904667f781d8822b31545ac867b04ba3154047808d1a0e1ffc0d58d0c820f022404681510bf6438a080c74f0d260542078c26d1f1503466da8c5481871d344244091a2ba00b203cd1db0e9d019e0478089011a3e7488085e8805b224432b808f011a35b448640298cca0102011d2ab052d006e01a82c924bd006600d80690052008c9c09231091200b40cd83d100ce1a0433f867900322d545e091a903c2075c3d3863680cf4e041e884bd0cba084c7ba8cfd0af20402016d231270212243a1801b00d200a425e865d073a2dc41e5879f0cfe19e400c8b5509be2f041e491f0803701a407884bd1946019c5b891b701e21d0c00d80592702328c1b884bd00ce2dc488d865d005201a4016828b140e10142008403070a2dec0118ff90dae04646de917b05ca054c06882e30d0e0c7c2ac81070eda1e645e74067803601a4615827b04f9006e9c08029097a0e743038ca309be077c1d583970036055403382de805b00ac048802d09fe193200dc0230d9601a401484bd09d613a41b8851d09122cd41da801b0cfe19e45aa80791782075c3d3401b897a197400d859a80d300a40348dbd11160932034c88b00d219e433f867b0c0a008c25e911b09ba485c061819b09d60f4c27480191782075c0f091f10a0a0f22078d15d005212f432e8a3303120b9c16f867f22f609f2068c5710f3e00740f6402999460b0c011802904fa035405b935480532b7c16182c50052065401a402981ba4bb440e401b806200a4017884101a245141aa80f1003600a4017824f00d22daa068c4c9058a006c014802f09d2400c89484010806034408a85fd05c633f468881530b16161c12888e922122f0208ac0d12252101408a865b0b0e2ab410b8426822b00bc00d823101a344a42019295080a00a4017801b01a207fc140815300220f5c08a91b71e823ed46ff81bb03a507fe017802900622104264801b04420a0c0aa82e72252119407880d1080600446328347236e36841a540f1a2521324162803100360d5407892d9072607fc487428384420a0616285fd0062006c0178029108244a4232848921b22d1c1e78392849f196c12785b084eb458415d89b284df0094013426998523cb4039920683ff07fc5c942598cfa1e143a3896084a3163432d8aad0d5600d210ec0050cd5085e33c82d720a9084634382f9176d03e60de80f882bb0b9c0ae418985ce0622104c56f0bc501be9bb806e83ff0de424191a91285071672787ae8383131c1be415b85aa19c20a8c5fb1afd011610489b5008a0c7c0e082e705ba0b040ff4045838a26940e0915d136a05444c9865714661a240ad9263138e01144bf41c5842207048ae815105ce34b433b81c503b605843538287073507164c98657136a07145e74151838228cc0e0899302a2196442382038cfe0a120a8c9c9038208244da89170422272c0ee813311da269416082e706ba0b7416f867702a2080c18f839b0b4a0d5a108ca0f038108268ae81c0840317e40fbc65107f107162f789d08383274c00289d30f3a1b74328854513a106fe18a8be304b246aa0d6c03d051a0e920c9c0050f3905f62b083c082e7195c2fd87fa82d7174c94a40a5814a267a0a5c133094d04f616082e2822715a42c94107965e065c59540f7808e3332070c60701c102e6039878e816f0b9405b40b5895245e204ac31f26c1020e2f7886881030c6c0588107085d016e2b38238809b08a40894041809a01045419126809b0014020c98f013e27fc020816b13363fe433e8269260627143b287330e8e09144d9926310da09bc16882c1063e064c18383151245010650189ff02d615f44d040118a1a012494a8f2d14120104503888b13d6004439c8c810f864742008c50d00924a54008888b13d619542c8856b0c92191c5048041140e1584026898f1e5a45240b2805b0e261c9c4d9405b8092026c4918dd71341004694a850d00920104503804d131e277c0088385074e0e8c1ca89eb0caa016c05c892302fa107c66d85c113f9016e4ef8385141215844c789f501021ce425d82ed0a5a026404d8c810a3a05943e387cd0f961e343b2878109b21f3c09689fd035a))))) (q (q (q (ReplayFast.packedGroup 6 0x327c36c884d0c7a2dc432c865b0082097c32e80450bba071c6c78c2517ea0fc46b181490b4d050632d86590bae196432d91b70c1a368209bc0df10a2183c6d0412586422f3a040c67b0102009a090c2a71ca1046644283bf101904563ac8044820f0ddc1c340f9803e46446fb817f1bb1030e0de829d01f21c3c061410187d20112078c227024903b6278857a81a700140fb400180024f02068c00121b5033e00091e2818f000411740c380021ac200ac001002902fe30d8d3a81770ab416d84de81232e6c9a78b1e811f2dfc4b7813304ad02365cc8971208a2e0a045c4d5130902260998e44810f176433b4081862a3e2a03cc5fb03ba2a12033c3e1008900b61ed8044804b008c197400f86c60122004c12d010100060078001011e02346fa4001801e17dc000800903261f8c63788e70f72022c046874b05ea22bc1608005022a0502007c00100120cd4007890503261f8c395802d017e21d4012801911cd00b6000800f11be466c0c940098002002410e865f00010096047808b0a46350c479874b0dfe02244cf80251ae602e44174009805a0022012c025133d00b6007802d001e267a016c7e306b21d2c012c849115d003e000808f011a35540c94009811e02340614001800202444214001800220e4004802d011202340a887310e0a35340128a0f133100260078817001e024440f86570002041c40a400180ce0024045808f00f20004477808713c602ec37e9159018d02ee0338001001201e404389e3011623bc04780bb018f141c6d7918c8177019c0008079011602240048199025a266432b808713c61e848ac87c3017623ec6ad8902817701bc0b488dc810f23bc045808f0112350c3d287071ae62662000c0090116023c04680870f961e8c05d8001018e17bc6a840c78012023c0468df511e100060048079005a1a7404387cb0f4602ec3c087cd0ea21c1c3e1800f01a20244045808d018e230c17a8001114a235c189834e818f002404387cb0f4602ec3d6808b011e142431485ef0fe5021e004808f011a021c2f480bb8116023c4798d430a0e16f44734087811e02348ac80870bd2047448240878f4a1d44016869d0cb20244045808d0c0a365446782f51b1a22ba03cc00f011e023403c87a10f8617a441740798012003c416808b011e350c00c882a80cf003c03c882f001e0024033882c80f30024045808f00f2353437e870722b243a444486570cfa17bc47940798012024446188cf00cf023c998400d8ca60d42004c009001e023c046800d00ce20bc03c808680cf022c047808d00ce353438186fd0f8648d42f482f5115d019e048808b011a225c46785ef0461003600480670019021e00780910116023440d82f5103d019e047808d0bd21f343a8806701220672033c08f011a17a43e68751005a022c17a8a0f135500364b28902801300b400780d10626021c0638067001203c44814009801e023c04685e90f9a1f2c3e187070f0202ec40980018bde003400480010116023c044808d089e47447aa91bb1bea066424b8391035e04da05dc02d141e2372033c0cf0bde019c05d8826819f20bc46f8d4d1a7244f205dc08f011a353438187070f8602ea063c0870122233c45d809100ce259446340878122023c04680870187233c2f785e90f8646ec44040878626030c33188550c561894016800f01a2181c7c5808f011a395404340c39b921474016800f01a20c4c3038f8b001e023c04680c30f8a17a2061c82f1206353490086fc810f00b40078087105e240c6a680d30e0e0d4448240258cae041a007c85f0122283c00780271086009441f82e70116023c7c8928b06424172012c00f0116210c012886710c6429c06181db025a0572012c00f004a0954063875d054e0ce418f89090436096a063c089011a1cac0a84025804a0ad4045808d05ce3e0a05fc089011a054446740bb8bd6189c33e4025817600940f681a3033e057205dc025001e196411a81190a221112012c00f06ea003c0458089011a2c647c48b331f0a3e1c29c88c7135621cc08082f4801f023c0908089017e3bbc0768025017e048419d80cf011e02249458ed109da023c0448e830c2a02ec063808f0112165c2d6800f1d5d03b60768025017e048419d808f0112023475d80e503b1048601280ed0242121c0c081948243033c01280ed017e061458c819b265249ec090419b811a022458c8c0f03bd04868c28031024249e49018432832b02fc0d54185804a03b479e8181823202fc04580891d2d033e07680bf019e03940ea81d1067616e421b40cf81da02fc17d85350112023c2468eee804b03b405f8185032a033c17d8024819f05d40f385b8804b02fc0c2831b004a16e40d9808b0112054c7464025817e009418181ec804b00940bb80bf01da061418d86590fea033c0c0938d0a4a073402e82108303065422989c303010656067808f0112119c92a8eee830b02fc044808f03a60cec0ba80ed0336147429a818508fe065424c8eea8337074c0478089017e066c777848b09d9074e076844b03a507b6044808d05ce3ae20d5c089011a3b020cdc089011e184477740ed817e0c6c043808b01120234076817b078e0cec0d88e8b04a6066c29d81f1027e10c4895419b863605ec0d8842d03e103b63a1819b00e603b40cd80730356022c0468905115e10ac4cf41ab811e) (ReplayFast.packedGroup 6 0x16dc2cb80390076186c6c985ad1ad60fac02284170086013e02f93c28087052464c865b0d1a19643458cc9007a344c6be9315183e0a5c133804f13fd00ee01c861b17d100e60358039008616dc20c83cf00b900e601c91771b0201ac01c8bed0292349c0a98ccd007a10046b7804311ee165c02e403980d610040a4807700f6026c01c80a101e6067c646403982a600e402185b700d61004952807b00ee0f5c428803b007a42f407486c50e1e4ebc0c58105034e327403a90c51a8e11dc6b8403b81ea062c082806508020f5c4288cc108ea03a401d8c31034e32245f580c30d8a32ec3878477218a333a01cc09b00f601dc0a9804300d6100407580a101923304605803901d1032634581490d1a0a5c32d865d0c720f5c32c803d217a1b043ed80e91832099c064818b276a01641258c3e81d3196c32c819b11ed02860a980430292196c32c8d1b196e00f40cd8d12813701ec03b8153008601ac20083d7029210f424f845d01d6026c68d8225196d026e075809b1982302c01c80e8813700f485e86c10fb620dc60c88f70b2e1854613407b80ee01ac1eb8153029201ec21e845308ba331468f8187183901ee03b8153008601ac20083d710a216dc0a4807b020a4a9498a818b198a347c01e90bd0d8a1c3c6c384810966039c29b84a3036e3414650407b80ee054c03583d700f6054c02c868b02921a3414b865b0cb2026c4ff8c0a8137054c02c8659013501ee0758149031601ec6628d1f183a32f494980c880f7196c346865d06e606ac22b80a080ef054c32d868d0cba01dc5f28373262a114c0d5845700f602860f28541036901de03b804302922f4c0358401037a21442db8685014204149528a510966039c0c5825f0a6e128c5e2855503c6075c5ed40a180ee01ac2008be102a62f240a48bd307ae010c32d8659177201ec0c580c90d9e48740cd91a280f72f240a48bd31772099c345868d052e196c32e86390cb24ed402c824b177901de035840117c206f40a98bc902922f4c1eb843d08ba2ee441b86cf243a468c3058bf880d706bc021405da546010e31e804308fa068a021c16f02a6196c32c80431b32333420380ef0bad010e0cc816f07ae010c0a9805d026e06b420680fb00ee0284087806b0d7e01ea035c14923d647d40c0816700d506066588db3196902861eb80a10d7e47ac8fa81d307ae05240c0806b9a36336468c836b00d506061eb8167967a06545f38cde80ef054c0b780430332017409b81ad081a03ec1eb807705ae043c05086bf23d634dc5f38d348143052405090bd1919043e08784f880ef10341eb81490d1a1a2c14780770d7e059c1eb80a10292196c32c868b217a32340e784b1030227fa03bc1490d1a1a2c147840d07ae47ac0e980771a022f9c68141d387ae33045f38cbe80ef47ac1eb814900ee346c5f38d1880ef0f5c32d865901ea0a6413080770d8e1cf41558335008106b61eb81491a56334420c8d7501ea00f403b86bf23d6468c8bb8d84826f01740cc816f07ae054c0a48407080234ac66880fb01ea01dc35f91f5167a33cc4518da080bb05bc1eb815300ba06642038cd1029234ac2cb8043026e06b20acccd1029234ac32d868d0cb21a2c14b8c2513fe056421e8836835b074c0d68cf283a712ac16b816080bb06640b783d702a6052434686850d16074c6958cd1083235d407a803d008e03a40888d8500ba06aa0e9c59712bd06f631e81a388fe139a0ccc6590cb62fd42eb92ad02df054c32d86590bba2fd46688d99033205ba0cac1491a362cf46714167829242f465b404380864ab40ca407b87ae01ea077c3d70b2e05246cc8bed1a4e35bc206803d01ea357c03b836b0d7e47ac8fa8d9b0b4633bc035c20726b5010e0d181530cb6196402281d3008617746cc4043808a052432d865d02de2f4c5ed8be1053a01ac1ed8bdf0762114c22e843d17ca2ee423a804301de099c0b381bd03962f143b88bf082df01140a4865b0cba0fd41f48d591a360ec422e843d02de30620e9cbc919820fa466641a3832a068c32d8659095d068e5fa8d99079e066634686850d1601140cc81a300ba07460238110833f052407a80eb078a011c61c4187830e20da075c14901ea03ac60841958cb6196430685d71b4103ee07d8bdf00962f220a9c19f02a6196c32c91b702a606541e785b7083107162cc8a068337165c8db4153832a066c34686850d1607142038bf503a204440a48d2b18d2196c6908cf302a61fbc65641d1832a071420393b0838b06540e28418839b015c11641c58cb2196c2eb92ad032b314c02281af17ea06640ca41af8cb619640e341ab8cb619741b984530771066e0cd819f1a69068e32d865d08022f720cfc05f0292196c346865d0d1608b40af8d1107721174011419b8442052432d8659045a34545eb803f033635042ee85d7080e0f5c2cb8d37217a1afc8f58be6833b0a6c11f90bc8337052468a825f0cb6196432e8d0b13361b0430b87db000a280c4f5838d059e277c3ec8923016230520ccc3ff07ea358a0cacd5f07ee366207dc03f007a32fa000cc631952362c6778d4f1ade311c07d82a308e200020c0c1c500b105260c081490c7e0b7c1a282e2830305040c085a5030b18f4275418182920b940a0865b0cb218f46a08b71038d05fe32d863b0cb216dc98f81c682a34ab40a041498282)) (q (ReplayFast.packedGroup 6 0x46fc9ca4047807a195c02385fb0f6a1f4c94a89bb0b6e2392023cb1f00f22e6a021c5f3173900fe01f86e91812064c3f186510be60064046403f83261f8c32893650f6900f68ae88d513ea064c36e803d007e02dc3c38a42807f45744fa803d03261f8c3a08019016e26644b689e31faa0d644d5403d86b200f429b915d13ea197c002803f008a13dc24d8083228e1474918808c807f45744fa81930fc6001446a86e90be606a42fd85f9007e2b9c52280190576023a01fc03f00d228e201fd15d011a27d201ed15d13ea197c002862c807704b4099806f170900e62fd85f9145d008e19489ee802704342b4856b075e06fa001c0e101ad00060a8865b0cb2314c0e3803b00260554000868d0d0a1a2c0e840019b3618f427480130d161a34000865b045a01446888149004603fc7ba80a30c7e11e417140018086011c01f803d008623ac09680030072004c0a4865b0d1a19643458ccd1b32104c20584111b1635bc6af89ff052e03fc0ab8ca918c606ec08b81791b2e11e400085a30d8500fe01e8039002619642db805300ae013c16b815705ca00fc4e24057808e010a029c0430006004c20480470292349c30d8d8a809f33bc6cc863b0cb235bc2d981c48087000c009863d0d52000c01e80390026196c34686850cb21a2c31e815518620444501857718c230f2001c01302921a3434580430752000a021c1350025000e0098da9002600e40aa8043007a1a340da804f000603dc01e865b0cb227fa001c149186230e41338002809f0114009865b0cb2197431e8a551482092c1c58c3d00a62f7427540438072055c009403f8292353c6938337195100f601e803f0a3a011c119403d8072004c32d868d0d0a1964345803d008a05542e585dd022100f60028039007a004c34686850d1618f43548110807f18f4274403d82aa004a01cc0391b9a350432d8659255a46da01cc03d002600fc6a080431a76013c69b80391a7d013e69d8045009e0f6469a404f8026196c32e868b00a60ec41db83731b52119a021c10b0e4100fe022803f1a6e0f9c69f403f808a00fc69a83f31a7d00fe009865b0cba4b8a01ec0130cb6197401e8d3b007e011402183ef07c634d49718d3680872a4401fc013007e35042058184807f052468a80bf007b004c01d84131a82214498084588077196c32c85dd0cb2196c0364039802602f42058d35006f0fb40224013807600e40a4865b0cb205042cb803700262f4c67c8cd9193236cc8fa86bf00fa0f5c41485dd1a55004e32c80370282165c01d80390292196c346868b002608b402b8205007e326401e8ceb23f647d435f807d07ae20a42ee8d8e807b052464c8043008a186c34581490d1a196c1168057040a0074149815f19fa165c03e86bf23ea47ec01e40438cb619641eb85dd09b500fe01b868b02921a3432d8013045a015c10282930cb205042cb803b00722fa45e6861b23f62fd45fc871f0bba16843bb83d7009d00f61eb8cf30b2e00f466f930b0d7e47ac10a83cf19c500f632d865d00c64c549dc8ce319ce02c493281470eee30cc3648afa806f00f49508039041e344402f80370cb608b412f81410076196401f804317d22ee45ef861b19aa111c5fa8bf9071e16845f040438d1611ac2cb865b0cba010c6758d5d08da0f5c0ce40438b2e186c0218d6319be359403885a11ab1010e2cb930b0d7e1b048f587db042a33546128c270b42306201fc1491a462f4c6088d1902724c2a01ec14100760524009803d02fe34aa01ec149002632dc01d8cd9040e2f4c01e80391932348c32c81410b2e196c2ee83d7197a1afc8fa823b2632168467d8d1a8027196401d81410b2e00e40a4865b0d1a1a2c01f804317d22f3430d8b3d17ea2fe438f85dd002616843bb83d7052e013e5f091a3042a4f12021c1410cb200ec01f85970072052432d868d0d1632640218ceb0c3633cc67a85dd002616841eb829719c632f435f91eb24ca0854673931519bd010e0a08659007e00f42cb80390cb62cf438b91f50fb61afc85e83d7105201942ee8d8f02b24c2c9ce8d62807f165c01d8039179232c466480710c36330466885a119a5004e0a085970cb619642ee83d7002600ec01c8149007e2f4c65b8cd9193208f201fc5b70b2e00fc5e48cb119a601c42d08cc0807f03f432d865913fe321c432829d08e6072c0638bcd007a0342009c03b007205245f48ceb1a46332464c8013167900ee0a4865b0d1a196434582370076175c8db92b9007e010c668828f13fe262c13989888087052432d868d0d1608340e6403f8cb6097c11681491a5633441308d0e807700ec021803b009e00fc01c805c80cb00e432d865907ae1774268405d8cb608b42cb805d0b46363c6ba8b1319a1017632d822d0b2e364c669803d19f635e2027c03b0b4a16b46d0403f807600fc021cbf50b462fe201fc03b007e35d42d18d78807f010c01d859700720524346868b007e168c6c784d1008a105c027829719a24c5401e90bd00ba361201fc0430b2e00e432d863b0cb216bc2ee83d700ca364c6b2803f042a1ddc36490bc80cb0524346868b009e0a5c98a8065199235f401e82f3217901966698d87007a42f402ec24924c9010e0a4803b1a56168c697403b829200ec5e980391a460ff402285b70b2e34bc2d68d1b082e0ff40a4804f196e0d3423893368077) (q (ReplayFast.packedGroup 6 0x32057c603015d03368ae818881934b2c29a405b8926016a063c5610cc605f421284bb0f8e223472c91248187048419086250c5e0bc205fd06b17f902ee2e38044814b02943c24005800a280a05cc005063902de0028274816b001450340a5800a27fa051c005065902860028b7a813f001404f409d800a05b204dc005185102460028892811f00145ae408d800a2a52045c005161502260028b6e81070014491407d800a27f203dc005116501e6002894c80ef00144d94075800a277a038c005131d01b600289a080c300144e2405d800a27aa004c6b30fe6454c91a800880b3001406b92bb1405011e002826880870014504403d86064a2a01cc7bb001900966d48757004900d628f89e2805f00bc1594005806a00f4002879d0fd21ae43ea80390c0227a41ce89dc807300d401c8005007a011427b849b010600644f4403d806a13cc82486dd0ca200f481586b2807b00d427990490fc600f482280a4807b12e401c8073006a13cc82487e30ca200f201cc2650dd100d625c803523f2010a01ac03503261f8c3288039007b17cc490403980720164110803d2056034a01cc03903261f8c32885f313d100e601e80710972180c0c987e30f161d0400281330f260b4480e84f504420e140228965022600e43fe403d83261f8c60485ba806b064c36e83290cca194401a8047008200f48cc89da807b064c3f090d50fd21ae400283290cbe28042fa86970c3a00f40814047865200d4038800506321a840fd80cd140100d603885f1006a01cc021d02b0dd100d63ef807100ea0c5405c8035094a0d0c70284a50ffa0e7c160867b00a600e4610822b26a64dcc93985528073180c01c8592806b01c403a80b905820c54010867b0c0601dc2b3890f008e010c02e81f502c6117c01a824102460cc48a780b500c2162410f405d858219ec487856725760c5401086030cca4e8c02e820f041201b42728a1480ef47e403a80b90582008430186650bb603e403b84610c2612740df407781720c543018b6b00ee11842ab4077858219ec02e820f060e0c7c1a440758ca2064c36e86b30bf6229c1a4407183261f8c32885f313f501be28b800c80db0b04902900d09421a8a035c513001901a60fa85b8804702c4014867b004609bc0c840238c0e008a004c77b10b2088400440018002041a032c0010405017e000920e80bb000411c405b80021be202bc0010381014e000935080a30004896404f80020272024c0010fe9011e0008aac80870004135403f800229f201dc0011b19008e0009136802f0004348400f80021932006c01722ba26ec4cb8017237e005c5078023001e00ec2fb800d054a0a9c2be822113c227b44c280ed05d601144eb92950ba200fa006c017004606a4173875d067e0ce40ed831f001a1d1c0ae812d059a0ae416e403f834227c2011c017141e008c4f7803f13da010c0078073095a1cb400b82e7002e011c2e69338808f19dc00b403f866a290c00b800f05ce1d0c33b808b0562188c8204023804600fa021c16b002d00fe01f9295002d00fe12f85b7007e010c19089a88087009c007403f8bf60a9c1384023941e005e4f980010bde010c01189f5001e01cc0248229044e005c18d86050dce064c3f090d50fc620d432f8697063e00fc33d82c126d214f454e89f08047008c4fa4043802e022c4fa810313e500fe4fa81930fc61d040078073009208844cb877b1351005e4fa832913de27d4002879d0dba005c32893650d65005e4fa800f00e618140248221000a005c47c804313ae00fc4f6401793ea00143ce87e121aa1fa435c865f001e267c54587d5023e1a5c00b89988087000418c86a103f6027406692d0807f27d4002879d0fd21ae43ea403d854a0c7c248857480771d0c0074029862a07a47b0400f801e27d4507803a801f19440c987e3001e0ca4021400f83261f8c328800f0be625c2007c0290326003c3f186510be62e0a007c005132e00ec81c808909ea08840228059001e1ff43238569224100e63239120805300e400c803d0ae600a201cc039154647e432f8039000a19ac36e865123322a2a01cc0230072130401c80590442089c01f8005040100fe46c80ba807347e402c8221000a00e40fb403b807a26ec4cb89ed007e246c02781dd0cae01e4023805100760492028c65700f22bac50d904500322b7201dc5f90bde0c840a188ed00a2014c0a78a4900762d9a029c005174901460c98b9e808f077402385ed0bde17e457482bb0642046447686b7025a04cc110805122362dfa028d14d170205345b140478cae0774023404f83ba195c2fb8047824a26a201fc91b007a00fc02389970cae013c58f8a1f00a20c7c58e8657007a17bc400862f26f200644dc4051858200f417b8057163a091458d85ef11fd013e4f689970cae00fc023803d05820774027805100a60c7c192832326be0bdc0b2824500ae23d45d285ef0be63c0c9928091100a18ac2b18565026204bc1548521019d015e00082c105ee094c9af8605268e0c4c33d813d05ba056c8a6890f101e04a42bc4053800218149a381dd058219ec0dc90370bde2e945d080f10b9a016a028ca4907be0c7c9b29036809f26140ee8657058227bc2fb811d179e1eb418f82f7048a2a041ee8ba4808f00f40238aa9133229cc0ee807910da194c32a876115462a5c35c81a5008a) (ReplayFast.packedGroup 6 0x2601080768007018403686570022005c001800b062a0024021401780da00441538365064201da004c2c10cfa1ed43fc82c713aa1d9401888050f8616dc248886d04424da40ed818f0169001e5a680070022005c004806c802f010c0038061018601c2003c0770052001a009c06d000a0004041804300ba004432b87b5100a1fcc3d682c106264de43198012802317bc021400d86b20044013800d002e006400180070caa010c3018315008e1fcc3d6808d097619549be8165084a11048c985e88033001402e40178022000c00386030086008400280171372023c15382c10045005e0088003000e008432b8027001a010c3018687008e1fec3fc87a30d7207d40e18555092214740f792590115003606780e101ae0032008c06d0cae010c2f987d306b201c42fd80050082027c310861f0b6e02e40b987910bf600148b082470c6a088402e80830daa13640088036802718bc05f400f8a3a01ba002c005001e004c2e692b280274a54007d11b027612f49c092310912003c0c184dc801f004c002824d097a003c15c812d23f2006400b810909b9005e3b191610121004e4458005800a328c0668a3327024a542018064800b328c1c28043000a042c0028ca30bc202d42ae838500320e7404e80a4800f00842fd801300ba19541608315000e0c2418f80010622018404f90f2800f05d40b2801300ba19540038001002e000c18a867b00360d3c1ac86a3008e031478c851d083e02bc250879726a6154a00dc165000219ec013804f0086001c009805d09761954010831526fa022c00d808c8027000c000801722de19240094031854e1d943998034800700040138003005200c201aca892195000e33d804f000500c600080310c12001a018c031011a00840008005015200c42ff8223048e041409684d32236023a018c043084a401400240298d0e000402c40238bf20c541b2831f06120c1c0b280d7048a1de2010c00100e1006e1608655054e498c18f8307048a0514002801b016a02ac021401b854e159c1b0400781ae001a00bc67b0042013c01340078cf6001c04b80d501ba037c0108117009e151a003c001062a001c3238649007d001e00380cf01e5001e005801b0cf6013c18a80170002001c00688fd0a9a06c40718315107a453c26740078016006c00083150c96034c89d9141235610d4261914f094600140d880070b25006e077802880170004013400380820006021800b00360c0400185f1007a035c0ba867b0042008c2f8860701624ca40008797255e0632011c01b063e002c06b844100e9006e16082f7048a00d4002837b0085002e0018035000a0c54005830b0612091403682b90086026c2af85e70f8e454c0fa8fbf05f9002e01a800b0a3a0c7c002804305820c34122883a801700640018069000607d418a81b105fa04b40058099006a0284011800505820c3402182450abe179c3e387cb0f1a1e046df8667011d002e001800b0be2008401a80a308b2154a005c0030be2008418a80e503d60154005812b0035002e18a800300aa16e401185f1004219ec01a80330062006402d876701460ec400585d501ee10a2011c0230053033c0064023800617c40108315005206c401c81f9004500e618a83090c96128c077800c8053000c2f88021015a029c01480ef01da039a014c039001a034c00d4023800603bc20e802280070c5400180d70076181c05880490d460d6c0f080288077000c06b804d0006035c18a80210d4600ec029830b061209fc32581b101e6003424281f080a7000c06b83150cf6008c129827f05fe06c40d981cf00a6045c07980c901a60344039405380a62f1c21a803900e704fc895402381ae3212001c00300e6000c01a80050086008c22480888047010c01a8005062a147c63c8245012a20ea001c07d006a001400180230ca6475a011c00302ca030402140038e8605dc0b28093006a001418a80c700921a8c021832b004602ec00140c78582147c04792770f421e8c3e1880b00862a0490c869a818310948748b3b21d5013610580cf009a0032014c0b10052035c2dc820b0182039c078811680e701242dc81f30d4500d60638035008601cc023831500da181403a84250cae1acc3f991530f5a17948738633048a0b2c110826281c70c5489d830b03ae484a063c03500420c5433d80d702324c1c35180ed01de15340d880a701cd00d62f8803501ae0464105804d81d203ac2a340358e8601cc06382af0be2031c01a80b5062a19ec902831105824d2c0bb804d062a4d2c03980430c0a0bbc07180ad02220a5a063c035016a181422a931d044e0c54195934b0a1d00d62f8806d0cae010c039804700ea109406380352209041e08390708233035c18a81170072003404b864706fe181400d83b303ca164a088c277054a09142f781110c3e1f4c883806c822f035c03741118bde16dc9d18005150201d403e8835093212da087c16500dd02e605c8082821b3b3481f82671ffd042e05d8196820f41dc2808f92820b194c12c406b819e01aa022c3e50089040e1f8804481ff0fd402240fd87f6011207dc3ff008903e6278804481ef13f421b40f589fa4612006c515001903ce28c800c81e310b400640ef8a520032076c52b001903ae298800c81d314cc00640e18a4e003206bc17b0019034e265800c81a3133400640cf898a)))) (q (q (ReplayFast.packedGroup 4 0x4d2433a86870d1200346d4800f0846000400380032692003433a86870d12003c7ff8da91b6219dc83a82b100fe043407c80050391003e012822c801b000433b90751c4e040483380ff20c602f483d4003a0ea34f400780052396003471380ff01f6418c83c8c1300c60394244806b020e004426481270005004600080070cea1a243438db106e2473c07a8b4508ce3d8c1088026801b00340078011000219d434380db07aa304c0898086801b00040078677001a2eea008c00f010a007c9ab907a801f419c83a81011c4e00b48319387001b1b4c83d400b941e0002004cdb10001001e8ae80008007015c0288e1c80030014036800100ee0d640014001800200440034001800204b400181f30195000600580010011002e00680090086195c008812d0fe648d4001831900e201dc943816524e1002600880b6800f02e47a4400380c20044001805d000e01b432a80430cfa1d442f988050012195433e874702660b443fc87c30e0e002c190832300f64de40a582bf057a12fc319804b0bca0db424a80150dee1ca4919862f1ae605c45df400b8caa200431793788013010c03c8321180a02cc34a869b02ca107c007400780260032001c043169a01840018007002201d40b490d5246a1eb40048321141a2004220869b083e18bc28e810f1729) (ReplayFast.packedGroup 3 0x9400680090052004413c800300320072014c025001e19fc013c015039e058200dcaf3212100660068019004e03f400d80bd1c55009e83480bd20fd00961708d2d000d008e008800c804304542568002803f0e6c88b84ec803b007401b80fd1c45007683281031c51006603380451c51005e009801d0016021400180170c1a006200dc0fd00ce3892005c01b01b600cc00583d50735006e120801d006600ac285801305bd006683f80fd1c5500060408000802f4d24000401583fa0002009c2e70001001e003833280231744000400f8cea0002006c6770001000e00080030f064ce2002c0070f6d000e00080070006)) (q (ReplayFast.packedGroup 2 0x168c00a801f0005005683f806720dd001e00680110b4a00bc00c800f0d1219fc3438005802a000695c805f05b2465c00380cf000a44ec00091ce80330044007867f001a00642d28287004d0066579811a8023009400c8011001a102c00d4019804a0364006801119c2003c3438009043200846d483a08023) (q (ReplayFast.packedGroup 1 0x1a2433f8687000e44a4000802300090006001800722520064008800f0d1219fc343800d0012090c2ec800b002e445c0008e068007001c008800d0012) (ReplayFast.packedGroup 0 0x4c00c8011001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33502 : (runProg 6 (evenMask 217) (s33502,get4 s33502 0) p33502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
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
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h55 h56 h63 h64 h75 h76 h84 h87 h90 h91 h107 h108 h110 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33502 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3880,Z7532,(R u1 Z4 1)⟩,⟨(R u76 Z803 76),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1845,(R Z6036 u75 75),Z1845,Z1845⟩,⟨(R u62 Z2792 62),Z6806,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u76 Z182 76),(R Z4263 u90 90),(R (R Z7768 u28 28) u55 55),(R u76 Z182 76)⟩,⟨Z1113,(R Z5355 u90 90),Z1113,Z1113⟩,⟨(R u71 Z2013 71),Z6272,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3197 126),(R Z6910 u75 75),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4658 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1485,Z5598,Z1485,Z1485⟩,⟨Z2310,Z6462,Z2310,Z2310⟩,⟨Z3454,Z7066,Z3454,Z3454⟩⟩,⟨⟨Z646,(R (R Z5062 u20 20) u84 84),Z646,Z646⟩,⟨(R u65 Z1704 65),Z5763,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2586,(R Z6658 u108 108),Z2586,Z2586⟩,⟨Z3677,(R Z7331 u55 55),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4072,(R Z7619 u108 108),(R u65 Z24 65)⟩,⟨Z864,(R Z5243 u117 117),Z864,Z864⟩,⟨Z1873,Z6084,Z1873,Z1873⟩,⟨(R (R u56 (R Z2902 u55 55) 56) u64 64),Z6837,(R (R u56 (R Z2902 u55 55) 56) u64 64),(R (R u56 (R Z2902 u55 55) 56) u64 64)⟩⟩,⟨⟨Z270,Z4382,(R Z7819 u108 108),Z270⟩,⟨(R u7 Z1143 7),(R Z5390 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2058,Z6326,Z2058,Z2058⟩,⟨(R u126 Z3306 126),(R Z6945 u55 55),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u63 Z1557 63),Z5633,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u63 Z2409 63),Z6512,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3517,(R Z7163 u108 108),Z3517,Z3517⟩⟩,⟨⟨Z681,(R (R (R Z5086 u20 20) u84 84) u90 90),Z681,Z681⟩,⟨Z1751,(R Z5828 u117 117),Z1751,Z1751⟩,⟨Z2645,(R Z6710 u55 55),Z2645,Z2645⟩,⟨Z3738,Z7375,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4138 u20 20) u84 84),(R (R Z7693 u28 28) u108 108),(R u1 Z40 1)⟩,⟨(R u91 Z958 91),Z5275,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1927,Z6146,Z1927,Z1927⟩,⟨(R u121 Z2958 121),Z6863,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4432,(R (R Z7845 u55 55) u108 108),(R u7 Z306 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5515,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2117 121),Z6374,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3352,(R Z6981 u55 55),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z479 76),Z4969,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1633,Z5670,Z1633,Z1633⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6562 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3564,(R Z7213 u75 75),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5122 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1787 u43 43),(R Z5964 u75 75),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u56 Z2672 56),(R Z6744 u108 108),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3789,(R Z7440 u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4184 u20 20) u84 84),(R Z7742 u28 28),Z87⟩,⟨Z1077,(R Z5330 u90 90),Z1077,Z1077⟩,⟨Z1969,(R Z6216 u75 75),Z1969,Z1969⟩,⟨(R u57 Z3020 57),Z6886,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4540 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u123 123),(R Z5547 u117 117),(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R u91 (R Z1392 u75 75) 91) u123 123)⟩,⟨(R Z2187 u110 110),Z6420,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3413,Z7017,Z3413,Z3413⟩⟩,⟨⟨(R (R u76 (R Z597 u75 75) 76) u108 108),Z5000,(R (R u76 (R Z597 u75 75) 76) u108 108),(R (R u76 (R Z597 u75 75) 76) u108 108)⟩,⟨Z1655,Z5726,Z1655,Z1655⟩,⟨(R u57 Z2518 57),(R Z6616 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3617,(R Z7273 u75 75),Z3617,Z3617⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5149 u20 20) u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1823,Z6002,Z1823,Z1823⟩,⟨Z2729,Z6779,Z2729,Z2729⟩,⟨Z3858,(R Z7475 u108 108),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3884,(R Z7557 u108 108),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1851,Z6044,Z1851,Z1851⟩,⟨(R (R Z2821 u117 117) u120 120),Z6813,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4283 u90 90),(R Z7787 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1119,(R Z5363 u90 90),Z1119,Z1119⟩,⟨(R u71 Z2021 71),Z6294,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3203 126),(R (R Z6916 u55 55) u75 75),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4688,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1496,(R Z5604 u117 117),Z1496,Z1496⟩,⟨(R (R Z2320 u46 46) u61 61),Z6476,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3469,(R Z7114 u108 108),Z3469,Z3469⟩⟩,⟨⟨Z651,(R (R Z5067 u20 20) u84 84),Z651,Z651⟩,⟨Z1724,(R Z5770 u117 117),Z1724,Z1724⟩,⟨Z2602,(R Z6672 u55 55),Z2602,Z2602⟩,⟨Z3707,Z7340,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4082,(R Z7627 u108 108),(R u65 Z28 65)⟩,⟨Z909,(R Z5254 u117 117),Z909,Z909⟩,⟨Z1888,(R Z6100 u55 55),Z1888,Z1888⟩,⟨(R u57 Z2936 57),(R (R Z6844 u28 28) u108 108),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z288,Z4393,Z7825,Z288⟩,⟨(R u56 Z1202 56),(R Z5395 u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2071,(R Z6334 u108 108),Z2071,Z2071⟩,⟨Z3320,Z6960,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z431 65),(R Z4939 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1574 u27 27),(R Z5639 u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2429,Z6524,Z2429,Z2429⟩,⟨Z3524,(R (R Z7169 u55 55) u108 108),Z3524,Z3524⟩⟩,⟨⟨Z692,(R (R Z5107 u20 20) u84 84),Z692,Z692⟩,⟨Z1755,(R Z5839 u117 117),Z1755,Z1755⟩,⟨Z2652,Z6716,Z2652,Z2652⟩,⟨Z3754,(R Z7388 u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4147 u20 20) u84 84),(R Z7708 u108 108),(R u1 Z44 1)⟩,⟨Z1038,Z5290,Z1038,Z1038⟩,⟨Z1943,Z6162,Z1943,Z1943⟩,⟨(R u121 Z2962 121),Z6867,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z311 7),Z4446,(R (R Z7851 u55 55) u108 108),(R u7 Z311 7)⟩,⟨(R u121 Z1280 121),Z5522,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6382,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3359,(R Z6993 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4974,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1640,Z5688,Z1640,Z1640⟩,⟨Z2488,Z6576,Z2488,Z2488⟩,⟨Z3589,(R Z7241 u75 75),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5128 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1791 u43 43),Z5974,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2680,(R Z6753 u75 75),Z2680,Z2680⟩,⟨Z3806,(R (R Z7449 u28 28) u108 108),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4202,(R (R Z7750 u28 28) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5335 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1975 u110 110),(R Z6226 u75 75),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z3092 u64 64),Z6890,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z334,Z4582,Z334,Z334⟩,⟨(R u76 Z1439 76),(R Z5562 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),Z6428,(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123)⟩,⟨Z3424,(R Z7021 u55 55),Z3424,Z3424⟩⟩,⟨⟨Z609,Z5010,Z609,Z609⟩,⟨Z1659,Z5732,Z1659,Z1659⟩,⟨(R u121 Z2541 121),Z6632,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3635,(R (R Z7279 u75 75) u108 108),Z3635,Z3635⟩⟩,⟨⟨Z787,(R (R (R Z5153 u20 20) u84 84) u117 117),Z787,Z787⟩,⟨Z1827,Z6010,Z1827,Z1827⟩,⟨(R (R Z2743 u55 55) u61 61),Z6786,(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩,⟨Z3862,(R Z7483 u108 108),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4050 u20 20) u84 84),(R (R Z7596 u28 28) u55 55),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R Z5200 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1860,Z6058,Z1860,Z1860⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6822,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4307 u90 90),(R Z7799 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1125,(R Z5368 u90 90),Z1125,Z1125⟩,⟨Z2030,(R Z6309 u28 28),Z2030,Z2030⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6926,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1530 126),Z5611,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2339,Z6488,Z2339,Z2339⟩,⟨Z3488,(R Z7148 u108 108),Z3488,Z3488⟩⟩,⟨⟨Z657,(R (R (R Z5075 u20 20) u84 84) u90 90),Z657,Z657⟩,⟨Z1736,(R Z5779 u117 117),Z1736,Z1736⟩,⟨Z2610,Z6684,Z2610,Z2610⟩,⟨Z3713,(R Z7356 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4114,(R Z7639 u108 108),(R u65 Z32 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5261,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1908,Z6114,Z1908,Z1908⟩,⟨(R u57 Z2945 57),Z6854,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z293,(R Z4408 u117 117),Z7830,Z293⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z5404 u90 90) u117 117),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R Z2079 u120 120),Z6350,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3324,(R Z6967 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z457,(R Z4944 u90 90),Z457,Z457⟩,⟨(R u91 Z1591 91),Z5653,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u107 Z2438 107),(R Z6532 u55 55),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3533,(R Z7185 u75 75),Z3533,Z3533⟩⟩,⟨⟨(R Z702 u110 110),(R (R (R Z5111 u20 20) u84 84) u117 117),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1759,Z5855,Z1759,Z1759⟩,⟨(R Z2661 u123 123),Z6720,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3760,(R (R Z7394 u55 55) u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4168 u20 20) u84 84),Z7716,(R u65 Z64 65)⟩,⟨Z1049,Z5296,Z1049,Z1049⟩,⟨(R Z1950 u46 46),(R Z6176 u75 75),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6874 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4462,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5530,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2140,Z6394,Z2140,Z2140⟩,⟨Z3376,Z7003,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z583 76),Z4980,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1644,Z5696,Z1644,Z1644⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6588 u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3596,(R (R Z7255 u28 28) u75 75),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u107 Z1805 107),Z5984,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2700,(R (R Z6760 u75 75) u108 108),Z2700,Z2700⟩,⟨Z3826,(R Z7457 u108 108),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4223,(R Z7754 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,(R Z5342 u90 90),Z1103,Z1103⟩,⟨(R u7 Z1984 7),Z6236,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3115,Z6894,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z338 7),Z4627,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5587,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2253,Z6440,Z2253,Z2253⟩,⟨Z3430,(R Z7031 u108 108),Z3430,Z3430⟩⟩,⟨⟨Z625,(R Z5032 u117 117),Z625,Z625⟩,⟨(R u65 Z1689 65),Z5738,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2556 u117 117),Z6642,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3645,(R (R Z7287 u75 75) u108 108),Z3645,Z3645⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5167 u20 20) u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1831,Z6018,Z1831,Z1831⟩,⟨(R u62 Z2777 62),Z6794,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3868,(R Z7497 u108 108),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4066,Z7613,(R u65 Z20 65)⟩,⟨(R u65 Z853 65),Z5222,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1868 u108 108),Z6074,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2894 56),Z6831,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨Z247,Z4372,(R Z7808 u108 108),Z247⟩,⟨(R u7 Z1132 7),(R Z5375 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2044 56),Z6318,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6934,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4911 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1542 126),Z5625,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2346 u110 110),Z6502,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3501,Z7155,Z3501,Z3501⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5081 u20 20) u84 84) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1744,(R Z5819 u117 117),Z1744,Z1744⟩,⟨Z2623,(R Z6694 u108 108),Z2623,Z2623⟩,⟨Z3732,Z7365,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4123 u20 20) u84 84),(R Z7669 u108 108),(R u1 Z36 1)⟩,⟨(R (R Z938 u20 20) u27 27),Z5269,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R Z1922 u117 117),Z6126,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2950 121),Z6858,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z298,Z4422,(R (R Z7839 u55 55) u108 108),Z298⟩,⟨Z1235,Z5510,Z1235,Z1235⟩,⟨Z2083,Z6360,Z2083,Z2083⟩,⟨Z3335,(R Z6972 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z467 76),(R Z4950 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5661,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2459,(R Z6544 u28 28),Z2459,Z2459⟩,⟨Z3547,(R (R Z7198 u75 75) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5117 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1763,Z5954,Z1763,Z1763⟩,⟨(R u56 Z2667 56),(R Z6727 u108 108),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3776,(R Z7419 u108 108),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4175 u20 20) u84 84) u117 117),(R Z7728 u108 108),(R u65 Z68 65)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5308 u117 117),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z1957,(R Z6192 u75 75),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6879 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4524,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1378 91),(R Z5538 u117 117),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2161 u46 46),Z6406,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3385,Z7013,Z3385,Z3385⟩⟩,⟨⟨(R u76 (R Z593 u75 75) 76),Z4986,(R u76 (R Z593 u75 75) 76),(R u76 (R Z593 u75 75) 76)⟩,⟨Z1651,Z5710,Z1651,Z1651⟩,⟨(R (R Z2506 u108 108) u110 110),Z6602,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3613,(R Z7265 u75 75),Z3613,Z3613⟩⟩,⟨⟨(R Z754 u75 75),(R (R Z5141 u20 20) u84 84),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1819,(R Z5992 u28 28),Z1819,Z1819⟩,⟨(R (R Z2715 u84 84) u120 120),Z6774,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3830,Z7465,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4248,(R Z7761 u28 28),(R Z164 u20 20)⟩,⟨Z1107,(R (R Z5348 u90 90) u117 117),Z1107,Z1107⟩,⟨(R u7 Z1995 7),(R Z6256 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6898,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4650,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1475,Z5592,Z1475,Z1475⟩,⟨(R (R Z2264 u12 12) u43 43),Z6450,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3447,(R (R Z7049 u75 75) u108 108),Z3447,Z3447⟩⟩,⟨⟨Z632,(R Z5052 u117 117),Z632,Z632⟩,⟨(R u65 Z1698 65),Z5745,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2579,(R Z6650 u55 55),Z2579,Z2579⟩,⟨Z3663,(R Z7306 u55 55),Z3663,Z3663⟩⟩,⟨⟨Z799,(R (R Z5173 u20 20) u84 84),Z799,Z799⟩,⟨Z1835,(R Z6026 u55 55),Z1835,Z1835⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6800,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3876,Z7515,Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,Z7547,(R u1 Z5 1)⟩,⟨Z808,(R (R Z5181 u20 20) u84 84),Z808,Z808⟩,⟨Z1847,Z6038,Z1847,Z1847⟩,⟨(R u126 Z2815 126),Z6807,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u76 Z185 76),(R Z4264 u90 90),(R Z7778 u108 108),(R u76 Z185 76)⟩,⟨Z1114,(R Z5356 u90 90),Z1114,Z1114⟩,⟨(R u71 Z2016 71),Z6276,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3199 126),(R Z6911 u75 75),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4659 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1487,Z5600,Z1487,Z1487⟩,⟨(R (R Z2316 u46 46) u61 61),Z6466,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3455,Z7073,Z3455,Z3455⟩⟩,⟨⟨Z647,(R (R Z5063 u20 20) u84 84),Z647,Z647⟩,⟨Z1706,(R Z5764 u117 117),Z1706,Z1706⟩,⟨Z2590,Z6664,Z2590,Z2590⟩,⟨Z3689,(R Z7333 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4074,(R Z7622 u55 55),(R u65 Z25 65)⟩,⟨Z882,Z5245,Z882,Z882⟩,⟨Z1874,Z6092,Z1874,Z1874⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z6840 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z271,Z4390,Z7821,Z271⟩,⟨(R u7 Z1146 7),(R Z5391 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2061,Z6328,Z2061,Z2061⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6955 u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4919 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u63 Z1562 63),(R Z5634 u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u63 Z2415 63),Z6514,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3519,Z7165,Z3519,Z3519⟩⟩,⟨⟨Z683,(R (R Z5102 u20 20) u84 84),Z683,Z683⟩,⟨Z1752,Z5830,Z1752,Z1752⟩,⟨Z2646,(R Z6712 u55 55),Z2646,Z2646⟩,⟨Z3739,Z7381,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4139 u20 20) u84 84),(R (R Z7696 u28 28) u55 55),(R u1 Z41 1)⟩,⟨(R (R Z966 u84 84) u87 87),Z5285,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1928,Z6148,Z1928,Z1928⟩,⟨(R u121 Z2959 121),Z6864,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4439,(R Z7848 u55 55),(R u7 Z308 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5516,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2119 121),Z6376,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3353,Z6985,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z481 76),Z4971,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1634,Z5680,Z1634,Z1634⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6568 u28 28) u55 55),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3566,(R (R Z7223 u75 75) u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1788,Z5968,Z1788,Z1788⟩,⟨Z2674,Z6745,Z2674,Z2674⟩,⟨Z3801,(R Z7444 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z88,(R Z4191 u90 90),(R Z7743 u28 28),Z88⟩,⟨Z1079,(R Z5332 u90 90),Z1079,Z1079⟩,⟨(R Z1971 u110 110),(R (R Z6218 u75 75) u108 108),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6887,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z329 71),Z4558,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),Z5549,(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩,⟨(R (R Z2188 u108 108) u110 110),Z6422,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3415,(R Z7018 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z5002,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1656,Z5727,Z1656,Z1656⟩,⟨(R u57 Z2524 57),Z6622,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3618,(R (R Z7274 u75 75) u108 108),Z3618,Z3618⟩⟩,⟨⟨Z782,(R (R Z5150 u20 20) u84 84),Z782,Z782⟩,⟨Z1824,Z6004,Z1824,Z1824⟩,⟨Z2738,Z6782,Z2738,Z2738⟩,⟨Z3859,(R Z7479 u108 108),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3885,(R Z7561 u108 108),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),(R Z5196 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1854,Z6046,Z1854,Z1854⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6814 u108 108),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4286 u90 90),Z7788,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,(R Z5365 u90 90),Z1121,Z1121⟩,⟨(R u71 Z2022 71),Z6304,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3204 126),Z6920,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4714 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1497,Z5606,Z1497,Z1497⟩,⟨Z2332,(R Z6480 u108 108),Z2332,Z2332⟩,⟨Z3470,(R Z7124 u108 108),Z3470,Z3470⟩⟩,⟨⟨Z652,(R (R Z5068 u20 20) u84 84),Z652,Z652⟩,⟨Z1726,Z5772,Z1726,Z1726⟩,⟨Z2605,(R Z6674 u108 108),Z2605,Z2605⟩,⟨Z3708,Z7346,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4083,(R Z7628 u108 108),(R u65 Z29 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5256,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1893,(R Z6104 u75 75),Z1893,Z1893⟩,⟨(R u57 Z2939 57),(R (R Z6847 u28 28) u55 55),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z289,Z4400,(R Z7826 u55 55),Z289⟩,⟨(R Z1203 u20 20),(R Z5398 u90 90),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2074,Z6340,Z2074,Z2074⟩,⟨Z3321,Z6963,Z3321,Z3321⟩⟩,⟨⟨(R Z436 u75 75),(R Z4940 u90 90),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u91 Z1580 91),Z5641,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2431,Z6526,Z2431,Z2431⟩,⟨Z3528,(R Z7172 u55 55),Z3528,Z3528⟩⟩,⟨⟨Z695,(R (R Z5108 u20 20) u84 84),Z695,Z695⟩,⟨Z1756,Z5841,Z1756,Z1756⟩,⟨Z2655,Z6717,Z2655,Z2655⟩,⟨Z3756,(R Z7391 u55 55),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4152 u20 20) u84 84),Z7713,(R u1 Z45 1)⟩,⟨Z1044,Z5292,Z1044,Z1044⟩,⟨(R Z1945 u46 46),Z6164,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2963 121),(R Z6868 u55 55),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4448,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5525,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2126 121),Z6384,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3372,(R Z6995 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4975 u117 117),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1641,(R Z5689 u117 117),Z1641,Z1641⟩,⟨Z2489,Z6580,Z2489,Z2489⟩,⟨Z3591,(R (R Z7244 u75 75) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5131 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u107 Z1793 107),Z5976,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u56 Z2683 56),(R Z6756 u75 75),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3808,(R Z7451 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4212,(R Z7751 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1100 u30 30),(R Z5338 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1976 u110 110),(R Z6228 u75 75),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6891 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4584,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1447,Z5564,Z1447,Z1447⟩,⟨(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),Z6430,(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123)⟩,⟨Z3425,Z7022,Z3425,Z3425⟩⟩,⟨⟨Z620,Z5013,Z620,Z620⟩,⟨(R u1 Z1663 1),Z5733,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),Z6634,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3641,(R Z7281 u75 75),Z3641,Z3641⟩⟩,⟨⟨Z788,(R (R Z5155 u20 20) u84 84),Z788,Z788⟩,⟨Z1828,Z6012,Z1828,Z1828⟩,⟨(R Z2744 u61 61),(R Z6789 u108 108),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3863,(R Z7484 u108 108),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4051 u20 20) u84 84),(R Z7601 u108 108),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R Z5201 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1863,Z6060,Z1863,Z1863⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6825 u108 108),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4308 u90 90),Z7801,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1126,(R (R Z5369 u90 90) u117 117),Z1126,Z1126⟩,⟨(R u56 Z2036 56),(R Z6310 u28 28),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u63 Z3230 63),(R Z6928 u108 108),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z386,(R (R Z4907 u20 20) u84 84),Z386,Z386⟩,⟨(R u126 Z1535 126),Z5612,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2342 u110 110),(R Z6492 u55 55),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3489,Z7149,Z3489,Z3489⟩⟩,⟨⟨Z663,(R (R (R Z5076 u20 20) u84 84) u90 90),Z663,Z663⟩,⟨Z1740,(R Z5784 u117 117),Z1740,Z1740⟩,⟨Z2611,(R Z6686 u55 55),Z2611,Z2611⟩,⟨Z3715,(R Z7357 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4116,Z7641,(R u65 Z33 65)⟩,⟨(R Z915 u90 90),Z5262,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1919,Z6118,Z1919,Z1919⟩,⟨(R u57 Z2946 57),(R Z6855 u55 55),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z294,Z4413,(R Z7832 u55 55),Z294⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5406 u90 90),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R Z2080 u120 120),Z6352,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3325,Z6969,Z3325,Z3325⟩⟩,⟨⟨Z459,(R Z4945 u90 90),Z459,Z459⟩,⟨(R (R Z1603 u87 87) u127 127),Z5655,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u107 Z2440 107),(R Z6536 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3534,(R Z7186 u75 75),Z3534,Z3534⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5113 u20 20) u84 84),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1760,(R Z5858 u117 117),Z1760,Z1760⟩,⟨(R Z2663 u123 123),Z6723,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3762,(R Z7407 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4170 u20 20) u84 84),(R Z7719 u108 108),(R u65 Z65 65)⟩,⟨Z1054,(R Z5299 u117 117),Z1054,Z1054⟩,⟨Z1951,(R Z6178 u75 75),Z1951,Z1951⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6876,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4464,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 Z1368 91),Z5532,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2151,(R Z6398 u55 55),Z2151,Z2151⟩,⟨Z3378,(R Z7005 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z584 76),Z4981,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1646,Z5700,Z1646,Z1646⟩,⟨(R (R Z2502 u108 108) u110 110),Z6592,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3609,(R (R Z7261 u75 75) u108 108),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5136 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 Z1808 107),Z5986,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2706,(R Z6762 u75 75),Z2706,Z2706⟩,⟨Z3827,Z7458,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z141,Z4227,(R (R Z7755 u28 28) u108 108),Z141⟩,⟨Z1104,(R Z5344 u90 90),Z1104,Z1104⟩,⟨(R u7 Z1986 7),Z6244,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3118 u108 108) u123 123),Z6895,(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4635 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5588,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2254,Z6442,Z2254,Z2254⟩,⟨Z3443,(R Z7032 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z626,Z5040,Z626,Z626⟩,⟨(R u65 Z1692 65),(R Z5739 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z6644,Z2560,Z2560⟩,⟨Z3647,(R (R Z7288 u75 75) u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u76 Z796 76),(R (R (R Z5168 u20 20) u84 84) u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1832,Z6020,Z1832,Z1832⟩,⟨(R u62 Z2780 62),Z6795,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3873,(R Z7502 u28 28),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4067,(R Z7614 u108 108),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),Z5227,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1869 u108 108),Z6076,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2897 56),Z6832,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z267,Z4376,(R Z7812 u108 108),Z267⟩,⟨(R u7 Z1135 7),(R Z5376 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2047 56),Z6320,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R Z6936 u28 28),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4913 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1546 126),Z5626,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2347,Z6506,Z2347,Z2347⟩,⟨Z3503,Z7156,Z3503,Z3503⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5082 u20 20) u84 84) u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1746,Z5821,Z1746,Z1746⟩,⟨(R Z2635 u55 55),(R (R Z6698 u55 55) u108 108),(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3733,(R Z7366 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4124 u20 20) u84 84),(R Z7674 u108 108),(R u1 Z37 1)⟩,⟨(R Z940 u20 20),Z5270,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1923 u117 117),Z6136,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2951 121),(R Z6859 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4427,(R Z7842 u55 55),(R u7 Z302 7)⟩,⟨(R u57 Z1242 57),Z5511,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),Z6366,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3337,Z6976,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z470 76),Z4966,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5664,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2461,(R Z6550 u28 28),Z2461,Z2461⟩,⟨Z3548,(R Z7199 u75 75),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5119 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1764,Z5956,Z1764,Z1764⟩,⟨Z2668,(R Z6730 u55 55),Z2668,Z2668⟩,⟨Z3778,(R Z7430 u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4176 u20 20) u84 84) u117 117),(R (R Z7729 u55 55) u108 108),(R u65 Z69 65)⟩,⟨(R Z1074 u117 117),(R Z5327 u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1962,(R Z6200 u75 75),Z1962,Z1962⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6883 u55 55),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4526,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5540,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2171,Z6408,Z2171,Z2171⟩,⟨Z3386,Z7014,Z3386,Z3386⟩⟩,⟨⟨(R (R u76 (R Z594 u75 75) 76) u108 108),(R Z4987 u117 117),(R (R u76 (R Z594 u75 75) 76) u108 108),(R (R u76 (R Z594 u75 75) 76) u108 108)⟩,⟨Z1652,(R Z5713 u117 117),Z1652,Z1652⟩,⟨Z2507,Z6604,Z2507,Z2507⟩,⟨Z3614,(R (R Z7268 u75 75) u108 108),Z3614,Z3614⟩⟩,⟨⟨Z758,(R (R Z5142 u20 20) u84 84),Z758,Z758⟩,⟨Z1820,Z5994,Z1820,Z1820⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6775 u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3833,Z7466,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4258 u90 90),(R (R Z7762 u28 28) u55 55),(R (R Z165 u12 12) u20 20)⟩,⟨Z1108,(R Z5350 u90 90),Z1108,Z1108⟩,⟨(R u71 Z2007 71),Z6260,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6899,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4651,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1476,Z5593,Z1476,Z1476⟩,⟨(R (R Z2267 u12 12) u43 43),Z6452,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3449,(R Z7051 u75 75),Z3449,Z3449⟩⟩,⟨⟨Z635,(R (R Z5059 u20 20) u84 84),Z635,Z635⟩,⟨(R u65 Z1700 65),(R Z5748 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2581,(R Z6652 u55 55),Z2581,Z2581⟩,⟨Z3670,Z7313,Z3670,Z3670⟩⟩,⟨⟨Z800,(R (R (R Z5174 u20 20) u84 84) u117 117),Z800,Z800⟩,⟨Z1836,(R Z6028 u55 55),Z1836,Z1836⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6801,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3877,(R Z7518 u108 108),Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3882,(R Z7548 u108 108),(R u1 Z6 1)⟩,⟨Z811,(R (R (R Z5183 u20 20) u84 84) u117 117),Z811,Z811⟩,⟨Z1848,Z6040,Z1848,Z1848⟩,⟨(R u126 Z2816 126),Z6810,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4266 u90 90),Z7780,(R Z190 u84 84)⟩,⟨Z1115,(R (R Z5359 u90 90) u117 117),Z1115,Z1115⟩,⟨(R u71 Z2018 71),Z6288,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3200 126),(R (R Z6913 u75 75) u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4679 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1490,Z5601,Z1490,Z1490⟩,⟨(R (R Z2318 u46 46) u61 61),Z6468,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3456,(R Z7078 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z649,(R (R Z5065 u20 20) u84 84),Z649,Z649⟩,⟨Z1712,Z5766,Z1712,Z1712⟩,⟨Z2592,Z6666,Z2592,Z2592⟩,⟨Z3691,Z7338,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4076,(R Z7623 u108 108),(R u65 Z26 65)⟩,⟨(R Z887 u20 20),Z5247,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1879,Z6094,Z1879,Z1879⟩,⟨(R u57 Z2933 57),(R Z6841 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z272,Z4391,(R Z7822 u55 55),Z272⟩,⟨Z1182,(R Z5392 u90 90),Z1182,Z1182⟩,⟨Z2067,Z6332,Z2067,Z2067⟩,⟨Z3318,Z6957,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z422 65),Z4935,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u63 Z1563 63),Z5636,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2423 u43 43),Z6516,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3521,(R Z7167 u108 108),Z3521,Z3521⟩⟩,⟨⟨Z684,(R (R Z5103 u20 20) u84 84),Z684,Z684⟩,⟨Z1753,(R Z5833 u117 117),Z1753,Z1753⟩,⟨Z2649,Z6713,Z2649,Z2649⟩,⟨Z3741,Z7383,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4142 u20 20) u84 84),Z7698,(R u1 Z42 1)⟩,⟨Z1023,Z5286,Z1023,Z1023⟩,⟨Z1931,Z6152,Z1931,Z1931⟩,⟨(R u121 Z2960 121),(R Z6865 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4440,(R Z7849 u108 108),(R u7 Z309 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5517 u117 117),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6378,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3355,(R Z6988 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z484,Z4972,Z484,Z484⟩,⟨Z1637,Z5685,Z1637,Z1637⟩,⟨(R (R Z2478 u46 46) u64 64),Z6572,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3569,(R (R Z7234 u75 75) u108 108),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5125 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1789 u43 43),Z5970,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u56 Z2677 56),(R Z6749 u75 75),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3803,(R Z7446 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4198,(R (R Z7744 u28 28) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R Z5333 u90 90),Z1082,Z1082⟩,⟨(R Z1972 u110 110),(R (R Z6220 u75 75) u108 108),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3071,Z6888,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z331 71),Z4562,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 (R u76 Z1426 76) 91),Z5559,(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R u107 Z2226 107),Z6424,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3420,Z7019,Z3420,Z3420⟩⟩,⟨⟨Z599,Z5006,Z599,Z599⟩,⟨Z1657,(R Z5728 u117 117),Z1657,Z1657⟩,⟨(R u57 Z2525 57),(R Z6626 u55 55),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3619,(R Z7275 u75 75),Z3619,Z3619⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5151 u20 20) u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1825,Z6006,Z1825,Z1825⟩,⟨(R (R Z2740 u55 55) u61 61),(R Z6783 u28 28),(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩,⟨Z3860,Z7481,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3886,Z7581,(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R Z5197 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1856,Z6052,Z1856,Z1856⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6816,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4288 u90 90),(R Z7791 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1123,(R Z5366 u90 90),Z1123,Z1123⟩,⟨(R u71 Z2023 71),Z6306,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3206 126),(R Z6922 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4715 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1498,Z5609,Z1498,Z1498⟩,⟨Z2334,Z6484,Z2334,Z2334⟩,⟨Z3471,(R (R Z7133 u28 28) u108 108),Z3471,Z3471⟩⟩,⟨⟨Z653,(R (R (R Z5069 u20 20) u84 84) u117 117),Z653,Z653⟩,⟨Z1729,(R Z5775 u117 117),Z1729,Z1729⟩,⟨Z2607,Z6680,Z2607,Z2607⟩,⟨Z3710,(R Z7349 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4091,(R Z7633 u28 28),(R u65 Z30 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5258,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1899,Z6108,Z1899,Z1899⟩,⟨(R u57 Z2940 57),Z6849,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z290,(R Z4406 u117 117),(R Z7827 u108 108),Z290⟩,⟨Z1222,(R (R Z5399 u90 90) u117 117),Z1222,Z1222⟩,⟨(R Z2077 u120 120),Z6342,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3322,Z6964,Z3322,Z3322⟩⟩,⟨⟨Z440,(R Z4941 u90 90),Z440,Z440⟩,⟨Z1582,Z5645,Z1582,Z1582⟩,⟨(R u107 Z2432 107),(R Z6529 u55 55),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3530,(R Z7179 u75 75),Z3530,Z3530⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z5109 u20 20) u84 84),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1757,Z5845,Z1757,Z1757⟩,⟨Z2658,Z6718,Z2658,Z2658⟩,⟨Z3757,(R Z7392 u108 108),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4162 u20 20) u84 84),(R Z7714 u108 108),(R u65 Z62 65)⟩,⟨Z1046,Z5293,Z1046,Z1046⟩,⟨(R Z1948 u46 46),(R Z6168 u55 55),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R u121 Z2964 121) u123 123),(R Z6870 u108 108),(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4454 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5526,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2128 121),(R Z6386 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3373,(R Z6996 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z517 u12 12) u27 27) u43 43),Z4977,(R (R (R Z517 u12 12) u27 27) u43 43),(R (R (R Z517 u12 12) u27 27) u43 43)⟩,⟨Z1642,Z5691,Z1642,Z1642⟩,⟨Z2490,Z6584,Z2490,Z2490⟩,⟨Z3593,(R Z7246 u75 75),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5132 u20 20) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u107 Z1796 107),Z5978,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2694,(R Z6757 u75 75),Z2694,Z2694⟩,⟨Z3809,(R (R Z7452 u28 28) u55 55),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4214,(R Z7752 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1101 u30 30),(R Z5340 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1977,(R (R Z6232 u55 55) u75 75),Z1977,Z1977⟩,⟨(R (R Z3094 u28 28) u64 64),Z6892,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4622,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1458,Z5570,Z1458,Z1458⟩,⟨(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),Z6432,(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123)⟩,⟨Z3427,(R Z7023 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z621,Z5029,Z621,Z621⟩,⟨(R u1 Z1666 1),(R Z5734 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z6636,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,(R (R Z7283 u75 75) u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5165 u20 20) u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1829,(R Z6014 u108 108),Z1829,Z1829⟩,⟨Z2772,Z6791,Z2772,Z2772⟩,⟨Z3864,(R Z7488 u55 55),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4055,Z7605,(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R (R Z5204 u90 90) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1865 u108 108),(R Z6062 u28 28),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6828 u55 55),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4370,(R Z7804 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1127,(R Z5371 u90 90),Z1127,Z1127⟩,⟨Z2041,(R Z6312 u28 28),Z2041,Z2041⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),Z6930,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z387,(R (R Z4908 u20 20) u84 84),Z387,Z387⟩,⟨(R u126 Z1536 126),(R Z5613 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2344 u110 110),(R Z6494 u28 28),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3498,Z7153,Z3498,Z3498⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5078 u20 20) u84 84) u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1741,Z5817,Z1741,Z1741⟩,⟨Z2612,(R Z6688 u55 55),Z2612,Z2612⟩,⟨Z3725,(R (R Z7358 u28 28) u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4121 u20 20) u84 84),(R Z7650 u28 28),(R u65 Z34 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5264 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),Z6120,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2947 57),Z6856,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z295,Z4414,Z7835,Z295⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R Z5413 u90 90) u117 117),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R Z2081 u120 120),Z6354,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3326,(R Z6970 u55 55),Z3326,Z3326⟩⟩,⟨⟨(R Z462 u12 12),(R Z4946 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1606,Z5656,Z1606,Z1606⟩,⟨(R Z2451 u127 127),(R Z6538 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3545,(R (R Z7187 u55 55) u75 75),Z3545,Z3545⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z5115 u20 20) u84 84),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1761,Z5874,Z1761,Z1761⟩,⟨(R Z2665 u123 123),Z6724,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3763,Z7409,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4171 u20 20) u84 84),(R Z7723 u108 108),(R u65 Z66 65)⟩,⟨(R Z1070 u87 87),Z5301,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1953,(R Z6180 u75 75),Z1953,Z1953⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6877 u55 55),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4469,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u91 Z1369 91),Z5535,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2157 u46 46),(R Z6400 u55 55),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3382,Z7007,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z586 76),Z4983,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1649,(R Z5703 u117 117),Z1649,Z1649⟩,⟨(R (R Z2503 u108 108) u110 110),Z6596,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3610,(R Z7262 u75 75),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5138 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1814,Z5988,Z1814,Z1814⟩,⟨(R Z2713 u120 120),Z6768,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3828,Z7461,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4239 u117 117),(R (R Z7759 u28 28) u108 108),(R (R Z162 u12 12) u20 20)⟩,⟨Z1105,(R Z5345 u90 90),Z1105,Z1105⟩,⟨(R u7 Z1990 7),Z6248,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3120 u108 108) u123 123),Z6896,(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R u7 Z340 7),Z4641,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5590,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2256,(R Z6446 u55 55),Z2256,Z2256⟩,⟨Z3445,(R (R Z7033 u55 55) u108 108),Z3445,Z3445⟩⟩,⟨⟨Z628,(R Z5043 u117 117),Z628,Z628⟩,⟨(R u65 Z1694 65),Z5741,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2573,Z6646,Z2573,Z2573⟩,⟨Z3649,Z7298,Z3649,Z3649⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5170 u20 20) u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1833,Z6022,Z1833,Z1833⟩,⟨(R u62 Z2781 62),Z6798,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3874,Z7505,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4068,Z7615,(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R Z5231 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1870 u108 108),Z6078,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R u56 (R Z2899 u55 55) 56) u64 64),Z6833,(R (R u56 (R Z2899 u55 55) 56) u64 64),(R (R u56 (R Z2899 u55 55) 56) u64 64)⟩⟩,⟨⟨Z268,Z4379,(R (R Z7814 u55 55) u108 108),Z268⟩,⟨(R u7 Z1137 7),(R (R Z5378 u90 90) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2052,Z6322,Z2052,Z2052⟩,⟨(R u126 Z3302 126),Z6937,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4914 u20 20) u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1547 u90 90),(R Z5628 u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2401,Z6508,Z2401,Z2401⟩,⟨Z3505,Z7158,Z3505,Z3505⟩⟩,⟨⟨Z679,(R (R (R Z5083 u20 20) u84 84) u90 90),Z679,Z679⟩,⟨Z1749,(R Z5824 u117 117),Z1749,Z1749⟩,⟨Z2642,(R (R Z6700 u55 55) u108 108),Z2642,Z2642⟩,⟨Z3735,Z7367,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z7682 u108 108),(R u1 Z38 1)⟩,⟨(R (R Z941 u20 20) u27 27),Z5271,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1924,Z6138,Z1924,Z1924⟩,⟨(R u121 Z2952 121),Z6861,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4428,(R Z7843 u108 108),(R u7 Z304 7)⟩,⟨(R u57 Z1244 57),Z5513,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6368,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3341,(R Z6978 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z473,Z4967,Z473,Z473⟩,⟨(R (R Z1630 u30 30) u64 64),Z5665,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2463,(R Z6552 u28 28),Z2463,Z2463⟩,⟨Z3550,(R Z7208 u75 75),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5120 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1765,Z5958,Z1765,Z1765⟩,⟨Z2669,Z6741,Z2669,Z2669⟩,⟨Z3780,(R Z7434 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4182 u20 20) u84 84),(R Z7735 u28 28),(R u65 Z70 65)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z5328 u90 90),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z1963,(R Z6208 u75 75),Z1963,Z1963⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6884 u75 75),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4527,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u123 123),Z5543,(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R u91 (R Z1390 u75 75) 91) u123 123)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6416,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3388,(R Z7015 u55 55),Z3388,Z3388⟩⟩,⟨⟨(R (R u76 (R Z595 u75 75) 76) u108 108),Z4989,(R (R u76 (R Z595 u75 75) 76) u108 108),(R (R u76 (R Z595 u75 75) 76) u108 108)⟩,⟨Z1653,Z5715,Z1653,Z1653⟩,⟨(R u57 Z2509 57),Z6610,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3615,(R Z7269 u75 75),Z3615,Z3615⟩⟩,⟨⟨Z774,(R (R (R Z5144 u20 20) u84 84) u117 117),Z774,Z774⟩,⟨Z1821,Z5996,Z1821,Z1821⟩,⟨(R (R Z2718 u84 84) u120 120),Z6777,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3837,(R Z7470 u108 108),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4260 u90 90),(R (R Z7763 u28 28) u108 108),(R (R Z166 u12 12) u20 20)⟩,⟨Z1110,(R Z5352 u90 90),Z1110,Z1110⟩,⟨(R u71 Z2010 71),Z6268,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z6900 u55 55),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4652,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1481,(R Z5594 u117 117),Z1481,Z1481⟩,⟨Z2295,(R Z6456 u28 28),Z2295,Z2295⟩,⟨Z3451,Z7059,Z3451,Z3451⟩⟩,⟨⟨Z641,(R (R Z5060 u20 20) u84 84),Z641,Z641⟩,⟨(R u65 Z1701 65),Z5761,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2582,Z6654,Z2582,Z2582⟩,⟨Z3671,(R Z7316 u108 108),Z3671,Z3671⟩⟩,⟨⟨(R u76 Z801 76),(R (R Z5176 u20 20) u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1837,Z6030,Z1837,Z1837⟩,⟨(R u62 Z2789 62),(R Z6802 u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3878,Z7520,Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3883,(R Z7553 u108 108),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R (R Z5185 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1850,Z6042,Z1850,Z1850⟩,⟨(R u126 Z2818 126),Z6811,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z194,(R Z4274 u90 90),(R Z7783 u108 108),Z194⟩,⟨Z1116,(R Z5361 u90 90),Z1116,Z1116⟩,⟨(R u71 Z2019 71),(R Z6292 u55 55),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3201 126),(R Z6915 u75 75),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4686,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1495,Z5602,Z1495,Z1495⟩,⟨(R (R Z2319 u46 46) u61 61),Z6472,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3458,(R Z7091 u108 108),Z3458,Z3458⟩⟩,⟨⟨Z650,(R (R Z5066 u20 20) u84 84),Z650,Z650⟩,⟨Z1723,Z5768,Z1723,Z1723⟩,⟨Z2596,(R Z6670 u55 55),Z2596,Z2596⟩,⟨Z3696,(R Z7339 u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4079,(R Z7626 u55 55),(R u65 Z27 65)⟩,⟨Z897,Z5251,Z897,Z897⟩,⟨Z1885,(R Z6098 u55 55),Z1885,Z1885⟩,⟨(R u57 Z2935 57),(R Z6843 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z287,Z4392,(R Z7823 u108 108),Z287⟩,⟨(R u56 Z1197 56),(R (R Z5393 u90 90) u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2069,(R Z6333 u108 108),Z2069,Z2069⟩,⟨Z3319,Z6959,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z430 65),(R Z4938 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u63 Z1568 63),Z5638,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u107 Z2428 107),(R Z6518 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3522,(R Z7168 u108 108),Z3522,Z3522⟩⟩,⟨⟨Z689,(R (R Z5105 u20 20) u84 84),Z689,Z689⟩,⟨Z1754,Z5838,Z1754,Z1754⟩,⟨Z2651,(R Z6714 u75 75),Z2651,Z2651⟩,⟨Z3753,(R Z7384 u108 108),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4144 u20 20) u84 84),Z7705,(R u1 Z43 1)⟩,⟨Z1032,(R Z5288 u117 117),Z1032,Z1032⟩,⟨Z1937,(R Z6154 u108 108),Z1937,Z1937⟩,⟨(R u121 Z2961 121),Z6866,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4443,(R (R Z7850 u55 55) u108 108),(R u7 Z310 7)⟩,⟨(R u121 Z1279 121),Z5519,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6380,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3357,Z6990,Z3357,Z3357⟩⟩,⟨⟨(R Z491 u90 90),Z4973,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1638,Z5687,Z1638,Z1638⟩,⟨(R (R Z2480 u46 46) u64 64),Z6574,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3570,(R Z7236 u75 75),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5127 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1790 u43 43),Z5972,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u56 Z2678 56),(R Z6750 u75 75),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3805,(R Z7448 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4199,(R Z7749 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R Z5334 u90 90),Z1088,Z1088⟩,⟨(R Z1974 u110 110),(R Z6224 u75 75),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3079,Z6889,Z3079,Z3079⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4575 u117 117),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u91 (R u76 Z1430 76) 91),Z5560,(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6426,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3422,Z7020,Z3422,Z3422⟩⟩,⟨⟨Z606,(R Z5008 u117 117),Z606,Z606⟩,⟨Z1658,Z5730,Z1658,Z1658⟩,⟨(R u121 Z2535 121),(R Z6628 u55 55),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3620,(R Z7276 u75 75),Z3620,Z3620⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5152 u20 20) u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1826,Z6008,Z1826,Z1826⟩,⟨(R (R Z2741 u55 55) u61 61),Z6785,(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩,⟨Z3861,(R Z7482 u55 55),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3907,(R Z7584 u108 108),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R Z5198 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1857,Z6056,Z1857,Z1857⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6818,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4306 u90 90),Z7798,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1124,(R Z5367 u90 90),Z1124,Z1124⟩,⟨Z2024,Z6308,Z2024,Z2024⟩,⟨(R u126 Z3208 126),Z6923,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4904 u20 20) u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1499,Z5610,Z1499,Z1499⟩,⟨Z2336,Z6486,Z2336,Z2336⟩,⟨Z3472,Z7143,Z3472,Z3472⟩⟩,⟨⟨Z654,(R (R Z5071 u20 20) u84 84),Z654,Z654⟩,⟨Z1735,Z5777,Z1735,Z1735⟩,⟨Z2608,Z6682,Z2608,Z2608⟩,⟨Z3712,(R Z7352 u55 55),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4107 u117 117),Z7636,(R u65 Z31 65)⟩,⟨(R Z913 u84 84),Z5260,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1902,Z6112,Z1902,Z1902⟩,⟨(R u57 Z2941 57),(R Z6852 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z291,(R Z4407 u117 117),(R Z7828 u108 108),Z291⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5401 u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2078,(R Z6348 u55 55),Z2078,Z2078⟩,⟨Z3323,Z6965,Z3323,Z3323⟩⟩,⟨⟨Z446,(R Z4942 u90 90),Z446,Z446⟩,⟨(R u91 Z1585 91),(R Z5648 u117 117),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u107 Z2434 107),(R Z6530 u55 55),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3531,(R (R Z7184 u75 75) u108 108),Z3531,Z3531⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z5110 u20 20) u84 84),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1758,(R Z5848 u117 117),Z1758,Z1758⟩,⟨(R Z2660 u123 123),Z6719,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3759,(R Z7393 u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4166 u20 20) u84 84),Z7715,(R u65 Z63 65)⟩,⟨Z1047,(R Z5294 u117 117),Z1047,Z1047⟩,⟨(R Z1949 u46 46),(R Z6172 u75 75),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2965,Z6872,Z2965,Z2965⟩⟩,⟨⟨(R u7 Z315 7),(R Z4455 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1312 u28 28),(R Z5528 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2136,Z6390,Z2136,Z2136⟩,⟨Z3375,(R (R Z6997 u28 28) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z518 u12 12) u27 27) u43 43),Z4979,(R (R (R Z518 u12 12) u27 27) u43 43),(R (R (R Z518 u12 12) u27 27) u43 43)⟩,⟨Z1643,Z5693,Z1643,Z1643⟩,⟨Z2500,(R Z6586 u108 108),Z2500,Z2500⟩,⟨Z3594,(R (R (R Z7253 u28 28) u75 75) u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5133 u20 20) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u107 Z1799 107),Z5980,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2695,(R Z6759 u75 75),Z2695,Z2695⟩,⟨Z3823,Z7456,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4215,(R (R Z7753 u28 28) u55 55),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1102 u30 30),(R Z5341 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1981 7),Z6234,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6893,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4623,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1461,Z5579,Z1461,Z1461⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u123 123),(R Z6434 u108 108),(R (R u107 (R Z2241 u75 75) 107) u123 123),(R (R u107 (R Z2241 u75 75) 107) u123 123)⟩,⟨Z3428,(R Z7026 u55 55),Z3428,Z3428⟩⟩,⟨⟨Z623,Z5030,Z623,Z623⟩,⟨(R u1 Z1672 1),Z5736,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),(R Z6638 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,(R Z7285 u75 75),Z3644,Z3644⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z5166 u20 20) u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1830,(R Z6016 u108 108),Z1830,Z1830⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6792 u55 55),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3866,Z7494,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4059 u90 90),(R Z7608 u108 108),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R Z5206 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1867,Z6068,Z1867,Z1867⟩,⟨(R u56 Z2891 56),Z6830,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4371,Z7806,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1128,(R Z5374 u90 90),Z1128,Z1128⟩,⟨(R u56 Z2042 56),Z6316,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z6931 u55 55),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4909 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1541 126),Z5615,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2345 u110 110),Z6500,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3500,(R Z7154 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5080 u20 20) u84 84) u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1743,Z5818,Z1743,Z1743⟩,⟨Z2613,(R Z6690 u108 108),Z2613,Z2613⟩,⟨Z3729,(R Z7360 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4122 u20 20) u84 84),(R Z7663 u108 108),Z35⟩,⟨Z917,Z5266,Z917,Z917⟩,⟨(R Z1921 u117 117),Z6122,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6857,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z296,Z4416,(R Z7836 u55 55),Z296⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z5509,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R Z2082 u120 120),Z6358,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3333,Z6971,Z3333,Z3333⟩⟩,⟨⟨(R Z464 u12 12),(R Z4947 u90 90),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1614,(R Z5659 u117 117),Z1614,Z1614⟩,⟨Z2454,(R Z6542 u28 28),Z2454,Z2454⟩,⟨Z3546,(R Z7197 u75 75),Z3546,Z3546⟩⟩,⟨⟨Z705,(R (R Z5116 u20 20) u84 84),Z705,Z705⟩,⟨Z1762,Z5926,Z1762,Z1762⟩,⟨Z2666,Z6725,Z2666,Z2666⟩,⟨Z3764,(R Z7413 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4172 u20 20) u84 84),(R Z7727 u108 108),(R u65 Z67 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5303 u117 117),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z1954,(R Z6188 u75 75),Z1954,Z1954⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6878 u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4523,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u91 Z1372 91),Z5536,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2159 u46 46),Z6404,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3384,(R Z7012 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z589 76),Z4985,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1650,Z5709,Z1650,Z1650⟩,⟨(R Z2504 u110 110),(R Z6600 u55 55),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3611,(R Z7263 u75 75),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5140 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1818,(R Z5990 u28 28),Z1818,Z1818⟩,⟨(R (R Z2714 u84 84) u120 120),Z6772,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3829,(R Z7464 u108 108),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4240 u117 117),(R Z7760 u28 28),(R Z163 u12 12)⟩,⟨Z1106,(R Z5346 u90 90),Z1106,Z1106⟩,⟨(R u7 Z1992 7),Z6252,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3121 u108 108) u123 123),(R Z6897 u108 108),(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R u7 Z341 7),Z4642,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5591,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2259,(R Z6448 u55 55),Z2259,Z2259⟩,⟨Z3446,(R Z7036 u55 55),Z3446,Z3446⟩⟩,⟨⟨Z631,Z5045,Z631,Z631⟩,⟨(R u65 Z1695 65),(R Z5743 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2576,Z6648,Z2576,Z2576⟩,⟨Z3651,(R Z7303 u108 108),Z3651,Z3651⟩⟩,⟨⟨Z798,(R (R Z5172 u20 20) u84 84),Z798,Z798⟩,⟨Z1834,Z6024,Z1834,Z1834⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6799,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3875,Z7510,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4071,Z7616,(R u65 Z23 65)⟩,⟨Z859,Z5239,Z859,Z859⟩,⟨Z1871,Z6082,Z1871,Z1871⟩,⟨(R (R u56 (R Z2900 u55 55) 56) u64 64),(R Z6835 u108 108),(R (R u56 (R Z2900 u55 55) 56) u64 64),(R (R u56 (R Z2900 u55 55) 56) u64 64)⟩⟩,⟨⟨Z269,Z4380,Z7815,Z269⟩,⟨(R u7 Z1141 7),(R Z5380 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2057,Z6324,Z2057,Z2057⟩,⟨(R u126 Z3303 126),(R Z6942 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4915 u20 20) u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1553,Z5630,Z1553,Z1553⟩,⟨(R u63 Z2404 63),Z6510,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3506,(R Z7159 u108 108),Z3506,Z3506⟩⟩,⟨⟨Z680,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),Z680,Z680⟩,⟨Z1750,Z5826,Z1750,Z1750⟩,⟨Z2643,(R Z6708 u55 55),Z2643,Z2643⟩,⟨Z3737,Z7368,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4135 u20 20) u84 84),(R Z7692 u28 28),(R u1 Z39 1)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5273 u117 117),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1925,Z6142,Z1925,Z1925⟩,⟨(R u121 Z2953 121),(R Z6862 u55 55),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4430,(R Z7844 u108 108),(R u7 Z305 7)⟩,⟨(R u57 Z1245 57),Z5514,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2115 121),Z6370,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3351,Z6980,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z477 76),Z4968,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5668 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2472,(R (R Z6554 u28 28) u108 108),Z2472,Z2472⟩,⟨Z3563,(R (R Z7211 u75 75) u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5121 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1771,Z5960,Z1771,Z1771⟩,⟨(R u56 Z2671 56),Z6743,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3782,Z7437,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4183 u20 20) u84 84),(R Z7739 u28 28),(R u65 Z71 65)⟩,⟨Z1076,(R Z5329 u90 90),Z1076,Z1076⟩,⟨Z1966,(R Z6212 u75 75),Z1966,Z1966⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6885,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4539 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),Z5544,(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩,⟨(R (R Z2185 u108 108) u110 110),Z6418,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3412,Z7016,Z3412,Z3412⟩⟩,⟨⟨(R (R u76 (R Z596 u75 75) 76) u108 108),Z4995,(R (R u76 (R Z596 u75 75) 76) u108 108),(R (R u76 (R Z596 u75 75) 76) u108 108)⟩,⟨Z1654,Z5725,Z1654,Z1654⟩,⟨(R u57 Z2512 57),(R Z6614 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3616,(R Z7270 u75 75),Z3616,Z3616⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5146 u20 20) u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1822,Z5998,Z1822,Z1822⟩,⟨Z2726,(R Z6778 u55 55),Z2726,Z2726⟩,⟨Z3854,Z7472,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4262 u90 90),(R (R (R Z7765 u28 28) u55 55) u108 108),(R u76 Z178 76)⟩,⟨Z1112,(R Z5353 u90 90),Z1112,Z1112⟩,⟨(R u71 Z2012 71),Z6269,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3195 126),(R Z6905 u75 75),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4654,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1484,Z5596,Z1484,Z1484⟩,⟨Z2306,Z6460,Z2306,Z2306⟩,⟨Z3452,(R Z7064 u108 108),Z3452,Z3452⟩⟩,⟨⟨Z644,(R (R Z5061 u20 20) u84 84),Z644,Z644⟩,⟨(R u65 Z1703 65),Z5762,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2585,Z6656,Z2585,Z2585⟩,⟨Z3675,(R Z7328 u108 108),Z3675,Z3675⟩⟩,⟨⟨(R u76 Z802 76),(R (R Z5178 u20 20) u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1838,Z6032,Z1838,Z1838⟩,⟨(R u62 Z2790 62),Z6804,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3879,(R Z7526 u28 28),Z3879,Z3879⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33502 ok33502)
