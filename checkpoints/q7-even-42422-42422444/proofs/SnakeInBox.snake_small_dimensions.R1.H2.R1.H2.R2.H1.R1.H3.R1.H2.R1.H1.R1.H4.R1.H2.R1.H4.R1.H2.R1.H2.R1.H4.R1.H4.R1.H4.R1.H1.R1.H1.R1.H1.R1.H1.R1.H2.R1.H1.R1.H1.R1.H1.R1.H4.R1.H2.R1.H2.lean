import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s22639 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125351036813323) (lf 90117) (lf 90117)) (node (lf 11745452195) (lf 136354072559706) (lf 11745452195) (lf 11745452195)) (node (lf 52232641470487) (lf 828743704423596040) (lf 52232641470487) (lf 52232641470487)) (node (lf 141304358887615) (lf 936849889374634032) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1269899) (lf 1144016568389681163) (lf 1269899) (lf 1269899)) (node (lf 16644571321) (lf 126450682740788) (lf 16644571321) (lf 16644571321)) (node (lf 1153045214430691536) (lf 972859992279531532) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3195179)) (node (node (lf 1220629) (lf 102265050841116) (lf 1220629) (lf 1220629)) (node (lf 6644342851) (lf 1144019866924613686) (lf 6644342851) (lf 6644342851)) (node (lf 15906463915) (lf 6493992585651732906004) (lf 15906463915) (lf 15906463915)) (lf 3490135)) (node (node (lf 253979) (lf 15435874348) (lf 253979) (lf 253979)) (node (lf 42336231399437) (lf 1026940568519524436) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 7453250302382673575962) (lf 1859763) (lf 1859763)) (lf 918820094950866972))) (node (node (node (lf 1204359) (lf 9328820276) (lf 1204359) (lf 1204359)) (node (lf 4228259887) (lf 123151745187884) (lf 4228259887) (lf 4228259887)) (node (lf 122610245001371) (lf 828753600028393480) (lf 122610245001371) (lf 122610245001371)) (node (lf 17248821441) (lf 1044939579503476798) (lf 17248821441) (lf 17248821441))) (node (node (lf 253969) (lf 1144019866924613643) (lf 253969) (lf 253969)) (node (lf 855787295844155546) (lf 1035933474257109044) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 55531981545509) (lf 7305658327697637818380) (lf 55531981545509) (lf 55531981545509)) (lf 3506485)) (node (node (lf 5838921751) (lf 1035913683047645212) (lf 5838921751) (lf 5838921751)) (node (lf 15369543875) (lf 1117015860944044086) (lf 15369543875) (lf 15369543875)) (node (lf 7315497005) (lf 7674755343157132083220) (lf 7315497005) (lf 7315497005)) (lf 3457381)) (node (node (lf 6510092319) (lf 12885426230) (lf 6510092319) (lf 6510092319)) (node (lf 8707854107422429315212) (lf 1035953265466703958) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523800631) (lf 8560226083593100328986) (lf 8523800631) (lf 8523800631)) (lf 425995))) (node (node (node (lf 4630618117) (lf 105562176487478) (lf 4630618117) (lf 4630618117)) (node (lf 1450033) (lf 1008908577555300396) (lf 1450033) (lf 1450033)) (node (lf 53332690001999) (lf 972881982243979272) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178765) (lf 1071984267011932264) (lf 3178765) (lf 3178765))) (node (node (lf 7600842271574581133446) (lf 139647037456468) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 96111964126363120197550110) (lf 123151745466420) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 57731273482279) (lf 7453340366678639755276) (lf 57731273482279) (lf 57731273482279)) (lf 3375425)) (node (node (lf 85232590957989897410068490) (lf 1026906483658768412) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13356277897) (lf 8412697184591615311930) (lf 13356277897) (lf 13356277897)) (node (lf 1144045712428351662) (lf 7453250300183650320406) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3449251)) (node (node (lf 11476967587) (lf 139650460008506) (lf 11476967587) (lf 11476967587)) (node (lf 16040714443) (lf 1071933685383413772) (lf 16040714443) (lf 16040714443)) (node (lf 136905775325369) (lf 882806693175001126) (lf 136905775325369) (lf 136905775325369)) (lf 14630469643))) (node (node (node (lf 188423) (lf 139646432886795) (lf 188423) (lf 188423)) (node (lf 3959873587) (lf 125351037157420) (lf 3959873587) (lf 3959873587)) (node (lf 1144037465621479630) (lf 6124985642184786214924) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3293467)) (node (node (lf 14026940553) (lf 1144034161180262490) (lf 14026940553) (lf 14026940553)) (node (lf 1581121) (lf 1117019159478976564) (lf 1581121) (lf 1581121)) (node (lf 8781695141208057757862) (lf 8560289126291302236172) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3457357)) (node (node (lf 15944730714125) (lf 8412697168098940895260) (lf 15944730714125) (lf 15944730714125)) (node (lf 1044953874766020804) (lf 1035940071327039564) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 974899) (lf 7674755344256643710998) (lf 974899) (lf 974899)) (lf 3441023)) (node (node (lf 125355399856260) (lf 704596) (lf 125355399856260) (lf 125355399856260)) (node (lf 15101206673) (lf 101166076616740) (lf 15101206673) (lf 15101206673)) (node (lf 2105565) (lf 8781587019075087368230) (lf 2105565) (lf 2105565)) (lf 9060139052)))) (node (node (node (node (lf 155659) (lf 3624304651) (lf 155659) (lf 155659)) (node (lf 26941055131685) (lf 136354475212896) (lf 26941055131685) (lf 26941055131685)) (node (lf 12618104419007622332438) (lf 8559955857719852957704) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140204310257855) (lf 1071957878195994672) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 42334217805837) (lf 105562445086784) (lf 42334217805837) (lf 42334217805837)) (node (lf 1531963) (lf 918836583665713204) (lf 1531963) (lf 1531963)) (node (lf 6913024067) (lf 828747003226963980) (lf 6913024067) (lf 6913024067)) (lf 3375405)) (node (node (lf 5704491029) (lf 10469687324) (lf 5704491029) (lf 5704491029)) (node (lf 14161584323) (lf 1026932871938015286) (lf 14161584323) (lf 14161584323)) (node (lf 15235375275) (lf 828753600833699860) (lf 15235375275) (lf 15235375275)) (lf 3440987)) (node (node (lf 4228112411) (lf 12482723892) (lf 4228112411) (lf 4228112411)) (node (lf 12249124496039062568972) (lf 1026943867054456916) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 958565) (lf 7453277323980437848090) (lf 958565) (lf 958565)) (lf 85771235786780))) (node (node (node (lf 1597579) (lf 119852807651335) (lf 1597579) (lf 1597579)) (node (lf 4228243495) (lf 139646432870444) (lf 4228243495) (lf 4228243495)) (node (lf 999920078253801626) (lf 7453250292487068925960) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260675) (lf 1044943977549987910) (lf 3260675) (lf 3260675))) (node (node (lf 1302673) (lf 1026932874555457612) (lf 1302673) (lf 1302673)) (node (lf 12685107357) (lf 981896874993221684) (lf 12685107357) (lf 12685107357)) (node (lf 107598678076773038304280612) (lf 8781397853597086302220) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424567)) (node (node (lf 10134634630) (lf 837755296490618908) (lf 10134634630) (lf 10134634630)) (node (lf 15369543813) (lf 1144050653250650166) (lf 15369543813) (lf 15369543813)) (node (lf 1957999) (lf 999917874464931860) (lf 1957999) (lf 1957999)) (lf 3457383)) (node (node (lf 532497) (lf 14630469686) (lf 532497) (lf 532497)) (node (lf 6376005711) (lf 8412724223781565628506) (lf 6376005711) (lf 6376005711)) (node (lf 17114800375) (lf 7453232293481722200100) (lf 17114800375) (lf 17114800375)) (lf 1138742))) (node (node (node (lf 9463472261) (lf 9060384822) (lf 9463472261) (lf 9463472261)) (node (lf 4362477613) (lf 918839882200645676) (lf 4362477613) (lf 4362477613)) (node (lf 52232909938767) (lf 7674755336560062316552) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326221) (lf 7674755366246876266558) (lf 3326221) (lf 3326221))) (node (node (lf 3288473613) (lf 119856096297046) (lf 3288473613) (lf 3288473613)) (node (lf 106115691405471) (lf 139646433148980) (lf 106115691405471) (lf 106115691405471)) (node (lf 56631493189671) (lf 7453376395475658784780) (lf 56631493189671) (lf 56631493189671)) (lf 3522881)) (node (node (lf 120407060603027) (lf 864776895999770652) (lf 120407060603027) (lf 120407060603027)) (node (lf 15638143175) (lf 9150503900445091135552) (lf 15638143175) (lf 15638143175)) (node (lf 7449944145) (lf 891813891356016662) (lf 7449944145) (lf 7449944145)) (lf 3187075)) (node (node (lf 12013854883) (lf 123158187999296) (lf 12013854883) (lf 12013854883)) (node (lf 1712209) (lf 134702523645972) (lf 1712209) (lf 1712209)) (node (lf 136904835801273) (lf 118759605190694) (lf 136904835801273) (lf 136904835801273)) (lf 15301640203))) (node (node (node (lf 1237127) (lf 102263641767994) (lf 1237127) (lf 1237127)) (node (lf 12550824083) (lf 1117015860944044076) (lf 12550824083) (lf 12550824083)) (node (lf 1144037465621381278) (lf 7231790286609372577804) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3490077)) (node (node (lf 1812111379) (lf 1117015860944044043) (lf 1812111379) (lf 1812111379)) (node (lf 106115691389105) (lf 918836583665713206) (lf 106115691389105) (lf 106115691389105)) (node (lf 1908841) (lf 6124994653782087483412) (lf 1908841) (lf 1908841)) (lf 3244369)) (node (node (lf 103914386186389) (lf 8486529180390187106332) (lf 103914386186389) (lf 103914386186389)) (node (lf 1663051) (lf 1117004865827684428) (lf 1663051) (lf 1663051)) (node (lf 811091) (lf 8781559988681230073878) (lf 811091) (lf 811091)) (lf 10469212171)) (node (node (lf 10847144907794593103878) (lf 15435874388) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6107603027) (lf 118759067967536) (lf 6107603027) (lf 6107603027)) (node (lf 2007229) (lf 909828291207708714) (lf 2007229) (lf 2007229)) (lf 102263641554988)))) (node (node (node (node (lf 548899) (lf 105562176487476) (lf 548899) (lf 548899)) (node (lf 59926403964941) (lf 139653278580836) (lf 59926403964941) (lf 59926403964941)) (node (lf 52232909840411) (lf 7674521149379438624776) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153061708849987774) (lf 7453376415266868084784) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 112709673787525) (lf 981890280943468608) (lf 112709673787525) (lf 112709673787525)) (node (lf 11585104751532957843482) (lf 1026922976333217844) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15369789635) (lf 7674539165976971395084) (lf 15369789635) (lf 15369789635)) (lf 3506477)) (node (node (lf 46732801122309) (lf 126454307012636) (lf 46732801122309) (lf 46732801122309)) (node (lf 15235342531) (lf 125351037141046) (lf 15235342531) (lf 15235342531)) (node (lf 129757540335786) (lf 7674611227969055965204) (lf 129757540335786) (lf 129757540335786)) (lf 3375457)) (node (node (lf 6375858207) (lf 704564) (lf 6375858207) (lf 6375858207)) (node (lf 112713566560397) (lf 1117019159478976596) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007269) (lf 936849887898239002) (lf 2007269) (lf 2007269)) (lf 981870490002604060))) (node (node (node (lf 7158066364012550996100) (lf 136347495333895) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819243183) (lf 5771804716) (lf 12819243183) (lf 12819243183)) (node (lf 14832853197) (lf 891813890416492552) (lf 14832853197) (lf 14832853197)) (node (lf 3482023) (lf 118761215950928) (lf 3482023) (lf 3482023))) (node (node (lf 1433739) (lf 9328836692) (lf 1433739) (lf 1433739)) (node (lf 35738356244535) (lf 1144026463994478644) (lf 35738356244535) (lf 35738356244535)) (node (lf 128108474179749) (lf 7453277316283856453644) (lf 128108474179749) (lf 128108474179749)) (lf 3440955)) (node (node (lf 188425) (lf 981870486713958428) (lf 188425) (lf 188425)) (node (lf 12027736546106338197510) (lf 918836584202731578) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8523735119) (lf 8559982887014198624278) (lf 8523735119) (lf 8523735119)) (lf 3482023)) (node (node (lf 1335331) (lf 16643981366) (lf 1335331) (lf 1335331)) (node (lf 6375989319) (lf 9371981942711529554020) (lf 6375989319) (lf 6375989319)) (node (lf 2039929) (lf 8191147092427720228900) (lf 2039929) (lf 2039929)) (lf 12886040640))) (node (node (node (lf 10000375941) (lf 5771804683) (lf 10000375941) (lf 10000375941)) (node (lf 12886352046) (lf 981896874993221676) (lf 12886352046) (lf 12886352046)) (node (lf 69825364418591) (lf 972891877848776712) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260687) (lf 8191264204709729747014) (lf 3260687) (lf 3260687))) (node (node (lf 5435957257) (lf 125351037157387) (lf 5435957257) (lf 5435957257)) (node (lf 140200551866543) (lf 1117012562409111604) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407277777123) (lf 7674755338759085572108) (lf 131407277777123) (lf 131407277777123)) (lf 3162439)) (node (node (lf 6862900449933387776138) (lf 9150503880653881835548) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14027366537) (lf 1026926274868330560) (lf 14027366537) (lf 14027366537)) (node (lf 7047094321) (lf 999900282413105174) (lf 7047094321) (lf 7047094321)) (lf 3416479)) (node (node (lf 8338730055520019054755) (lf 139650862661696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6510223377) (lf 855766400827375638) (lf 6510223377) (lf 6510223377)) (node (lf 9187586568371679461560) (lf 7453340380972290916390) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 16644104312))) (node (node (node (lf 1188959098322862084) (lf 102263910219834) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11363716796102272647188) (lf 102258474139700) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 193520556818512) (lf 972858892767887372) (lf 193520556818512) (lf 193520556818512)) (lf 3227941)) (node (node (lf 10403094675) (lf 1117018061242564708) (lf 10403094675) (lf 10403094675)) (node (lf 869299194305118384) (lf 1026922976333217846) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8121032805) (lf 7453160227091591118868) (lf 8121032805) (lf 8121032805)) (lf 3391829)) (node (node (lf 121506572181645) (lf 12482723884) (lf 121506572181645) (lf 121506572181645)) (node (lf 14698520779) (lf 8486529206778466173004) (lf 14698520779) (lf 14698520779)) (node (lf 2023669) (lf 1071975468637208598) (lf 2023669) (lf 2023669)) (lf 85770967089180)) (node (node (lf 126455045701766) (lf 15033172054) (lf 126455045701766) (lf 126455045701766)) (node (lf 14698569875) (lf 118761215451216) (lf 14698569875) (lf 14698569875)) (node (lf 1153055660864929980) (lf 7453376411968333201450) (lf 1153055660864929980) (lf 1153055660864929980)) (lf 112155286667275)))) (node (node (node (node (lf 1204357) (lf 112155286732811) (lf 1204357) (lf 1204357)) (node (lf 11068532857727317475340) (lf 105557411659820) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12765696388194831515674) (lf 6272631650169745866760) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17249067233) (lf 1044953872617766960) (lf 17249067233) (lf 17249067233))) (node (node (lf 7526974222789667537028) (lf 1026926277217255488) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015911211163) (lf 105558753935412) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859779) (lf 8781343810401557757964) (lf 1859779) (lf 1859779)) (lf 3375413)) (node (node (lf 10000416900) (lf 85765531205660) (lf 10000416900) (lf 10000416900)) (node (lf 1613893) (lf 1008926169741606966) (lf 1613893) (lf 1613893)) (node (lf 893005) (lf 7453340371076686266388) (lf 893005) (lf 893005)) (lf 3514795)) (node (node (lf 12819095703) (lf 15435874356) (lf 12819095703) (lf 12819095703)) (node (lf 8707854109071898132676) (lf 1026940568519524438) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121147479) (lf 972888580521803802) (lf 8121147479) (lf 8121147479)) (lf 1144000076319801372))) (node (node (node (lf 2483101701) (lf 139647305891892) (lf 2483101701) (lf 2483101701)) (node (lf 16040452267) (lf 139646432886828) (lf 16040452267) (lf 16040452267)) (node (lf 14832738461) (lf 999900281473581064) (lf 14832738461) (lf 14832738461)) (node (lf 3178761) (lf 122060287705182) (lf 3178761) (lf 3178761))) (node (node (lf 1695879) (lf 125353386082388) (lf 1695879) (lf 1695879)) (node (lf 69823350956087) (lf 126450682986548) (lf 69823350956087) (lf 69823350956087)) (node (lf 9003056068993060733092) (lf 936849886958714892) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3211583)) (node (node (lf 50031738724379) (lf 1144000075715215388) (lf 50031738724379) (lf 50031738724379)) (node (lf 15503843527) (lf 1035930175722389562) (lf 15503843527) (lf 15503843527)) (node (lf 17114718415) (lf 7453232285785140805654) (lf 17114718415) (lf 17114718415)) (lf 3252619)) (node (node (lf 3422871587) (lf 119859250413626) (lf 3422871587) (lf 3422871587)) (node (lf 14966989007) (lf 666609718919331852) (lf 14966989007) (lf 14966989007)) (node (lf 206716307144808) (lf 7453340379872779288612) (lf 206716307144808) (lf 206716307144808)) (lf 1106006))) (node (node (node (lf 13221666949) (lf 123151745204235) (lf 13221666949) (lf 13221666949)) (node (lf 12886352016) (lf 119852807913516) (lf 12886352016) (lf 12886352016)) (node (lf 140202833862863) (lf 8781650052977196253192) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277079) (lf 8191291228506517274698) (lf 3277079) (lf 3277079))) (node (node (lf 9731940489) (lf 139647037456470) (lf 9731940489) (lf 9731940489)) (node (lf 1144019871287689374) (lf 1144037459110920244) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 131407143526599) (lf 8781559983183671934988) (lf 131407143526599) (lf 131407143526599)) (lf 3244363)) (node (node (lf 8043618172539877081226) (lf 1035913683047972892) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15638143185) (lf 9150593972437638709312) (lf 15638143185) (lf 15638143185)) (node (lf 1657384043480219696) (lf 7674728322658879438870) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 3539325)) (node (node (lf 11074289796) (lf 123158993305676) (lf 11074289796) (lf 11074289796)) (node (lf 15101206735) (lf 118757323137046) (lf 15101206735) (lf 15101206735)) (node (lf 1007675) (lf 8191246172719034187814) (lf 1007675) (lf 1007675)) (lf 17046683659))) (node (node (node (lf 221195) (lf 1026922976333217803) (lf 221195) (lf 221195)) (node (lf 11437512784544503578646) (lf 5771804724) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 141302345490641) (lf 5682272791614206427148) (lf 141302345490641) (lf 141302345490641)) (lf 3227943)) (node (node (lf 12013723795) (lf 1144050653854679160) (lf 12013723795) (lf 12013723795)) (node (lf 1153027620231119024) (lf 981890277923356726) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16712016101) (lf 6125012668180596998164) (lf 16712016101) (lf 16712016101)) (lf 3539285)) (node (node (lf 990895282651873420) (lf 704556) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1679437) (lf 125351037157460) (lf 1679437) (lf 1679437)) (node (lf 2023651) (lf 7453232287984164061210) (lf 2023651) (lf 2023651)) (lf 85765531074571)) (node (node (lf 90067113590792198824411146) (lf 17046683734) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1531287650685304852) (lf 6493884492663606050824) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 14093884496544902529086) (lf 855785096081817648) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 119852807585803))))) (node (node (node (node (node (lf 155653) (lf 125353654517804) (lf 155653) (lf 155653)) (node (lf 12550791339) (lf 139652607492186) (lf 12550791339) (lf 12550791339)) (node (lf 52232641372183) (lf 7453151213295266594824) (lf 52232641372183) (lf 52232641372183)) (node (lf 141304358756543) (lf 118759605272624) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1400971) (lf 918839882200645643) (lf 1400971) (lf 1400971)) (node (lf 2031801) (lf 136347495350324) (lf 2031801) (lf 2031801)) (node (lf 1859683) (lf 6125012663782550487052) (lf 1859683) (lf 1859683)) (lf 3244331)) (node (node (lf 5704425491) (lf 105563585773596) (lf 5704425491) (lf 5704425491)) (node (lf 5033746499) (lf 112155958018102) (lf 5033746499) (lf 5033746499)) (node (lf 16040878283) (lf 7453223277486374420500) (lf 16040878283) (lf 16040878283)) (lf 3539287)) (node (node (lf 516127) (lf 16643981356) (lf 516127) (lf 516127)) (node (lf 44535388872717) (lf 1035947767908483156) (lf 44535388872717) (lf 44535388872717)) (node (lf 1728691) (lf 7674611231267590848538) (lf 1728691) (lf 1728691)) (lf 918820095219302428))) (node (node (node (lf 1335431) (lf 9060401204) (lf 1335431) (lf 1335431)) (node (lf 7449485359) (lf 125351036878892) (lf 7449485359) (lf 7449485359)) (node (lf 120410684874907) (lf 7453232278088559411208) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162371) (lf 1071961177267748926) (lf 3162371) (lf 3162371))) (node (node (lf 81605370723245044590002182) (lf 112159514869836) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 846779546229620890) (lf 1116998268757737524) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 57731139018789) (lf 7453232280287582666764) (lf 57731139018789) (lf 57731139018789)) (lf 3522869)) (node (node (lf 84023517546408279781031942) (lf 1116978477548273692) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 125907840311491) (lf 1144037459110920246) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941733) (lf 8191264177221939052564) (lf 1941733) (lf 1941733)) (lf 3506533)) (node (node (lf 532509) (lf 13690830902) (lf 532509) (lf 532509)) (node (lf 8707854109071898083468) (lf 1144039658134208598) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986798679) (lf 8781587012478017601562) (lf 7986798679) (lf 7986798679)) (lf 1138740))) (node (node (node (lf 2483200005) (lf 105557411676171) (lf 2483200005) (lf 2483200005)) (node (lf 35737416622125) (lf 1026922976333217836) (lf 35737416622125) (lf 35737416622125)) (node (lf 69825498701911) (lf 7453367386077380771848) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195149) (lf 7453367415764194721854) (lf 3195149) (lf 3195149))) (node (node (lf 1187857) (lf 139646433132555) (lf 1187857) (lf 1187857)) (node (lf 96114251527134608856891422) (lf 125351037157428) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 61029942616135) (lf 7674701295563557027852) (lf 61029942616135) (lf 61029942616135)) (lf 3408193)) (node (node (lf 102815008792731) (lf 8043618171436002656284) (lf 102815008792731) (lf 102815008792731)) (node (lf 14564335815) (lf 9371927876426256826426) (lf 14564335815) (lf 14564335815)) (node (lf 7449976937) (lf 972870988067061782) (lf 7449976937) (lf 7449976937)) (lf 3473785)) (node (node (lf 12013838499) (lf 12885590080) (lf 12013838499) (lf 12013838499)) (node (lf 14966972615) (lf 675621316220600340) (lf 14966972615) (lf 14966972615)) (node (lf 141303956185305) (lf 891813892429758502) (lf 141303956185305) (lf 141303956185305)) (lf 14630871130))) (node (node (node (lf 319495) (lf 864793392096739386) (lf 319495) (lf 319495)) (node (lf 3691405347) (lf 136347495612460) (lf 3691405347) (lf 3691405347)) (node (lf 1008928926708908190) (lf 6272559594774731063308) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3391773)) (node (node (lf 14027202705) (lf 1144034160575987723) (lf 14027202705) (lf 14027202705)) (node (lf 4362592305) (lf 1144040757645852724) (lf 4362592305) (lf 4362592305)) (node (lf 9076843046387410583718) (lf 8781650055176219508748) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490125)) (node (node (lf 1946329101) (lf 8486484144393913319452) (lf 1946329101) (lf 1946329101)) (node (lf 972891882010476680) (lf 1117004865827668044) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1007715) (lf 972888580253368342) (lf 1007715) (lf 1007715)) (lf 3506559)) (node (node (lf 15302172804) (lf 14630469716) (lf 15302172804) (lf 15302172804)) (node (lf 1008921229322190992) (lf 909820591472197674) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105533) (lf 8560289140584953397286) (lf 2105533) (lf 2105533)) (lf 3624239115)))) (node (node (node (node (lf 286731) (lf 9328574516) (lf 286731) (lf 286731)) (node (lf 26941055131661) (lf 139653010145376) (lf 26941055131661) (lf 26941055131661)) (node (lf 16711950553) (lf 828744803935240200) (lf 16711950553) (lf 16711950553)) (node (lf 140203773386943) (lf 7453340386469849055280) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 80999653353768227677749252) (lf 105562176667712) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638576050203) (lf 102260219002932) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913024035) (lf 7010456379322219577356) (lf 6913024035) (lf 6913024035)) (lf 3391789)) (node (node (lf 5704425477) (lf 119857237147676) (lf 5704425477) (lf 5704425477)) (node (lf 15235326147) (lf 1117004865827602486) (lf 15235326147) (lf 15235326147)) (node (lf 130857723248842) (lf 7453232284685629177876) (lf 130857723248842) (lf 130857723248842)) (lf 3490139)) (node (node (lf 6375596059) (lf 12885426228) (lf 6375596059) (lf 6375596059)) (node (lf 12249124497688531337228) (lf 1035953265466703956) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 958549) (lf 7674638252865355120666) (lf 958549) (lf 958549)) (lf 85770967367708))) (node (node (node (lf 1335443) (lf 119852807651339) (lf 1335443) (lf 1335443)) (node (lf 7449468967) (lf 102258474139692) (lf 7449468967) (lf 7449468967)) (node (lf 990912328639266970) (lf 828759097586614280) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293443) (lf 1071965575314260038) (lf 3293443) (lf 3293443))) (node (node (lf 1433745) (lf 1144026463994478603) (lf 1433745) (lf 1433745)) (node (lf 12953559197) (lf 1026932871938015284) (lf 12953559197) (lf 12953559197)) (node (lf 107598678076771388835266596) (lf 7305676342096147333132) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522871)) (node (node (lf 10604437638) (lf 864776894657495068) (lf 10604437638) (lf 10604437638)) (node (lf 125907840311429) (lf 864793388674187322) (lf 125907840311429) (lf 125907840311429)) (node (lf 8523735143) (lf 1044953870738718740) (lf 8523735143) (lf 8523735143)) (lf 3285391)) (node (node (lf 794689) (lf 15033172022) (lf 794689) (lf 794689)) (node (lf 7449747535) (lf 8486511200076538052698) (lf 7449747535) (lf 7449747535)) (node (lf 16712130791) (lf 7453250307880231714852) (lf 16712130791) (lf 16712130791)) (lf 12482723851))) (node (node (node (lf 10000343173) (lf 5637586955) (lf 10000343173) (lf 10000343173)) (node (lf 4362477585) (lf 981890277923356716) (lf 4362477585) (lf 4362477585)) (node (lf 69825364451415) (lf 972888579313844232) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162383) (lf 999917877283504190) (lf 3162383) (lf 3162383))) (node (node (lf 5435957261) (lf 123151745466379) (lf 5435957261) (lf 5435957261)) (node (lf 140200686117051) (lf 1008926169741606964) (lf 140200686117051) (lf 140200686117051)) (node (lf 61029808136231) (lf 8191246158425383026700) (lf 61029808136231) (lf 61029808136231)) (lf 3547567)) (node (node (lf 120409073885339) (lf 8043645193033766928412) (lf 120409073885339) (lf 120409073885339)) (node (lf 14564253833) (lf 105558888316992) (lf 14564253833) (lf 14564253833)) (node (lf 7449944113) (lf 909828289865531414) (lf 7449944113) (lf 7449944113)) (lf 3219847)) (node (node (lf 15235080355) (lf 125357211287616) (lf 15235080355) (lf 15235080355)) (node (lf 5436465229) (lf 738672810515529750) (lf 5436465229) (lf 5436465229)) (node (lf 9445854497302812360920) (lf 999900283486847014) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 15301959780))) (node (node (node (lf 1368199) (lf 102263910203450) (lf 1368199) (lf 1368199)) (node (lf 102266595197074) (lf 1035953265466703916) (lf 102266595197074) (lf 102266595197074)) (node (lf 1144036915530023070) (lf 7305577262904345001996) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3178785)) (node (node (lf 1812127763) (lf 1144037459715145824) (lf 1812127763) (lf 1812127763)) (node (lf 141300197744825) (lf 102260219002934) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047274597) (lf 6272568606372032331796) (lf 7047274597) (lf 7047274597)) (lf 3260753)) (node (node (lf 103914386186381) (lf 9371972895929856196636) (lf 103914386186381) (lf 103914386186381)) (node (lf 12175202411205714526218) (lf 8265123241897275113548) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 811059) (lf 972891878788300822) (lf 811059) (lf 811059)) (lf 10470121500)) (node (node (lf 88859811120685952352403462) (lf 16643981396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107619411) (lf 14497022075) (lf 6107619411) (lf 6107619411)) (node (lf 1941725) (lf 7453340383171314171946) (lf 1941725) (lf 1941725)) (lf 102258474057739)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105557411659787) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 136354877866086) (lf 26941055082509) (lf 26941055082509)) (node (lf 12765696389844703002698) (lf 972859992011096072) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1153061708313116862) (lf 7674755358550294872112) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 112710479126669) (lf 981890277923356683) (lf 112710479126669) (lf 112710479126669)) (node (lf 11585104749883086422042) (lf 1035930175722176564) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15369789603) (lf 972862191302819852) (lf 15369789603) (lf 15369789603)) (lf 3522861)) (node (node (lf 85771907383428) (lf 136349911810076) (lf 85771907383428) (lf 85771907383428)) (node (lf 14161633475) (lf 136347495596086) (lf 14161633475) (lf 14161633475)) (node (lf 130857051963562) (lf 7453277320681902964756) (lf 130857051963562) (lf 130857051963562)) (lf 3408225)) (node (node (lf 10671579287) (lf 14630469684) (lf 10671579287) (lf 10671579287)) (node (lf 121509793849485) (lf 1144040757645852756) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023543) (lf 999900282681540634) (lf 2023543) (lf 2023543)) (lf 1008892084880637963))) (node (node (node (lf 1089541) (lf 136347495333899) (lf 1089541) (lf 1089541)) (node (lf 16040468655) (lf 119852807667756) (lf 16040468655) (lf 16040468655)) (node (lf 14832853149) (lf 909828288926007304) (lf 14832853149) (lf 14832853149)) (node (lf 3514795) (lf 999913478834339920) (lf 3514795) (lf 3514795))) (node (node (lf 1695883) (lf 119855827861588) (lf 1695883) (lf 1695883)) (node (lf 35738356244527) (lf 119852807913524) (lf 35738356244527) (lf 35738356244527)) (node (lf 130307497435301) (lf 7674638245168773726220) (lf 130307497435301) (lf 130307497435301)) (lf 3473723)) (node (node (lf 172041) (lf 1026906483658752028) (lf 172041) (lf 172041)) (node (lf 12027736550504854511622) (lf 8412634134196832010298) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 17114718439) (lf 7453223278585886048278) (lf 17114718439) (lf 17114718439)) (lf 3359091)) (node (node (lf 2617548835) (lf 17046683702) (lf 2617548835) (lf 2617548835)) (node (lf 7449731143) (lf 675614719150833672) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988264583272) (lf 909828290805055524) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 13690830859))) (node (node (node (lf 11074117765) (lf 9328836662) (lf 11074117765) (lf 11074117765)) (node (lf 11879694480) (lf 1008918473160097836) (lf 11879694480) (lf 11879694480)) (node (lf 123710025195727) (lf 8560226073697495678984) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293455) (lf 8781587036667273412678) (lf 3293455) (lf 3293455))) (node (node (lf 401425) (lf 126452897726550) (lf 401425) (lf 401425)) (node (lf 140200551866527) (lf 1144034160575987764) (lf 140200551866527) (lf 140200551866527)) (node (lf 135805726957799) (lf 972888579582279692) (lf 135805726957799) (lf 135805726957799)) (lf 3227975)) (node (node (lf 8043492070650799079562) (lf 85767679016988) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15638143173) (lf 8412697187890150195264) (lf 15638143173) (lf 15638143173)) (node (lf 1657385143260479568) (lf 1044936278686892054) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 3441021)) (node (node (lf 1351717) (lf 13690896460) (lf 1351717) (lf 1351717)) (node (lf 12396644407632502292496) (lf 909809595953266710) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 9445854496202495295672) (lf 972881984257245222) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 16643981323))) (node (node (node (lf 79174032212100) (lf 981886982408585274) (lf 79174032212100) (lf 79174032212100)) (node (lf 1387172460461588500) (lf 105557411676212) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123710025212113) (lf 8191020978444014092300) (lf 123710025212113) (lf 123710025212113)) (lf 3309861)) (node (node (lf 12013707411) (lf 1144039658738401380) (lf 12013707411) (lf 12013707411)) (node (lf 9445602264933595545776) (lf 1116994970222805046) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136904835916005) (lf 7674521155976508391444) (lf 136904835916005) (lf 136904835916005)) (lf 3424597)) (node (node (lf 846763051944411276) (lf 12885426220) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14698537163) (lf 9372062994310682837068) (lf 14698537163) (lf 14698537163)) (node (lf 2007267) (lf 7453223280784909303834) (lf 2007267) (lf 2007267)) (lf 85765396856843)) (node (node (lf 126455515504774) (lf 15301640278) (lf 126455515504774) (lf 126455515504774)) (node (lf 119860928987282) (lf 5460866824533992112136) (lf 119860928987282) (lf 119860928987282)) (node (lf 2089087) (lf 7674755355251759988778) (lf 2089087) (lf 2089087)) (lf 5637505035)))) (node (node (node (node (lf 1335429) (lf 112159514787892) (lf 1335429) (lf 1335429)) (node (lf 11068532859376786243596) (lf 5637570604) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 122610379350171) (lf 6493992579054663139336) (lf 122610379350171) (lf 122610379350171)) (node (lf 17249067201) (lf 936853188446388286) (lf 17249067201) (lf 17249067201))) (node (node (lf 918813498284261508) (lf 1026926274868150283) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 102816351084699) (lf 105558888153140) (lf 102816351084699) (lf 102816351084699)) (node (lf 1859747) (lf 7453223273088327909388) (lf 1859747) (lf 1859747)) (lf 3391797)) (node (node (lf 85771907383428) (lf 918820090991181852) (lf 85771907383428) (lf 85771907383428)) (node (lf 55531042086981) (lf 1026940568519524406) (lf 55531042086981) (lf 55531042086981)) (node (lf 892973) (lf 7453367392674450538516) (lf 892973) (lf 892973)) (lf 3375461)) (node (node (lf 14966579351) (lf 16643981364) (lf 14966579351) (lf 14966579351)) (node (lf 8117504253868195217548) (lf 1035947767908483158) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8121147447) (lf 8560199061995336056858) (lf 8121147447) (lf 8121147447)) (lf 1144000075715018763))) (node (node (node (lf 4630585349) (lf 102263641554998) (lf 4630585349) (lf 4630585349)) (node (lf 12819226791) (lf 918836583665713196) (lf 12819226791) (lf 12819226791)) (node (lf 1826911) (lf 1044936277747367944) (lf 1826911) (lf 1826911)) (node (lf 3227913) (lf 127557845844072) (lf 3227913) (lf 3227913))) (node (node (lf 1433759) (lf 125351037141003) (lf 1433759) (lf 1433759)) (node (lf 69823216705591) (lf 136347495596084) (lf 69823216705591) (lf 69823216705591)) (node (lf 9003074083391570215076) (lf 118759604977676) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244351)) (node (node (lf 85231410240267290920763402) (lf 837755296490635292) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1035941177349128326) (lf 1116994970223018042) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17114718383) (lf 7674593214670058078230) (lf 17114718383) (lf 17114718383)) (lf 3375481)) (node (node (lf 6644097059) (lf 123157785346106) (lf 6644097059) (lf 6644097059)) (node (lf 16040730831) (lf 909804098797781004) (lf 16040730831) (lf 16040730831)) (node (lf 141303956300009) (lf 7453250308979743342630) (lf 141303956300009) (lf 141303956300009)) (lf 704523))) (node (node (node (lf 13221798021) (lf 125353386082358) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 125351037141036) (lf 1466419) (lf 1466419)) (node (lf 140202833862815) (lf 5534689831825006821388) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293463) (lf 1071975472529522768) (lf 3293463) (lf 3293463))) (node (node (lf 11879456909) (lf 139646433148939) (lf 11879456909) (lf 11879456909)) (node (lf 9371810785588751483038) (lf 1035953265466703924) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 135805726941383) (lf 8191291194421656813580) (lf 135805726941383) (lf 135805726941383)) (lf 3375437)) (node (node (lf 1286173) (lf 1116978477548601372) (lf 1286173) (lf 1286173)) (node (lf 14564335753) (lf 9372062987713613070400) (lf 14564335753) (lf 14564335753)) (node (lf 1007735) (lf 972885281718435862) (lf 1007735) (lf 1007735)) (lf 3359103)) (node (node (lf 15302172834) (lf 125358016593996) (lf 15302172834) (lf 15302172834)) (node (lf 15101206733) (lf 1071939182941552662) (lf 15101206733) (lf 15101206733)) (node (lf 208915397509228) (lf 7674755353052736733222) (lf 208915397509228) (lf 208915397509228)) (lf 17046790270))) (node (node (node (lf 352267) (lf 1035930177937129530) (lf 352267) (lf 352267)) (node (lf 11437512780695877238806) (lf 119852807667764) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9445746397716005191888) (lf 828744804203675660) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3260711)) (node (node (lf 14161207443) (lf 10469343260) (lf 14161207443) (lf 14161207443)) (node (lf 1153027620096901296) (lf 1026926274868150326) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 136355080093924) (lf 6272586620770541846548) (lf 136355080093924) (lf 136355080093924)) (lf 3359063)) (node (node (lf 8117414155484147122316) (lf 14630469676) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535388921925) (lf 126450683002964) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023635) (lf 6494019610548032061466) (lf 2023635) (lf 2023635)) (lf 837755301926486044)) (node (node (lf 10994466657705893576714) (lf 123159932829786) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12544308434414017740820) (lf 7231754255613330292744) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 14093884496544902398014) (lf 882806693846089776) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 119856096297004))))) (node (node (node (node (node (lf 286725) (lf 136347495268363) (lf 286725) (lf 286725)) (node (lf 12550758563) (lf 125359358771296) (lf 12550758563) (lf 12550758563)) (node (lf 12618104422856248672326) (lf 7674512142180183867400) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140204310388959) (lf 999900284157935664) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1663115) (lf 105562176651328) (lf 1663115) (lf 1663115)) (node (lf 16644571321) (lf 139646432886836) (lf 16644571321) (lf 16644571321)) (node (lf 6913040483) (lf 6272586616372495335436) (lf 6913040483) (lf 6913040483)) (lf 3260715)) (node (node (lf 46732801122323) (lf 112160655638556) (lf 46732801122323) (lf 46732801122323)) (node (lf 6644359235) (lf 981896874993221686) (lf 6644359235) (lf 6644359235)) (node (lf 16040878251) (lf 7674584206371291693076) (lf 16040878251) (lf 16040878251)) (lf 3359067)) (node (node (lf 778271) (lf 17046683692) (lf 778271) (lf 778271)) (node (lf 12249124497688531386436) (lf 1117012562409111636) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1108019663920054450) (lf 8191120065332397817882) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 85770967351324))) (node (node (node (lf 1204363) (lf 5771788299) (lf 1204363) (lf 1204363)) (node (lf 3154468903) (lf 126450682724396) (lf 3154468903) (lf 3154468903)) (node (lf 999920078253867210) (lf 972868788104249352) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3187075) (lf 909834889216999492) (lf 3187075) (lf 3187075))) (node (node (lf 1187979) (lf 1026932871938015239) (lf 1187979) (lf 1187979)) (node (lf 855786745484361882) (lf 1144019866924613684) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 59930162274341) (lf 8191102043237306908684) (lf 59930162274341) (lf 59930162274341)) (lf 3359031)) (node (node (lf 86871553228934) (lf 1144000075715149852) (lf 86871553228934) (lf 86871553228934)) (node (lf 15369609413) (lf 1035953265466703926) (lf 15369609413) (lf 15369609413)) (node (lf 1941709) (lf 8781559987581718446100) (lf 1941709) (lf 1941709)) (lf 3539301)) (node (node (lf 794653) (lf 688182) (lf 794653) (lf 794653)) (node (lf 1695823) (lf 1144040757645852758) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 1044953871141371930) (lf 7986798647) (lf 7986798647)) (lf 1105974))) (node (node (node (lf 4630683653) (lf 112159246352438) (lf 4630683653) (lf 4630683653)) (node (lf 4362477615) (lf 1035930175722176556) (lf 4362477615) (lf 4362477615)) (node (lf 53332690001951) (lf 7453376393276635529224) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260685) (lf 7453376422963449479230) (lf 3260685) (lf 3260685))) (node (node (lf 1140957193) (lf 119855827861590) (lf 1140957193) (lf 1140957193)) (node (lf 96114251527134608856825886) (lf 126450683002932) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 61029942616103) (lf 8191210129628363997196) (lf 61029942616103) (lf 61029942616103)) (lf 3440961)) (node (node (lf 120407194837147) (lf 8264979100320919928860) (lf 120407194837147) (lf 120407194837147)) (node (lf 15638077639) (lf 9372062984415078187066) (lf 15638077639) (lf 15638077639)) (node (lf 7449976913) (lf 7453277321781414592534) (lf 7449976913) (lf 7449976913)) (lf 3506553)) (node (node (lf 15235063971) (lf 12885606464) (lf 15235063971) (lf 15235063971)) (node (lf 16040714439) (lf 693635714730115092) (lf 16040714439) (lf 16040714439)) (node (lf 141303956185273) (lf 909828290939273254) (lf 141303956185273) (lf 141303956185273)) (lf 15033491552))) (node (node (node (lf 581639) (lf 864793387331960843) (lf 581639) (lf 581639)) (node (lf 3691405331) (lf 1035947767908483116) (lf 3691405331) (lf 3691405331)) (node (lf 1144037465621479582) (lf 6493920523659648335884) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3440925)) (node (node (lf 936845489248239752) (lf 1026943867054456843) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 175926223028272) (lf 1144050653250650164) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870068535266164902) (lf 8781695091172493295628) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539277)) (node (node (lf 1279038238836817932) (lf 9150566931048665137180) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1044949476048404616) (lf 981896874993303628) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1007699) (lf 8191264178321450680342) (lf 1007699) (lf 1007699)) (lf 3539327)) (node (node (lf 1368103) (lf 15033172052) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 101166881873968) (lf 1728595) (lf 1728595)) (node (lf 2007277) (lf 8781650069469870669862) (lf 2007277) (lf 2007277)) (lf 9328574508)))) (node (node (node (node (lf 548875) (lf 102263641554996) (lf 548875) (lf 548875)) (node (lf 24741897609229) (lf 126459138850916) (lf 24741897609229) (lf 24741897609229)) (node (lf 16644833497) (lf 7305586267904576503816) (lf 16644833497) (lf 16644833497)) (node (lf 1153061708850118878) (lf 972881984928333872) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 81000833945388945089052676) (lf 105558888153099) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11585104751532957909034) (lf 981886979388424244) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15504023779) (lf 7305604284502109274124) (lf 15504023779) (lf 15504023779)) (lf 3440941)) (node (node (lf 5704687637) (lf 123155772080156) (lf 5704687637) (lf 5704687637)) (node (lf 13624729795) (lf 1144026463994478646) (lf 13624729795) (lf 13624729795)) (node (lf 130857723248810) (lf 972868788909555732) (lf 130857723248810) (lf 130857723248810)) (lf 3539291)) (node (node (lf 4228112407) (lf 13690830900) (lf 4228112407) (lf 4228112407)) (node (lf 114912724082829) (lf 1117018059967332436) (lf 114912724082829) (lf 114912724082829)) (node (lf 958517) (lf 8191147086930162090010) (lf 958517) (lf 958517)) (lf 85767678558219))) (node (node (node (lf 1597587) (lf 119856096297012) (lf 1597587) (lf 1597587)) (node (lf 11879702699) (lf 112155286749228) (lf 11879702699) (lf 11879702699)) (node (lf 999919527894007962) (lf 7453277314084833198088) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3318163) (lf 936859785516154954) (lf 3318163) (lf 3318163))) (node (node (lf 1695889) (lf 9060401236) (lf 1695889) (lf 1695889)) (node (lf 105565801365660) (lf 1035940071326974004) (lf 105565801365660) (lf 105565801365660)) (node (lf 107598678076773038304034852) (lf 7453250294686092181516) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3359035)) (node (node (lf 86871553228934) (lf 918820090991247388) (lf 86871553228934) (lf 86871553228934)) (node (lf 1026932878448541828) (lf 8043645209526441345082) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927759) (lf 828747003898052630) (lf 7449927759) (lf 7449927759)) (lf 3408241)) (node (node (lf 6510092305) (lf 15301640246) (lf 6510092305) (lf 6510092305)) (node (lf 5302214727) (lf 8486529217773582450784) (lf 5302214727) (lf 5302214727)) (node (lf 17114783975) (lf 828759099465662500) (lf 17114783975) (lf 17114783975)) (lf 12483387450))) (node (node (node (lf 11074084997) (lf 9328820278) (lf 11074084997) (lf 11074084997)) (node (lf 11215908654132681342992) (lf 1116998268757737516) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 69825364451407) (lf 8191264170624869285896) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211535) (lf 1044953873557291070) (lf 3211535) (lf 3211535))) (node (node (lf 139273) (lf 123154631229526) (lf 139273) (lf 139273)) (node (lf 140200686117039) (lf 1026940568519524404) (lf 140200686117039) (lf 140200686117039)) (node (lf 108203214782563847118798918) (lf 8560181039900245147660) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178821)) (node (node (lf 120409073901723) (lf 8412580074508629049372) (lf 120409073901723) (lf 120409073901723)) (node (lf 14564335813) (lf 981890277923520576) (lf 14564335813) (lf 14564335813)) (node (lf 7449747505) (lf 936849887629803542) (lf 7449747505) (lf 7449747505)) (lf 3375485)) (node (node (lf 12013887651) (lf 126456722931776) (lf 12013887651) (lf 12013887651)) (node (lf 6510223439) (lf 747680009770287126) (lf 6510223439) (lf 6510223439)) (node (lf 9445854497302812360888) (lf 1044936279760633894) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 15436144742))) (node (node (node (lf 1630343) (lf 102263641784378) (lf 1630343) (lf 1630343)) (node (lf 1387172460461703204) (lf 1117018059967332396) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1843297) (lf 7453151215494289850380) (lf 1843297) (lf 1843297)) (lf 3211553)) (node (node (lf 5570256915) (lf 1144037459110920203) (lf 5570256915) (lf 5570256915)) (node (lf 106115557171377) (lf 102260353220662) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500755045) (lf 828744804740546580) (lf 66527500755045) (lf 66527500755045)) (lf 3342673)) (node (node (lf 121506572230797) (lf 426028) (lf 121506572230797) (lf 121506572230797)) (node (lf 13893214411) (lf 8412697194487219961932) (lf 13893214411) (lf 13893214411)) (node (lf 679987) (lf 8560226081394077073430) (lf 679987) (lf 679987)) (lf 85764859985931)) (node (node (lf 95668720124038) (lf 17046683732) (lf 95668720124038) (lf 95668720124038)) (node (lf 5839151171) (lf 134705745166440) (lf 5839151171) (lf 5839151171)) (node (lf 1941693) (lf 8191210146121038413866) (lf 1941693) (lf 1941693)) (lf 105557411594251)))) (node (node (node (node (lf 1106053) (lf 105562444922932) (lf 1106053) (lf 1106053)) (node (lf 11068532859376786292772) (lf 139654620758136) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12765696389844703002650) (lf 8559964864919107715080) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1148553160883421374) (lf 972888581998198832) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 112710479093893) (lf 981890281211904064) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015911276715) (lf 1144016568389681204) (lf 105015911276715) (lf 105015911276715)) (node (lf 1892579) (lf 8191048000041778364428) (lf 1892579) (lf 1892579)) (lf 3178801)) (node (node (lf 85771907383428) (lf 139648446742556) (lf 85771907383428) (lf 85771907383428)) (node (lf 15235375299) (lf 119852807929910) (lf 15235375299) (lf 15235375299)) (node (lf 1941613) (lf 909828289731313684) (lf 1941613) (lf 1941613)) (lf 3440993)) (node (node (lf 12819095707) (lf 15033172020) (lf 12819095707) (lf 12819095707)) (node (lf 130305886871693) (lf 1144050653250650196) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523817079) (lf 7453340374375221149722) (lf 8523817079) (lf 8523817079)) (lf 1026906486276390940))) (node (node (node (lf 872488965) (lf 139647037456436) (lf 872488965) (lf 872488965)) (node (lf 11745452199) (lf 125351036895276) (lf 11745452199) (lf 11745452199)) (node (lf 15101305037) (lf 936849886690279432) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 1044949475108126800) (lf 3547567) (lf 3547567))) (node (node (lf 1302663) (lf 119852807913483) (lf 1302663) (lf 1302663)) (node (lf 69823350956091) (lf 123151745450036) (lf 69823350956091) (lf 69823350956091)) (node (lf 9003074085041039229124) (lf 8191147079233580695564) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3506491)) (node (node (lf 153933104447496) (lf 1035913683047710748) (lf 153933104447496) (lf 153933104447496)) (node (lf 13893165251) (lf 981886979388637242) (lf 13893165251) (lf 13893165251)) (node (lf 16040911055) (lf 972867689532129302) (lf 16040911055) (lf 16040911055)) (lf 3391859)) (node (node (lf 2885984291) (lf 112162668904506) (lf 2885984291) (lf 2885984291)) (node (lf 7449862223) (lf 134702523547656) (lf 7449862223) (lf 7449862223)) (node (lf 1693419988264583272) (lf 118759605174308) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1106004))) (node (node (node (lf 13221601413) (lf 119855827861558) (lf 13221601413) (lf 13221601413)) (node (lf 105564995960976) (lf 1026932871938015276) (lf 105564995960976) (lf 105564995960976)) (node (lf 140202833862875) (lf 999917873659625480) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326223) (lf 8560289158177139441734) (lf 3326223) (lf 3326223))) (node (node (lf 663569) (lf 136348502523990) (lf 663569) (lf 663569)) (node (lf 864796144299262110) (lf 1026943867054456884) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 131407277777095) (lf 8191264172823892541452) (lf 131407277777095) (lf 131407277777095)) (lf 3293511)) (node (node (lf 8043618172539944263818) (lf 981870486714220572) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14564237449) (lf 8486484164185122619456) (lf 14564237449) (lf 14564237449)) (node (lf 1657385143260479536) (lf 1071957876451164182) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 3473789)) (node (node (lf 55528894341157) (lf 13690912844) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027448525) (lf 1103492969447112726) (lf 14027448525) (lf 14027448525)) (node (lf 1040507) (lf 7453367402570055188518) (lf 1040507) (lf 1040507)) (lf 16644137080))) (node (node (node (lf 1138699) (lf 1008908580172857402) (lf 1138699) (lf 1138699)) (node (lf 34638307581975) (lf 112155286749236) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025179345) (lf 8559955859918876213260) (lf 123710025179345) (lf 123710025179345)) (lf 3162407)) (node (node (lf 14161191059) (lf 1144039658134208523) (lf 14161191059) (lf 14161191059)) (node (lf 1153027620231151800) (lf 918839882200645686) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257893) (lf 972859992816402452) (lf 15638257893) (lf 15638257893)) (lf 3473749)) (node (node (lf 990878240020267148) (lf 13690830892) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14698504387) (lf 119852807929940) (lf 14698504387) (lf 14698504387)) (node (lf 2007251) (lf 6272640667264605274138) (lf 2007251) (lf 2007251)) (lf 85771235524636)) (node (node (lf 1035923583015338118) (lf 15435874390) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 46734814781461) (lf 6051162634893771505672) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826438225983) (lf 972888581595545642) (lf 69826438225983) (lf 69826438225983)) (lf 9328820268)))) (node (node (node (node (lf 1597573) (lf 9060384820) (lf 1597573) (lf 1597573)) (node (lf 3288719403) (lf 5771788332) (lf 3288719403) (lf 3288719403)) (node (lf 122610245066955) (lf 7453223270889304653832) (lf 122610245066955) (lf 122610245066955)) (node (lf 17249018081) (lf 118760007991358) (lf 17249018081) (lf 17249018081))) (node (node (lf 918820095555379338) (lf 1116998269764829248) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 855787295844221098) (lf 981890277923356724) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1876069) (lf 6272640659568023879692) (lf 1876069) (lf 1876069)) (lf 3424565)) (node (node (lf 10470203524) (lf 981870486713892892) (lf 10470203524) (lf 10470203524)) (node (lf 11953940561512599404548) (lf 1035947767908483126) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315693645) (lf 7674728321559367811092) (lf 7315693645) (lf 7315693645)) (lf 3391845)) (node (node (lf 14966841503) (lf 17046683700) (lf 14966841503) (lf 14966841503)) (node (lf 8707800064226900869260) (lf 1117012562409111638) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523800679) (lf 972891879056736282) (lf 8523800679) (lf 8523800679)) (lf 360459))) (node (node (node (lf 1409392645) (lf 102258474139659) (lf 1409392645) (lf 1409392645)) (node (lf 16040452263) (lf 102260219002924) (lf 16040452263) (lf 16040452263)) (node (lf 53332690034775) (lf 1071957875511640072) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293449) (lf 130856380727406) (lf 3293449) (lf 3293449))) (node (node (lf 1695903) (lf 126452897726548) (lf 1695903) (lf 1695903)) (node (lf 69823216672815) (lf 139646433132596) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892455) (lf 1044936278015803404) (lf 1892455) (lf 1892455)) (lf 3277119)) (node (node (lf 85232590831888008332066826) (lf 918820090991263772) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14564253893) (lf 1026922976333447226) (lf 14564253893) (lf 14564253893)) (node (lf 140203773452495) (lf 972868789043773462) (lf 140203773452495) (lf 140203773452495)) (lf 3408249)) (node (node (lf 6644129827) (lf 125356808634426) (lf 6644129827) (lf 6644129827)) (node (lf 13893198023) (lf 936825696562053132) (lf 13893198023) (lf 13893198023)) (node (lf 141303956299993) (lf 828759099599880230) (lf 141303956299993) (lf 141303956299993)) (lf 1138774))) (node (node (node (lf 1105927) (lf 126452897726518) (lf 1105927) (lf 1105927)) (node (lf 3691421747) (lf 136347495596076) (lf 3691421747) (lf 3691421747)) (node (lf 140202699612367) (lf 5682263784414951669772) (lf 140202699612367) (lf 140202699612367)) (node (lf 3408153) (lf 8781695128555888640080) (lf 3408153) (lf 3408153))) (node (node (lf 14026940557) (lf 1008926169741606923) (lf 14026940557) (lf 14026940557)) (node (lf 1144019871287591070) (lf 1117018059967332404) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 9076870068535266394310) (lf 8781587004781436207116) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391821)) (node (node (lf 1946378261) (lf 981870486714236956) (lf 1946378261) (lf 1946378261)) (node (lf 15638077577) (lf 981896874993287244) (lf 15638077577) (lf 15638077577)) (node (lf 974947) (lf 7453376400973216923670) (lf 974947) (lf 974947)) (lf 3383707)) (node (node (lf 125355399856260) (lf 136353133035596) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027432081) (lf 765696607303057434) (lf 14027432081) (lf 14027432081)) (node (lf 2105589) (lf 972888581327110182) (lf 2105589) (lf 2105589)) (lf 3490021387))) (node (node (node (lf 614411) (lf 1116994970222805003) (lf 614411) (lf 614411)) (node (lf 1573049) (lf 123151745204276) (lf 1573049) (lf 1573049)) (node (lf 1153045214564942040) (lf 7010438364923710062604) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3309863)) (node (node (lf 12013756563) (lf 10469408796) (lf 12013756563) (lf 12013756563)) (node (lf 4765294659) (lf 1035933474257109046) (lf 4765294659) (lf 4765294659)) (node (lf 16040960203) (lf 7453178241490100633620) (lf 16040960203) (lf 16040960203)) (lf 3408215)) (node (node (lf 990895282651824268) (lf 15033172012) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 44535388921869) (lf 136347495612500) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023603) (lf 7010528444612839030810) (lf 2023603) (lf 2023603)) (lf 864776899422322716)) (node (node (lf 10994520702001000833034) (lf 125358956118106) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1531287650685190164) (lf 7453115184498247565320) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 141304358953199) (lf 891813893100847152) (lf 141304358953199) (lf 141304358953199)) (lf 123151745122315))))) (node (node (node (node (node (lf 548869) (lf 139646432804875) (lf 548869) (lf 548869)) (node (lf 837765199679471754) (lf 126458870415456) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12618104422856248672278) (lf 972858892499451912) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204310388927) (lf 1044936280431722544) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1155085) (lf 105558753935371) (lf 1155085) (lf 1155085)) (node (lf 16644571321) (lf 864793387331960884) (lf 16644571321) (lf 16644571321)) (node (lf 6778806307) (lf 6493947545257412608012) (lf 6778806307) (lf 6778806307)) (lf 3309867)) (node (node (lf 3557007381) (lf 10469670940) (lf 3557007381) (lf 3557007381)) (node (lf 13624713411) (lf 1008918473160097846) (lf 13624713411) (lf 13624713411)) (node (lf 16040681643) (lf 972867689397911572) (lf 16040681643) (lf 16040681643)) (lf 3391835)) (node (node (lf 2080595991) (lf 442420) (lf 2080595991) (lf 2080595991)) (node (lf 12249124497688531386380) (lf 1144034160575987796) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 991349) (lf 8781415875692177211418) (lf 991349) (lf 991349)) (lf 85767544340491))) (node (node (node (lf 1335435) (lf 9328836660) (lf 1335435) (lf 1335435)) (node (lf 4228243499) (lf 136347495333932) (lf 4228243499) (lf 4228243499)) (node (lf 999920078253867162) (lf 6494019600652427411464) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195139) (lf 909835988728627270) (lf 3195139) (lf 3195139))) (node (node (lf 1187975) (lf 1026932871938015243) (lf 1187975) (lf 1187975)) (node (lf 12953559227) (lf 112155823800372) (lf 12953559227) (lf 12953559227)) (node (lf 107598678076773038304280644) (lf 8560036924712169029644) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408183)) (node (node (lf 86871553228934) (lf 85765531271196) (lf 86871553228934) (lf 86871553228934)) (node (lf 13758931077) (lf 1144040757645852726) (lf 13758931077) (lf 13758931077)) (node (lf 15906676941) (lf 972891878654083092) (lf 15906676941) (lf 15906676941)) (lf 3359079)) (node (node (lf 6510092317) (lf 704566) (lf 6510092317) (lf 6510092317)) (node (lf 5436465223) (lf 1144050653250650198) (lf 5436465223) (lf 5436465223)) (node (lf 7986667575) (lf 8781650062872800903194) (lf 7986667575) (lf 7986667575)) (lf 442379))) (node (node (node (lf 4630814725) (lf 112159514787894) (lf 4630814725) (lf 4630814725)) (node (lf 35737416605713) (lf 1144016568389681196) (lf 35737416605713) (lf 35737416605713)) (node (lf 69825498701903) (lf 8191246156226359771144) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293453) (lf 972886383914434622) (lf 3293453) (lf 3293453))) (node (node (lf 139277) (lf 119852807929867) (lf 139277) (lf 139277)) (node (lf 106115691405487) (lf 136347495612468) (lf 106115691405487) (lf 106115691405487)) (node (lf 57731273252903) (lf 7453367388276404027404) (lf 57731273252903) (lf 57731273252903)) (lf 3473729)) (node (node (lf 102814874558611) (lf 9150422815860589019164) (lf 102814874558611) (lf 102814874558611)) (node (lf 14027382921) (lf 8412634137495366893632) (lf 14027382921) (lf 14027382921)) (node (lf 7449976881) (lf 972874286601994262) (lf 7449976881) (lf 7449976881)) (lf 3539321)) (node (node (lf 11476983971) (lf 119859653066816) (lf 11476983971) (lf 11476983971)) (node (lf 16040845519) (lf 738671711003901972) (lf 16040845519) (lf 16040845519)) (node (lf 141303956054201) (lf 936849888703545382) (lf 141303956054201) (lf 141303956054201)) (lf 15033171979))) (node (node (node (lf 1122439) (lf 864793392365174842) (lf 1122439) (lf 1122439)) (node (lf 12550824099) (lf 1144034160575987756) (lf 12550824099) (lf 12550824099)) (node (lf 9371954918371161129118) (lf 7010429357724455305228) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3473693)) (node (node (lf 1204243) (lf 1117015860944044039) (lf 1204243) (lf 1204243)) (node (lf 106115691421881) (lf 864793387331960886) (lf 106115691421881) (lf 106115691421881)) (node (lf 9076870067985174806694) (lf 5682272796012252938260) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211601)) (node (node (lf 86322065875085) (lf 8412724189696705167388) (lf 86322065875085) (lf 86322065875085)) (node (lf 1044953874766020744) (lf 1026932871938097228) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1007667) (lf 8560199059796312801302) (lf 1007667) (lf 1007667)) (lf 9060122635)) (node (node (lf 10846928735012479320070) (lf 15301640276) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5839167571) (lf 101166881923120) (lf 5839167571) (lf 5839167571)) (node (lf 2007261) (lf 7453277332776530870314) (lf 2007261) (lf 2007261)) (lf 102258474057735)))) (node (node (node (node (lf 286739) (lf 102263909990452) (lf 286739) (lf 286739)) (node (lf 59926403964965) (lf 136354743648356) (lf 59926403964965) (lf 59926403964965)) (node (lf 1794139) (lf 7453160220494521352200) (lf 1794139) (lf 1794139)) (node (lf 1153061708850118846) (lf 7453367408067613327408) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 81000834017446539126980612) (lf 105562445103168) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11585104751532957909018) (lf 1008908577555300404) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876195) (lf 7453178237092054122508) (lf 1876195) (lf 1876195)) (lf 3457325)) (node (node (lf 46732801187861) (lf 125354795368476) (lf 46732801187861) (lf 46732801187861)) (node (lf 14161600707) (lf 119852807913526) (lf 14161600707) (lf 14161600707)) (node (lf 130857723052202) (lf 7453250299084138692628) (lf 130857723052202) (lf 130857723052202)) (lf 3318163)) (node (node (lf 6375596055) (lf 688180) (lf 6375596055) (lf 6375596055)) (node (lf 121509793849541) (lf 1144039658134208596) (lf 121509793849541) (lf 121509793849541)) (node (lf 2040053) (lf 909828290133966874) (lf 2040053) (lf 2040053)) (lf 981870489734168604))) (node (node (node (lf 1597603) (lf 123154631229492) (lf 1597603) (lf 1597603)) (node (lf 11879702695) (lf 5637586988) (lf 11879702695) (lf 11879702695)) (node (lf 15101305051) (lf 972874285662470152) (lf 15101305051) (lf 15101305051)) (node (lf 3449251) (lf 118760813297738) (lf 3449251) (lf 3449251))) (node (node (lf 1302667) (lf 5772050443) (lf 1302667) (lf 1302667)) (node (lf 1564735) (lf 1117004865827602484) (lf 1564735) (lf 1564735)) (node (lf 130307766132901) (lf 8560054939110678544396) (lf 130307766132901) (lf 130307766132901)) (lf 3391803)) (node (node (lf 188437) (lf 85767544537116) (lf 188437) (lf 188437)) (node (lf 47834057990211) (lf 9150449853951027707962) (lf 47834057990211) (lf 47834057990211)) (node (lf 7449927727) (lf 7453178242589612261398) (lf 7449927727) (lf 7449927727)) (lf 3457393)) (node (node (lf 10625756967207314882576) (lf 15435874358) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 7449731147) (lf 9372063005305799114848) (lf 7449731147) (lf 7449731147)) (node (lf 139654621749478) (lf 7453277329477995986980) (lf 139654621749478) (lf 139654621749478)) (lf 12885426187))) (node (node (node (lf 13221568645) (lf 9060401206) (lf 13221568645) (lf 13221568645)) (node (lf 105564995960976) (lf 112155823800364) (lf 105564995960976) (lf 105564995960976)) (node (lf 69825364418639) (lf 8781559980984648679432) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244303) (lf 7674755370644922777670) (lf 3244303) (lf 3244303))) (node (node (lf 3288473609) (lf 125353386082390) (lf 3288473609) (lf 3288473609)) (node (lf 140200686117023) (lf 1035947767908483124) (lf 140200686117023) (lf 140200686117023)) (node (lf 108203214782563847118798886) (lf 8781541968785162420236) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227973)) (node (node (lf 120409073868947) (lf 8412634117704157593628) (lf 120409073868947) (lf 120409073868947)) (node (lf 15638077637) (lf 981890277923536960) (lf 15638077637) (lf 15638077637)) (node (lf 7315726417) (lf 118759605059606) (lf 7315726417) (lf 7315726417)) (lf 3391869)) (node (node (lf 15235113123) (lf 136352327729216) (lf 15235113123) (lf 15235113123)) (node (lf 6510223437) (lf 134702523662358) (lf 6510223437) (lf 6510223437)) (node (lf 9445854497302812229816) (lf 1071957877524906022) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 15435874315))) (node (node (node (lf 1122313) (lf 102260353220619) (lf 1122313) (lf 1122313)) (node (lf 1387172460461703188) (lf 1144050653250650156) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510338129) (lf 7674512144379207122956) (lf 6510338129) (lf 6510338129)) (lf 3277089)) (node (node (lf 10134659219) (lf 1117018059967332363) (lf 10134659219) (lf 10134659219)) (node (lf 141300197695665) (lf 981886979388424246) (lf 141300197695665) (lf 141300197695665)) (node (lf 8121032807) (lf 7305586274501646270484) (lf 8121032807) (lf 8121032807)) (lf 3375445)) (node (node (lf 103914386137229) (lf 442412) (lf 103914386137229) (lf 103914386137229)) (node (lf 13758980291) (lf 9150593979034708475980) (lf 13758980291) (lf 13758980291)) (node (lf 111830139851395718072385586) (lf 1044953870872936470) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 85771235459100)) (node (node (lf 1035923583015338118) (lf 14630469718) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698569923) (lf 127555697860712) (lf 14698569923) (lf 14698569923)) (node (lf 1810621) (lf 7453367404769078444074) (lf 1810621) (lf 1810621)) (lf 105562444922924)))) (node (node (node (node (lf 1138821) (lf 112155286732807) (lf 1138821) (lf 1138821)) (node (lf 11068532859376786292748) (lf 3624304684) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12765696389844702937114) (lf 7453178234893030866952) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 17249067257) (lf 999917876343980080) (lf 17249067257) (lf 17249067257))) (node (node (lf 702640716170477700) (lf 1008911876090232843) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 105015911276699) (lf 918839882200645684) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504007331) (lf 8559982881516640485388) (lf 15504007331) (lf 15504007331)) (lf 3211569)) (node (node (lf 10470203538) (lf 85765396987932) (lf 10470203538) (lf 10470203538)) (node (lf 8338874188302428700867) (lf 125351037157430) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 893029) (lf 936849887495585812) (lf 893029) (lf 893029)) (lf 3490145)) (node (node (lf 14966579355) (lf 15301640244) (lf 14966579355) (lf 14966579355)) (node (lf 130306155323533) (lf 1008926169741606998) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121147495) (lf 7453376403172240179226) (lf 8121147495) (lf 8121147495)) (lf 1116978477548142603))) (node (node (node (lf 1409359877) (lf 139646432870411) (lf 1409359877) (lf 1409359877)) (node (lf 12819226795) (lf 136347495350316) (lf 12819226795) (lf 12819226795)) (node (lf 15101304989) (lf 118759604944904) (lf 15101304989) (lf 15101304989)) (node (lf 3383707) (lf 1071971072872398928) (lf 3383707) (lf 3383707))) (node (node (lf 1433735) (lf 123151745449995) (lf 1433735) (lf 1433735)) (node (lf 35738356211759) (lf 125351037141044) (lf 35738356211759) (lf 35738356211759)) (node (lf 9003074085041039229092) (lf 909828289194442764) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3522875)) (node (node (lf 1269787) (lf 1116978477548339228) (lf 1269787) (lf 1269787)) (node (lf 15503777987) (lf 1008908577555513402) (lf 15503777987) (lf 15503777987)) (node (lf 16040911023) (lf 828753600967917590) (lf 16040911023) (lf 16040911023)) (lf 3506547)) (node (node (lf 2886000675) (lf 12482936890) (lf 2886000675) (lf 2886000675)) (node (lf 14027448523) (lf 1103492968507588616) (lf 14027448523) (lf 14027448523)) (node (lf 206716307161204) (lf 1044936279626416164) (lf 206716307161204) (lf 206716307161204)) (lf 688139))) (node (node (node (lf 11074183301) (lf 119852807667723) (lf 11074183301) (lf 11074183301)) (node (lf 105564995960976) (lf 1117004865827602476) (lf 105564995960976) (lf 105564995960976)) (node (lf 123710025195679) (lf 1071975467697684488) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227927) (lf 8781650087062056714310) (lf 3227927) (lf 3227927))) (node (node (lf 5436219409) (lf 136347495612427) (lf 5436219409) (lf 5436219409)) (node (lf 1144019871287689390) (lf 1035951066443415604) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 131407277777063) (lf 8560199054298754662412) (lf 131407277777063) (lf 131407277777063)) (lf 3342663)) (node (node (lf 8043618171440365453450) (lf 1026906483659014172) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15637979273) (lf 9150566950839874437184) (lf 15637979273) (lf 15637979273)) (node (lf 1657385143260282928) (lf 7453340372176197894166) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 3506557)) (node (node (lf 10773348923200854310916) (lf 119860458373196) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 123709085573325) (lf 909809596355919894) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007707) (lf 7453376409769309945894) (lf 1007707) (lf 1007707)) (lf 17046757502))) (node (node (node (lf 106507) (lf 1026922978682372154) (lf 106507) (lf 106507)) (node (lf 11437512784544503578662) (lf 5637586996) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 141302345490649) (lf 8781316788803793485836) (lf 141302345490649) (lf 141302345490649)) (lf 3211559)) (node (node (lf 10403111059) (lf 1144040758250029158) (lf 10403111059) (lf 10403111059)) (node (lf 1153027620231151792) (lf 105558888153142) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16712016103) (lf 8559964871516177481748) (lf 16712016103) (lf 16712016103)) (lf 3490133)) (node (node (lf 990895282651873428) (lf 688172) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8043708269824413548682) (lf 123151745466452) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007219) (lf 828753601236353050) (lf 2007219) (lf 2007219)) (lf 85770967105564)) (node (node (lf 1400875) (lf 16643981398) (lf 1400875) (lf 1400875)) (node (lf 1531287650685304900) (lf 6272523563778688778248) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 14093884496544902529118) (lf 1044953872215113770) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 5771722763)))) (node (node (node (node (lf 1138823) (lf 5637570571) (lf 1138823) (lf 1138823)) (node (lf 3288719399) (lf 119852807651372) (lf 3288719399) (lf 3288719399)) (node (lf 122610245066907) (lf 972867688592605192) (lf 122610245066907) (lf 122610245066907)) (node (lf 17249018049) (lf 999903583229689918) (lf 17249018049) (lf 17249018049))) (node (node (lf 918820095354028164) (lf 1144019867529101376) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 855787295844221082) (lf 1026926274868150324) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 59930162520101) (lf 828753600296828940) (lf 59930162520101) (lf 59930162520101)) (lf 3473717)) (node (node (lf 1237015) (lf 1026906483658686492) (lf 1237015) (lf 1237015)) (node (lf 13758931139) (lf 1026943867054456886) (lf 13758931139) (lf 13758931139)) (node (lf 7315693613) (lf 972885281584218132) (lf 7315693613) (lf 7315693613)) (lf 3424613)) (node (node (lf 999903581552459926) (lf 12482723894) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8707854109071898132620) (lf 1117015860944044118) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523800663) (lf 8191291202118238208026) (lf 8523800663) (lf 8523800663)) (lf 1105972))) (node (node (node (lf 2483134469) (lf 102263909990454) (lf 2483134469) (lf 2483134469)) (node (lf 16040583343) (lf 981886979388424236) (lf 16040583343) (lf 16040583343)) (node (lf 69825498701915) (lf 7453340364479616499720) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326217) (lf 1044957171689521246) (lf 3326217) (lf 3326217))) (node (node (lf 1695919) (lf 136347495596043) (lf 1695919) (lf 1695919)) (node (lf 69823216672799) (lf 119852807929908) (lf 69823216672799) (lf 69823216672799)) (node (lf 57731273482311) (lf 7305766414088694906892) (lf 57731273482311) (lf 57731273482311)) (lf 3350935)) (node (node (lf 85232590957989897477251082) (lf 981870486713974812) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15637995717) (lf 1116994970223034426) (lf 15637995717) (lf 15637995717)) (node (lf 140203773452463) (lf 8560036930209727168534) (lf 140203773452463) (lf 140203773452463)) (lf 3424633)) (node (node (lf 11208532131) (lf 136351925076026) (lf 11208532131) (lf 11208532131)) (node (lf 14966972619) (lf 1071933684980760588) (lf 14966972619) (lf 14966972619)) (node (lf 136905775456441) (lf 7453277330577507614758) (lf 136905775456441) (lf 136905775456441)) (lf 14630838362))) (node (node (node (lf 73735) (lf 139647037456438) (lf 73735) (lf 73735)) (node (lf 3959857203) (lf 139646433132588) (lf 3959857203) (lf 3959857203)) (node (lf 140202699612319) (lf 6051198665889813790732) (lf 140202699612319) (lf 140202699612319)) (node (lf 3277083) (lf 8781695136252470034526) (lf 3277083) (lf 3277083))) (node (node (lf 11879456905) (lf 1026940568519524363) (lf 11879456905) (lf 11879456905)) (node (lf 1144019321196232862) (lf 1144039658134208564) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9076870068535266394278) (lf 1044953870201847820) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440973)) (node (node (lf 1946378253) (lf 1026906483659030556) (lf 1946378253) (lf 1946378253)) (node (lf 15638143113) (lf 1026932871938080844) (lf 15638143113) (lf 15638143113)) (node (lf 974931) (lf 972886381230080022) (lf 974931) (lf 974931)) (lf 3408255)) (node (node (lf 125355399856260) (lf 139651667968076) (lf 125355399856260) (lf 125355399856260)) (node (lf 123709085556881) (lf 909811795379175450) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105581) (lf 8560199068592405823526) (lf 2105581) (lf 2105581)) (lf 9328558124))) (node (node (node (lf 1155211) (lf 1144016568994218042) (lf 1155211) (lf 1155211)) (node (lf 16644571321) (lf 125351036895284) (lf 16644571321) (lf 16644571321)) (node (lf 1153045214564942032) (lf 7453160222693544607756) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3162411)) (node (node (lf 14161240211) (lf 10469425180) (lf 14161240211) (lf 14161240211)) (node (lf 5033730115) (lf 1116998268757737526) (lf 5033730115) (lf 5033730115)) (node (lf 16040960171) (lf 972862191839690772) (lf 16040960171) (lf 16040960171)) (lf 3424599)) (node (node (lf 1302559) (lf 15301640236) (lf 1302559) (lf 1302559)) (node (lf 59928551710789) (lf 1008926169741606996) (lf 59928551710789) (lf 59928551710789)) (node (lf 1859795) (lf 7305676349792728727578) (lf 1859795) (lf 1859795)) (lf 864776894657298443)) (node (node (lf 10994520702000933650442) (lf 126458467762266) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 52232641470535) (lf 972854494452875272) (lf 52232641470535) (lf 52232641470535)) (node (lf 141304358887647) (lf 909828291610361904) (lf 141304358887647) (lf 141304358887647)) (lf 123154631229484))))))
set_option maxRecDepth 524288 in
private def p22639 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x355a336cf7d0d8201fc03182291ef209d46978d45181e350403c8189019e0a2c0db81ff0d061a0434387390e961c3c33c864d0cda1a5c35c866103d2028c25e83a51f02103c7c18d6505c60b1412685310be608246b48d330a82014c05580bb012e119c0ad8f1c9f07033c051844d05c60b127c0c079028204fc07380e902b633c402881129ef33de460b8f77826234ba7b3c05102391b067b386c11eee36fc6dd8c231af2328c110807b1eff0a2c0678035041607f4343870f0c8e057c0454f7784ea3ddc69746c19ece1b047b38f791efb308c7bdc1311a710cee036833a9ef308a403180791ef20a2c0db8eed83fe1a0c39c86791dd93de66a0813118513d9e6e88e0b1b2a37ac61f8cc100c6087c03c81b7019e00d410581fb1ece1a0a360cd791b12323c6c08063045201dc10586c09e9307fc32fcf490cbd3dde03c822904ea35146078d4118fe033c14581b7006a082c0ff86810d0e1d2c38786970c8e09340d1808a85f319e439c86ba85e30be42f182f09d4301347504f4180263d0433e4f75805a0cb20dfc06b037d3c8e79181fe9ee70f0c27346518ca2028a7b8c0e3077203027b7c23105bd1b464b98971056a261231cc6d10c713db6041822d0181192e02f80a30c961d2431c8071000a078a7b5c0ad017e094a0f9c06b03e53da605682568c7718ec341464f8146193c7b3c63b00e1195632a80a29ecb02a405d82529ec7192c05141e383c607a239ac7510e6a15ba77bc28b05811af639586bc8c4f004c0518ef70c4d3d8638786869ebf03bc096c06902591b3e39c86ce9ebb03bc7924f5b80d204a236bc6bf0dad3d6617482569eaf16c41414f55838207627a9c64d014507e614581f89ea30fac21e84148cf702ec33d4f4f80f607e279bc5871e6d3d3615a82e49e971d7c357c7510d5d3d2639586848c931bb435f86489e8f015c08c4f458d0e1c3c3234f4381b6093a789c07f01b63c4a7a0c70f0c5507b611781ec8b6b16d479fc5db0e7a1d443a74f3d815202d47824f3b80d23ce607781288b6f161c1f485b68c6718cc37b4f378b2a16d279ac75f0e0f1d44383473f8e821cfa799c65301453cc638087190ec51bc63a886f09e5f1634097826e9d3f163412f826e8cff19fc74f824c8d8306dc33bc6771dd91ab617286c10d5917ee2cf84430bf53cb612f826c9dbf098415d828e8eb71d743ad8ede9e57161c12f828f0d5a1d7439d85b49e530eec0604f27878e119a316c0d90c593bae05480af1dd53c96034819902493c8e0518ef70d013c8606c80729e3f1ce433c463b8e7218ea78ec46d035d195e03080a30cae048a78dc75d0d593c662c6826d0d8a16d2321c74b0c8539f62b785db1cfa1cca78bc6370bf53c56737871a9de715bc779871a9e27014c04b467783f619dc788c74b0d013c3e0318f088ceb06040af80a3011a192c3a486408c5b01fc02480968c4b0124025817a800f19d433e86250c5a18e436a80069e1b193c0514007800e01c2369c7390da53c2e33e870f0da93c260db81e89e0f022c12686430e961a5a782c04b00e5195e32b87390c9d001e00383309e07014c0ec4f0184763bfe03581ec9dfb1cac32f4ef59dea19d277dc06700e53be61df846a8da31d243684ef78e9619320aac08102a919ee054824e8cb31964395867a9deb1d2431c4ef38eba1cca778c62d0cf93bbe024807283c719f4051862d0ca5076e0ed801b03c5056604081589ddb06dc0f3415981ee056234ac24d01461a543a4864a9dd7014404b41bf837e07b2397c5550c6318c43974ee98b2a17e4773ce710b653b9600e802f03b11d362fc86378eb618dc355c74d0bb50b66040815885af0b6405d82d68c6b18d43554ed19da21ab20e5c1c903961612771c2ab1d7516de1fc86f70b6e18ce31987449dc3024c1d14edf8b2a3b52761cec30d591b1639e869b8ea21a6a317c73f0c5e1b141724edd8b160f9c1fc4edb817e11a2360c6370d813b662d085fa8d4b1d743524ed788e21bc43a887129dab17542fd4ed38eb63b463ae86989d2f09bc34ec5db1d2e1a72767c5870b6d3b361f38eb89d97048413c4ec98cca1bce3a086f29d8f16a43074ec58e161c6435a47058eba1c12761c75d0e753b0631786a904f13afe37786fb8eba1bea75ec7410d393aee21c809302f13ae62d38121080d3a162b98e849d6f0aac2f84eb5846e081a759c52508620dc41cc4eb18b663abe238873f0e821c52756c6170b993aae2d082b904ed3aa62c583e707ed3a9e0e181c105453a960e082069d470b2c14f4ea180ce037c0394473861a11ca2e9c61d0ba53a7e3a48694825b066c0964e9d816602e40184e9b8b1212b474cc5db0e3e3a5e3a08752838b070c0e285849d2b01b42e585ab06753a4e07a83f29d2310d41cf45d18b561742747c43507453a362c785d29d17163c2d485ce88f308cc2a04473810a0ef41bb446588f211cc2f8446188ca02f42304e898bb60b943a787510d853a1e2ba8e8585563a0e21c85f09d03104c73fc5db0e0a39f63ae874c9cf7071c103471d8ea21c7273cc2151cef176c34787310ea939d621a85f09ce70f641f080c09ce31cec737c75d0eb539b62c385990b6d39ae2c3859b0b6d39a628d82490ab1399e2ec826105620a320fac1c7046a07d2732c5d7087a0fac2094e638a320e12730c2490a3608522d9c5870b65) (q (ReplayFast.packedGroup 6 0x37741af834b1bbe375c32083a70d95398e01f81b51c93022c7a281fa9c8b328c10580d3043a342c01e8f7d0e81375603d8209036a04a2320c0c90c82022c02085511ba918ee31d807086170c2c18485849c8708fc30082dc8d07185c74546718ce21a0a6eacdd506a2376a6f8c6370bed12be2f884af03b5355e0258efa99b305843a5475d8d0e1d6638784708eaf087c3a947559e7a049a3a9c0c9007e084c3a047518dc61a1a3a7c0ef024d1d2e074866c8e933c2c1984129843a04a233bc2270ced1d0603b8f0683c7018c0f147398baa3c5a39bc59b1e5519d60638674800f0194003466d844e19b20fcc07b03f11cce2c78e948e63037c777472b8bb23b7a394c05703b11c9e2ea8ee88e43175476c407180be01c220bc5d7082d104e2eb841289571624255413b80f204ea0f3c06303cd023e03b808e83f701ec0fd413d80f204f20a0c07902810cc60328330811701dc045436b80fa0daa199c065066504fe03c813e83d7018c0f541e980c607a2091c0610245023603b808c8e3f0f3c73142718b1a09c2137c58d04dd09ce2c6827287fb162c1fe43fb8b160fea1fcc58b07f109b62c6826c83ff01ec0ff45f78baa17da146c5d9051910662eb8418882b175c20a42938bb20a4a148c5d905210a3e2ec828e8b73161c2dc43f78b160fda2fcc5d50bf112b62c484ac894f162425344a98b1212a238cc0691e091bfe3a086fe8d531d0435447178e821c7a340c7510d011b763a886dc8d171d4434546638ea2198a338c7390ce11b2e3a48f628c471d2431146c98d961b2235bc6cb0d6d1a8e36586a28d271b2c349470f8e321c5a385c7190e151c0638c87008def1c6437b46e38e321b8a334c7190cd11bb639887288dc31cc437046bf8e621c82314c75d0c511ae63ae87268d1f1afc37646738e1e19ca337c72b0cdd176e3ac85da8d0f1d5c2ed46818e9e176a33fc7550bb519e63a985da8adf1cdc2b746298e6615ba009c6290025188e311801285830a2c0c48227058114b60c0852c83db01ac0f6465b8b1a3cb2329c5d71ea117ee2ea85fa8c9b020c75a46478b1e3ab22e9c58f0ba517462c785d08b9f020c7524377810a0dda04fc07f013d026e03f809a896f164425b41f180d607c20f7c06b03dd081e04182068b9b020c73d45cb8b1e172a04cc07f0131025e03f8096813b01fc04e412780d2049a25ac591096912e62c884b88977164425d432f8b1e1732126c58f0b9d054e040815282a302040a841578102055a0fac06b03e907f61cb85f0814718642f84073865e01cc6e88e0b1b2a37ac031821f00f206dc0c080d303fa3304105815f03f61a04343874b0e1e193432380a3011600d40208653187d07f632d8c3f02663cec68c41298cfe07ea067c5270be101ce1978073019e19e411081291af2323c6c08077041606dc12641298d1e07f41108069036e1a5c094468f80f208846dd8c231efe328a067c32f019e19e66c48dbf1bce01e40c4828b045206dc0ff86870e1e19842968f3b1a2514b603c80e902ba04ea067c073065e033c0fecc2902663cec6874175893200c2092c7310d1d033e039832f00d207f40678c1702663ce467e40cf80d2049479c80ce824b08840db80e902ba19b2067c22100f606dc14581ff0d021d2c35c864d0d061ce433c818900c601a460180cf05c6028c78482c5074a12f429685f31a4a150405580bb02ea04920fec069184604cc79c8d0a825701a4095417581ce0064110807f0cda056c04b4073865e01a40398d891b7e379c03c8189051608a40db81ff0d0e1c3c330865b196205d40af866d01d2355c689417580f2039c077813b02c2344a039c32f044207f40398d8100f2034c171865b195a057c6f88cd882e705d42f781729be300cc0268dab04263c1a6abcf3d024933660318cad1b02034c1e54073844201ec0db865b00e6323c105824d849a07ea34bc0e701de19b433ec15f02ba31b2039c22100f606dc14581ff0d021d2c35c864d0d061ce433c818900c601a40f484bd0cfa082c1048c9b01a60b8c02680a3058a14ac03983a50be63bb466c467d844201ec14581ff049b1a043a58697049919de03d828b03fe1a1c38786470cda000c045424d8442034c171824c8cdb01ec0c4828b1e9204ea0fec2211b7635e403d81890516034c32d8ca30416057c0fe86870e1e191c3308f808cb701240348f20865f19b41978dd11c1636546f58d5700c6087c03c8187036e034c78e8cc10416057c0fd86810d0e1d2c387864d0c8e028c04580410ca7390c1a883411c920e9c722432f865e36246df8de71a8a18ae03c8189051603ac11481b704ea07fc34086870e961c3c35c86611dee068c09d432f84423c747bc80630cee36046a08cad00f20624075827501920cbc6d5804d079737d41a3c07900ce01cc0708355069637cc6f78df1070601041d38674865f032403181b3042600fc0f3867d0e1e194c31586470cb6028c009808f02460cbc1e58df1068e37ca33bc22100f606dc33b8d2f18fe062414580c9041607fc343870f0c8e19840af8f818116000c09d4f7d85c209f2776c0ab0a8119de13a81b700f6018c1108eed191e082c33b4eed84ea06dc03d806304420a2c7764f79844236ec6bc8d39194601ec0c4828b01d6082c0fe86870e1e19840af813a9e3b012406c8efa8cdb19b461f86c18262) (ReplayFast.packedGroup 6 0x1d3c0c081b700c61b0411380ed02621d2a076c1b7044a1b0414581ff0d0a3bf40c08063044e10ec0a082e10262068c5eb8bd3193619b409f823301da093c06d8c7f0cee08447404141844a06dc031828b044e07fc1d286851dfa1af416082c504ea17cc235840f028204fc073811582b6057c08a805118fd113603181b7044a113413e8cb6889b32dc31d82e105d206046588c030516089c34b81ff0176066c3428efd0d7a0b1409985f3074a038c0c08d231886113409f81fd0a4a056c04e867c996f04cc68a4c038c76060465882270d2e066c0998c031a4132c60998d188d2f049c00c80e70d2e19b406d8d328adf15bc2044c9b9ac20eac6b44c439a3234946918189076a089a601c3a91a451d2e6b083a91ac903166118225036e00cc0628c170ce230cc60b874b01c6300c2578c3e98071d2c071862b181e03bc12980bb024d1d2e6198c490e9630fc1188225030206dc1748f5d181e03ac25780a901b62ff40af8eee8e9706040db8063044e0ea4626862b1ebe303a338c181180619c40978c430e95031661182250066326c66380c49937037c6ab8ea1044a06dc65b8ea101be019c398867d193612bc6584d0b9e3a05ca062cea119fa35cc3a08c8f02c6031265bcf1d0cfa32dc0628db2996333040628db8993719b464d80e9018a31b2611ccb1184604cc0988d0b1e7634e2188c311061e1612658c033198e32c2113c07b044e0a2c7914cb180663a846d481b501be35e468580e9025e057469c866d196237426ebcef503d137163a481e89b7f08c46d7c2e919b1334606380d519a1359e6b380e90cda031c6604d67818e31b23a5cc3f0e96300a699c15b012d3366071825699af015c6eb872885db0bb42f84c9b993633646814cd38a4a1442663c0df1aad310e6078c331eba310c601828901d23b7a658cf251897006477d4c45891e12d2621c19904620ba416a4c2d8462094a5dbc23304a51d0603387308ce305746014641833a0b52257c2e90462095a1e1c2c901810e5e118819d1ee10d460da81fb0ce2075a0fec541006b12542884033806637fc01980351bd101361e3804c82530f0c19d4073891e144201ac0331b1e19040db821f00e6082c0fd8f61019201ec03180330302057c6168f33006a01046198e2506a238b41d383411c4d01ce0198cb7006601cc78e8c33026604c468a8f5d1a9501363058bb6806701cc0fe80331bce12bc6588dbf044a36240af80c7018a36bc03c8063009a3bec0708e131c2a0d541a58e0f1c220104094434780560462094c383074e19d2062c20d1cc500d601a80c51c9100ce0fe80730c8200cc6c08c8f036e082c03d80d3025100ce0198347072d0f2e12f828c868f087c0db8347006a30b21a3c13318da3d740988c7e8067034c10f8063006632b461483471a823c9400c83ca868f04bc6878df500960d1a046c383011900ce663803318861d046994c43998e00cc0db818100f2034c10f8063025e334c5fe8c031896082c02081fb18863c447a98119004a0d340728c451891334e019874199a6057c0698f7d0e81334e66981b7030201e4069821f06be3bec66b80e1069633447568cc8998f06dc10f8c2d17fa331c6ed8c7e998f087c0db8c2d19a603ac03c806306be335c1aa834b198e3ad46644d45815602a416a4d3397fa303c01e8f5d1805344e66484c719ad30b6069815f04163922320cd790c8236ea0fec0731e3a07f4257c4af18593076136869b0d860b92257c1330262344c7ae8d4483fb3c7403981fd18520e5e0998d0f1eba04c46a041fd9e3a01cc60e84af00e60e5c6e28f5d0262358c7ae805101ba0f2404b809b02de05c477481fc85d70bac2f84cf184c20a3c78d86aa895f3c7403984af183b305c0998cfd1eba3dda257cc1d00e612bc1cb463b826604c467844af81a606dc6b38dc51eba04c45ea8d630b9218ec6998f67050e05bc0b882eb095d18ee10e8209007218ec0fd4d679b8a3d746ee81311acd37767ae81310aa235826e2c1330262376c6784c1d8c8235e25dbc23f0a8119ae1ad8e2e872f19040398ef7072e02ac05480d901ba19ac62446cb9d4e0762335cf5d181e03ac02880d3030206dc031821d00f6307479986cb1ec219ac0ff8289176e0b541708f6702b615340d78c4f08de3c1260ecf5d181e03ac0c081b7043a0ea41d58c4d189e182c5dbc2df05ba0a2415382a31dbe09a40ad8112872f01cc3208ef71e0e034c0c08c4b183a31245db80511ece05bc0b88397013530765db805100fe06dc031821d00f631147998f6103f607fc1048289012e026c60e816f02e237147764c45874a0ea41d383ab189a3114627819d00da3772783c0511df53c163058c4c9def3c74601812f1bb6303a76cced905a93bbe76f828905a90e5e1cb8ee90be13bb62f8852703b53ba617585c705013b7e09d865f03fd3b6611f860c9d6b131c17e8f411e1d3ab626383a703c53a9626382fd06613a561cb809a9d170aac0bb4e7b8a4a17c2722ce990955377e19285271d0a12d20fecbd503fa35826eec23f018115be380856e9bb706640954dd78056046a320c0730c82308c0998d0b1eba3dea094cf7d0251371617582810c2e0b5a320c1811e3a328c0af86411b891d06105821d00f61d0400281288c8308740698ca30416398c6d4804d00f601cc7228f5d1df634e407080611bb6))) (q (ReplayFast.packedGroup 6 0x3c3e2d6860c9e17165c2d94f098ad609c2783c55f0ac2385234fc43708fd15a627885690d7e12a42ae856b0b661b1413845698d3e1d0c13885610b650fd62b483f509553c162f685eb1def05e40bb805101353bd61b883a09d5b12347564ef18ea21c7a777c321065200c2776c0191ee93bae02a809e806b021404180348d3b163434e47cb810a020c27880730f953ba62d5861f065d3b7e33c8ebd04d9375e6eb80709d97161c1604ec18dde1bec2034eb582123b726d7c4351b5d3ab627a84b49d430abc3074e7d890a162473e4e95810a020421984289cc7009c77f4e5984d61612728c0b3015e0214040857b0b5211a42164e4f87b612026d7c08500fe14946d74e498dee0fda426c521109938be2a085129bff118c3094daf87b60e7a67dc26f0d461d1c7674cf98d7e1a7a673c25d04dd322e1558dae98f331e4641827519151a7634e865a91631cf434d865a915333ec0af8cfb00fe020c0ae8c6290a713a425b484d810a020c28f88a88ed7383c3b5483f821a09bc416ce110f470fa41fc476b8f121dac41f880b109a097c13786a10dee3b7442947898f12042408388208f131dd408687888ed71dac0128017022637fc041808110d62084130826f0d321a9445885a70242392413c476b8ed61eb40128017022602c40138eff1bfe1e8c41648c999ce057c62d482d84c2020c040882d04de1a647178e49024209d4464813919f13926675828b19cd20b6040882d104e04e40908ce69c5f09843528f1b051e04e446488cd8b4e3b2a3d1c0850102233421583e504c238543d14e278d421bdc1fc48cd84c210bc0d2882f04de1a8437b8edd119938962d381210212101c75f83f89c2b0fe4709c26f1c231a8c37c4e0f80fe009400b8081023205ca6ffc0af004a049a268c4d10b0937d633f86310aa51cbe397867e9bdf19fc35f84a699f701fc0418081190a058c67d4de98cfe18c42ab48a980e622a26f3c5d90d0136ee2cd8dba9bbb3b043b04dd18a321a1a6dfc6a31ad136ee13c8ecf0c6a1d1a6dcc25f1d2d36ce21f84149b5f01fc040843702f136ae31983f88cdb19b433c4da997ae0fda6b9c5870b661cf438e86810ac612a26b4c7470b65359e02a809a9acb07340e785849ac311a46aec0a907c5352e07183e284b3014412c4d418b3a17e269cc22d04a5326e28b8c9a8eb71d6c39d4d3387d210521bec37d06f631a2697c5871e7e39aa692c2491d11348e2aa8d198c621d0a68ac5130a4a0dda687c27d049933f6105808b1e8a3d3a668c083046e0302663c5250a1907ee30c860c836b08740da820903f532de0c980f781ee049a658c2990c99096606d809a84a309640558250872f0bec1cb8480993712142544c4d87ce3132627c70f0ec531362fd83f90de61d82624c43708f9047630f85f0822f047400c811698870c641fb4c3f8a2e1aaa619c23705b930a62c5867e98470f1c2a04c1781ba0f8a607c67f0c621562601c0dd01352ff612e86a304d92f5e37b868697ab1bc438e84a70ad20fda5e9c31b07111d2e15a82908e8301dc03d86388e63146411346d58c4211ea360c25d057209e235ec67507f11a5e247850a8d0b10c41b884248cfb10cc0a584268cf715242fb4677887e105a33ac6f70e8a3b3a338c7090cdb1bcc1fc42938ada0a4a335c73d1d9d18ee1e78519070d12462498491006118e612482168c57043c0b244db8bb6156c76744af8d56097c78d8292889b097c149422780fa01dc11342c19e7e3b3a113c3cf070d07fe304829e836f0fa420c41a980c61b543698ef11e1a002c0f441558032076208ac431085503b6198863900e1031e24a850a818710dc0be40738a4601ca050c15102aa03fc2124033806602846dd80c3185204cc0988d0f1e763502062c0510231030e6c08ea11b56037c033807900c6331c3988d0f1df632b409780430032013c6fa8d411e4a04b46f7835b069637ac08a8df304520e0c33a40a1818a033406280330142305c03380c70e62323a050c0c5184600cc0768227014230cc06280c31aad028605080c3044a06dc66380c703522ff40288e950582303c7ae80ef187e0a2c0ff86850d7a0b142f98127017602f40cd8c4d0bea07f462742c1998e18ac6df8c3e844f08940db86710cd6019c06187310cfa12bc6b340ed818a00cc06a8cd10e823122062c0c501da04cc0988cfd1e7634ba09fc0a904a503b60628c2300661134076813f1eba08c40988daf1a9504fe0198c23018a03b4226813f044d093e0718252844f089c79d819e844f1d3c0c081b700c61b0411381311ac635941d883431ab904fe0c0803318460314076844d0582066c36081310336358c23a81b7044a02ec66c828b03fe1a1435e8efd03360b8416285f308c2103c127813e82eb126c0ba42c18e9e0ee40c08225036e1b0414581ff0d0a3bf435e81311ac611d416085f3058a068c09f83a5881e118a160c47504230ee423440ed81da08c410880a9033204c47ac8d4a842303b4226874f046204c46a582e904a103b62268f3b01d9045608a83a90762393a08ace59074e3942076c44d01da02f40c08225036e018c360819f0516089c0ff86851dfa19bc35e81311ac22f5464d83a71aba084433d82e1058a17cc1608461081e045409f42c188da06bc127c15b02be3bac63f4211805a03cc07a833b0283136426d858481db) (q (ReplayFast.packedGroup 6 0x166c542422189d63952001c22100051cde2ec873689db13b478b48bb8b3a3dc2047c3b91ac100fe01f808e819710c477a408d8196023245bc3e71c491a262198688839307240f848a781b63e0a43cc4eb19351d4615c87208e830a9c75146978a461a5a07fc19701fd1b9630b8f5e8dbf185c76345cd846a1732349c4cb00091a260a584288ad301e403d844c882f0f1c1c3c2390181089e1e78470842f1e84453851500fa01dc03d8523070e175c10b87f911be22d40ea831b0432105c1c442178f42085c1c38bdd0bb2175434488a706f217b42ef807d00ee01ec210822717c62eec2b4809d0dbe036c14c82f6882f1a4c3724227914e14540a58bdf0dbe089c45b43878f42085c21d858d0a2a01e403e83871cfe105a1c3c7a10b1a14543a885230f42085c21d88a70b1a17ac2ef851500fa01dc1138389070e22dc1e484811f46102c45d87f3116a22fc7ca845509e23b9c46145698a2a177c2f587a1114e148c03b807d0712089c45b8387079212047d1840b0f0e22ec3f988bf03aa041c2b44689914e163428a807d00ee37cc34485db0cfe1a4c370874107123e747d046898a2a229c6f9868910f222dc291807d00ee17542eb8f9b07123e5c47a831b11853e5e22a8f991f2d3e6e37286e10d263e943a08f9a90f3089c3728693034e1d043b646899be6229c2c6851500fa01dc34487411f4221e433f86e107123e7618d87f290f3148c28a85d70bb22f743fc814b10f11a26291843b114e163428a807900fa01dc34486910d26049438286e30bb63eb420b82270712175445b8bdd17be237c7ccc31b11692f7e22a814b11012f7603c807d00f62f7c2808bdc9be710ec453858d0a2a01e403e85231be61a2434881250e0a1b8c20b8227112622dc22a88a111cb175433f42178f423e7410b46df8dca1b843498faa842f229c2f585df0a2a01f403b821711ca148c2c685df0a2a01f403d86df0dca1b8439f86931be619fc7d287411f32183427e84ff17c537ce03b807b0fda3e7c44d42178a46229c1bc85df0a2a01dc03d88b7079e089c36f86e50dc21cfc3498fa51be6085c3064fa98baa175c4714fa386363e8a6f9c4ff00fa01dc03d84fd0a7237cc60b8cac842f3e6410b82190492075444d4f9d8f42229c28a8f9d116e089c37286e10d263ea27d2c58d0cfe17547d24fad8b1a176433f4fab8b1a145433f85d90a4621e27d4c58d0bda177c28a867f0baa176429188791f4a0b2c309861109fe3e9e2be829c9f4b01dc03d88071f3e23d243cc07700f621e47cf87ea9f3b1e842f585df1f3a11f27cfc1d504313e767ce8f9f0a463e8a319c6331cd93e8e20588ef11a219d62cc86750d9d3e8629188009f3f229c2c6851500fa01dc18d83890dbe1b8437983f70aca19fa7cec8a70bd6177c28a807d00ee01ec29187f31176075410c86910dc623961c383c908fd22de453851500fa01dc03d85230ffa23940ea82190d221b8c1c4831b116d3e6e22a87f89f33164c2d685a90f9e201427785b29f2f3e5c4724f9580fa01dc03d8e77042e153433f86e1070d229e2918f950a4a229a7cbc45511bd3e563ce851500f601dc0ea82190d1a3af4349858d04da159c2ed46db9cde1b6a7c9c2cb0c1d08be11781f283bf00ac00c81de9f23145c2534f8f8b02138a68ac48f0a4612da003cd150a19001600280069f1b186430841cb80ae046a07fc0ff0395079e0d9822903cd07760e081dc9dcf165477385f69f170b7c16e82a705453e2607f842305b13e1e0ca80f691f723ec48781d511f93e1630d82f4858717542ec82c29f07015404b40eb80f203ac0c386269f0314742534f178b2e121478b85b28cc3132c3304f7f887205f27bec3e907ed3dee2fb8e711d9d087e0d9821e895b145c2564f7987e616127bbc16302ba324a7bac10f11590bbe218839e811f084c04742ed85de0bb27b8c52b09993d9e29582b91a813d8e35182729ec316cc362826e8eb71d6c79b41e99e3e07a27afc5a90b953d6605b80a704a53d4e2b0826e9ea31cf434d8ce6837706ec0dc86289e9f123425b44e58d3609ca270c4e50af213827a4c5950bed3d161b8850a9e671cf434d826c9d7f075428f84ac81db046460840058022001407646478b52191a72fc2a91e65304603480671821395e3d28ebf0f71307612e8c1c9cab326c6f2ccf904d9307e69a8131183d304632c8c0100d2019c605c12f18151966098813319d9048e0f5865902453016608812f1809378e01080150231376672a8de31bb2130c6f24e559cbe39542628e569cbf131c2658e5e9e831d6476a47638a5617da3acc7590ec53cf615c87211e730b9436487649e6710cc0a581769e5b1a6c13747118e223ae2679c131026633ca795c2a705ed21a6434810d10193c9621985f09a9301b403480671a9204c461847118df61c4275fc79f19fa1ed2464c107119133f61f386cf0db33afc75c46cf821a3b7210fc21f03c5001e00381e88cc308ac0f446458d9e1b62145c4950a2507e618383768397107c16c408b83963bfa001c28b0416022c09d8003001e33f2045c6611dfa3d8432281f9000a022a741c2a91d0533f610e8cfc9e470c542c2432d80b20cb2790c0fb024d255e1ef847e8f0b1e14083810d12ad1e164998109156d1dc67908771021a1e12790c109020e207278bc73d0e3a129a788c2a70be1) (ReplayFast.packedGroup 6 0x16547384ed58b2a3dea597cb2f05762bfa5bbcf9716ed30e615a8ed51e960a425cbc3f71efa0f9c5cb48eb9aa204c461c48e191d6238421e88d8987730ec0988d52895f16342574b7f9c3a0b8c7014b7796ee112c5bf50a184d60c2a84fc05902312bce15c82b515e54276219814508553ee621b8fb881e703cc07a8584a13709f419750998866109243ac875088621b2769ced31f69425e1f8842687870b1c1e14367886e12021b0c36706c23bea84ac14b0855424e7018e310a9a38f2848c0ab01520b72847c5990b692d3e1f483e7169d42360ea8976a117167c79885f6a11316ac8444e1187d63842844c61d0816421e27b85ca9c9f18742058e4e8c6f0ae431b8d40a10b0aa41698143053d40a630c869ea0030fa480042d185a240a414e508387be0f5c06050818b0e3f0276fc5891dbd37966f284a8a0ff052c14f4f319e62101a82ac73d0e761bc437d9054a0fb16642cd8b14a0f7162428f907a8c9319241e9504589e2411283dc1d50ac13fde2cd8ff6a0f316247ce4fdf8b120b02708c5a71fbd0fee70883fa9fbf04847ef8414a0ef1c5c43c4fbb84ba3eea83ac1d51309401e0ea90069da73b4c7ec4a798b3e168453c507388de386a79ec2491e791b1e36382e4a0e3185c36f83c719350d1e00d83469fbf3f7c203506f877e118a7dec3d51f793b7e0ea8edea0db0434366506b84ba0882834c3cf181d384e0868e12a0cf05dc0628178907f097441f5065896a016c0ec4ec187ce3b02831c4f90dc939c67678e710bf11b1e31886c6a0c314a421d8fa6a0bf02fc11c8dfea0bb0f1c2314dff8c3637fa07dc0fb1eb51c463888470a0b716b430750598492270a82bcfdf1cc9415676e812f080d2f762c38bdca0a709244e3472f84921cba6f4c2491bd13b5e76b8f7c80ab01540bd505187d610f475c504fa05e30ce1518c33053d41361248554a09700ac01783f2892704347f04247805e124a121c24704861942824c97d04922722811c0ad08d13c2e8118d191e15411e1e4843b08e13abe08687a28d9b097474b46238c461b3418e46f58dc21bd2009cefd002539fe7578ece9a6739fc699456189b61a8c13685670ac20b026d9c3e91b654116124862ea0870c8c25d50418a3616d20f2c1e504ba166c13b503f8102007c819449380560fcc249503da05e0a7281dc44319f92e962ca8ba4a0730efc1e08fa6a06f166c2cc8a78a06b0efc2344ac9a06a2b4c21e8ac8a06b110c21f8abe9777161c5dd5033853e0a84041902ea063020404182a0a05f099c1348030a05b166c2cc8af69d2f163474b502b85960bd226dc74709b540a611c860ea04f177c30750258c360b2c30844938b22099c24985849e93110c3ac8f489e733ce42fc50238a5613bc2a94fab8a4e3eaa7e8cfd1097540860e281d8a03f0754806d00d1ae53fe62eb8ff8a03b040409b8176a037075474d4fdf8dfe1c227d3c6171fbd349e1538d270c363e9a80cc24903aa30726f2c5611bc92ff60ea8bfca02f0ae42fd501583aa25f2784cebd1e11404e0ea8982973f112c21f8b9ea023097467d500f83aa25ea5d2c5970b322e922dac5870b6940362b08fa0a01716345fe500985723a22803cebd1fb118be31785b2a00b3abc79b500385723072800c3eb16f93ffe28f86809c9339243914b9d87ce2e724b9c1d512e53b8621c8ee09ffb162c3404ff38d463fca7fdc58b1cfd3fe61f48da89fef097439a866a9feb0c6c5ea4ff38ac209b27d3c2cb1f4d0ff61fe87229fe3110c2fb4fef829a0b4c213857b0c21389e1f38e269fdb09742d286289fd733e41394fe987ce389c6734fe7884616126d4c58b1b513f8e2c58fe30d0d3f960ea8f339e6639aa7f1c6f70d9d3f8670986ce9fbf16a43064fdd80a6027a7edc1d51fb309741364f2386263c8a7b1cf630bb53f5e2ba85f097fb2ff42ed4fd59cee08621c4c0890d0e1b8c1c44fa5821e3e927e9c25d1fa13e967838fa487fb1bdc1fe4fd183a609b27e7c58d05813f365eb83fc86c30d8402783669f4f3e9c3084fcb9d3212a2799c25d1e653b267648edc89cb139476746c58d8a16e239cc59f08961ce27e4c0bd05b93f1e28b84ec9f8b161c2c48adc9f87185c64d4fc18b320b0216dc237032a0b6a7cec5171f393efe016801d02313ef61ee80c09f7704341374fb98b1e18742f845b7821a16da7dbc69b0ada09b27dac5a1057217e27d9c61b0c193b4676883ca9b7317642c68db89f630fec7d7c6f70e453eb62d684e6862b0c5418384b49d4713bc3b18ea30ec13c2e2778f0a9f570c9475647278a5613bc3934fa59d9e2f7e39e869b0de22f7a7d1c1d3063212ea7d0cf330b71349e1658d269f3b13c45dd4f9b8e7a16e27a9c6810cf21cf475e8f530b653e6624284eb0a2e37ba3b1c59d0ec53816700846f1c093e5e21f844316e91396272873c9f2b2f5439e4e1f8896387a35ec3e70d79349e30d8d26823b163c08e4f71821e3b727afc3db081611ea35ec10f0d793d4627b84de9e7f0c9425d46bd8b321af278bc3dd064e0e8a77acf511cd53b1e3518ce69d471cfc79b4e558b0e162c55d4d418a563502712c5d50d021cf479b4df38e7a16ca6b0c10f07fa34a670882729a4f141c3094c9b8b5218425f1cd2708de34a25efc3f90ada09ba257c5d9095d2f762ea859505812eee79f85b891bf110c77348c38b2a)))) (q (q (ReplayFast.packedGroup 6 0x17648408515094a12ec44c41638f8a224421e888a82a706ac3e240eb814e03ac2f980b50b6202e4034806708d20a0447540eb8b62029c1408c1101d6164c08088232022213a075c163014e1f1407587c5014e164c2d88ecf0e761bec352873d0d360a042be8069004200546a48c110202044c0dd81531d3e181430481e7107609c60a581e985520a7a0f3c25d02423ae41388d5504f60fb41d981b30cc106ee0d5881082c7029c05a85b10172118c140815380d2019c47540eb8356227a053c0a702a61e7c85d80eb0b62161c036806b0b5e058c76a852909c213a427a88b90a2e38920b1c5b10b5e17542c3806d00d6058c76a852909c213d47ce88ce82c7164c76783e720a903ae46c88c119fa217a053c1530f3e42ec2b887c5017202d430d80eb08c618240dd81e703d2164c2bd80a7022b0dc408a40a79d9e1d1438780a7002a026423882c304ba33ec0b183cf0f0107a620d90b883cf17b430d80eb0c1207a20ddc5930b5a3b3c3a2870f0e7a1c7430d8571055610cc2f881bb10ba1f8411388450a4e216c0ea8878837715c4155861b086617c430285931d9e1cf434d85790afa15ec0dd8fc5016e008c1038512837710cc15580a7002a10843a082771d3e04040bd8395013503ae2c990bb0f8a1e7c767873d0d5e186c0a985710af6079c07581bb0866426421390b9026e13f430982af05f220ec13bc5230fd23f9443b41bb81d6164c767873d0de206ec250884e837709743b88cfa81d7164c767873d0e0e029c00a80eb0556025c0dd884f10aa20ec3bb81390ca506ee2c98ecf016a008416c873b0df6097467d81bb055e058c3c7878b07d63ae20b1c06b00d205740b18c78837709742c98ecf0e761a9413c873d0d363cba075c5930b5a3b3c3a2870f0e761cf422082af0c0e11c406a87bf01d61c1c3578579109e20ec73283cb06d207dc28940eb8bae1bec35287070d5e1a6c2c3805d04ba09dc13c84bf11a621ec1f58e650ca63a7c32d83cb080a06ec18183ad0086089407544bf826201b40338c4709963162220c61b03d33d6417b41e78c360b2c30982cb054e186c0538bb705ed054e3cf87c52176079c0a981e88803043c67342c59a4e10920a9c43b0b263b3c39e869b0de20b140a98401088212863bb8849216911063b88ce68803213c3c5830584ba42d20a9c5930afa02d401081530e820c1412f8401216a1e2a200c43d02422152162c5931d9e1cf4357861b08760aac1628401109e10f442a44018876186c2c98ecf0e7a1abc15582c5024223142db88ac860b21b421e8872858b16b42b8857b086619f484c84270be204dc27e8613055e0b1417c812110750be612f828e858b234c427886d09de1cda0f4c79f2176164c0f488d905f221d412f82c519f50be63e281e911c210ec3cf90bb0b2615ec33e878b212a09747ba8cfa83d3079c20087c5088642ec3cf85870b2615e4736873d0d361bc40f4887f0bb2097c32d873503a623047548fc10632128428a84bb11e507a685d87c51cda1cf4378844311c210ec3cf857b0cfa1e640f48edd118107a608788c083cf1f140f387d721761e7c0f381e9109d0b1608688ac83d32364470843b0b2615ec12e8ecf1b761cf415d869b10ea19f43c58f7519cd079e3dc85ad0be61e7c3e290bb0b0e164c222844103ce217412e8e6d1b761cf439d869b0d4a09ec0f483e7117907a617081e904521bec20481bb0c520c146e241e98452176413682c5036607a435d41e78f8a10f422290bb08761e7c2c3859300d2019c3da8ecf0e761a9437d840903ce097413d84c91fee2ecc0998cfa83cf164c767873b0df6102439e86f10d36161c170806b00d2215442481e705f234f20f3c59300d2132c26481e70c52181c5ed42f980d601a45e68629097e34fc1ac83531d6634ec161c3cf1089079e03484c90c522f4413682c305f2079a424c57b04be20ec33e87771ee221223dac3e70f6942f61f38404a1771f443e290bb1cad23863e288e1088610fc46250bb8b521ee43ebc4430fad23e647c844311a942e605a80211e2217c41558150a12b213c221885e9d333a647c04d199a3216ca6d5cdab0b6541ce13082b104ed3d7e21a8f5ea057186c8154e4f886a393a7e2c43321290326310869e807f032401f40cb8a4a032a64dc61719352d0e21990728e9317545a1439d8b1a3f121cdc39d0bd60e6a330c4cb0e9219827ffc5891ffd3f362c58fcca163186421790b09c271b3c12f8e12a16f145433c4c9b8b52183411f8c9a8a7f16b429f860e8cd7166433550b5820e33ea859c2cf059a0302858c45508fd40ae153902aa15f10fc39050ad8a1a173427350ab80fe02141d050a981020214215503f855202bc05882dd207d302e06c809a8007032400140c38556030a594cb2916b5300601881472065196632c8c0b1801429e0cb81729687175c2ec8b42a14b020404182a2a147178c0be5097833a0a7a839c149212d419623484289f2f08b4119850c9ef7123c25b8f7b011b016c25a4041808202320e1c581038641920aac02b02a939562c38e24980f392c603813119e9392e097813318250c4e18983769c2f163472a41ef847607ba360c5a10d812ca65a282b11651381672582e31c2d2e7670282e320e52e168008b9d17092cbe0a2842695e72bcc5974f7b891e14447aa84b68583161c5d282c09ce3) (q (ReplayFast.packedGroup 6 0x2ee40af877a8517145401a420b902a223c4448e1310cd07f603f8081002e009408c81730f123a5c413882103c33b742c58bd6803f0cbc2d5858f0fea021403f8029004a005c04084e9003e103c2eb81e1051613640fe8343067a0fcc08c839b0b0a05cc426825b041601fc0408017004a04640b987891d2d082e413882f0eea2084405843d116d078600f840f0fbd007e00f87f500fe009400b8081023205cc3f787ff034e1dba00fc32f09d20a2c03f8081002e009408c8173016202bc00f80a5010a00a4041825503c20a8c819858305ba182c216889503461e420fec5ab016602c404280830dca172c2ef81fc83c302cc0578029004a005c01385ed0bc61ccc1a5833d0236049c3c48ead03c21e0c3f285af041a082c68044a38caa128a3fac32f016600a43ea908906751f6e15390a485170214041828a8f87145c40e88f08f7b146c69247b181120e2a3d6c2a70ed50cbe19787d48b5f020c0988cea865f16bc13e832e8f5316a430b909a865f02bc05885af01060204274864705ba1fd4197857d108a0a9405780b308d602c416e87b10f521f6c3d687c30f7a0ac470f47f589d2191c05980b1010a020c2ef85b783fa143a2d7c76b003e02bc05980a5016213a42d78083010220ec1658f8b0b0216dc420478380fe020c41a878317ea08245fc47838416083460d41bf837e3d3a2dbc57d1f1d044e00b8025022602bc093807f0102211c45187831036048446444a380fe02040b980851a06346c25185b718d9195603f837d0ca91f9603f808318c6317c1048c648fbf1f943fd87df107e1fd232ac08500fe0e6c0418654908b0214040857b1ca210bc21546559a0a344463786551a39210605980b1010a020c717483b8106020415382a0906b2fdc60c8213184d13762d6849509b900be017802d04d5208e29384b48f0312343c0414f8062053c819481d81060214039481181b60262406c23f0a191f863f08aba90070db428547e989e213bc56d47e186362aba3ebc59b1b7e3f623e8d015140915ae2b5826c8f9b147c80f47c59de6129a3dfc517090a37ba3dcc95b021a24da3dacb8d09d62e423d2c4ef09e22e2a3cfc5e70aea02cc85484628f3337346a982751c411e5624a85330a191e3e158878b8bb23a223c0c1c709cd1df617285291d411dde5ea8df289bb14cc26e408b8476022a3b8c5d70cf11d9e2998fa68d130dc43444755832e425a032c5ad0a66137a02fc05f00c2019460641af88de06ba39bc5eb0bda05e2011c02f004e008c00d82a920791bd627889688c8b166421e8eb086d70f9c2cf85fb08863cc218ec2ff06d6191418e40498092302a146c2bb04c20a32349cfe705450e361c6805118050ece1d986928cab08341c089748307060c06a86548d5b399c15886ac8d77186c85986108cf731c40af8cfe8cc3170450784eb1425193e5079013133517de68c85588b8313c42778a0c8b6f1e54401820d115116be73180c08a6330dc0988d4e89c730bc0988d4689c314dc100850c89930aac0bc44bf9aca081a252c19505320282250cd650c99127e130828e88f3066c095444780f601e46424445805e00b485044418c3a120211ac48d09e612da0e3c1c7046a3bfa20dc0ef0ea906a6025811880230ef4186833a801b06a4198800d0022078a202c2331ed211e200ac52300290fb629884470bed0eb611e81f2872b043479643018802246a161c55d1bc909e627882778a2e073e2c48d730aba156c7e541bd877e0dda0ddc525023906061c68c16827b1c4c3af867b08e1042e762841482071c7c37a8ea88173132c2628e28816f16846ee8720816b0aa414f857700db1494741406b80be193a034c0e9030204f202ec207039e142a00ac48f0a19004e3dc80b9002a1e94009879f0b1a097402e8e570c2e1b9421d861102420abc72b85a700da01ac0348d5f1a7a2f6413c83ff0d4e1cd427b84c90f9901763d28121002601a41418d4e80271e942d380b9002a1f1405b80b500ba103472b86170876111421e8611055e04841618767103a162c1f381bb05aa203413b85d904c21a9c39a86af0de23b74754810b0212040c180828f051a04f40de8012837700543e2902503750b0e0908617002a395c21d8611055e1f1421e85a704ba09e4353869b0d5e1bc43678de31166339c00a86171cae10ec30686110ee20b0c72f8868858710cc15780b7016a0a2417c82d5026e0aac21484fd02390ace7138e9e84ef186c3089025055e2034130827883ff3f0c20641e785660b920b1c225041e127c1a840b981da02e42d8840c81731ee43e280b9106a110c72b40b99bc603b400a87c500da01ac034858d02c6169c12e81210172395c22188c107ce04343678ced178633bc67486ef0b9218a424184c909c623da05cc163024202e405a84690f8a01a447c82831aa1058e3e290951cad054e2cf8ddd0bf503b66f1806900ce301a075c5191de1029e2c1829e804315f42bd814b0cfa0aa40ff40159cae029c07581530f8a02dc05a806d00d6058c46a85a90b560b7484a88d311b20ae400a8e1d1c8e374c2df84c71c99005601080150b8203b20b1c16301d61f420b1c7c50b521f5a0a9c7c5113a395c2d4889f0886222a075c0a702a62044075843b0b2615e42bd81631116210479981d31d9e1cf4378825d1e6633ec442810f1d521df418c867d10c6) (ReplayFast.packedGroup 6 0x12ec19f84b68bf70aec2fd485f85761c8242ec51b2099211628e8ff48f3f167c7f8418981762112001c189000513863108c4880cb12540324497892e13820c0c0af0f3d01a61db81808053057403440178052005a3bbc4350eed216e30e8f5e8a7b186429e48558a463112223c077088d05660c98158909f0aa460045618b1a158226dc58709b5213628d8de8909316ac7a848478a3e3e7a422c2cd20bd005e00b903e907f117c7f747778c42255a048c0911e2d0e1e2858511078a0e1a1c4c5870b1a2b4211dc421071107ce11d81f288270c6c3bb437b87d21a1c7fc870b06f6104a41dcf950b7120d624281d709d63ebc338482f88863d0220fc5830af6409420f8740891712142458622904f0bdc120880e82a704840a9426189ee3ba20a9c2bb04c2054a33ec5190cf9208613088cc872f188421b82ab072e0df240ac4350145203e69185b290170fa43d1901d08291ffe28d86788443075411047fb9aaa04c461e400b88be002c2148425032a15ec30a400b8bd6178400547f588ba14e47d9421b811239dc10d47ef8a22142c11c854083a308140e847e59fd621e23efcd3702623082336c58b0cd91f562cd85b480c7148c03147cb8bb2098439a46378baa18da254c51f03aa1c7434d856b09511e4615a85fa8f1304c45ff44d7820e04344a440978a4e018c0658053012d0eb626b83ac8a7b16b422c853d0c19190611d864089b31364084810715711e0e76c861086c711cc1b1837f876e0dda1bdc37b06fe1d723bac0bd1ab901460bc805102ed05ee02b805302f51ba633c8563094d115e22b86ac8da714947a246c7853203fa33ec3cf0aa519ce2c68e888ce30c6c7c046578d8e1552325c55b177518f62cc85971735134e53483cf14ad0e9e1ed8e8e8713065c837437d8c420aac17a433d98aa315c2fa8c4086670aac1538150860714841c4423d8a4202247ea422b8a5200520d9c2a9036508a629182051dde31120ebc3e706360fda0d9c67d1f8a1d5481a419b833a11a20c6c37119a5025e04b80dd1d6505fe06e80968247175c2c58d3281a30aac17b407f8bc2428a035c19502e5018603f82a900c1019e06d8d3880c30254600403b8722359a00fc1b3007201c40eb86730c79003e2948696800b001401d8bf2800b1dd463a80d109a631ac3ba8c7500c23184263800518ca1544007400589a631ac0918c770eea31d400f8067000a0024119806b18de030463680d5074e0f1c1818c73066211bc36986e907a60df4027c04f1df501860918c770eea31d400f8067000a08f40bf80c1077631bc2a8806082ff1dd463a80d181be03840684123801e1dd43c8406b878208cc3bd4063891e12ea004c0e300110006000864a80771f2c002812a801f1e0c637400b8c1a15e4285400984663ca2002c19b18de00241d48c73000a06345f9400980122fcc002c005001d0026004807918ba064c3e54009833631bc06a8009001631840bf86570c9500260028c6b0012134c5f940098012002c32b8c60801312f4638800518d605fc19e8c69007601ac03e8122800b066c637800b18c205fc1d3800918b606640c98c6718ba08a403c80d500c62fcc6388005098e31d41a98c69007601aa031c19b18de0e9c0048c5b0326317403c817f0016318403180d50332319c1148f0d0da608ac6384009833631bc1d3800b18c2018c0bf8c7101aa00242018c73033a065c6338c5d045201e478686d302622fcc115c35f06aa31d47528c688013066c63780d5074e002c630806302fe0024633819518ba01e43c4822b1e1a1b4c199422b8f12066c637800918ce0674639846f074e03540988bf318e2002c630822b044a31dc6318355066631a436986e907a6141c338478982622fcc638800b0f123182004c19b18de0e9c06a813117e631c40058c61045200243c4c4c706be31d20cdc19b17e61e0e1ad8c708337066c63a835918e1066e066819b001631840bf878318d6131c00686578452319c0cc87ca83d7125428384de8337063463983b10f0631aa0c6c19b0f95048e0088c6c8017048c05d800a8247048c3c48c5a824702a405d8eff00363bea030c25318c9003e2698c6a80173bfc0158f5a80130634030827500123c3432b8f1f001e07aa004c0090016048a068c0d118dd1f2e0988c5a8f23152463a478982622fca3c1c34318e11dee03380df01811dd61af8c7089a70d2c63840d18aa23192038c0d100e10ece11583b2800300040058dd689a3134c268476f95e62ca2356c433165d19ee21c83988ce319c4690838118dd19c61c1837b18d9046e02c811a8cab0f1419d45af8b1e0a1c5da44d992b2043449a44b98386076a251c585052a1442216c3e90ce2104a1cdc39b03560694481439b9392068c486402588ce0094060432f931625cc4e542dd8a420862152c2ab022d007e3e5801e85170214041808105420a942f785830855082e0878e9683fb0924356415f9cd63b0c73341139eee19ea013c4370145007e00f87d4804b02cc05780850102419200fc32f016600a419d832f0166021403f8029004a005c0418027010213a400f861f0f5a1ccc3b582a306860cf408c8581073605cc089878903b212e4251401f803e1fd4145820b002e009408c807f010205cc3c4815f03fa0b7412f882f034e1dd216ec80f10e23f8c435415f80fe02040b985d9178a))) (q (ReplayFast.packedGroup 6 0x334a003c339092a001a52ac51b0a32145c52a4cdf826604c467b40039c3236946fb8e4d1a56000c66f47898f12320260ac12f18290eb60e383ad0029272630f89c89b9f373c26284c71c55373e6e184c31b9d08e611c82069bbb1434287808502e907b60f68f0105ed375e4ab85b49ba70ee423e4231934a04844f0413f85f60bd47b78231027d0ff6275848507f9371632d8aee9b7f16cc374c73d0e7e1c7437440a3885e028a6ddc5d90fa936ae4278dab00611df63be8a1a969f0fac6b9487182ba21c247ccb4f11f136ce21081971df12cc659883cf166d36ae0a38c5b1151349e2bd8f8c85170a2c6934c638596318a0d7c0d5035d0d9e3108366894f145c25343bf80f20efa374c5890dd12e7621d8b9c8453020c11443058b360c120a7c28b029d35ce2c68fec835f06140d7469d8bb21a726b3c5231ef531668188c589acb312423f477d8e8e1b243a1863104921df442e4d5d84923d325a5c2bb104123e647c8b4a9aab10dc06180f10991354e3d1852d1b65352684089a699db02a46764d3fa0b225da488c4ef12211bd627786f49a773b2c69cc5990b362c5a699c54b1ce1150e2a1890e9a53065472145978b36165c592414d829a34a421485830ea934a60a6842a9a4f0aa4622907e9a4b16542fc48158b22149c40a455f9a3a157a691c10f00093486799899c9a3b15941fb4cfb8b3609740868cfa8cab16642cb8ac482531954094860c9a370054039853906ed015e029805702f934662eb87bc9a2310dc3108eb69a0b13bc4cc4d038bd612d2175c0ab017e0f8a173c2e705d5044e65b81129a032ddc4f641c38b02070c25b4cff821e19b2677c019013533b61558433028a33ae028809b0991017602e850e99d3403c4c94cd18152408a655c6f103ad323e6a68131186931e60ce80c098ef17647ff421b8a42086a229c5190ee110962298373084904f62218587027931d62eb90808a873e944f3413d827a150c340474d8baa1d32089c0ef0225150e2a785431e9131ce299866098e311e46a74c6f886a120205bc121089602da636c62101a131ae28b87d498d3145c72a4c67892a331a1cbcc8b072e138229bc5350a6e03020f2c2af03c931962418f90985b30b417a4c638ed6315a630c2d909912fde1b88bf698bf1e0c035861098bb32dc0bb4c5b832a05da5c8c2cb0c36409482e860e858b107c16248f388aa2e4204ec0db0139004e00988f2882f004c20b48f7802623da454c01311510e1e0098386872f004c1cb4229802608a2030c01300c100260098008829f004c0a7449180261242012c01300491aee00986ba98b3004c81e4c57802642ca427c013109d0f0e00983c29893004c8414c4780263ef2622c013205d31060099032987b004c7774c2f80263db2613c01319a1030600980c09837004c7394031802600c260ccd290d9d227644e8e68982f11543424c118c321202606c3c91cd11d761e785190eb902860508428965f004c0648009165d302e1e48c0186323aca2afcda90abe3b2a5eac31b0a2e2f54389872d044e418433e4bff855e0be25fcc495215906ee155843903752fde29280c697eb0abc3de43858a920e125f9c08702e521164228f9a82cb04e4044816497b71254299851297b3145c2da4bd78b2e16d204fc09f1dd6014c0314bd19f2e3d0a026c04d05320452026c52506e20634287849500992f3634286890afe1292234c3c708d112962188371031a12942144b4d885e2d325e2c42f08aa15fc2bc84250a0607ea0bac01302e92f0e2a582e4977309445f341fb88aa07ea5dbc4311cf52e6e21885251e2108ae0fb822a972340942bd842f05892e362998f0e82a310c41b885250d0a10a474383f102a12d3622a81ca968b1254299850d0bbe3c3a076c5d71d01004e07680131bc60a0c6084b398ab615946d54b2f8c420aac17d4b29844e19f421d85291f652bce21f880a95b7175c2da4ad5881e0dda568c25d09252b2e28b8fde911f09744474ac98c32416a209c51d082518ce3198ea8958314742428e98939316ac12640138816004a4b9c5331f59122e369857f0d091226244848a894f121427584a691e7160c4798969840a0a8a02ac05900a9256e2c48f9892b3161414d84be92af165c2cd89ae9293142c2888239097d246e6ed8fc290470c9441147d18fa22652481c139095d231656488c515950b7e16a8fb305bd0efe03b807d191d0c4e20e83bf062523e61f58b4c91e323c423148f78b0a23ce1f883ef006123c623586190c1d23862a58e0091b3260c12489ce91ab10ec11348d389f222220e5c61908f9046e0e5811b09751efe2eb87be919f17542ec8b44919316340878f62882f020c20b48c595b2112c56048c19d66411c34248b1916216ca45ec2cb11730a9c14e48b38baa402a456d075133902e672080b91b9922a682782d6914701ec03b8caa87fb0c6c1fe8670913f0e7c7c18398913b0f2485843c1878207e244cc5190d5522562eb85d9151922462c485171bcd223e2cd8f608ab30f3c2ac488b8b0e3d4a444c32510a922161b480c78a66031a43fc32500c521ee1e083768217042c24f48798a2e0d42001c16100051ee63dc88778212041c55d487589de2ce2439c5d9177521c6158849e90db13c4806486b9c3637e42a68e2290d3162c2c6898e90cf0d6c1d1486395aa24cc0d38a9e867f) (q (ReplayFast.packedGroup 6 0x24bc009808b0a86186c52a80d10c1e184c2d684fb045e0a0c23c8bef0f323522045c61b0b6219842e085ad0a6612540e3860f062614342f2808a908b2f5c4cc45438a86296c3e68975108a25da5edc25d04be267a5c3c7cd0b6a175c4bd45438026150c4cb4b5f85960a9c564c61b05ed1e262998ac8884b322c21b84250f112cc67d28b5e961b14ac556492f802624bc5868b2389e22842586c4f10baa295469d4ab589e225fa52dc98d149321144c7492f80262f6c4f689851422277c4d9899d063624bc67c8ebe946b16cc3e688c2945b296c511891f080228d24b9c98514221f344ce492f930a28447ed899c89ab161c72a84d50d0108fe11f82f6805f00bc791489f85563c9238fc73f08a5150628d8519149112066e9848089ab175c53343ad8de2347200fccef003d046e21b82ab19d5028e079811a803f10dc6aa8c608027004c0518e8f07f6007c5dd81b38bae1764577401f802606cc00f8d151d1e0eb426a89570a81007e0318013036633cc102801f103a0b2c194c3290642213a26ac48f09aa25ca0d9c0a300c60c6444f8e8f03663a3c05183fb1ca9004e00f80a3113e004c03183191d1e1c7c1fd806306323a3c72089571c551c7e1fd8e5503672c8c586871f0b71004e219848f00c620742c882a9029636a402a8c45002630cc0d9489f8146227c0518523003e164474782a9004e388c72a89b2913f0fec4cf85d91a9115062d8827f04a2388c2a085b481473a3c2cd80a30b661cfc0318d150b62161c13f8e230cf20d4c5f540a380c6028c2cd801f1d1e24bc291861b063216441558f250b661cf4378889f0e3e2e5c4f2492f9d1e166c05185b300c60c647118e5514161c7c4ef48a9931625b44c48d5d1339028e00f8d1500c6028c21b834f06a63042051c0a300c60c647118e8f0b3616cc39f873d0de2161c5c340a38a46007c2c88e8f0b36207403180a30632388c7154457869e0d4c23d40a39a2210dc154814b1b52028c02a8c410026115c45447b1850640aa38fc7430c621cf436e871e8dab043c7838bdf0b650c0681b85b4803f007c18089a50abf3e9447f43fb8a3614645164301803e261a0e8c10f07f6100200fc59b1d1e16cc3d8873d0d360c0436a8e8f0b3616cc39e86f100c60c6400f8bbb1caa157c2eb80631a2a0d4c1a783210652123c4f189ed16620a9c0e882cb029d1ec636a8e8f0b3616cc39e86f10dba018c18c8cbb0abe286c55a8aa7125e0f3c3d846d59d6e3a3c2cd85b30e7a1a6c68a806306a60d3c00f83010b3616d472a85d719f627b44f1842f08aa1b52180ca4f0a3614641804eb78b363a3c68a8063069e0c642d9873d0de232ec75b855f1caa2af275bc5b30e7a1bc42da855f0bae42c455941fb8a7a14cc2d680c703f607e2758c5190ab13a962eb8bba94a7146428d8a52938317644e046c58d8a10024a1c5d912853a860cb80c09d33146c4bb41d184ce074265dc98d0a4225b244fc9d31efa275a2a0c5d717ce0d5e829897a84270dc436987ef0a820eec44f401f891e2d1468a8063093a16c47758e99069e0d5c13f83ad04a238c461b8db5197637247018213003d3a6603183531a29347668e86808e3f1c7c33e800f86d2003a26ac4d508e61a5a0e8cd15075a07425edc5950baa3cdc2da873d17b63ffc28e89749d1f13a468a4bf1885e109a5edc97f0a42276a51dc51b0a3228ea598c5d916622fc2535c51714d5219e1aa8866968b149c79f4313968a0c4c5ed4e818a660052739c81d1c99219e2f785ed1e3a219a738c357074539ae1dd83b90c25398e48989dd0112260a2e0c4e900ca170272bc36d018139062d685331c8139464ba867d12f9040e1b481029c8f080c0604de39c8e378a726c53b0a720302723ca5510e5378e4db89bd1bc626d2722c22f01a12ca6389872d1651293e28d8519149d14fe30d82cd0a7d25761b4807292a725744a983eb12a9390600a869709ea071c0f546418a36145c4bf40078c322e3422d85ad0a6607ec56484950c820b542738237066e001a2ffc37108620454214857f0bfe1b4a717c57f0a1525761f483e712b92b0618d8ac09c5716cc2da873d0bb2159437883f7136d38a62eb85d9147d389e27488549c4b146c28c8a569c47146c28c8974831306242e7472f8a361cba70fcc491d21387679183a09c3741dc33c4e198b123912596c5d70bb22cb2700c5110a1614ec2e74cf39a360c1c0394c0599e630126fcc2070c9a02ec05f853b11e218526fbc5070c1d37ce6ed84790c211ab622f86ac9a4f0c2c7bc41bd8c0a06f42854cdf878e1fba320c4950a6616b42e68b450a1a19048134b2589de2c92521c5170a36290a5e2c35906a63aca252c455178a305c2528d26986700840a580130b0930562cd8ada970f19e42af8b868ce30c6c7d8867080d7026c0354199996e30cc0cc829e8f13115c060425581c609520cfc167033d138e3c48c1f0426138a536c51b0a2e29b2604ccdf182a302212acf9704a937c618f852506de0f6c33d4da9829610cc1f7837508551afe05f8fc887eb19fc7e68da90d7e0fd22a0c0ab015a15026f4c5d51be12e1e2ea85d7170d3796124821a866b379428e851f149d0c3618683350fdd379652d852116bd378e27888449b4b149466982390a15364e1ed85251d1d33de2c48fca9683175c2ec8b40831f063c6c9433986de) (ReplayFast.packedGroup 6 0xc02138c57705561d5463682711ed611aa09fc62105560a0c09f404d855e01343ad8a5f1016299a180c75b009a2af44058ad285a3053c13c82c387b6032213cc08b03a609e215bce9f203a0be20c8cf370e7639bc2ca83ed1d4614ac78587270322203c1e882bd0d2907a6330884e823732dc093826903d1007e08d801f05b1084e0ed808a834f329c2658ccc83071e540e38064829f13c449782d10602060c0a781a70b3616cc1618517111e043c3e686e90fa9069e2cd85b30f9a1cf43a1871d0c62145c0d38adb1239069e29283710016031c18c84a71241053e109818306020b440a7892f0a2e069c15b888f0b3616cc39e86af10e2145c08787d50bae2cd215bc59b029e2cb42da41a78b3616cc39e86af111e043c25282b710e2069c59b42b791222caa109c3010b360b444978517056e084c2da42b7894a166c2d987430c621f5419385d9079225142a985290ab239fa0c1c3010b36053c2d982d1125e0e6435e82c30a2e166c2d987430c621cf41bc85890d02175c54e882b1052287c822885d1cd20adc1d580d5034e060c34783d285871d0c31885170586002e1b884310a4a3acc06590ab079203742a985290916002c287845d1c8d1af6180859b029e16cc3a1863105a224bc49585170d8a24c42eb86bc8d8b14942528371018e245c4de8e6918163f1a1ccc14f06020b4449783990b36145c36288950b691b162cd85b30e7a12944488a8f034e2a1a1ccc3011252145c6dd430186021f3448c85170f9a20bc0878a2e8603053c168892f14e6145c1cc8a7b0bae0c021ccc927094a069c53e42d1829e24bc41c82d10f9a1b1441c85d518d50b462cd8c69154a28a42d987430c621cf438e852510ba0b44734852908620dc41e486d30e8a0e6241cc8390f9a31a451c483991862a142d985d50a2e1cf47fe8a768e8b0c6463246f5890a35ca374c5d714b105fe0bf90368cc3081462c45598876122a26dc5950b36156446142d18b661cf4162c7cd1ffe175c569414f89e2053a0bfc5990b3605fc51842c386321ba2109c5d7128505fe0ea851f0585053e0a787cd093a145c80688fb1f4a25da0a7c66118d224bc0a78a291436145c41d817f0632084c7528a1e829f31a4330851f02fe0a9c0a7892f0a3e15745dd83190bae264c109c2a7059640c430d8431107e0b1475980cb1736117406e85770ae20b44060414f8a3e05fc497852515b2230c41c8bd9146a15742eb874506322b4c387814f08620dc475986d3042605341ee853682ff24bc2ae84db0632166c2d985b50e8a176444a870f151e0dc475980cb118205fc2bf801b1b491986634892f0cc20a9c42288630d8a0b2c81886f490c71f34422c661125e31a46d7899d0deb188415384351cf615c42bb852505961d0445e82d1204a183c0cb85071892387c1cc88a705ed1986634892f0cc21f3436284a51c5241e2362ca3914be1b14492466198d224bc33084a5112a41e235ec7d5124d19864618a950bb22f622acc7cd1471136e50b8a710a3e21ca193cc010dd1053e2bf8499093623040268327029d0c162ea85d7140507960f28013125e253c5988aaa83cb218c4228013125e0c1433081e50d7a069c5c441e5802624bc28c8661060a211443189411492136c31a89671cda1d1438787430c62156427486f5044e16b403285330876079430a455992ce1564124891e90c7004c045892f0cc2218a422c013125e257c5618fa516f119861828519125e004c4a6896b15ae2bec35e88451646198444e85d713f922762c386791d7a161c2778b8b0f122fd451646618c3216c422a8b8d0cc12116182894d15ae004c497896b15f6146435e8b110faa175c5c08305002624bc28c894d108a004c4978d390b661d0c318873d0d3622745164b11925e004c5884afb802624bc2c38ba30c322bec2778ba1171a1e245308455055e34645cc4afb802624bc28c882f021e2de256bc96b002624bc1828d390a32161c53f8adf0c322b5c3f48b8d0f12288c22a82af1a322b3256bc013125e1f542d985d70e862b34318889d144525ae28c8bdc929b0c144978013128234e428c858717ba25ac30c894d0dea2e343c4891f08aa0abc68c8960929b24bc00987d50b66175c3a189610c62227448f43058116004c497894d153e0c1457d4a5b86d207dc2884a4997ba25aa422ce55171e211456f478b855e1e2a4dec935034e2b5a497c4f1125e268c2cd89050b661cf434d898d0802274a497c4f1149214743e6855d063625da2aec5871b7e15742ad8dee9117175433c48799caa26723e2c5170f89073e72a9075039d2116087882f9116156c2b38f608f8b146455547bf821a306219cc499067104f62cf813c8b8316243df45438b121f12026c04d17990c4e1078878851f167c417422f8af64262045c28f045e004c52a892f011614cc18982cb0b810c4e117892f0a66004c2948a550116150c30d80d10482255c407428f802624bc0458543086633b411785290b6214cc42282af05961dac3058a5b14aa255c1898bdb0b663d8439e874302021abc3188e8b1ca204dc254828f1379296e1418b2e908b004c29d84330556022c30d80d104a6036c0bc814b1bc51e66155861b01a2183c7b28f6b0ae2009c6ff45c192ae17045c383128b8329545a085b4845f004c497808b045e0b2c6f14313908a17644c4422f8b62))))) (q (q (q (ReplayFast.packedGroup 6 0xe7e071839e88ef3d9417b4473802a1a5c239878088d30aac2c8861b019d119e0ce8c2688cb149c2489043109d118e2ed8ff30b690fd67688e9e87db074c74743df8b1a379a180c301139509d663d8275193d0f760be817901e206a21eac61f01a10b1e0958f5b0152312a161cdf90f2907760bd81dc84f3145c70d418f831e0b1a06bc0d70ec5053615484330a4a0dc41618689029a15d42bf846504f10f4e22183e70f3e422c3af86f1025e3b721e8c62106dd0ef60e9869c8763146c73c872f03a6214a1b7c59106dd0ea62c68f628743412c0e24311862204a21cccfc30dbe116c726439192f209244e242118b1208421c3c9ab024227c21b7c5271ce90cde2a88e36864f0f1c7b9430d9b860ec46e54301849225fa17ac32b00c50bbe2ea908f11be151480242d98a463442168c5d7087a1d72163c527091e018c1b88e00858b146c4c14285883a118a140cf1305e109c62388c4f0ec5088e1de8386819f10e406742118b16163455b41cf826e2ffa0d7ca5d021e248a02cc51f00b106662ce859f13e903162c480c482ff17544e041498bbe17b417d407f8a4a01fc1b78316827f1624560411b8a5637a208ac4eb15c1035e78a84a6818b0fd42b185651c9212aa030cb7306362e5202cc5d503aa162409f403f839e21e2006c51f2035001e29283711d660f543f7857f022a1a140cb8210800300042d88035050a09440a48525029e10e424e84f11c760f6c63785e3000e3c74738400783b636d461b832f02622dfc0308d4e800300041ed8148800316c401a82850292053c21c84f10002178c433847f08f230ec43382850a4a0d4c1d3816f0cb1000624e81db0b6200d41428251029214940a7843906f2001c1a98001012a0e9a003c46d02b6381c5f68e351b6e034c2f88477007d000606b8149029e00d46f88daf0b620a14128852508722f141a4835306be0e9c0c3867b06da06bc34f85dd000e40a40f48c45033200046d58c5b092e0302000c5b90e8e1b2415784bd093a076c2d88035050a053c06281671d2600ac02c84d11e0223ac3fd87df076a00046d682e5065d000606982230002003461840078b6200d4142814f0872001c0bb8cb70cb1001e0bf85b30e8e1b2401a85b10292001c16b814f1b5e0a14128811b0a6e21ac36887cd115106be23c84771cf616bc0988bce81af12740ed85b1006a0a14128814908da053c21c837902b613ec1388e071c6a36dc23b80d7007f38fc1d483d30dce1bac321866f007e06bc65e82e31e3a38840308c3a84e305241ed814f006a16c41408525087211fc2f8847904e109e62928e910a16334c049841684e32f3c0988bb509e20d7c5f6425399be142a0a4c4f10291067e1b780308323063c0c841498a2e14940a7814906e209c406384db0322094a0a4c51704e2192c2928035092a16c413f819f1d9616b4299879517d6071c0a44271893a00d42d8827f09f62fbc4ab8aca84a73b2c72a85d9152a1f34523419185520b0c2bf8190833f16e439e8e55058a13520c7c52508720aa40c78fd70585063e0a585fe830f0f74770414989ce0d2426f403589e200d209fc6791e1233da08dcf3b033d04663d18abe819710e40ca819d02f20e4421440c38a4a0db41dd867a80ff0cdc186405980b2063c6964059830e062c6a84035829e00d402c85b10556186c14182fa80b300d402c814f04f20aac03f80c301263b8c0718ee11efe03c484f40c3859a094a03fc52504f101867ae8c5c80b3053c15585b1006a013630d828305e900d6030849d03b609e4292804d029e10e42d880350afe15cc24a805905860b9c27d82af1b6e25cc3e8875b087e33a201ac2790a4a01fc01a884080ff01842d8804d04f214940a784390556127414180c300fe13ec06580931dc602447bf81470231032e29b82c080ff076c6db8e3b00fe1f42061cf6505920bc203fc2ab032209c471f846f1c6a311c1ad82c7023630ea030c76b04f214940a7806100fe3a12030c0610ed609e424e804d029e0aac06186d30a5214d4065813f08763b9c4b940cb86e2149404983dd05dd01860268ba50b661cf435782790a4a053c21c82ab05c2127406183710da606343f783c703ee0eec2148eb3026e0c6406587cd089a052202cc2ab0b02429424d849900c2213c16880591efd0b4624d84990b02149421c88b900c214241d042c386e23f12160c525198e142c1018e5684e314942338f271005064621c83710da61a240a68468829329043f38a2b14861fac5238191148904fe29283710da60b0c29b87ee80ff12540a7827904e215fc1b88115213a052403f809502e9030e0a784390b1216e439e86f10e0e04fc3e685171bce030a09fc5b90e7a1c1c378814f087204fc63b82c0827f2a3c09f8a94858710e41b8814508510b065108a2914362bcc50f42718a2e1d24160413f95162bcc54640cb8a2e13b45128c77152501fe21c807f099203c484f80cb05b1030e51f8a41148e2bcc51e404d84f201340a78c8b0c4210e415585251cf63a1c2b88c17027e116422d827101260f7c77080c31aaa427a138cc631c9a1e6209fcc8b01921ddc1eb86ba809b0b442dc873d09521c1c378814f0c4209e421c82ab0b62149473d8e87027e0b0c21d804d04e10b4646185b30e7a1c1c378814f0c4209e421c82ab0b62149473d82d11d0e10ec09f8271055e) (q (ReplayFast.packedGroup 6 0x6444f7424d93aa27844c8861f049a18bc4fa424d821a0ff20fac5d520d9077e7ad82f7003220420e4c1f5039207cc45c41099eca109203fc1f31c89016618f807e800f001c4c380071322077c02c8485000e042430f8e8d09d21a0c090899d0a56263c1f3867107a6265484582871319077e003861f1d1a13e44cb40d783be3d1a003c0590212001c18c80d7072e0bcc21d8305000e187c74684f913e6110c2258a05049a27f2179c059060a1d8c3af869b01ae042467340d78c3e3a3427c80d713590936217845681af187c02c83051d1a269c003852b0baa0c64274824d0b26121428b84a701ae1c6c38e8e6f0d721cb46a088bb0aaa0abc1ff82410a860bcc1538bda88db14645814397894e3b1c3924305800e0c6402c81090c3e3a3434184f913f2284425387230dee3b744f640078c3e3a3427c8007135a001c02c810906921f92003c61f1d1a13e41cb80590212272434184d90a2e1b3423685d5060a001c26a44d99422175432086cc89ab27e44ef883513d90e5e02c81090c3e3a3434184f9072e282c26c8a04872f0e5c12e84d50baa136448789e70417190410544d98baa145c36644d5942208844c240598c3e3a3427c861f09aa04244e48e8d0d0619640ed8059164e2ec419f825d0a3e136202cc4e900b2283232cc9c9130113665f08e9689ab13544e48ab889ab2724562861f139209342bd81090d062b8c54084d5126a2a0408b8121116e33d421d8443089632dc4ca8bf1159d13561f38109072e265422186d91db9042608489c9133204244e484d9037604244e484d5021a2d8226ac109139213641cb84d50d0604345c989e5079e110c718808f1c71135608489c916f62724084810d1589042608489e10212135432c86610212241a330c109072e279422182310cc11966084868313d9042608681090d062672084c659021a0e5c08488fc8cb3196408689908cc331c471c46598a5604341e989948c97161c340873d0b66118c81b464989e22c921a0cc131a7a0d042638d5e8c871e943da463f89e2284a31cc3cf0e2116ae686812f026634f46128cb71a1515ae2ed8e190d4615aa177c65b137504f622185d5027a0bba239c5ab08e50ce60a3833900da05d42928c591a521432317c5ab210d17de2c383cf20d2156c2fb45ff8b36170675e873f1fb20fb42d9453f9d7a3f4a26dc4db0212043447e424b8baa1a043af86790d521294125853e8b5f102c831428b8a3215820c8c82d19cd00f63ed828a806f00dc01e40f981f23d6a0a6c14d03210eb62c583ac837b15e40de457789d617022bac51b0c7115ce34b800a8ab300540fb8e6088c7161c23145518b36400c15c81d31d1e18ba29fc25d1f6a1d444598eab076a061410f44f389de137e2d9873d0e861a2c31884d79cc208ac42e42778a6616b41ad8276860708f452d830288ab163428d868687c309244e841cb8926159c7f1401fa1622d341ac90b1169a0d3442a801e834f069c672401f803e115421781cb001500f601e804517f5093e3dc814f0f09028626b892a803f007c22a86192162093c0508612849f42c41f08455003e318c7e1824f07af0a0c178424fa16208cc12740a187c2318a00fc45511e6186421780bf015a02f485883b707ae39ac1dd801f014112f682b9050896f13cc26f448d8c3216a42058d0e85ef376c17b408d811a12da213c5210cf110961648f2a8173373c05c4349930e25bc0ea89ac867f22b4508428b878622e2065c32b0646149c2c882a91d0606440a58c450516186475d82a30d7e032c61343319e76317216fcec10d9d007e16f801f0af61092180c04907b909de299853f0b5a09da0c7c87f0025025e0c7809683f7148c0fd8854850f10ec42d4277891a148c7408bf90b9e0cfa08ac5890a3e03b207dc7e9022901c615c8f38807f32dc23c80fb084d00e6124898a8017002c180855904ee1542005c32f0072092418085170ab215441ce8979001631d4674400b9cda1d0c318873d0de20924005897503ae25da005c5170aba0c6428b803f1bce002c4b8403980720c042a8855913221f344bc403980721544180851704a22fa484040398aa2156418085170b3217dc40783ab04a20a1c70384fb06be0d4c1a484bd185637ec6fe803905fa0cc436b863f00e10c0618085590aa2094413f8be70c822eea2acc55104fe2ad412884f1060215622b1ccfb13cd15665f384f1135a155e28d8d2e8aa3094446c81db0c9e09fc6d6438397b609ba1adc61b1f2505262f685df185a0522186cde1098e394a020c551070630840208d37025e355c6844041996e0e0c61085510aae372462583551b8235dc684815d025a372c1ad834b1b8e0c3406a846f00823c7464f4557870630842a88718870701bc0998d091e761f7a020c3830c9201022a8cdc90ab2371c2ab80df1b7a0d7c2a88dcc8ab303842abcc2101521f7c099874f1a11154e2c48c3e8a8b163c30b806c8a6f3b940aa83f28a6b169415c852b1e71033e2c880ce89db187c27c8dde89cf15cc36944df8b56172a26dc90709ab041c4c74417984e105c47842b78b1a176428c88990bb63c6c15b44d1855e183c255c52905c6155a15bc6a3056d0b662c882d8895307dc4ae8418894b17548044497892625da248cee500c5072e20581ca8917110c3ac879e88ff0ee463c4115822a2b72230c40f08c1) (ReplayFast.packedGroup 6 0x92445042f7886e1102179c07700f615d2174c7e30b4230e2163c5750a3639da143c56904e71acc126c1250ae906460c887d3043b102c003420d9ff606da0cfc847200e1a320c8c191033e083410e807d115e12f4425421d843a01f441284bd1011087603e8079036e1c243798eae841b231c41588b50d9e1be43518fbb10ad067e0c888e911ba232c1f5807900fa10644ca870d0d6e15a44dd819f10b216a4812843b1c21067e4768859119601e42258e10832306443e9861f0b1e083410b889f033e06943cd87730f1a40ec3bc419f80f201dc0cf8994841b279430f858f042e069444f8786834f1f3c03b807b034e087464e8ca10a0e130c65441a78f9e083403b807b195e141c0d3421d80ee13142638ccf0a0e228a106c07d00ee344c65141c98dc637420c8c07900ee07240c88833041a21f42b486b50cd208743cb862b117d0876419820d10fa15a4359812500ee01ec10e88ef108e201210ec2ab0c3616440be420d8c360a9c165841f11ae08343cb814b1f8a00846fb82a0841b20cc03c8077117e043c764862a832306440d2876883bf1fc42a287ea839301e403b88e9132a06440cfc79313ca043c3158ec9119506462c7861b055605f610b8f2482e3175c7e7412b893a047e2d8800a81f313c40a780f9023e14742ae831b1776175c0958a1b105e040472f8a58825714742ae831b0bb226da08fc00112ea03e683d84f1023d025621c85250cf60e8c04a80f8823f147c5dd85d70ab6047c0958001155104ae2098ab2823f147c5dd855b0aba0c642dc873d18ee053c3a18631006a04ac08f8a9708262a6208fc1ab023d04ae0a68eb3181a2a1a08fd07b132904760418085016202cc2db41138bb616d435186491fb21fa207cc085033d02de286887b0a2102662f085e302f501fe5e485f080cf0c6c256403f87860a7a004c5d7169d001e0038191022e136c004803f11fe23f44868907024233f481d8cf50876246c48a403f8012064401f804f034a26aa027c1a515a2279201fc1a51329002600384db022e064430f804f0012261c47e8121116e33d421d8f5b007e04aa004c61f0322001c02784db00122b4447f8eb51c261be44cf86a3054e09cc1e883488013187c0c88007009e136c08b86cf1c261bbc352800911fe2404090825d119a0a9c67a82af01f100260c8861f000e013c36786f90d46136c08b8ce70706268c153806700120014044896e80cf187c7ad81df0225013e26d8117120e08c467a8f5b025611e401fc11308fa006405484350131002678e8c06800f187c00384b703760aac0c88009130e2664090807f09f2172c2bc803f1ade013c69e8cf5098e13147df8d5f1ae20f14399404f9ade040472581331e3a0d04681817c807f0aac30f8f5b02560cc417b802d015202f421b833b1a960d82004c0070322002403389b7007e269474f869920c61a945a589ec807f0aac30f8007096e01fc0dd81010b5604cc0278433007e0c04725404f8012019c4db85d9134a097430f8007096e27a40c8823110d2013c15589e307d604740b88ddb066211e416384371f86340462a40678c3e001c25b81c900ce040405b811f0b5502de03381011cbe00244f189a504ba06441188007041a0abc16580b713d90836155817101f332dc07c829e82e313e46b7411f80ce040400489a504ba187c00384b713d206441188869009e13a437289ed0baa04741f58e5f13c5019e30f8007096e072400489a504ba27a40c8823110d2013c2c7906309f227b42ea8067023e04741f589e30a46227a08fcd3d1e76343208ec4c7098215ba033cd6f1e7634aa004c19100121b3c434849304ba1bcc2b3842712dd013e2d185a7135d002600381bb032226344d189d304ba169c09083e7021a0e5432e86a70dfa04d413d84070812418c066843b0766277c27083d313b1001e0dd82ab0322001c4c680091bb632dc07c829f136a384c4e940098376001c02789db131a076c4ba81d51a69001e0dd82ab0c3e001c6ed8cb71e763d6c095833108f20bdc0b9802d168602ec05e85eb1f86019c1bb85b6800f013c003800905d2351c0ad82e103b605c469a811d01ba32043a98757043a34f40e38d42823b013c0b883c903b634d400482af1c1e06ec0c8811d05d60f8c3e8847f07760a3c7d3833e823b013c00381db1a6a0ba46a380d30c3e0b8421b84e1090206746138dd51a85002602781bb05560f547b5817101c6352c00484371e3a355c0be4009809e0f547b28e0f02e200246b881bb1ed6352c84480e303b634d4603811d023e0e644c0852b130905c60ed8d3506ce35ac1e787d0823f30bc7828d4302ce0834640411d980e013c0dd82ab0c3e163c08e889f1f7e0cb40b88d5b19020e041b18d62809f076c0c8804f049a0d9c0c88121023e038c06e80e109c625ba027c1bb032204844d189ad023e0e1c14383d5009e037c1a48c1e809f064409089ad0376268c1c382870c3e0f3c4d1812f0262013c62883e31cd60ee41dd833d1365013e0278d571a3e0c6c4d2424d8242047c1a48c1f1aae04bc12642878a3a0abc4c38191079e0a3c4d986e50b520b2c274899f07be2ca2126c1db19ea341c090834883eb3c741ee4191832206ec48481f5034a27c20face4f032326444f089a70c3e163c4ea824d13e6064448481a513e214640fa85af13f10646291810d113e))) (q (ReplayFast.packedGroup 6 0xb7203ac6dd00ea1eda02ec02b00ba166c2cc885080bb00ac02e8ece80eb01f403b851d17a5017603a805c817302e43f1407580f200ac01a873d0e0e1abc331807d00ee01d440087e30196004c3ee87f30ad218ac0db87eb0eda05343fc40cb8e7a1a6c0e980b99fb21f7203ac51b005600d439e868b00ee01ec10c81d3031e1f2202ec813108600ac03a807900fa01dc03d87ed00ba146c44d85ff0cca1a34358870904320a4c0e9801300c6221c31581b70efe032c449405d80ee01ec0cf402b805606443d7402b8f3a01dc03d802b049a199a015c02b00f201dc3db862b0f4100ae3b487d3032203dc05c87c1005601742a280ff0bae01e403e87dd1032207c290820c81ff00ac02e87b70b1a15142eb828900f201f40db870b0d0e03fc28c81de81ff14843d9405d8f8e1ebc05c87c11f5201dc03d805d01fe201c41b858d058d017603c807d10c21f8c02e880881ff0ae403c807d0cee3cd485740b980560aa42c7817d005605343d780b913ca23b43fe88590b16294c12484a4817302e440387dd0fe217542c681c8817301f403b807b0172146c2ba86910dc618ec45588190b1a239205cc07700f6093202ec4550e1619da015c02b00ba01f403b807b05ae02e407f87eb110220f415c8deb19820924705822d1e8503fe02e80b900f201dc03d80ff100e21841588273093d03fe02e80b900f201ec3a586b70eca03fc42c879110a103fe03c807b0e961adc3b286b3024a0bcc3fe90170fed02e603c88651142225c421872b0d6e1d942fd888c805701e4015843b017203fc43288430e563d2c42f40ff805610ec05c80ff025a1eaa07fc07900f60ba43f540fd80f61a2c2ba40b980ba02e2015c05d017201ec01580fd00ba03fc43282d7107a0ae46f640ff80ba03f403d80ff00f205142cf8c3903390516446805d01fa03fc096c2b5028903fe03c807b0fda1fac174880681fb017409680fd01fe1ff422187f681ff017409680fd01fe26ec221886e81ff017407f805d025a03f421f807900f60a4435986e1028a224c1b887311105051603c807b05221acc09280770ae903f603c807700f6228440380fd110104b602e82f70fb2110c07f40fd84e60a4205cc07700f622844038881050e20da015c05d02d2141c2e68509005602e409680fd10921f3c0088dd881fb05ac280858f02da17c42848bd105b6170c2dd85c51e3a051405580bb040200ec7c4858501fa02547028196828b12fc298842302b104b6283802b017201dc6718cdb0a9a094465a40b980561424280850700d201dc67185cd04aa32d42a58ce100ee21241a2812d0f9d00ae28485010a0e17340b4805d032a02e40b3814504aa00aa0a2c05d01fe05143ba8fa911a621243e7852b11c605bc47a402b8a12141c2e688490a120b6c283802b0da605641828011063d00ae3e78f890a120b6c2e6858f00ee0bac10389590056049c008852b034e2284403886106b216fc12482751c19059e05c819502d2094402e80ff05b611bc03b8cb30602330a05cc50102d201742c7816b02da059c03485f101fe141c2e6846f196e02e45f1812f1ad502e62e185c70b7a07ac3e78011017106560b4807700ba03fc283819517822efc0e683c9042e110c3fb884d1119085e450884d100d0736283807708de33720cac05d01fe140428385cd0b1e05ac0b680690be211bc72d85c30b7a39740f587cf00220c320b4c1950a0e065403c80770a0214240b48c951b4e01a46cf8bd10a9a36320b4c19502d207341168cd8839b0734034807900ee326464b854b190d073603c807700d2324c03c80770b9232220b4c1950a12140403c807702d232446d18bd11b16152c6d080791b3a17246c8419580f201ec2238d8500d2360c0b4c05d08de03fe03c807700f6225c47689bb0ffa09cc3a5405d80f201ec02e80ff02d23e9c28185071b0a111c03c807b09fa01a45e88d831af611bc44b82490ff905a607f805d02d2065436f807b00f235f422384fd0a062f446bd82e30fda21940cec8130a3612ba0cac05d01fe05a4305807b00f2361c0ca82170a19065603c807b092a126c3e780111afe132c0f78d7482d340e42d4858f0a0e1b7c0ce8285094103fe02e823b1f86326c0ca82d480bb185c2c780ff02d20cb403c807d00f6360411b81cd042e01720e6c07d00f201ec6c0832d0c9a07342e68d790a66363c6cc87cf0c2e16a42c7807900fa0c442e48d97098e366a196c0ff00f201f403d86df065a36046ca84ff0a0a2f446c482e30f5d0cb607f86170b1e05a60b5816d02d103fe2d4858f00fa01dc03d8cad077e0cb47e186df01fe13fc2828948865b185c2d4807700fa01ec65683bf0b1e193425081cd0d8e33543b383111f0e332463f84030f7505be0b78552863f01dc6628cbf18fa100c46588db087e231a182c5f505ee23b421e88e282fb185c0be42f7911a236c15a886e83930724398429390ca15a4409419780f201ec44188650a3212bc409416f9e361c1403c807d00f619dc20c8293110105a610b85f0825b329467184cb199503de10b8e4f2112102c21b861d1f720bdc1ec847d025a05a40cb80f7180e0d742e586e508d615e421087ee825b10dc30e840b08fa0aa4844830502de01246018019025a301a182c7cf00f201dc03d8c85077e17342838c831932132c2628c8d068a325a180c5f5100e) (q (ReplayFast.packedGroup 6 0x244c234827f11b22ee206fc04d0b52385c43f81d313623f6435182c50bb5017e2d489ea809b01342d48a0e809b16a44d8825d0b5216b45098221130500de59983df155500467d28aea800700440a8818f02a2123c0018591009a00660aa83a10a6e3962008cf572055000e0a8861b0afa000c0098037054e0b2c3a0801108ee0064089403782a2000c026805f003a00dc68d405f82a2000c0098579009a148c7728f55016d00de0a880030026013430d85cf038208e41668523030100467aa88bc8007186c001815106de1eb429384690af216c4008803709760e9c1418280806f0c940a84011886a186c16682cf0c123592001c21702a2207429185ad0b2615e42c8849d009a161c30d85f3031e3b940aa81d31c0206241b480111a3600541bc836d0a5214ec119823f024e000c2f8822f07260e3c3bd805f0b66042439e87430bae1a6c37887070dda03fc73289f513c204641f48f7d036e00dc07481e30e6a133c26681b905fa07aa001c151031e055411f8127009a085c0c480151ce615e47728d1b0466181c291819b02ae16c42f780e519ae000c14180e2800718b406f80e1074612c400140e582a2013410b818f03123b9468d886702a216b40c781d3042e01340c480150c0e15e47728d1b0466164c2d9873d0d3603fc3a186ed0e0e1bc42f78155047e049c739853b0a52148c700837900220da440e8591093a17cc02f80e30286311c0728053006206c40848e6513ea278408c8f7d036e03a402281e302b207aa071c2f101c6036c1d184b1187508fe0a8804d042e063c0c480151eca181c2d883d6846713a4411422f8c0e2b2210bc1510afa186c15382cb0e82063c0aa84770225066e0cd815108d2004c0e9804d042717cc08485d701ed066e0a884690026148c2bc804d032b13a4713808d1eaa33ca08ccedd09ca04620c1c611078e183a0c0c1bd0c25054602685f30212175c01a80d19a72034207ec1090bae0342065c233047d016e1858e1c809b016c065804d006a34e407e8ecf0e7a1a6c0a8834911f610044f341518cb63ccc57840fd9a722a442ec80d18c823b2a065c0cb00b6084c21982ab08be117400f861b032a0dc42928e7b0a76066c0c080c101a2024c1cf40cb809a186c06580fd0152054402d821281fb03f474a861b18ae1aec309857b0d5a393207ec373045e1fd2065c61b009a03f430882cf02a207940e9805b006a2e3406540fd8c362e3402d857b0d0a079402681d3006a032e2cb80fd0f8a3ccc28c8b08809b0b2c30d82a7009a183c294805b0b6200d469c8b5f04821904639880e80b7016c30d82cb054e060c00981d30a46085c27484f512ae0134065860e842f016c165818300260554114816e80b7060c00981d300b616e439e869b042e2eec2ec820d1311016e0c1801309d2389c259805a842f32ec32d8a3a83070c9404b405b9d1e074c713805b0632186c2c8889f0306085c15382cb083e013481042179a0a24444ab8d6110ea3ccc2ec8217134508ee76584e5197508de7ec865b15d104460888ef48393123c5a2882303a613a426b418587d60642069cfb50ea20ed415c825d0d921a8c31a82e51fb23aac0698185039107a615481e8845b10f4388421f9d2e15b433642198a3628aa10bc5191d9508560ed81e4841b118c2ad85671e31081e24785851a4e12441f940a38b22028a015c02b049507ae015862283c700ac24441df8056189a0e6c02b04850726015821e834f00ac328419f8056078a0cdc3c70c16066a0cec3e11309065e22c8416832b139c5db41919e361c1409c84a9089904961e7851b109a19fc0078529024a074c2ac417d8cf214fc007416f854e12e414e416d96e62da45b18c4d16dd05ae2f9810882d33f646e24109940604240968a00829b09241d8412d940605344bd899302120944005816909d23a3c7138ee51ace09fc192837f078204b20b4c3570a3605a400981d31dca05ac2ad846282d7004c0e9851b0b661cf4345821503ee346a0b4c0c31f561f5c31e84df15f1056617e84cc829b280c4c98109140605341c48a0102d205640b7846902ce146c061816b0fae1a8c0b6416f8116074c0b587d70d460fec0b6c1b30bb505ae32d87d715dd05665008169054e056440a808b03a61f5c4d44159859628040b4861b02b211a4068824113f6275c71185f682d313bc13b89fe82cf28cc48e888f021e29620acc90b1f4a278a0a6ca0113fa145c674886c8213264c08482e1035612344fd41098212102c00389c6821327bc4f186170b52384c4e389b902122e420a2d067022d050e1768250825b04b419b8e08825b152447041138666013207fc2ef132903f62c385610226176454840cb8196186c294882681ef2eec065c3fb0fae32ea026c5a90099030e0e9818e81732d1400940b593ca0f3c5ae407d87723a8203dc2ab0592050c212817702f202d412c400f879e14640318d15063213a4075800f1be901de2c585da80eb13a4397405d955e24dc0448a2680571e7401587a700ea1cf42cd85b309e201f4015805d0f4e01dc03d85750d1a17fc3d0407d9cda234203cc52506da030c285407580ea1edc05c87f10fba01f403c8707036e1fe4357866300ee15a431587eb029a1db205cc07701fa017203ac68b0056017403b807b06f201d405c80130aea200205cc69b0d16074c05c807700f6) (ReplayFast.packedGroup 6 0x8419c820505323d5423240218872015c17a401b800616c400582a90036026417a401b800616c4005848f0d9602e2009c003003216c4005881d0552004c7728155003610cc0a58ea702f600c200dc003003216c4005801303a6000400d84e90425006e291881d091e164415488551a2a02340e18d6702aa3d546ee82a30d2614e419c81f88033039400c848f0a46006c1b88e0110fd006e00c848f0a46000401080131c02074c0018591086600dc00d81c5038210742118e8112ae014c080804902f2178c00180df1d9e08ec6828b3901f101262d8827f04a2012404d838d0152351479088eb01be26545ce898a80a705dc2f187830c2202a4035403782aa1ca40ec826b00a6161420e84230132317a00cc5b10006002c247859101fa000400c84e91d1e389c2e784451046346a00cc5b90e761a943a186310e7a1a2c39f80030b0e17cc00c89c3006e04243b881d30026017c28d8a2f1436166c447815f20e6010c1128312803316e42f981090e7a1bc47be831900c600042c8848f003103f6000853b01ca00541008df881d326541e589ba80bf072451e4021803e17cc084805f0bae008474c8eca8043017c2eb8ecb0c82146428d848f004213a44118974804319042c8851500be000c010801f000216cc39e86f11efa0c6403181d307420b0c08880e880bf008400185870b32166c816895714622bb43c4851b04921e2a010c5d720f2008406885910a46017a07cc0010efa270a072c003023d00860a7801f004217cc69c80fc809b007c0b5402180061864010836f055a007c000818f064a364c1238f02804307940e98003003e00840268cbb01ca192c2eb855b153a137c50f40e5891e148c0f281d3003e161c2f984e91c4e13bc0fd83190212289455689350bae0c0a026c14f03ca074c0018587159a288c54f89331556175c6f2402181ca0792004c9c311f20fda000c0f90006002400f8021000216b42c98105002632ec0e9811309de16d42eb804d1539044e4fa8c75159d041607c8009003e008400085ad0b261fa452a85b50bae264a07cc5a90042266a000c021000216a44cd40018012008400f85ad0b52164c07c8e1701f6190400085b3159a1cfc3b840f98b2616b400180090042007c43f80e981d22a8454e8a1909de175c82040e983a601342eb8ecb0a3625b2026cacf09e6287a010c0210012186400f85ad0b2615c402680e901f20414036811303a621fa089c1111c4e13bc18c89f50cd61a6c3788f7d02d1044679981b31bae22c410c41058012007c010804d01f2164c2af8f331dea3b3c0e9810f0e7a018c4a986f1188503e62b8800901d2013400180210c32007c2c9800101f22e645308b1716a2175c12e81050416257a082c06d167a3f3c799820f02bd03e62b88009003e1864010804d01d200047d280f90bae2d04036896081f30134320908081d303a40268009003e16a470b85931d9e1cfc52a811281d3013400980e583a6037e79983fb0ac1013602680df0a4600242d4801f170a008430c80e900c6345418c832106a60d3c0de847b086e0392074c02103a616a43df89f681cb244c0e889b0804316a401089ea80bf0aa401340218042017c00981d30006148c00489c3003e164c2bc81950089017e00180211386164c2bc82330b661cf43a1868b0c62030c01b40458b661cf43a1868b0c6200de01b84d7143500de3eb820d0a3628ba010c5a913d600840048335003e164c2f9803715b6042201bc5ad0b52190a010c00113cd002602f80030012270c0d589e48013017c07c80030b5a164c0728ecf0e8618c402280090fd2265454f8aab1d62092451140098b52385c02f80f901ca011400485190b2605c402f80f9008a3e942c985a91d9e1cf470b80e5001214641ef803717322cf4010895e806f19d402f40098006164c2d68ecf0e761a9439e869b16122dc44528b67168e10040888ce707ce18cc7ec8143020a00245b68021166600dc0af81270f9500260f18008808b164c2d4805f1d9e1cf438386f101ca03e470b85790a46004c0e9815107d23df43d18319008a389c0ac81570e3e04640748b0682b3164c767873f08a626320a8c59300be000c76787430c621cf40728151132a263428c83ad0632389c758803912d90546072805f0026074c2c98ecf0e7a1bc40a883f9021e05ac2c98ecf0e7a1a6c799828b127a008411b41579e6611b42b041518026074c7db873c828707947e98940824f058c83940e98d361bc41fb8fa31fb1039602f80e50b52385c2c98ecf0e7e03a432081138ee205aa074c59300be3b3c39e86f101ca17cc07483191efa0422074c0e900be000c29280e506f203e42c985791c4e12ec2d981d30e7a1bc438381131dba3aa4022816b0233191473283cd0639044e71385b30e8618c439e869b0d16044c08c8f3315ed04667ec84d71461044e54d84d7143903a602f80e50b5a164c4ca8ecf0e7a1a6c3788b97063203a471386d5022503a607c8bad09de03a2089c5250af215c42be881d0976074c07f890d00da42140c385fd058103a607c8b1f0c8230545d440e58af215ec36986050d09038e2eb843d024605740f0405f8b52266c2d48a09009a017c06f85a91c2e16a44d889dd01c314640be405f80be175c2ec85670b5227dc50089bf0042244c0878fe081bf017c02685a901be26c44fb8fe9021e)))) (q (q (ReplayFast.packedGroup 6 0x2a8a0a3c003150505160018aba8287000c57f414180062c4a09fc003141104f60018a14826b000c52e412d800629a2095c0031499049e0018a6e823f000c590411980062d6a089c003174d04460018bae8213000c5ca410780062cea082c00315c903f60018a3681f3000c4a340f7800626fa079c00313b903960018a6281bf000c4fb40d38006289a068c003130502fe00189368117000c4cd40898006273a02bc003136100f600189ea807304346dc40359686004a011c1c703e207cc0114009817e00f2001c003001226cc068818f03a63482001c00317ba146c09e8978800700d401c800301a6022402b8995140a26ac4dd8a0b057617fc3588761051a08ac69240898072000c069817f0112261c2ab896c811303445ed80df0006022c711808881bf000c7d58325174a389c26d8f6081a300d406840d3807200d406f80d301ca0346068899681cb0a9c001858707a2022c71181d301ca02244ce896d11fa175411e821b1caa07dc69984e90a460abc0b7408983a603947ee80f3130a24540448cd71a4627b2079c5d501e623fc46489a481e7161c2ff888a81cb26344ef89050baa23244e940d38072000c01a858701a5037e01c8003006a161c02b80d3932a28144be89ab1416166c2ea85c10ffd015e01a805705b203462b189ac80af00d416c89968073047c01c898b1342063c0e98f328073047c2d8827f04a200e44b7851b04922f9c6a4403980ae25b401c851b0b0e0024252899c80af09442c385ff0012015c4c2819d0a362f9c33c405784ba0ae42a88057021a34fa05cc0b9002500d601a812a819b09140f340578b2a015c7b040c38036030a062c32f1342272c4c5906b1399007e00f845b032d00ae4fa89f313aa04fc4f0401980560062017c02b005d030e0158338817300ac44f40b780563c8a013c02b004d02d601582e6815300ac688406d805601b2051c02b0281026601584a2812f00ac079407f80563a0a038c02b1e2101ae01585f0807b080c01e405ba11a279a010c431002704242ea806b00b6008400984ed000e102c0388b1516ea2d9428c906d157d01c6038807f07a602d4245407f8baa279458c8b6b0a3241b44ca407180d614a4038852b08e62eaa038c44300e21bf437f86f10e2a11c405a86cf044e2aa2038c44300e214ac58e8ecd170501c6294847300d5008603580210816001c00940218056008408485f300d6016c009861f00e22afc4ca88c5156629e453d815302420f9c546840700da1bf46558aa880e300ac03580130c3e042402d807116322c5458784430d9e384c3788aef0e2601b423883cf160901c6010810913de168412e85890baa01c4228844f16ee0484367810d07ce0e54377865d0d4e18a409a88cd04f6121c24280cd057a067a038c5a100e2279409082de80e340ec4f140138026271a010c109002601ac5a98b99000e102c5d48b81159a40ec58d4013932626a4010816b1406145c2ea8012804326a408489fd057217542c6806b00221ef428a802103a608d41708a6506ae14d2035c06b140201c44d489c70b36264c2ff8761025a15447b38fb501a6152c6b44071801601ae5008035132625ec4fe851b1402000c5018587111617fc4d4405f8a3e3b7a02dc99300d601c402d907d00be258406184e480bf068c02f4071829e016a02fc05f138d016e02f809700e2026454e805b16a613e4444854100fd016e038805f01322a740838a4b00b6025c8448b5503aa1f9204cc1a300e3025c48e810900b642244b1859d00be252c295824900e224fa03fc1090baa01fa04bc05f12ca068c5ab407f80be270c087821e80d7041c086895480bf01ac500806b0712000c501807f0b2a175404b8e271d1e148c24783250642074c05b81f700be02644458ebd1fb224c450f823d1551026628d851914a1025e04b904102cd025e8208a1e80ff053c4fe406b800e102c02dc05b1215017e49f8a33047a2c1202dc1a513f5015e13786990d3639bc3618bc30bf10016051800480a727940868994808b13ac31f402b8bce17a402981f50b1e0a0c015804480a7045c2f385e90bba163c2f28053050601fa029c5910b1e093a015cbb50bce17a42ee85e5005604cc0c9807f01de0512022c0451769012618d80c4805700ac5e740458bce17a42ee85e5026604c403f874f179d00ae0988bb480433b4c2a39002802716242ed86a30d021a9c673812f0d8100462c686370055003e2c68519077a003a004c0e50006123c02480130012063c0e9801100423414029402181be097c1198fa08023262479980111275002600482050026000c00085b1091e0124123818d03ca074c13f80570042037c682402197de03da004c003091e0004291881d0b220124010807300b6345404684b5062a074c18c8c4512ae161447b83e51a363b3c39e86f100120fdc1198044804301244ab8523103a123c2c880010be6016c04684b5104608a418c82690b0a23dc1f280210211016e24780b900af074c00185910092000427484b102aa16e439e80530d36037c136809704b6081a029c6551316137c4b640499c82004c10a85f317ee04242eb8013029e034201bc26712d100862c38ecf0e7a1cfc37883f7149e1dc200dc4390552015a00cc4390a4a051c04082a90672081414d805b0061004e00c82a9000616c40058591103a004c036801b028e) (q (ReplayFast.packedGroup 6 0x642308111081a38e200ec019023a0072012c2a9003204740bc8051004a01a401380170126036c1b4817702020f5c1578111085a05b408489e502e20f3c1474027855200dc01d809b007e09a404a40258032005c2308019004e16dc1548177020201440bc8017004a024c06e80db01b200b415780b5006203d40f5811102da0c24187806306ca07740db80671b6100c600c80270b6e0a54157819d055205e4043805102ee00dc00b811d006203bc08888ea806300c40ba87ef0a16028c08883170632015c09f80f3027a1c841e786db071500b6154829f04d2419a012c019023a026c01f801d8b0601646224017803202ac00e8085014a02bc05880b3002e082c0548024803b0aa40558019003a02a401b801b005a0724019c051006100b615480ab003600dc0f381e502f2014404d9091109d00760558019003a078c10581e7078e38ba013c2a904060a8c150858110190076055801b055200dc028884f188a00c4151803519a2119a00cc2a90032052c055803700d6006c00e808500a2059a00ec0ab02960aa410581e70c06029a00dc1d103b2079a00cc001003a06340cd819d00fe00643008603002a1a5c1028cb100a9006623482a9091e009c842829f053a080c102802d00f212ec060801b01260062013c267004e00b6191832b109d009e13484690552123c25d80270536030a013c2a9091e12ec21c82a102f6018a00ec7b10016175c70b801d004e176c35183690b02144404180010b060264133825b01160ca47e84027805a2d7c1548027006607dc00e83690312175c0b18e170cfe1aac318808d053e011429486010a0a01fc05b807301ce02240a6811501a501162eb81b90d2e142c0018483017a024402280570dea011c06940918256025c0a7408d8bae385c15486870e1600cc1029085214a062400081371962105421d86150c2239342f0808d0126024400c408d80660aa40138001040a32c40c485d71c2e1a1c3858137082a10ec30a85050a5207dc0b180b7011a039e096814d02d1023670b85d70d0e1c2c09b865301bd01ce07e80fb023d00ce00e83690312175c0b181b90552009c70b80730a22143c45e829d0546000c2418601026e02f4036867f0d0e1aac318870b033e023420a402d84a242141548001004e186c16581832049007600e81890bae058c15480271c2e0004076867f0bb61a1c355843b0c621a8c3859025083204dc01b82a1054607bc12d85810066143429c860100fe2b5401680d3132a053c0af8125033d00b60dc802d0006121405e808d8dea01140a1402d860e3f4200ec1890bae0aa470b800101da1a1c21d870b204a106409b808d005a00740058063840a020c61e86cb00c5023670b8189055203b421d85d70d0e1c2c20c81370002020c0468295188a18442f08050811b385c0c482a9004e03b421d85d70d0e1c2c20c813700aa0004812867f0c621aac0b181b9210a0a7c046807f1c861a5c2858003090602f402281431ae6053a022c0030372011402b8d7301a50116022846f1cd102f60968995012f07540e3408d8552009c0c485d71c2e1a1c3858419026e0a7c84280ed087601540c58001204a081404181f702c6056c14480970bc218342948505016e023401880e702763bf405e80df087a11240be812d039a0ec205ec1691cca2712046c5d71c2e19fc318808d09d2044c05e82068227064c6fa40bd9c2e1cba05bc5d70d5606e4001819f0dea015a04bc06b1c8615ca02ac00102c60aa410282030106141c28486150c1a0b4c14a85e1016e05fc56a8113017a025c0bd862500aa018c27d836482ff0db475d80c0812f3a7404b817682c7070c0b1800a82cf07a401886030069058e3ca820309ea06fc032411581c2058a07dc143024a059a023c5d7037216940bf8003073a03ec73e895b038e0454397826504c60bfc02383af035a068429781de8307060c1d2420d9d5a06e20fcc1f91c59082e0a580ab0025081e0b4867d02b102f605e80ad0166088a0d1c1b9000607ec04581a30fc90806000860e832f065c08c818f0f7906f60de815483f7087401e810d0115052615584370c420a0c17d806b01b60522097c12f1a9907e671984111b2107d62c4856a830326bc27589ac82270edc56a41118302044421e811283e700840f28012818f14f4063802f805e2b520f8c40f08d507ae20783f2802710a400941e78856004a0f2c3710025078e1b9801283b30dd4009414b8296004a0e8c3ef002507261f88012815710cc0094081885e004a01fc2a7007d0026055800880fb020403e41c78b1209e202cc49900b107162ec8cf0833f06e4001819f0aed019e01e81b700060c6c0d9858909f613a40ca80670e2e071407b81c3111604f20e2c0030366176474d41c38a6616b41ad41c1892e25e2001c003141d0176001805c82db000c0b641bd800621da0dcc003142506de001864e8367000c16241b18006398a030c00300c106be00181ae8347000c809419f80061f820cec0031c49066e0018a6c832f000c4674195800623620c9c00309a5063e001876e831b000c3e14189800640020c0c003173d05fe001883082fb000c473417180062df20b7c003167d05ae0018ac682d3000c5ac416780062c2a0b1c00314ad057e0018aae82bb000c5b4415980062d220abc00316dd0556001891282a3000c4a8414f8006) (ReplayFast.packedGroup 6 0x187c2d48df3043a265400383cf002213a41af8359001500460008003043a26544c8898f0022001c009834309ba265c41a899880270004001821d132a0f3c4c885a9131e0044009861f1be6001c00a834b09ba005c0908d590636265a00bc00114fe06045ea40158002004c2d4861f1be60d946028fbf054a0d1c09481ed00c9004e000861f0b5237cc007800706aa0d34776909f1809004600084f910aa359c18c81028007263c0008003043a26444ca861f002213e442a8523063202e421e83cf1dad0046000899107ce08740078cbb132a0f3c00881d70de21c4c1138443067e0122008cadf14fe110c3884003931e00044c883e7043a265400881a5000624e2008c001043a26540d28926801f00040dd8001043a26540d288fc8017000464785c918a604c46b6400995aa07e2002c0bb1db5000e22186388003022c01e80df000a04fc00780010a4a000c30d80090366002c038802101c60552005c01100120074005400f87ce00240d9800f19fe0552002c013000607ec00881b3000a0134083816f0bae0782009c13d0baa000c0fd81b30d9a015a008c0090bb206cc12f8012801300240d9803d007203da001c01100060552008c08b007a06cc087821f021e15942b38e148007002404581b30032000c08489c300220502006c1e50a4a07cc0f3857f04a5000e0d9808b01ee006402b818f000616340088197024d000e2c68143023204ac2d0800302b2168400b803f0e99000e2ec858d00ee30a43a686b70dc214a429583cb037207dc24a80150a26000c1b4831b070a003200cc0f7011606cc00c89c302820ac409a824903fa40640fb8003002a14a40134019811203dc00c83e9011606cc02b80010a4a16342ec85db0d461aac78d86810d860ac48058e6719ce03343de804303ee0d443ca802c8033022c2c681b301ee17642ed86a30d563c6c02b82b1038a402c7338ce71d1200a432f81b4802f16842ec86ab0e9a3c6c294828d03ee319a007c5d50279002e15980f6800b000421a861900e2070c29381a28003022c0ce80311b7206f4079800f001600c4002819d1c2e0aac06f80010c3600f42ec86ab1e360f9c33682d10eba0404055843b02ee073c308400f8016067470b80050062176433c86f301be186c0af814505a2075c05c85230005002e079800b000a385c00782d102e1003e00b80310bb2385c0ce80050116097c74b800b079e19fc3188001001e000c02f801b0bbe17ac2f684d1056e06ba00bc0310bb2385c0ce80050cf23af4045865b001e000c0ea812a801700c4045819d0bb2001470b86790de6002c4e189c50bb2075c0078002801700c4045825f033a17640058013837a3a5a005c005006206742ec8e170d0e1c3c46a819d003200141e780310116097c2ec8e170d563c6c33f86310dc2000474b8101001604dc17c82af09561852005c01306d22fcc31d40058016001409f803103f63a7c34c86a10cd2005c0d182d9009a00c40198155005e06441f580e4806705440c2815c805f07ec026816502a9005e0fd804d051216b4299853d0f12125415783f503ee00bc28940058c3600c41448995009a00140d185ad0a661e2478782af02d610ec0a380c707d6042c2f585ed026e04e405f814902f100160fd82d900ba0012005c031033a002c069814f0492094413f814717ca1e3a005c13f0112067400580d10b1a00c42ec869d03a603cc68a801700e90016000848f0a46027c002403181ee03cc0ce803116be3dac004809d011606c402b80330bae013409f8d4b079e2ef2018c00904a200dc0ce827f17ce2f942ed86a3011600c402b403784822d7c0ca401b8bae0c6c00d80eb110a06e200fccb91b22058468b4017802e14a414480150c3208040008d45003e183200bc529002a07dc1bc819d009a0b6448181548013002429180168067385c2ed86a3006306f467340278cae0fb460e401d81f2043c0834019807a10dc055801d1c2e006409f85d706f5007621c80f28033006421b80ab087200740ab843d02b9007628c85e10876000430882af1c2e10dc05585eb002e175c2ed86a30d563c6c00e843d02d203a407f812d04123a2200ec16b138a03941248672803310dc08880aa802f034428d80310152009c21c801d0032005c01e81370222048a013c019006202a400b803d001204f409f80f3079e009a018c08901a2146c02b8195007a162c25280190279006e18d85768013002c004800301a2006c292801700da186c088851f0872007409b81230079006e06880030116075428f80f3009200f2004c00b00761494022801b086e0aa42f985df00f6068c0188495001215f413381ed0066032419381f0806710dc154847500660a5c028803680670a0c1be40098076011421b81a3092a177c2f9801b00f6322c0198009008e306c064404783e236cc1e38f6b0a260a646364031806211f2022c0450016070c0d14045820a000c06881d50076149428f801b0bae01840fa403f8a5606e201dc0a9001500ce00d8033000500de21b84c918060322019c2a9053e0abc068851f0b121ce406f401b886e0aa40a5801700360a8c28081e70392419a00dc2a9029600dc21b801b0b0609a40f38085006500c624081f0805b1bd40dc4027887e3b5c1388319041900961f5822c802f052c00b401d8552005c01280ad00a23bdc00e829f016a))) (q (ReplayFast.packedGroup 5 0x1754295800f17ca303c28d8a6a801f26041248024800700340298005007a13a400f8013000606642ea802b001e00844c08f3d135d008632082110235003e01b843b0896003a002c005001b00b401d40058086011471c8cd1000a013c0179093008633440028461011e01f4010800c808b010c02289f5000e110c503404580a2010c0228e0300a60134221804a80a7010c00340519c7a010c2958006809f0014611400380060312000c00100061ea2026c0030721012e001904880931514000404780060e6a022c0030809010e3418000807f191c000403d8ba6000201dc5d1000100e62058000806f1874000403580062682019c00315e900c600189c2805f000c12b402d89ee0002014c00315f9009e0018a72804b000c4e6401f89f2000200ec0031601006e0018ae68033000c13e40178006271200ac00304a1004e000861d18dd0046001898a801f020423d40098012003c61a40099c6200040088f1d06aa0d7c3238013025e345c02581a91f7e045c77d80f10e6e02b40c38cd1001200d2009c00300223c7420d8cb71a2e05cc00f805303560282008c001081638c2007c06f0266323c79d8d16800f27b44fc899d130a146c0e540038002000c2c6861f000e00444f2800f00260aac06780150a4602e42eb80e113a5005600389a48027001c0088003134a241c02789e0801f001c00889e5001e274c1e7801513c1003e000801309b6001c4f385170006187c03689b7001e1a7200ac007134a048400984db0556279c28b801113ca000c2c6802501560cc40ed800f12ee2f2c5fe40138026001c4f385170006076c0078bc70751004e00380030462279c28b8f3b01ae003c5e583a880230874000400f80b6000a005c9ab15a227c2003c003000e04342b385651c2a000a003c003021a001c28d8003038209744b74007843e000e00880010006003c10e8995154e26440058ab1034a24b415583d308860f9c40b80070b9229d409081530e223ae41b58a8907561bf415e82bf0de21c1c06a81a71dfa354c0558edd0a5a15240a583311a610046000800f00062a9c4c8821d132a002c55883d304c22c32005c0011322003c0018aa707ce162c40d821d000e187c2d48df314ea048400580111d7222dc37e8701125a1bc41558edd020204cc0098f8520e207fc30783d50b92032c00a8c091766153c34340159e3a429c3bd40139322003c0018aa707ce29d40088eb90e0618d415782cb10422a22008c0010016087423789948017000400780030b5208744ca8a750c3e264455383e70b16001c388843b087a07fc81282af151220842ec86a70d521bc475a892d216e02e2001c0010006) (q (ReplayFast.packedGroup 2 0x9c2d18e130d9e006c37786f1004639bc37d8713008242f4265879f003a01241138032801300140d5800280030014000800393ca002c4ca40018006003c003800106b211bc004400f888606ac00b400d808e001601c8003800a00f400f800304220f6c52a84e90792014c2ea8df5002a003400183c900a6) (ReplayFast.packedGroup 1 0x640028003035600d40188011000200b400b803f2076001a000c00d000a00040018009002e00c40088cfd0052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22639 : (runProg 6 (evenMask 217) (s22639,get4 s22639 0) p22639).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6211 := (m.poolC false [10, 36] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h20 h28 h30 h44 h46 h56 h64 h80 h84 h86 h90 h91 h100 h106 h107 h117 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s22639 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4231 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 Z1062 117),(R (R Z5170 u20 20) u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2202,(R Z6738 u28 28),Z2202,Z2202⟩,⟨Z3246,(R Z7692 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4419,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5322 u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R Z2506 u80 80),(R Z6913 u44 44),(R Z2506 u80 80),(R Z2506 u80 80)⟩,Z3519⟩,⟨⟨Z440,(R (R Z4907 u20 20) u84 84),Z440,Z440⟩,⟨(R u1 Z1669 1),(R Z5442 u91 91),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u117 Z2755 117),Z7084,(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3722⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R (R Z5068 u20 20) u84 84) u86 86),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1931,(R Z5762 u106 106),Z1931,Z1931⟩,⟨(R u121 Z2962 121),Z7337,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4078⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4276 u90 90) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1137 7),(R (R Z5201 u86 86) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2336,(R Z6808 u28 28),Z2336,Z2336⟩,⟨(R u126 Z3306 126),(R Z7739 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4467,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1497 u125 125),(R Z5347 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2570,Z6964,Z2570,Z2570⟩,Z3569⟩,⟨⟨(R u12 Z503 12),(R Z4932 u86 86),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u100 Z1741 100),(R Z5492 u91 91),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u62 Z2792 62),Z7158,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3780⟩,⟨⟨(R u16 Z768 16),(R (R (R Z5089 u20 20) u84 84) u91 91),(R u16 Z768 16),(R u16 Z768 16)⟩,⟨Z1975,(R Z5802 u107 107),Z1975,Z1975⟩,⟨(R u57 Z3031 57),Z7390,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R (R Z4127 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4318 u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1182,(R Z5228 u86 86),Z1182,Z1182⟩,⟨Z2406,(R Z6852 u44 44),Z2406,Z2406⟩,⟨Z3372,(R Z7768 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z333 71),(R Z4586 u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1574,(R (R Z5383 u90 90) u107 107),Z1574,Z1574⟩,⟨Z2617,Z7003,Z2617,Z2617⟩,Z3614⟩,⟨⟨Z625,(R Z4960 u91 91),Z625,Z625⟩,⟨(R u100 Z1848 100),Z5560,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2876 u120 120),Z7232,(R Z2876 u120 120),(R Z2876 u120 120)⟩,Z3861⟩,⟨⟨(R u65 Z843 65),(R (R Z5114 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2019 71),Z6099,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3107,(R Z7589 u28 28),Z3107,Z3107⟩,(R (R Z4159 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4367 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1248 57),(R (R Z5279 u86 86) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2448 u107 107),Z6888,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3447⟩,⟨⟨(R u71 Z367 71),Z4646,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1606,(R Z5410 u90 90),Z1606,Z1606⟩,⟨Z2662,Z7034,Z2662,Z2662⟩,Z3675⟩,⟨⟨Z657,Z5030,Z657,Z657⟩,⟨(R u100 Z1865 100),(R Z5712 u106 106),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u57 Z2941 57),Z7278,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3883⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u100 Z2074 100),(R Z6363 u28 28),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 Z3202 126),Z7626,(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R (R Z4194 u86 86) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4255 u90 90) u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1077,(R (R Z5176 u20 20) u84 84),Z1077,Z1077⟩,⟨(R Z2213 u44 44),Z6746,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3256,(R Z7696 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z267,(R Z4432 u106 106),Z267,Z267⟩,⟨Z1447,(R Z5329 u90 90),Z1447,Z1447⟩,⟨(R u57 Z2521 57),(R Z6922 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3527⟩,⟨⟨(R u12 Z453 12),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u65 Z1694 65),(R Z5458 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2764 117),(R Z7097 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3737⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1949 u46 46),(R Z5768 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7347,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4084 u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4281 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1146 7),(R (R Z5207 u86 86) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2345 u125 125),Z6823,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3323,(R Z7752 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z320 71),Z4532,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u126 Z1536 126),(R Z5365 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2582,Z6970,Z2582,Z2582⟩,Z3575⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4938 u90 90),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u100 Z1754 100),(R Z5508 u91 91),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2825,(R Z7167 u44 44),Z2825,Z2825⟩,Z3789⟩,⟨⟨(R u16 (R u12 Z775 12) 16),(R (R (R Z5094 u20 20) u84 84) u91 91),(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,⟨(R u7 Z1986 7),Z5817,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3045 121),Z7495,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R (R Z4132 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4330 u91 91) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u56 Z1197 56),(R Z5236 u86 86),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2412,Z6869,Z2412,Z2412⟩,⟨Z3380,Z7782,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z337 7),(R Z4592 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1582,(R (R Z5389 u90 90) u107 107),Z1582,Z1582⟩,⟨Z2629,Z7016,Z2629,Z2629⟩,Z3619⟩,⟨⟨Z632,(R Z4981 u106 106),Z632,Z632⟩,⟨(R u100 Z1852 100),Z5606,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u56 Z2884 56),(R Z7250 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z3866⟩,⟨⟨(R u65 Z851 65),(R (R Z5120 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2030,(R Z6130 u28 28),Z2030,Z2030⟩,⟨Z3117,(R (R Z7593 u28 28) u44 44),Z3117,Z3117⟩,(R (R Z4167 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4382 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1280 121),(R Z5296 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2452 u107 107),Z6893,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3456⟩,⟨⟨(R u1 Z392 1),Z4667,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1637,(R Z5420 u91 91),Z1637,Z1637⟩,⟨Z2666,Z7040,Z2666,Z2666⟩,Z3691⟩,⟨⟨Z684,Z5042,Z684,Z684⟩,⟨Z1871,(R Z5723 u107 107),Z1871,Z1871⟩,⟨(R u57 Z2945 57),Z7282,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4051 u20 20) u84 84)⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5152 u20 20) u84 84) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u57 Z2089 57),(R Z6519 u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3206 126),(R Z7646 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4198 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4262 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1086,(R (R Z5182 u20 20) u84 84),Z1086,Z1086⟩,⟨Z2310,Z6759,Z2310,Z2310⟩,⟨(R Z3260 u125 125),Z7712,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z286,Z4438,Z286,Z286⟩,⟨(R Z1471 u30 30),(R Z5334 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 Z2541 121),Z6927,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3533⟩,⟨⟨Z460,(R (R Z4916 u20 20) u84 84),Z460,Z460⟩,⟨(R u65 Z1701 65),(R (R Z5467 u91 91) u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7113,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3758⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1957,(R Z5781 u106 106),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7357 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4092⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4305 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1163 71),(R (R (R Z5213 u86 86) u91 91) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u126 Z2382 126),(R Z6841 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3335,(R (R Z7759 u28 28) u44 44),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4556 u106 106) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1554,(R Z5372 u90 90),Z1554,Z1554⟩,⟨Z2602,Z6986,Z2602,Z2602⟩,Z3593⟩,⟨⟨(R u16 (R u12 Z551 12) 16),(R Z4944 u90 90),(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨(R Z1788 u36 36),(R Z5532 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u56 Z2833 56),Z7186,(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z3830⟩,⟨⟨Z811,(R (R (R Z5100 u20 20) u84 84) u91 91),Z811,Z811⟩,⟨(R u7 Z1995 7),Z5856,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3071,Z7519,Z3071,Z3071⟩,(R (R Z4140 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4335 u91 91) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),(R Z5260 u86 86),(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨Z2420,(R Z6874 u44 44),Z2420,Z2420⟩,⟨Z3386,Z7820,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z341 7),(R Z4599 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1594,(R Z5395 u90 90),Z1594,Z1594⟩,⟨Z2640,Z7022,Z2640,Z2640⟩,Z3642⟩,⟨⟨Z646,Z5010,Z646,Z646⟩,⟨(R u100 Z1857 100),(R Z5619 u107 107),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u56 Z2897 56),(R Z7254 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩,Z3875⟩,⟨⟨Z859,(R (R Z5126 u20 20) u84 84),Z859,Z859⟩,⟨(R u56 Z2050 56),Z6199,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3121,Z7599,Z3121,Z3121⟩,(R (R Z4182 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4388 u107 107),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1312 u28 28),(R (R Z5313 u90 90) u91 91),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6897 u44 44),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3491⟩,⟨⟨(R u65 Z418 65),Z4688,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1653 u80 80),(R Z5425 u91 91),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u56 Z2677 56),Z7047,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3708⟩,⟨⟨Z696,(R (R (R Z5059 u20 20) u84 84) u86 86),Z696,Z696⟩,⟨(R u117 Z1905 117),Z5738,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2949 121),(R Z7289 u44 44),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4058 u90 90)⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5158 u20 20) u84 84) u107 107),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u121 Z2128 121),(R Z6675 u44 44),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7667,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩,(R Z4211 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4271 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1101 u30 30),(R (R Z5195 u86 86) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2320 u46 46),Z6794,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u126 Z3293 126),(R Z7728 u44 44),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z295,Z4446,Z295,Z295⟩,⟨Z1487,(R (R Z5342 u90 90) u106 106),Z1487,Z1487⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6931,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3563⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z4922 u86 86) u91 91),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1712,(R Z5481 u91 91),Z1712,Z1712⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7139,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3763⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1971,(R Z5790 u107 107),Z1971,Z1971⟩,⟨(R u57 Z3021 57),(R Z7384 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4118⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4312 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1171 71),(R (R Z5221 u86 86) u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2394 126),(R Z6845 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3351,(R (R Z7763 u28 28) u44 44),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z329 71),(R Z4566 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1560,(R (R Z5377 u90 90) u106 106),Z1560,Z1560⟩,⟨Z2610,(R Z6996 u28 28),Z2610,Z2610⟩,Z3608⟩,⟨⟨Z609,(R Z4951 u90 90),Z609,Z609⟩,⟨(R u100 Z1797 100),(R Z5546 u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u117 Z2865 117),Z7221,(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z3854⟩,⟨⟨(R u1 Z825 1),(R (R Z5107 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u71 Z2012 71),Z6031,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7533,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,(R (R (R Z4154 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4343 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R Z5269 u86 86) u106 106),(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨Z2435,Z6882,Z2435,Z2435⟩,⟨Z3427,Z7834,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z361 71),(R Z4618 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1602 u91 91),(R Z5402 u90 90),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2651,Z7026,Z2651,Z2651⟩,Z3665⟩,⟨⟨Z651,(R Z5016 u106 106),Z651,Z651⟩,⟨(R u100 Z1861 100),Z5636,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R (R u56 Z2904 56) u64 64),Z7267,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,Z3879⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z5141 u20 20) u84 84),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u100 Z2061 100),(R Z6219 u44 44),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7615,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4187 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4399,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1364 u28 28),(R (R (R Z5318 u90 90) u91 91) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2488,Z6901,Z2488,Z2488⟩,Z3501⟩,⟨⟨(R u65 Z427 65),Z4730,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1657 u80 80),(R Z5435 u91 91),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u100 Z2706 100),Z7055,(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3715⟩,⟨⟨(R Z702 u80 80),(R (R (R (R Z5064 u20 20) u84 84) u86 86) u107 107),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1924,(R (R Z5755 u106 106) u107 107),Z1924,Z1924⟩,⟨(R u121 Z2955 121),Z7326,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4063 u91 91)⟩,⟨⟨Z1044,(R (R (R Z5164 u20 20) u84 84) u107 107),Z1044,Z1044⟩,⟨(R (R Z2159 u44 44) u46 46),Z6720,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R Z3233 u64 64),(R Z7688 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R Z4223 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4232 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 Z1064 117),(R (R Z5171 u20 20) u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2207,Z6742,Z2207,Z2207⟩,⟨Z3247,(R (R Z7693 u28 28) u44 44),Z3247,Z3247⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4427,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5325 u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2507,Z6919,Z2507,Z2507⟩,Z3521⟩,⟨⟨(R u12 Z444 12),(R (R Z4908 u20 20) u84 84),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R u1 Z1672 1),(R (R Z5455 u91 91) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u117 Z2757 117),Z7089,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3724⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R (R Z5071 u20 20) u84 84) u86 86),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1937,(R Z5763 u106 106),Z1937,Z1937⟩,⟨(R u121 Z2963 121),Z7338,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4080⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4278 u90 90) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1139 7),(R (R Z5202 u86 86) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2339,Z6812,Z2339,Z2339⟩,⟨Z3317,(R Z7740 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z317 7),(R Z4520 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1498 u125 125),(R Z5350 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2576,Z6965,Z2576,Z2576⟩,Z3570⟩,⟨⟨Z519,(R Z4935 u86 86),Z519,Z519⟩,⟨Z1744,(R Z5493 u91 91),Z1744,Z1744⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7160,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z3782⟩,⟨⟨(R u16 (R u12 Z770 12) 16),(R (R (R Z5091 u20 20) u84 84) u91 91),(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨Z1976,(R Z5806 u107 107),Z1976,Z1976⟩,⟨(R u57 Z3032 57),Z7391,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R (R Z4128 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4319 u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1184,(R Z5229 u86 86),Z1184,Z1184⟩,⟨Z2407,Z6857,Z2407,Z2407⟩,⟨Z3373,Z7770,Z3373,Z3373⟩⟩,⟨⟨Z334,(R Z4587 u106 106),Z334,Z334⟩,⟨Z1576,(R (R Z5384 u90 90) u107 107),Z1576,Z1576⟩,⟨Z2619,Z7004,Z2619,Z2619⟩,Z3615⟩,⟨⟨Z628,Z4971,Z628,Z628⟩,⟨(R u100 Z1849 100),Z5565,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u56 Z2879 56),(R Z7234 u44 44),(R u56 Z2879 56),(R u56 Z2879 56)⟩,Z3862⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5117 u20 20) u84 84) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2021 71),Z6103,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3114,(R Z7590 u28 28),Z3114,Z3114⟩,(R (R Z4160 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4370,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1250 57),(R (R Z5283 u86 86) u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2449 u107 107),Z6889,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3452⟩,⟨⟨(R u71 Z370 71),Z4647,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u16 Z1614 16),(R Z5411 u90 90),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2663,Z7035,Z2663,Z2663⟩,Z3677⟩,⟨⟨(R u16 Z663 16),Z5031,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u100 Z1866 100),(R Z5715 u106 106),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u57 Z2942 57),(R Z7279 u44 44),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3885⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z5149 u20 20) u84 84) u106 106),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨(R Z2080 u120 120),Z6471,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3203 126),Z7630,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R Z4195 u86 86) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4256 u90 90) u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1079,(R (R Z5177 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u100 Z2285 100),(R Z6754 u28 28),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3257,Z7699,Z3257,Z3257⟩⟩,⟨⟨Z268,(R Z4434 u107 107),Z268,Z268⟩,⟨Z1461,(R (R Z5330 u90 90) u106 106),Z1461,Z1461⟩,⟨(R u57 Z2522 57),Z6923,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3528⟩,⟨⟨(R u12 Z455 12),(R (R Z4913 u20 20) u84 84),(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R u65 Z1695 65),(R Z5462 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7101,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3739⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1950 u46 46),(R Z5774 u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7348,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4283 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1148 7),(R (R Z5208 u86 86) u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2346 u125 125),(R Z6829 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3325,(R Z7753 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z321 71),Z4551,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u126 Z1542 126),(R Z5367 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2585,Z6975,Z2585,Z2585⟩,Z3579⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4939 u90 90),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1757,(R Z5511 u106 106),Z1757,Z1757⟩,⟨(R u56 Z2830 56),(R Z7168 u44 44),(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3823⟩,⟨⟨(R u16 (R u12 Z777 12) 16),(R (R (R Z5095 u20 20) u84 84) u91 91),(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨(R u7 Z1987 7),Z5818,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3046 121),Z7506,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4135 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4331 u91 91) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u56 Z1202 56),(R Z5239 u86 86),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2413,(R Z6870 u44 44),Z2413,Z2413⟩,⟨Z3382,(R Z7791 u44 44),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z338 7),(R Z4595 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1583,(R Z5390 u90 90),Z1583,Z1583⟩,⟨Z2632,Z7019,Z2632,Z2632⟩,Z3620⟩,⟨⟨Z635,Z4983,Z635,Z635⟩,⟨(R u100 Z1853 100),(R (R Z5608 u106 106) u107 107),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u56 Z2885 56),(R Z7251 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z3868⟩,⟨⟨(R u65 Z853 65),(R (R Z5121 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u56 Z2033 56),Z6179,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z3118,(R Z7594 u28 28),Z3118,Z3118⟩,(R (R Z4168 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4384 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5298 u86 86),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2453 u107 107),Z6894,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3469⟩,⟨⟨(R u1 Z398 1),Z4670,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1639,(R (R Z5421 u91 91) u106 106),Z1639,Z1639⟩,⟨(R u56 Z2667 56),Z7041,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3692⟩,⟨⟨Z686,Z5046,Z686,Z686⟩,⟨(R Z1894 u53 53),Z5725,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2946 57),(R Z7283 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4052 u20 20) u84 84)⟩,⟨⟨Z943,(R (R (R Z5155 u20 20) u84 84) u106 106),Z943,Z943⟩,⟨(R u57 Z2095 57),(R (R Z6555 u28 28) u44 44),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3207 126),Z7654,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4199 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4263 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1088,(R (R Z5185 u20 20) u84 84),Z1088,Z1088⟩,⟨(R Z2316 u46 46),(R Z6760 u44 44),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3261 u125 125),Z7718,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z288,Z4439,Z288,Z288⟩,⟨(R Z1472 u30 30),(R Z5335 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2542 121),(R Z6928 u44 44),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3534⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4919 u20 20) u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1703 65),(R (R Z5471 u91 91) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7122,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3759⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1959,(R Z5782 u106 106),Z1959,Z1959⟩,⟨Z3018,(R Z7359 u28 28),Z3018,Z3018⟩,Z4095⟩⟩,⟨⟨⟨Z35,(R Z4307 u90 90),Z35,Z35⟩,⟨(R u71 Z1165 71),(R (R Z5214 u86 86) u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 Z2384 126),(R Z6842 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3337,(R Z7760 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z326 71),(R Z4558 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1555,(R (R Z5374 u90 90) u106 106),Z1555,Z1555⟩,⟨Z2605,Z6987,Z2605,Z2605⟩,Z3594⟩,⟨⟨(R u16 (R u12 Z557 12) 16),(R Z4946 u90 90),(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨(R Z1790 u36 36),Z5536,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u117 Z2862 117),Z7209,(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z3833⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5101 u20 20) u84 84) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1996 7),Z5963,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7525 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,(R (R Z4147 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4336 u91 91) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R Z5261 u86 86),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨Z2429,Z6876,Z2429,Z2429⟩,⟨Z3388,Z7826,Z3388,Z3388⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4602 u107 107),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1595,(R Z5396 u90 90),Z1595,Z1595⟩,⟨Z2644,(R Z7023 u44 44),Z2644,Z2644⟩,Z3645⟩,⟨⟨Z647,(R (R Z5012 u106 106) u107 107),Z647,Z647⟩,⟨(R u100 Z1858 100),Z5626,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7255 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,Z3876⟩,⟨⟨Z864,(R (R (R Z5138 u20 20) u84 84) u106 106),Z864,Z864⟩,⟨(R Z2052 u36 36),Z6209,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3123,(R Z7601 u44 44),Z3123,Z3123⟩,(R (R Z4183 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4390,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5314 u90 90) u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2482,Z6898,Z2482,Z2482⟩,Z3495⟩,⟨⟨(R u65 Z421 65),Z4690,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1654,(R Z5429 u91 91),Z1654,Z1654⟩,⟨Z2694,Z7048,Z2694,Z2694⟩,Z3710⟩,⟨⟨(R Z699 u80 80),(R (R (R Z5060 u20 20) u84 84) u86 86),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u117 Z1911 117),Z5752,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2951 121),Z7314,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4059 u90 90)⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R (R (R Z5159 u20 20) u84 84) u107 107),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6713,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3211,Z7673,Z3211,Z3211⟩,(R (R Z4215 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4272 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1102 u30 30),(R (R (R Z5198 u86 86) u90 90) u106 106),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2325,Z6795,Z2325,Z2325⟩,⟨(R u126 Z3294 126),(R Z7736 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z296 u86 86),Z4447,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1490,(R (R Z5343 u90 90) u107 107),Z1490,Z1490⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6953,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3564⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4926 u86 86),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1729,(R Z5482 u91 91),Z1729,Z1729⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7146,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3775⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1972,(R Z5791 u107 107),Z1972,Z1972⟩,⟨(R u57 Z3022 57),Z7386,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4119⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4314 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1172 71),(R Z5224 u86 86),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2401,(R Z6846 u28 28),Z2401,Z2401⟩,⟨Z3353,(R (R Z7764 u28 28) u44 44),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z330 71),(R Z4567 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1566,(R (R Z5380 u90 90) u106 106),Z1566,Z1566⟩,⟨Z2611,(R (R Z6997 u28 28) u44 44),Z2611,Z2611⟩,Z3609⟩,⟨⟨Z620,(R Z4952 u91 91),Z620,Z620⟩,⟨(R Z1817 u107 107),(R Z5549 u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2866 117),Z7222,(R u117 Z2866 117),(R u117 Z2866 117)⟩,Z3858⟩,⟨⟨(R u1 Z827 1),(R (R Z5108 u20 20) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2013 71),Z6079,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3102,Z7572,Z3102,Z3102⟩,(R (R (R Z4155 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4346 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1235,(R (R Z5271 u86 86) u106 106),Z1235,Z1235⟩,⟨Z2437,Z6884,Z2437,Z2437⟩,⟨Z3428,(R Z7845 u44 44),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z363 71),(R Z4619 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1603,(R Z5403 u90 90),Z1603,Z1603⟩,⟨Z2656,Z7028,Z2656,Z2656⟩,Z3671⟩,⟨⟨Z652,(R Z5019 u106 106),Z652,Z652⟩,⟨(R u100 Z1862 100),Z5652,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u57 Z2938 57),(R Z7268 u44 44),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3880⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z5142 u20 20) u84 84),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R u100 Z2067 100),Z6231,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7618,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,(R (R Z4188 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4402,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1365 u28 28),(R (R Z5319 u90 90) u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2501,(R Z6907 u28 28),Z2501,Z2501⟩,Z3503⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4904 u20 20) u84 84) u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1658 u80 80),(R Z5437 u91 91),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7056,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3716⟩,⟨⟨Z703,(R (R (R Z5065 u20 20) u84 84) u86 86),Z703,Z703⟩,⟨Z1925,(R (R Z5756 u106 106) u107 107),Z1925,Z1925⟩,⟨(R u121 Z2956 121),Z7332,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4068⟩,⟨⟨(R Z1046 u53 53),(R (R Z5165 u20 20) u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z2161 u46 46),Z6723,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3234 u64 64),(R Z7689 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4224 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4247 u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u117 Z1067 117),(R (R Z5172 u20 20) u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2210 u44 44),Z6743,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3254,(R Z7694 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4430 u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5326 u90 90) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u57 Z2509 57),Z6920,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3522⟩,⟨⟨Z450,(R (R Z4910 u20 20) u84 84),Z450,Z450⟩,⟨(R u1 Z1675 1),(R Z5456 u91 91),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u117 Z2758 117),Z7090,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3733⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R (R Z5072 u20 20) u84 84) u86 86),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R Z1945 u46 46),(R Z5766 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7340,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4082 u106 106)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4279 u90 90) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1141 7),(R (R Z5203 u86 86) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2342 u125 125),(R Z6814 u44 44),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3318,(R Z7742 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z318 71),Z4529,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1499 u125 125),(R Z5351 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2579,Z6968,Z2579,Z2579⟩,Z3572⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4936 u86 86),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u100 Z1750 100),(R Z5494 u91 91),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7162,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z3783⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨Z1977,(R Z5810 u107 107),Z1977,Z1977⟩,⟨(R u57 Z3033 57),(R Z7393 u44 44),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R (R Z4130 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4326 u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u56 Z1191 56),(R Z5230 u86 86),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2408,Z6863,Z2408,Z2408⟩,⟨Z3376,Z7776,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z335 7),(R Z4590 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1577,(R (R Z5385 u90 90) u107 107),Z1577,Z1577⟩,⟨Z2620,Z7006,Z2620,Z2620⟩,Z3616⟩,⟨⟨Z629,Z4972,Z629,Z629⟩,⟨(R u100 Z1850 100),Z5586,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u56 Z2881 56),Z7242,(R u56 Z2881 56),(R u56 Z2881 56)⟩,Z3863⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2022 71),Z6107,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3115,(R Z7591 u28 28),Z3115,Z3115⟩,(R (R Z4162 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4371,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1251 57),(R Z5287 u86 86),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2450 u107 107),Z6890,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3454⟩,⟨⟨(R Z386 u80 80),Z4651,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5417 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2664,Z7036,Z2664,Z2664⟩,Z3679⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5034,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u100 Z1867 100),(R Z5717 u107 107),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u57 Z2943 57),Z7280,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z3886⟩,⟨⟨Z917,(R (R (R Z5150 u20 20) u84 84) u106 106),Z917,Z917⟩,⟨Z2083,(R Z6493 u28 28),Z2083,Z2083⟩,⟨(R u126 Z3204 126),Z7631,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R Z4196 u86 86) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4258 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1082,(R (R Z5178 u20 20) u84 84),Z1082,Z1082⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6757,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R Z3258 u125 125),(R Z7701 u44 44),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z269,(R Z4435 u107 107),Z269,Z269⟩,⟨(R Z1469 u30 30),(R Z5332 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2535 121),Z6925,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3530⟩,⟨⟨(R u12 Z456 12),(R (R Z4914 u20 20) u84 84),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u65 Z1698 65),(R Z5463 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7103 u44 44),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3741⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1954,(R Z5777 u106 106),Z1954,Z1954⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7350,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4284 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1158 71),(R (R Z5211 u86 86) u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2347 u125 125),Z6833,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3326,(R Z7754 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4554 u106 106) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5368 u90 90),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2586,Z6976,Z2586,Z2586⟩,Z3589⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4941 u90 90),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R Z1763 u106 106),Z5513,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u56 Z2831 56),(R Z7178 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩,Z3827⟩,⟨⟨(R u16 Z778 16),(R (R (R Z5096 u20 20) u84 84) u91 91),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u7 Z1990 7),Z5838,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3055 121),(R Z7512 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4136 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4332 u91 91) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1203 u20 20),(R Z5245 u86 86),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2415,Z6871,Z2415,Z2415⟩,⟨Z3384,(R Z7792 u44 44),Z3384,Z3384⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4596 u107 107),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1588,(R Z5391 u90 90),Z1588,Z1588⟩,⟨Z2634,Z7020,Z2634,Z2634⟩,Z3632⟩,⟨⟨Z641,Z4985,Z641,Z641⟩,⟨(R u100 Z1855 100),(R Z5609 u106 106),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u56 Z2888 56),(R Z7252 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z3873⟩,⟨⟨(R u65 Z854 65),(R (R Z5122 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u56 Z2038 56),Z6183,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3119,(R Z7595 u28 28),Z3119,Z3119⟩,(R (R Z4170 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4386 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5301 u86 86),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2454,Z6895,Z2454,Z2454⟩,Z3470⟩,⟨⟨(R u1 Z405 1),Z4671,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1643,(R (R Z5422 u91 91) u107 107),Z1643,Z1643⟩,⟨Z2668,(R Z7043 u28 28),Z2668,Z2668⟩,Z3696⟩,⟨⟨Z687,(R (R (R (R Z5057 u20 20) u84 84) u86 86) u90 90),Z687,Z687⟩,⟨(R u117 Z1900 117),Z5726,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2947 57),Z7285,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4055 u86 86)⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5156 u20 20) u84 84) u106 106),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u57 Z2097 57),(R Z6562 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3208 126),Z7657,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4203 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4264 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1098 u30 30),(R (R Z5192 u20 20) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2318 u46 46),Z6762,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3263 u125 125),(R Z7719 u44 44),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z291,Z4440,Z291,Z291⟩,⟨Z1484,(R Z5339 u90 90),Z1484,Z1484⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6929,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3545⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4920 u20 20) u84 84),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u65 Z1704 65),(R (R Z5473 u91 91) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2772,(R Z7131 u28 28),Z2772,Z2772⟩,Z3760⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1960,(R Z5788 u106 106),Z1960,Z1960⟩,⟨(R u57 Z3019 57),Z7364,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4100⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4310 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1167 71),(R (R Z5216 u86 86) u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2388 126),(R Z6843 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3339,(R Z7761 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z327 71),(R Z4559 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1557,(R (R Z5375 u90 90) u106 106),Z1557,Z1557⟩,⟨Z2607,Z6989,Z2607,Z2607⟩,Z3595⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),(R Z4947 u90 90),(R (R (R u12 Z570 12) u28 28) u44 44),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨(R u100 Z1792 100),(R Z5543 u106 106),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u117 Z2863 117),(R Z7211 u44 44),(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z3835⟩,⟨⟨(R u1 Z817 1),(R (R Z5104 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1997 7),(R Z5990 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7527 u28 28) u44 44),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R (R Z4150 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4338 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1232 u86 86) u120 120),(R Z5262 u86 86),(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨Z2430,(R Z6878 u44 44),Z2430,Z2430⟩,⟨Z3390,Z7830,Z3390,Z3390⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4614 u107 107),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R Z1600 u91 91),(R Z5397 u90 90),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2645,Z7024,Z2645,Z2645⟩,Z3649⟩,⟨⟨Z649,(R Z5013 u106 106),Z649,Z649⟩,⟨(R u100 Z1859 100),Z5627,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7256 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,Z3877⟩,⟨⟨Z882,(R (R (R Z5139 u20 20) u84 84) u107 107),Z882,Z882⟩,⟨(R u100 Z2057 100),Z6210,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7606,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R (R Z4184 u20 20) u84 84)⟩⟩,⟨⟨⟨Z194,Z4394,Z194,Z194⟩,⟨Z1358,(R (R Z5316 u90 90) u91 91),Z1358,Z1358⟩,⟨Z2485,Z6899,Z2485,Z2485⟩,Z3498⟩,⟨⟨(R u65 Z422 65),Z4691,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1655 u80 80),(R Z5432 u91 91),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u100 Z2695 100),(R Z7049 u44 44),(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3712⟩,⟨⟨(R Z700 u80 80),(R (R (R Z5062 u20 20) u84 84) u86 86),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u117 Z1914 117),(R (R Z5753 u106 106) u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2952 121),Z7320,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4060 u90 90)⟩,⟨⟨(R Z969 u91 91),(R (R (R Z5160 u20 20) u84 84) u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2145,Z6717,Z2145,Z2145⟩,⟨Z3231,(R Z7674 u44 44),Z3231,Z3231⟩,(R (R Z4216 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4274 u90 90) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1132 7),(R (R (R Z5199 u86 86) u90 90) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2332,Z6800,Z2332,Z2332⟩,⟨(R u126 Z3302 126),(R (R Z7737 u28 28) u44 44),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z297 u86 86),Z4462,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R Z1495 u125 125),(R Z5344 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2560,Z6959,Z2560,Z2560⟩,Z3566⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4929 u86 86),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R Z1735 u36 36),(R Z5483 u91 91),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u62 Z2789 62),Z7147,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3776⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5087 u20 20) u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1973,(R Z5794 u107 107),Z1973,Z1973⟩,⟨(R u57 Z3029 57),(R Z7388 u44 44),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R (R Z4123 u20 20) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4315 u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1174 71),(R (R Z5225 u86 86) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2402,(R Z6847 u28 28),Z2402,Z2402⟩,⟨Z3357,(R (R Z7765 u28 28) u44 44),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z331 71),(R Z4570 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1571,(R (R Z5381 u90 90) u106 106),Z1571,Z1571⟩,⟨Z2613,(R Z6999 u28 28),Z2613,Z2613⟩,Z3610⟩,⟨⟨Z621,(R Z4955 u91 91),Z621,Z621⟩,⟨(R u100 Z1846 100),(R Z5553 u107 107),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2868,(R Z7223 u44 44),Z2868,Z2868⟩,Z3859⟩,⟨⟨(R u1 Z830 1),(R (R Z5109 u20 20) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u71 Z2016 71),Z6083,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3103,(R Z7578 u28 28),Z3103,Z3103⟩,(R (R (R Z4156 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨Z88,(R Z4350 u91 91),Z88,Z88⟩,⟨(R u57 Z1239 57),(R (R Z5275 u86 86) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2441,Z6885,Z2441,Z2441⟩,⟨Z3433,Z7848,Z3433,Z3433⟩⟩,⟨⟨(R u71 Z364 71),Z4623,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1604 u91 91),(R Z5406 u90 90),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2660,Z7030,Z2660,Z2660⟩,Z3672⟩,⟨⟨(R u16 Z653 16),(R Z5021 u107 107),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u100 Z1863 100),(R Z5709 u106 106),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u57 Z2939 57),Z7272,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3881⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z5146 u20 20) u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u100 Z2069 100),Z6247,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u126 Z3200 126),(R Z7619 u44 44),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R (R Z4191 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4415,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5320 u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R Z2503 u80 80),Z6908,(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3505⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1663 1),(R Z5438 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2748 117),Z7062,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3718⟩,⟨⟨(R Z704 u80 80),(R (R (R Z5066 u20 20) u84 84) u86 86),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1928,(R (R Z5759 u106 106) u107 107),Z1928,Z1928⟩,⟨(R u121 Z2957 121),Z7334,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4070⟩,⟨⟨(R Z1047 u53 53),(R (R Z5166 u20 20) u84 84),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6725,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3242,(R Z7690 u28 28),Z3242,Z3242⟩,(R Z4227 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4251 u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1070 u86 86),(R (R Z5173 u20 20) u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2212 u44 44),(R Z6744 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3255,(R Z7695 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z247,(R Z4431 u106 106),Z247,Z247⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5327 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2516 57),Z6921,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3524⟩,⟨⟨(R u12 Z452 12),(R (R (R Z4911 u20 20) u84 84) u106 106),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u65 Z1692 65),(R Z5457 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2761 117),(R Z7091 u44 44),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3735⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1948 u46 46),(R Z5767 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7342,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4083 u106 106)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4280 u90 90) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1143 7),(R (R Z5206 u86 86) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2344 u125 125),Z6818,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3319,(R Z7748 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z319 71),Z4531,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u126 Z1530 126),(R (R Z5363 u90 90) u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2581,Z6969,Z2581,Z2581⟩,Z3574⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4937 u90 90) u91 91),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u100 Z1751 100),(R Z5502 u91 91),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u126 Z2815 126),(R Z7163 u44 44),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3784⟩,⟨⟨(R u16 Z774 16),(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R u7 Z1984 7),(R Z5816 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3034 57),Z7396,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R (R Z4131 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4328 u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1196,(R Z5234 u86 86),Z1196,Z1196⟩,⟨Z2409,Z6866,Z2409,Z2409⟩,⟨Z3378,(R Z7778 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4591 u107 107),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1581,(R (R Z5388 u90 90) u107 107),Z1581,Z1581⟩,⟨Z2623,Z7010,Z2623,Z2623⟩,Z3617⟩,⟨⟨Z631,Z4977,Z631,Z631⟩,⟨(R u100 Z1851 100),Z5602,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u56 Z2882 56),(R Z7244 u44 44),(R u56 Z2882 56),(R u56 Z2882 56)⟩,Z3864⟩,⟨⟨(R u65 Z849 65),(R (R Z5119 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2023 71),Z6115,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3116,(R Z7592 u28 28),Z3116,Z3116⟩,(R (R Z4163 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4372,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1279 121),(R Z5291 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2451,Z6892,Z2451,Z2451⟩,Z3455⟩,⟨⟨Z387,Z4665,Z387,Z387⟩,⟨Z1633,(R Z5418 u91 91),Z1633,Z1633⟩,⟨Z2665,Z7037,Z2665,Z2665⟩,Z3690⟩,⟨⟨Z683,Z5036,Z683,Z683⟩,⟨(R u100 Z1869 100),(R Z5719 u107 107),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u57 Z2944 57),Z7281,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z3911 u90 90)⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5151 u20 20) u84 84) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u57 Z2086 57),(R Z6495 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3205 126),Z7637,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4197 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4260 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1083,(R (R Z5181 u20 20) u84 84),Z1083,Z1083⟩,⟨Z2295,Z6758,Z2295,Z2295⟩,⟨(R Z3259 u125 125),Z7706,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z270,(R Z4436 u107 107),Z270,Z270⟩,⟨(R Z1470 u30 30),(R Z5333 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6926,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3531⟩,⟨⟨Z459,(R (R Z4915 u20 20) u84 84),Z459,Z459⟩,⟨(R u65 Z1700 65),(R (R Z5465 u91 91) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7112,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3756⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1955,(R Z5778 u106 106),Z1955,Z1955⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7356 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4090⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4288 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1161 71),(R (R (R Z5212 u86 86) u91 91) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u126 Z2377 126),(R Z6835 u44 44),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3333,(R (R Z7755 u28 28) u44 44),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4555 u106 106) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1553,(R Z5371 u90 90),Z1553,Z1553⟩,⟨Z2599,Z6980,Z2599,Z2599⟩,Z3591⟩,⟨⟨(R u16 (R u12 Z547 12) 16),(R (R Z4942 u90 90) u106 106),(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,⟨Z1776,Z5519,Z1776,Z1776⟩,⟨(R u56 Z2832 56),Z7182,(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z3829⟩,⟨⟨(R u16 Z782 16),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u7 Z1993 7),Z5852,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3069 u91 91) u107 107),Z7516,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩,(R (R Z4139 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4334 u91 91) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R Z5258 u86 86) u106 106),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z2418,Z6873,Z2418,Z2418⟩,⟨Z3385,Z7818,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z340 7),(R Z4598 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1589,(R Z5392 u90 90),Z1589,Z1589⟩,⟨Z2635,Z7021,Z2635,Z2635⟩,Z3635⟩,⟨⟨Z644,Z5006,Z644,Z644⟩,⟨(R u100 Z1856 100),(R Z5617 u107 107),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u56 Z2890 56),(R (R Z7253 u28 28) u44 44),(R u56 Z2890 56),(R u56 Z2890 56)⟩,Z3874⟩,⟨⟨(R u65 Z856 65),(R (R Z5125 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u56 Z2044 56),(R Z6194 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3120,(R Z7596 u28 28),Z3120,Z3120⟩,(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4387 u107 107),Z141,Z141⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5312 u86 86),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u16 Z2463 16),Z6896,(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3472⟩,⟨⟨(R u65 Z415 65),Z4687,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1650,(R Z5423 u91 91),Z1650,Z1650⟩,⟨(R u56 Z2671 56),Z7046,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3707⟩,⟨⟨Z695,(R (R (R (R Z5058 u20 20) u84 84) u86 86) u91 91),Z695,Z695⟩,⟨(R u117 Z1903 117),Z5736,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2948 57),(R Z7288 u44 44),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4056 u86 86)⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5157 u20 20) u84 84) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2126 121),(R Z6563 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3209 126),Z7661,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4204 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4269 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1100 u30 30),(R (R (R Z5193 u86 86) u90 90) u91 91),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2319 u46 46),Z6773,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u126 Z3291 126),(R Z7727 u44 44),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z294 u86 86),Z4443,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1485,(R Z5341 u90 90),Z1485,Z1485⟩,⟨(R u121 Z2548 121),Z6930,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3546⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z4921 u86 86) u90 90),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1706,(R (R Z5475 u91 91) u107 107),Z1706,Z1706⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7132 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3762⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1966,(R Z5789 u107 107),Z1966,Z1966⟩,⟨(R u57 Z3020 57),Z7377,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4115⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4311 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1169 71),(R (R Z5220 u86 86) u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 Z2390 126),(R (R Z6844 u28 28) u44 44),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3341,(R Z7762 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z328 71),(R Z4563 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1558,(R (R Z5376 u90 90) u106 106),Z1558,Z1558⟩,⟨Z2608,(R Z6995 u28 28),Z2608,Z2608⟩,Z3596⟩,⟨⟨Z599,(R Z4950 u90 90),Z599,Z599⟩,⟨(R u100 Z1794 100),(R Z5544 u106 106),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u117 Z2864 117),(R Z7217 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z3840⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2007 71),Z6006,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7529 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R (R (R Z4151 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4339 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5266 u86 86),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2431,(R Z6880 u44 44),Z2431,Z2431⟩,⟨Z3425,Z7831,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z344 7),(R Z4615 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1601 u91 91),(R Z5398 u90 90),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2646,Z7025,Z2646,Z2646⟩,Z3651⟩,⟨⟨Z650,(R Z5015 u106 106),Z650,Z650⟩,⟨(R u100 Z1860 100),Z5630,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R u56 Z2902 56) u64 64),Z7259,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,Z3878⟩,⟨⟨(R Z887 u20 20),(R (R Z5140 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2058,Z6211,Z2058,Z2058⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7612,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R Z4186 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4398,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1363 u28 28),(R (R (R Z5317 u90 90) u91 91) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2486,Z6900,Z2486,Z2486⟩,Z3500⟩,⟨⟨(R u65 Z424 65),Z4706,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1656 u80 80),(R (R Z5434 u91 91) u107 107),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u100 Z2700 100),Z7051,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3713⟩,⟨⟨(R Z701 u80 80),(R (R (R (R Z5063 u20 20) u84 84) u86 86) u106 106),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1919,(R (R Z5754 u106 106) u107 107),Z1919,Z1919⟩,⟨(R u121 Z2953 121),(R Z7322 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4062 u91 91)⟩,⟨⟨Z1023,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1023,Z1023⟩,⟨(R (R Z2157 u44 44) u46 46),Z6719,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R Z3232 u64 64),(R Z7683 u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R (R Z4219 u86 86) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4275 u90 90) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1135 7),(R (R Z5200 u86 86) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2334,(R Z6802 u44 44),Z2334,Z2334⟩,⟨(R u126 Z3303 126),(R Z7738 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z298 u86 86),Z4466,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R Z1496 u125 125),(R Z5346 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2567,(R Z6961 u28 28),Z2567,Z2567⟩,Z3568⟩,⟨⟨Z493,(R Z4931 u86 86),Z493,Z493⟩,⟨(R u100 Z1739 100),(R Z5488 u91 91),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u62 Z2790 62),(R Z7148 u44 44),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3778⟩,⟨⟨(R Z754 u80 80),(R (R (R Z5088 u20 20) u84 84) u91 91),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1974,(R Z5800 u107 107),Z1974,Z1974⟩,⟨(R u57 Z3030 57),Z7389,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R (R Z4126 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4316 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1175 71),(R Z5227 u86 86),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2404,Z6850,Z2404,Z2404⟩,⟨Z3359,(R Z7766 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z332 71),(R Z4583 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1572,(R (R Z5382 u90 90) u107 107),Z1572,Z1572⟩,⟨Z2616,Z7002,Z2616,Z2616⟩,Z3613⟩,⟨⟨Z623,(R Z4958 u91 91),Z623,Z623⟩,⟨(R u100 Z1847 100),(R Z5557 u107 107),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2869,Z7225,Z2869,Z2869⟩,Z3860⟩,⟨⟨(R u65 Z840 65),(R (R Z5113 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2018 71),Z6097,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3106,Z7582,Z3106,Z3106⟩,(R (R Z4158 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4366 u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1242 57),(R (R Z5276 u86 86) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2443,Z6887,Z2443,Z2443⟩,⟨Z3446,Z7852,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z366 71),Z4627,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1605 u91 91),(R Z5407 u90 90),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2661,(R Z7032 u44 44),Z2661,Z2661⟩,Z3674⟩,⟨⟨(R u16 Z654 16),(R Z5023 u107 107),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u100 Z1864 100),(R Z5711 u106 106),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u57 Z2940 57),(R Z7274 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3882⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5147 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2071,Z6271,Z2071,Z2071⟩,⟨(R u126 Z3201 126),Z7621,(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R Z4192 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4418,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5321 u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2504 u80 80),Z6911,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3517⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4906 u20 20) u84 84) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1666 1),(R Z5441 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2749 117),(R Z7064 u44 44),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3719⟩,⟨⟨Z705,(R (R (R Z5067 u20 20) u84 84) u86 86),Z705,Z705⟩,⟨Z1930,(R Z5761 u106 106),Z1930,Z1930⟩,⟨(R u121 Z2961 121),Z7336,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4071⟩,⟨⟨(R Z1049 u53 53),(R (R Z5167 u20 20) u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2200,(R Z6727 u44 44),Z2200,Z2200⟩,⟨Z3245,(R Z7691 u28 28),Z3245,Z3245⟩,(R Z4228 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22639 ok22639)
