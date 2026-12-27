import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s38913 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 7453340364479616499720) (lf 57349)) (node (lf 29139809902627) (lf 1008926169741606923) (lf 29139809902627) (lf 29139809902627)) (node (lf 48933166964745) (lf 864785690750566444) (lf 48933166964745) (lf 48933166964745)) (node (lf 136904835915977) (lf 1130507970007253012) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 79791760605864921497911300) (lf 3359079) (lf 693635711173345300) (lf 79791760605864921497911300)) (node (lf 103915460010125) (lf 13690830900) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731147) (lf 100062269489206) (lf 7449731147) (lf 7449731147)) (node (lf 909417) (lf 138003608223776) (lf 909417) (lf 909417))) (node (node (lf 2214731789) (lf 14227767307) (lf 7969732114849716273178) (lf 2214731789)) (node (lf 11437512784544503578662) (lf 136355146301546) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769417) (lf 8265123235300205346880) (lf 66526963769417) (lf 66526963769417)) (node (lf 9445854497302812360888) (lf 1103500667773452336) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 120407194837147) (lf 123154362794036) (lf 1071957877524906022) (lf 120407194837147)) (node (lf 106115691421881) (lf 1116978477548732444) (lf 106115691421881) (lf 106115691421881)) (node (lf 1153045214564942040) (lf 1130484879457419272) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326223) (lf 7010429355525432049672) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204357) (lf 3211591) (lf 5682263784414951669772) (lf 1204357)) (node (lf 56628540153895) (lf 136348502524004) (lf 56628540153895) (lf 56628540153895)) (node (lf 127556839309448) (lf 100059450884148) (lf 127556839309448) (lf 127556839309448)) (node (lf 58830516477995) (lf 134702523662358) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1155085) (lf 3391859) (lf 7969732111551181389844) (lf 1155085)) (node (lf 4228243495) (lf 128655075131446) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 954863183272247350) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 137999715713060) (lf 679987) (lf 679987))) (node (node (lf 3422724115) (lf 918820090991050763) (lf 792724797103849504) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 900805692213329948) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909905995) (lf 1008916274405441608) (lf 52232909905995) (lf 52232909905995)) (node (lf 2007229) (lf 138003608961118) (lf 2007229) (lf 2007229))) (node (node (lf 86322065875085) (lf 116553870163979) (lf 1044936280431722544) (lf 86322065875085)) (node (lf 5570601027) (lf 116553870114856) (lf 5570601027) (lf 5570601027)) (node (lf 1053968771877191842) (lf 1103486371437723656) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3440925) (lf 693629111553441800) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 3342673) (lf 6125012663782550487052) (lf 1409359877)) (node (lf 57727112241189) (lf 123155772080156) (lf 57727112241189) (lf 57727112241189)) (node (lf 129207314800843) (lf 954868679756480564) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742765) (lf 84670247419930) (lf 7315742765) (lf 7315742765))) (node (node (lf 7527046280383705464964) (lf 3473789) (lf 882806691967041556) (lf 7527046280383705464964)) (node (lf 3288703017) (lf 128655746220096) (lf 3288703017) (lf 3288703017)) (node (lf 48933972254741) (lf 1008916274136809530) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 1130507971215212582) (lf 1728691) (lf 1728691))) (node (node (lf 46732801187861) (lf 9328607272) (lf 747687702794911780) (lf 46732801187861)) (node (lf 32439015923739) (lf 981870486714007580) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675162) (lf 1008922871475208276) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303889002688) (lf 1130534361507938372) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 4228112407) (lf 105562176782400) (lf 127555697705030) (lf 4228112407)) (node (lf 55530505183301) (lf 954868679756480552) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777123) (lf 1103463281961631756) (lf 131407277777123) (lf 131407277777123)) (node (lf 3408169) (lf 7010501413119470108680) (lf 3408169) (lf 3408169)))) (node (node (node (lf 11074183301) (lf 3162463) (lf 828753600296828940) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 15435874344) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249124496039062568972) (lf 1117009263874179124) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449927759) (lf 16844668960) (lf 7449927759) (lf 7449927759))) (node (node (lf 1187975) (lf 1105960) (lf 792716002487304214) (lf 1187975)) (node (lf 3959873587) (lf 128657088397396) (lf 3959873587) (lf 3959873587)) (node (lf 14564352151) (lf 1117015860944044090) (lf 14564352151) (lf 14564352151)) (node (lf 16712130791) (lf 138001863180330) (lf 16712130791) (lf 16712130791))) (node (node (lf 10256632915856606773254) (lf 918828887084204043) (lf 1044936279626416164) (lf 10256632915856606773254)) (node (lf 4228309039) (lf 8043735265026314502172) (lf 4228309039) (lf 4228309039)) (node (lf 6510338127) (lf 1053968763756265572) (lf 6510338127) (lf 6510338127)) (node (lf 3178761) (lf 1130534363923857512) (lf 3178761) (lf 3178761))) (node (node (lf 87046201075363972919820304) (lf 1117002668079775816) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 954875284410613892) (lf 1117012562409111592) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 57731273498665) (lf 1130514566540247052) (lf 57731273498665) (lf 57731273498665)) (node (lf 3309873) (lf 8781397851398063046664) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548869) (lf 3350935) (lf 7969876220142187741192) (lf 548869)) (node (lf 55528894308389) (lf 1117012562409111563) (lf 55528894308389) (lf 55528894308389)) (node (lf 4899512329) (lf 8043645201829859950636) (lf 4899512329) (lf 4899512329)) (node (lf 136355080093896) (lf 1130514567077117972) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 900799099506311300) (lf 3391851) (lf 855765297221861396) (lf 900799099506311300)) (node (lf 1062946280693858444) (lf 819252) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966972619) (lf 7379562420672666271798) (lf 14966972619) (lf 14966972619)) (node (lf 892977) (lf 1103473179177041956) (lf 892977) (lf 892977))) (node (node (lf 3288473609) (lf 15033171979) (lf 792718201510559770) (lf 3288473609)) (node (lf 101717107957927) (lf 900805692213231644) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272277) (lf 9150566950839874437184) (lf 15101272277) (lf 15101272277)) (node (lf 2056411) (lf 1103512762401538096) (lf 2056411) (lf 2056411))) (node (node (lf 981871590655615114) (lf 128649974415371) (lf 1044926379994955814) (lf 981871590655615114)) (node (lf 141300197744817) (lf 819749693805658152) (lf 141300197744817) (lf 141300197744817)) (node (lf 140752589668568) (lf 134699301470216) (lf 140752589668568) (lf 140752589668568)) (node (lf 3326229) (lf 8191020976244990836744) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1204359) (lf 3342663) (lf 666609713483513868) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 1117019160754192486) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829979623499) (lf 1008906378532012084) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355929156955920744490) (lf 1130511268676403222) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 81000833945388945089052676) (lf 3408249) (lf 6494001592850987663380) (lf 81000833945388945089052676)) (node (lf 12819243183) (lf 14227767354) (lf 12819243183) (lf 12819243183)) (node (lf 6107586579) (lf 1035927976699265078) (lf 6107586579) (lf 6107586579)) (node (lf 2007267) (lf 1130525563267301412) (lf 2007267) (lf 2007267))) (node (node (lf 5570256915) (lf 1008892084880637959) (lf 96761721258016) (lf 5570256915)) (node (lf 9076653869361651826838) (lf 85768618278940) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224275530) (lf 8634112164368642523208) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 9445858999802391134396) (lf 1130511271360757822) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 990895282651873428) (lf 9328951354) (lf 882802288686039088) (lf 990895282651873428)) (node (lf 5570650179) (lf 136347495333928) (lf 5570650179) (lf 5570650179)) (node (lf 107598678076773038304280644) (lf 134699301781512) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178785) (lf 738665108095631368) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483134469) (lf 3490133) (lf 7231817308207136849932) (lf 2483134469)) (node (lf 26940786647049) (lf 136349911810076) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634004080183119200394) (lf 1116998268757737524) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315693645) (lf 1130507970409906202) (lf 7315693645) (lf 7315693645))) (node (node (lf 253969) (lf 3383707) (lf 882786895523250196) (lf 253969)) (node (lf 4362477585) (lf 123158724870216) (lf 4362477585) (lf 4362477585)) (node (lf 12544308436063486509076) (lf 1008918473160097850) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 958565) (lf 137999849930790) (lf 958565) (lf 958565))) (node (node (lf 117108525670547) (lf 109960223064104) (lf 792723697592254500) (lf 117108525670547)) (node (lf 1414162721943142426) (lf 1116978477548388380) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305051) (lf 1117009263874310228) (lf 15101305051) (lf 15101305051)) (node (lf 3219847) (lf 134705744511046) (lf 3219847) (lf 3219847))) (node (node (lf 12819095707) (lf 1035933476740448320) (lf 1044957171689521246) (lf 12819095707)) (node (lf 97926681079912863791333380) (lf 1035933474257109032) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288167) (lf 137998104789004) (lf 135805324288167) (lf 135805324288167)) (node (lf 3195179) (lf 8191093033839028895752) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1105927) (lf 3342687) (lf 1044912086343565324) (lf 1105927)) (node (lf 26941055131685) (lf 100067101294636) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 1035951066443415604) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960527) (lf 16443179040) (lf 7449960527) (lf 7449960527))) (node (node (lf 1302667) (lf 425991) (lf 882787995034877974) (lf 1302667)) (node (lf 100067571941522) (lf 126458467762266) (lf 100067571941522) (lf 100067571941522)) (node (lf 14967005335) (lf 1053968763756265530) (lf 14967005335) (lf 14967005335)) (node (lf 16577781943) (lf 134705744511018) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282224791) (lf 94564711235595) (lf 101166210170918) (lf 12282224791)) (node (lf 864796144030826654) (lf 9150539909450900865052) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101321435) (lf 137997837049864) (lf 15101321435) (lf 15101321435)) (node (lf 3293449) (lf 630578716770140168) (lf 3293449) (lf 3293449))) (node (node (lf 2885984291) (lf 112159246549068) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 128649974808616) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500754985) (lf 1130485979774369812) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473717) (lf 828759097586614280) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286731) (lf 3506497) (lf 972852292208869384) (lf 286731)) (node (lf 11544076450) (lf 1035951068658057312) (lf 11544076450) (lf 11544076450)) (node (lf 7047028745) (lf 918828888695078956) (lf 7047028745) (lf 7047028745)) (node (lf 61030211084387) (lf 1130488178931875862) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 1138699) (lf 3539307) (lf 1044916484389994516) (lf 1138699)) (node (lf 1433647) (lf 12214288438) (lf 1433647) (lf 1433647)) (node (lf 6510207049) (lf 8265006136212335362102) (lf 6510207049) (lf 6510207049)) (node (lf 958563) (lf 1130500274499485732) (lf 958563) (lf 958563))) (node (node (lf 401425) (lf 15436144742) (lf 882790194058133530) (lf 401425)) (node (lf 101717107859607) (lf 1053928081825529884) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950553) (lf 1053947873035321408) (lf 16711950553) (lf 16711950553)) (node (lf 2056413) (lf 138001461477438) (lf 2056413) (lf 2056413))) (node (node (lf 18143888236565) (lf 900819990092513334) (lf 8560289140584953397286) (lf 18143888236565)) (node (lf 9445602264933595545776) (lf 1008900880973791272) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7181475939) (lf 1103473177297993736) (lf 7181475939) (lf 7181475939)) (node (lf 3277079) (lf 6124994647185017716744) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335435) (lf 3260747) (lf 7231790286609372577804) (lf 1335435)) (node (lf 127005875364007) (lf 10469408796) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291179273090748661770) (lf 109955995090996) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1126030764565946594) (lf 1130514567211335702) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 112710479126669) (lf 3506553) (lf 747678906701889556) (lf 112710479126669)) (node (lf 16040583343) (lf 15435874362) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 954868679756480570) (lf 14295916691) (lf 14295916691)) (node (lf 2023651) (lf 134701314818086) (lf 2023651) (lf 2023651))) (node (node (lf 14161191059) (lf 1116978478823964700) (lf 111063023042592) (lf 14161191059)) (node (lf 136352328261814) (lf 7527091322972686172188) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765570287405265141786) (lf 1008918473428697164) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 7449862207) (lf 1103500668712976446) (lf 7449862207) (lf 7449862207))) (node (node (lf 1302559) (lf 128652189450298) (lf 104465953243198) (lf 1302559)) (node (lf 15235326147) (lf 109955995090984) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 1103500665089097736) (lf 1892455) (lf 1892455)) (node (lf 3326241) (lf 882780298318970888) (lf 3326241) (lf 3326241)))) (node (node (node (lf 4630814725) (lf 3277145) (lf 76968632778764) (lf 4630814725)) (node (lf 10920940892388331929636) (lf 475176) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1679437) (lf 109957874253876) (lf 1679437) (lf 1679437)) (node (lf 15906726061) (lf 1130514567479771162) (lf 15906726061) (lf 15906726061))) (node (node (lf 253963) (lf 3506559) (lf 8560262109091584475156) (lf 253963)) (node (lf 864788446912544912) (lf 123158993305676) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311307415701) (lf 116554944118842) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007253) (lf 1103503965637296166) (lf 2007253) (lf 2007253))) (node (node (lf 116558702747794) (lf 123154362794024) (lf 7010555471708161441828) (lf 116558702747794)) (node (lf 1564735) (lf 864776897073512476) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 8634085152666482901082) (lf 15101305045) (lf 15101305045)) (node (lf 3285391) (lf 1130525565817438282) (lf 3285391) (lf 3285391))) (node (node (lf 14966841503) (lf 918844280247222283) (lf 1044942872669372484) (lf 14966841503)) (node (lf 117111747322053) (lf 1035937872303685672) (lf 117111747322053) (lf 117111747322053)) (node (lf 1071984270166999206) (lf 137998104870924) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3375405) (lf 6494001586253917896712) (lf 3375405) (lf 3375405)))) (node (node (node (lf 581639) (lf 3539297) (lf 1044936278015803404) (lf 581639)) (node (lf 26941055082509) (lf 123156845821996) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472097415308) (lf 128649974808628) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 131407344877774) (lf 134703328296992) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1433735) (lf 12214951990) (lf 747682203089240090) (lf 1433735)) (node (lf 11363716796102272647188) (lf 126458870415456) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1108007568621060246) (lf 918839883811356736) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1693419988264583272) (lf 1103486374122078256) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 50029725442067) (lf 3892740107) (lf 8560081975002093977638) (lf 50029725442067)) (node (lf 864796144030826654) (lf 8634058096983858167836) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14967070879) (lf 137999716098084) (lf 14967070879) (lf 14967070879)) (node (lf 3244301) (lf 5534689829625983565832) (lf 3244301) (lf 3244301))) (node (node (lf 6644129827) (lf 1053954470104891403) (lf 6644129827) (lf 6644129827)) (node (lf 1646665) (lf 1117021358502264872) (lf 1646665) (lf 1646665)) (node (lf 7047258153) (lf 1130493676355878932) (lf 7047258153) (lf 7047258153)) (node (lf 3408183) (lf 8560081958509419560968) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548899) (lf 3195205) (lf 8560262102494514708488) (lf 548899)) (node (lf 11544076420) (lf 1117015862219309152) (lf 11544076420) (lf 11544076420)) (node (lf 128106595131529) (lf 1053936877919043628) (lf 128106595131529) (lf 128106595131529)) (node (lf 59930564976683) (lf 1130494776001740822) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 614411) (lf 3441009) (lf 828752501322055700) (lf 614411)) (node (lf 7449485359) (lf 116560447045686) (lf 7449485359) (lf 7449485359)) (node (lf 794701) (lf 9150449851752004452406) (lf 794701) (lf 794701)) (node (lf 974931) (lf 1130507971080994852) (lf 974931) (lf 974931))) (node (node (lf 96766755176584) (lf 16643981323) (lf 101166075904032) (lf 96766755176584)) (node (lf 100617327796375) (lf 8043555121041219354652) (lf 100617327796375) (lf 100617327796375)) (node (lf 136903762026697) (lf 8633995070778330677320) (lf 136903762026697) (lf 136903762026697)) (node (lf 2105565) (lf 134703731900490) (lf 2105565) (lf 2105565))) (node (node (lf 1279039888305635348) (lf 1035927979182309430) (lf 118759604551722) (lf 1279039888305635348)) (node (lf 1153027620096901296) (lf 1116987273641295912) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15504007363) (lf 1103478674856214536) (lf 15504007363) (lf 15504007363)) (node (lf 3195163) (lf 7453160220494521352200) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597603) (lf 3178833) (lf 8191020978444014092300) (lf 1597603)) (node (lf 1035927981531652230) (lf 109961632350236) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410416455883) (lf 6711361588) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941613) (lf 1130534358420930582) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835717) (lf 3375485) (lf 828759098391920660) (lf 112711552835717)) (node (lf 35737416622121) (lf 116561118134336) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698569923) (lf 1035933474257109050) (lf 14698569923) (lf 14698569923)) (node (lf 2056403) (lf 101166210785318) (lf 2056403) (lf 2056403))) (node (node (lf 12013756563) (lf 94567328481320) (lf 118753161953312) (lf 12013756563)) (node (lf 16644571321) (lf 9150404801462079504412) (lf 16644571321) (lf 16644571321)) (node (lf 122610245066907) (lf 1117004865827799116) (lf 122610245066907) (lf 122610245066907)) (node (lf 210014103650366) (lf 138001863196740) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 6375612447) (lf 918839882200645643) (lf 1071961177267748926) (lf 6375612447)) (node (lf 1613893) (lf 6711361576) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 1130531058946473992) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227943) (lf 6125057697579801018376) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221568645) (lf 3440987) (lf 76970511826956) (lf 13221568645)) (node (lf 58827831877675) (lf 14227767336) (lf 58827831877675) (lf 58827831877675)) (node (lf 59928551710733) (lf 112156897542196) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449960551) (lf 1130534358689366042) (lf 7449960551) (lf 7449960551))) (node (node (lf 647199) (lf 10469212167) (lf 828752501456273430) (lf 647199)) (node (lf 105564995944592) (lf 119860995244116) (lf 105564995944592) (lf 105564995944592)) (node (lf 9002984002601856041108) (lf 1035947767908483130) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147447) (lf 134701985955882) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 136348770959400) (lf 8781442902787499622436) (lf 1237015)) (node (lf 4362592311) (lf 8265060165114212745244) (lf 4362592311) (lf 4362592311)) (node (lf 14832803997) (lf 1035951066443448416) (lf 14832803997) (lf 14832803997)) (node (lf 3449251) (lf 1103512765085892696) (lf 3449251) (lf 3449251))) (node (node (lf 53330676293661) (lf 1035937874518523976) (lf 1071967769371164742) (lf 53330676293661)) (node (lf 954875284611965122) (lf 1008922871206674472) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1908841) (lf 138001058463756) (lf 1908841) (lf 1908841)) (node (lf 3522861) (lf 7453232278088559411208) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1122313) (lf 3424613) (lf 6125012668180596998164) (lf 1122313)) (node (lf 11068532857727317475340) (lf 12214255668) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 778319) (lf 918834384642457654) (lf 778319) (lf 778319)) (node (lf 131407076245678) (lf 111058526748704) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695919) (lf 12885426187) (lf 84667093221402) (lf 1695919)) (node (lf 30239992635415) (lf 15704342628) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 8043735284817523802176) (lf 1777753) (lf 1777753)) (node (lf 141303956185273) (lf 134701986136112) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85231410240267290920763402) (lf 109955995041803) (lf 909828290939273254) (lf 85231410240267290920763402)) (node (lf 175926223028272) (lf 8634085118581622439964) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690018337) (lf 138002266234954) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211535) (lf 6124985639985762959368) (lf 3211535) (lf 3211535))) (node (node (lf 12013854883) (lf 116554944118795) (lf 12013854883) (lf 12013854883)) (node (lf 5973286983) (lf 94564711301164) (lf 5973286983) (lf 5973286983)) (node (lf 8121032777) (lf 1103478675661520916) (lf 8121032777) (lf 8121032777)) (node (lf 3391803) (lf 101164197134344) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90117) (lf 3244351) (lf 7969849198544423469064) (lf 90117)) (node (lf 55528894275619) (lf 119853479051275) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729259986953) (lf 981879282807029804) (lf 57729259986953) (lf 57729259986953)) (node (lf 136355080093896) (lf 134700107087892) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 9740205152083120300038) (lf 3424615) (lf 738671705165398036) (lf 9740205152083120300038)) (node (lf 130303739076749) (lf 14227767348) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989319) (lf 1035927976698921014) (lf 6375989319) (lf 6375989319)) (node (lf 7449944113) (lf 134705744511008) (lf 7449944113) (lf 7449944113))) (node (node (lf 3288473613) (lf 14630838362) (lf 828753601236353050) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 774704900767809564) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1549291054346960968) (lf 981890278594658368) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 9445854497302812229816) (lf 1130525564072607792) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 120407060603027) (lf 123151745187851) (lf 882796791127900198) (lf 120407060603027)) (node (lf 106115691421873) (lf 8634112140179386712092) (lf 106115691421873) (lf 106115691421873)) (node (lf 123709958095064) (lf 1103464381204840456) (lf 123709958095064) (lf 123709958095064)) (node (lf 3178773) (lf 7231790284410349322248) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335429) (lf 3227975) (lf 666609712812425228) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 136347495727115) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1044953874296242312) (lf 864791188308672564) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 13355938164705535475786) (lf 138001058545686) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 42334217707533) (lf 3539315) (lf 8191093040436098662420) (lf 42334217707533)) (node (lf 7449468967) (lf 12885426234) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 8486484158687564480566) (lf 6107603027) (lf 6107603027)) (node (lf 13651122103079349665842) (lf 1130514568150859812) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1812127763) (lf 981870486713761799) (lf 101166210138144) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 918820090991247388) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909905947) (lf 9150593976835685220424) (lf 52232909905947) (lf 52232909905947)) (node (lf 1941725) (lf 134705745166440) (lf 1941725) (lf 1941725))) (node (node (lf 121506572230797) (lf 119852807700491) (lf 1071957878195994672) (lf 121506572230797)) (node (lf 5033746499) (lf 123151745187880) (lf 5033746499) (lf 5033746499)) (node (lf 59930162520133) (lf 1130507969201946632) (lf 59930162520133) (lf 59930162520133)) (node (lf 3473693) (lf 6051225685288554807304) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483101701) (lf 3375445) (lf 693631311247785996) (lf 2483101701)) (node (lf 26940786663433) (lf 10469802012) (lf 26940786663433) (lf 26940786663433)) (node (lf 129207314768067) (lf 1008911876090232884) (lf 129207314768067) (lf 129207314768067)) (node (lf 893029) (lf 137999044395034) (lf 893029) (lf 893029))) (node (node (lf 7527046286980976582794) (lf 3506557) (lf 101165002440724) (lf 7527046286980976582794)) (node (lf 4362477613) (lf 136352327729216) (lf 4362477613) (lf 4362477613)) (node (lf 12544308436063486623812) (lf 109957874253882) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 9224480056518695862450) (lf 1103489671985922086) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 46732801122309) (lf 105562176487464) (lf 8191102056431446442020) (lf 46732801122309)) (node (lf 1414164371814629418) (lf 1008892084880883740) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9224371956933029609626) (lf 8486511196778003169364) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162371) (lf 138002265882694) (lf 3162371) (lf 3162371))) (node (node (lf 6375596055) (lf 105559827677195) (lf 130854232637510) (lf 6375596055)) (node (lf 55531042054213) (lf 981890277923356712) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608643239) (lf 1130484879725854732) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457321) (lf 738665110377365512) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221666949) (lf 3244383) (lf 101164465340428) (lf 13221666949)) (node (lf 90068884532267570048622602) (lf 15704342568) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121509793849541) (lf 1053962166686400564) (lf 121509793849541) (lf 121509793849541)) (node (lf 909391) (lf 134701985955872) (lf 909391) (lf 909391))) (node (node (lf 1302673) (lf 1138728) (lf 855785094336987158) (lf 1302673)) (node (lf 3959840803) (lf 136353669906516) (lf 3959840803) (lf 3959840803)) (node (lf 16577716441) (lf 126450683117626) (lf 16577716441) (lf 16577716441)) (node (lf 2040055) (lf 16844898346) (lf 2040055) (lf 2040055))) (node (node (lf 100615985488019) (lf 954857684640038923) (lf 8560199067492894195748) (lf 100615985488019)) (node (lf 4228309023) (lf 8265096193911231774748) (lf 4228309023) (lf 4228309023)) (node (lf 6376087631) (lf 1117019159478976612) (lf 6376087631) (lf 6376087631)) (node (lf 3211529) (lf 5460866824533992112136) (lf 3211529) (lf 3211529))) (node (node (lf 10625756967207516225552) (lf 954875276826345483) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 954875284611965060) (lf 123152013983784) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 8121032807) (lf 1130525561656688652) (lf 8121032807) (lf 8121032807)) (node (lf 3375413) (lf 101164196904968) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 155655) (lf 3375425) (lf 8191237149027105013768) (lf 155655)) (node (lf 55528894341157) (lf 1117012563684425818) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166948361) (lf 864785693166534700) (lf 48933166948361) (lf 48933166948361)) (node (lf 136355080093896) (lf 1103509461987557396) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 109960357789828) (lf 3441003) (lf 882786895388737556) (lf 109960357789828)) (node (lf 1062952877965025420) (lf 15435874356) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 16040714443) (lf 7527136373262611120182) (lf 16040714443) (lf 16040714443)) (node (lf 860209) (lf 1130494776941264932) (lf 860209) (lf 860209))) (node (node (lf 139273) (lf 1106020) (lf 101165405093914) (lf 139273)) (node (lf 101717107957911) (lf 954848888546983964) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564368585) (lf 1008911876358930496) (lf 14564368585) (lf 14564368585)) (node (lf 25502318700) (lf 1130534360165761072) (lf 25502318700) (lf 25502318700))) (node (node (lf 981870491076804746) (lf 136348502523956) (lf 8560199068592405823526) (lf 981870491076804746)) (node (lf 106115557171377) (lf 94561892663336) (lf 106115557171377) (lf 106115557171377)) (node (lf 140752589652184) (lf 137997836353544) (lf 140752589652184) (lf 140752589652184)) (node (lf 3162391) (lf 8559955857719852957704) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335431) (lf 3162443) (lf 6493920523659648335884) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 1117021359777448042) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979639883) (lf 100062269456436) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407546245347) (lf 134700241305622) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 828753600833699860) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 14630469690) (lf 16040468655) (lf 16040468655)) (node (lf 1745107) (lf 1053942375477182518) (lf 1745107) (lf 1745107)) (node (lf 2007251) (lf 1103509463061299236) (lf 2007251) (lf 2007251))) (node (node (lf 10134659219) (lf 1008892084880637963) (lf 104465953177632) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 1035913683047710748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275482) (lf 9150620998433449492552) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 7986864223) (lf 134702925660222) (lf 7986864223) (lf 7986864223))) (node (node (lf 990895282651873420) (lf 126453166161978) (lf 1071953475719970864) (lf 990895282651873420)) (node (lf 6644392003) (lf 100062269456424) (lf 6644392003) (lf 6644392003)) (node (lf 107598678076773038304280612) (lf 137997836664840) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211553) (lf 747672307484590088) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630618117) (lf 3539285) (lf 693631313126834188) (lf 4630618117)) (node (lf 57727649128485) (lf 11543085096) (lf 57727649128485) (lf 57727649128485)) (node (lf 8634058124478226456714) (lf 918844280247222324) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7315693613) (lf 1130511268944838682) (lf 7315693613) (lf 7315693613))) (node (node (lf 385041) (lf 3408255) (lf 972858889278636052) (lf 385041)) (node (lf 91880723694654925561987088) (lf 13422592072) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 117112149942421) (lf 112156897542202) (lf 117112149942421) (lf 117112149942421)) (node (lf 958549) (lf 1103492970520854566) (lf 958549) (lf 958549))) (node (node (lf 117108525670533) (lf 112159246352424) (lf 101166075953188) (lf 117108525670533)) (node (lf 12953559213) (lf 7822284264148849655836) (lf 12953559213) (lf 12953559213)) (node (lf 14832853205) (lf 8634112170965712289876) (lf 14832853205) (lf 14832853205)) (node (lf 3227907) (lf 138004279394374) (lf 3227907) (lf 3227907))) (node (node (lf 14966579355) (lf 1053947873035026443) (lf 1071984267011932264) (lf 14966579355)) (node (lf 112713432342723) (lf 1053947873035026472) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407143526567) (lf 1103472078054785036) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244331) (lf 8560027915313891016712) (lf 3244331) (lf 3244331)))) (node (node (node (lf 73735) (lf 3408225) (lf 8560081960708442816524) (lf 73735)) (node (lf 26941055131661) (lf 11543199788) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472097464516) (lf 1053965465221333044) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449927759) (lf 16845832224) (lf 7449927759) (lf 7449927759))) (node (node (lf 1433739) (lf 1105972) (lf 972859988790263830) (lf 1433739)) (node (lf 1387172460461703204) (lf 128657491050586) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16577716375) (lf 900825485301841984) (lf 16577716375) (lf 16577716375)) (node (lf 2023607) (lf 138004682096682) (lf 2023607) (lf 2023607))) (node (node (lf 819742003734659206) (lf 94567328940076) (lf 828759099599880230) (lf 819742003734659206)) (node (lf 105565935550638) (lf 8265123215508996046876) (lf 105565935550638) (lf 105565935550638)) (node (lf 15101321423) (lf 137998105485324) (lf 15101321423) (lf 15101321423)) (node (lf 3326217) (lf 6124949611188743929864) (lf 3326217) (lf 3326217))) (node (node (lf 6644080675) (lf 112156897542155) (lf 6644080675) (lf 6644080675)) (node (lf 12027736542807803314182) (lf 136347495727144) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 57731273269289) (lf 1130488178797658132) (lf 57731273269289) (lf 57731273269289)) (node (lf 3506485) (lf 7010555456314998652936) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548875) (lf 3522881) (lf 999873890375745544) (lf 548875)) (node (lf 94569074278532) (lf 1053965465221333003) (lf 94569074278532) (lf 94569074278532)) (node (lf 57730333745161) (lf 954857685714108460) (lf 57730333745161) (lf 57730333745161)) (node (lf 61030211084363) (lf 134700240994326) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 106507) (lf 3285391) (lf 6125057704176870785044) (lf 106507)) (node (lf 3288719403) (lf 105565330604086) (lf 3288719403) (lf 3288719403)) (node (lf 794703) (lf 864791190724673590) (lf 794703) (lf 794703)) (node (lf 958547) (lf 134702523777060) (lf 958547) (lf 958547))) (node (node (lf 9731940489) (lf 15435874315) (lf 909811792090808346) (lf 9731940489)) (node (lf 135802102669479) (lf 1116978477548240924) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885001) (lf 1116998268758032448) (lf 16711885001) (lf 16711885001)) (node (lf 2056381) (lf 134703329247300) (lf 2056381) (lf 2056381))) (node (node (lf 18143888236557) (lf 918834388602028086) (lf 8781695105466144456742) (lf 18143888236557)) (node (lf 1153027620231151800) (lf 94564711235624) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7181492323) (lf 1130494775062216712) (lf 7181492323) (lf 7181492323)) (node (lf 3293463) (lf 828744803935240200) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597579) (lf 3342667) (lf 666609715362562060) (lf 1597579)) (node (lf 819750800901554310) (lf 100066027552796) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385855918090) (lf 112155286782004) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1126030764565946570) (lf 1130525562327777302) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 112711552868493) (lf 3539321) (lf 7969741118750436147220) (lf 112711552868493)) (node (lf 1071961176731410598) (lf 15704342586) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1794259) (lf 981890277923356730) (lf 1794259) (lf 1794259)) (node (lf 2023635) (lf 137999849701414) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 94560953106439) (lf 118759604551712) (lf 10403111059)) (node (lf 136352328261814) (lf 8264961085922410414108) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610379350219) (lf 9150593979034708475980) (lf 122610379350219) (lf 122610379350219)) (node (lf 210014640652382) (lf 1130525565012131902) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 2214846491) (lf 136347495383051) (lf 909831590682116158) (lf 2214846491)) (node (lf 14161633475) (lf 116553870164008) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 1103503963624030216) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309861) (lf 74771488571400) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9463472261) (lf 3342681) (lf 101164465258508) (lf 9463472261)) (node (lf 10920940892388331929608) (lf 12885426216) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 5167996997) (lf 1117002666804314164) (lf 5167996997) (lf 5167996997)) (node (lf 15906480301) (lf 1130522264061280282) (lf 15906480301) (lf 15906480301))) (node (node (lf 385035) (lf 3539327) (lf 693636810684973078) (lf 385035)) (node (lf 105564995961004) (lf 13691027532) (lf 105564995961004) (lf 105564995961004)) (node (lf 121510330671253) (lf 1117009263874179130) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 1130525563401519142) (lf 2023543) (lf 2023543))) (node (node (lf 116558232961156) (lf 123151745089547) (lf 792723699068698660) (lf 116558232961156)) (node (lf 35738356244535) (lf 8633941003393546321948) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305037) (lf 1053962166686482522) (lf 15101305037) (lf 15101305037)) (node (lf 3318163) (lf 1103509465611436106) (lf 3318163) (lf 3318163))) (node (node (lf 999903581552459926) (lf 954873077803057163) (lf 7969903274725300846660) (lf 999903581552459926)) (node (lf 112713432342661) (lf 1117002666804314152) (lf 112713432342661) (lf 112713432342661)) (node (lf 1108013067185963174) (lf 1103478675124649996) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3440941) (lf 828753600028393480) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1122439) (lf 3228003) (lf 7969876222341210996748) (lf 1122439)) (node (lf 59926403915789) (lf 11543543852) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 1117019159478976564) (lf 1695823) (lf 1695823)) (node (lf 131407344877742) (lf 138001863180320) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1695879) (lf 475147) (lf 101165404782618) (lf 1695879)) (node (lf 1387172460461588500) (lf 128657893703776) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 135254427451542) (lf 8486421113790339317824) (lf 135254427451542) (lf 135254427451542)) (node (lf 1693419988264583256) (lf 1130507971886301232) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 50031738724379) (lf 105557411659787) (lf 855785095410728998) (lf 50031738724379)) (node (lf 105015575691422) (lf 9150566931048665137180) (lf 105015575691422) (lf 105015575691422)) (node (lf 1008928926708908190) (lf 16845283370) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260685) (lf 5682263782215928414216) (lf 3260685) (lf 3260685))) (node (node (lf 11208532131) (lf 1117004866834595916) (lf 11208532131) (lf 11208532131)) (node (lf 4899528773) (lf 819749693805723692) (lf 4899528773) (lf 4899528773)) (node (lf 66527500738633) (lf 1103473178103300116) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424567) (lf 8781442887394336833544) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 8560289124092278980616) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 126452897726564) (lf 1368103) (lf 1368103)) (node (lf 128107668906121) (lf 1116987273641754668) (lf 128107668906121) (lf 128107668906121)) (node (lf 61030076801099) (lf 137998775959574) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1155211) (lf 3457393) (lf 7010501419716539875348) (lf 1155211)) (node (lf 3154468903) (lf 123157516910646) (lf 3154468903) (lf 3154468903)) (node (lf 794697) (lf 9150485880549023481910) (lf 794697) (lf 794697)) (node (lf 974899) (lf 1103489671851704356) (lf 974899) (lf 974899))) (node (node (lf 1204243) (lf 774704900767711243) (lf 90164651393056) (lf 1204243)) (node (lf 105015642742935) (lf 774704904525938716) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930377) (lf 9150503904843137646664) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105533) (lf 138002266783818) (lf 2105533) (lf 2105533))) (node (node (lf 1279039888305635340) (lf 1116992772206690358) (lf 1071961172301299754) (lf 1279039888305635340)) (node (lf 1597507) (lf 100059182432296) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 1130500272620437512) (lf 15504007331) (lf 15504007331)) (node (lf 3244315) (lf 7969669054559328321544) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7158066364012550996100) (lf 3211601) (lf 8559955859918876213260) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 112160655638556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410282221763) (lf 136347495383092) (lf 120410282221763) (lf 120410282221763)) (node (lf 893035) (lf 137999044313114) (lf 893035) (lf 893035))) (node (node (lf 112711552966797) (lf 3391869) (lf 7231916391796985692180) (lf 112711552966797)) (node (lf 3288719401) (lf 119859653066816) (lf 3288719401) (lf 3288719401)) (node (lf 14698569875) (lf 1053947873035026490) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 134702523793446) (lf 2056371) (lf 2056371))) (node (node (lf 14161240211) (lf 3489988619) (lf 127550328717344) (lf 14161240211)) (node (lf 34638576115755) (lf 864776894657544220) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610245001371) (lf 8634112166567665778764) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249018081) (lf 1130522266879852612) (lf 17249018081) (lf 17249018081))) (node (node (lf 2080595991) (lf 954868679756480523) (lf 107764488126532) (lf 2080595991)) (node (lf 42336097181763) (lf 126450682773544) (lf 42336097181763) (lf 42336097181763)) (node (lf 65427854647335) (lf 1103512759717183496) (lf 65427854647335) (lf 65427854647335)) (node (lf 3260711) (lf 738665108498317320) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000375941) (lf 3473755) (lf 6493992581253686394892) (lf 10000375941)) (node (lf 58827831894059) (lf 14630469672) (lf 58827831894059) (lf 58827831894059)) (node (lf 7315497029) (lf 1117004865827602484) (lf 7315497029) (lf 7315497029)) (node (lf 909419) (lf 137999715434528) (lf 909419) (lf 909419))) (node (node (lf 647215) (lf 10470088732) (lf 8560027923010472411158) (lf 647215)) (node (lf 1466419) (lf 123159530176596) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 1053962166686400570) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974951) (lf 138000520839210) (lf 974951) (lf 974951))) (node (node (lf 10256632915856606773254) (lf 94561490010123) (lf 855785095276511268) (lf 10256632915856606773254)) (node (lf 4228341815) (lf 918820092602056732) (lf 4228341815) (lf 4228341815)) (node (lf 14832738461) (lf 1053965465221365856) (lf 14832738461) (lf 14832738461)) (node (lf 3482023) (lf 1103509466953613406) (lf 3482023) (lf 3482023))) (node (node (lf 53330676293649) (lf 1035937874786959432) (lf 1044953867785797702) (lf 53330676293649)) (node (lf 7822338331541218279556) (lf 116554944118824) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274597) (lf 1103486371706159116) (lf 7047274597) (lf 7047274597)) (node (lf 3178801) (lf 7969741112153366380552) (lf 3178801) (lf 3178801)))) (node (node (node (lf 40134926016521) (lf 3457381) (lf 828747003763834900) (lf 40134926016521)) (node (lf 97318390243469) (lf 475188) (lf 97318390243469) (lf 97318390243469)) (node (lf 909391) (lf 954863182198292534) (lf 909391) (lf 909391)) (node (lf 1076488969238724782) (lf 138002265882656) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7600842271574581133446) (lf 13422878792) (lf 909811792090497050) (lf 7600842271574581133446)) (node (lf 34638307581975) (lf 16643981412) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332425) (lf 8265096213702441074752) (lf 53332287332425) (lf 53332287332425)) (node (lf 141303956054201) (lf 138000521019440) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 85232590831888008332066826) (lf 112155286732811) (lf 972878685722574886) (lf 85232590831888008332066826)) (node (lf 175926223028256) (lf 9150593952646429409308) (lf 175926223028256) (lf 175926223028256)) (node (lf 6510338081) (lf 1130480481410842632) (lf 6510338081) (lf 6510338081)) (node (lf 3244303) (lf 666607514460258312) (lf 3244303) (lf 3244303))) (node (node (lf 15235080355) (lf 1053958868151468043) (lf 15235080355) (lf 15235080355)) (node (lf 7047028807) (lf 1116987273641361452) (lf 7047028807) (lf 7047028807)) (node (lf 8121032745) (lf 1130500273425743892) (lf 8121032745) (lf 8121032745)) (node (lf 3440955) (lf 972878683709308936) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155653) (lf 3277119) (lf 8781505937789120135176) (lf 155653)) (node (lf 29140078370853) (lf 1053962166686400523) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973286981) (lf 94564711350316) (lf 5973286981) (lf 5973286981)) (node (lf 16644907238) (lf 137998641971220) (lf 16644907238) (lf 16644907238))) (node (node (lf 79174032212100) (lf 3457383) (lf 747678904554356756) (lf 79174032212100)) (node (lf 846773498580074636) (lf 14630469684) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449731143) (lf 1053942375476838454) (lf 7449731143) (lf 7449731143)) (node (lf 909361) (lf 134706147213344) (lf 909361) (lf 909361))) (node (node (lf 139277) (lf 14630469643) (lf 747682205236772890) (lf 139277)) (node (lf 11437512780695877238806) (lf 85765396955164) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1549304248486494280) (lf 8486484164185122619456) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 9187586568371679461560) (lf 1103509463866605616) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 711654513434574986) (lf 6711312395) (lf 909818389160575014) (lf 711654513434574986)) (node (lf 106115691389105) (lf 9150620974244193681436) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214564942040) (lf 1130485978969063432) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195157) (lf 666607516339306504) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597573) (lf 3260743) (lf 6051198665889813790732) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 136348770959460) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127557845983368) (lf 918834384642424884) (lf 127557845983368) (lf 127557845983368)) (node (lf 13355938164705535475754) (lf 1103486372377247766) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 42334217805837) (lf 3252619) (lf 8560027921910960783380) (lf 42334217805837)) (node (lf 7449600047) (lf 13422362682) (lf 7449600047) (lf 7449600047)) (node (lf 5704933395) (lf 8634058111277509328950) (lf 5704933395) (lf 5704933395)) (node (lf 2023669) (lf 1103500666968145956) (lf 2023669) (lf 2023669))) (node (node (lf 5570224147) (lf 981870486713761803) (lf 91264163037216) (lf 5570224147)) (node (lf 9076653869361651925142) (lf 954848888547082268) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909840411) (lf 1053952271081832520) (lf 52232909840411) (lf 52232909840411)) (node (lf 1941693) (lf 138004682702958) (lf 1941693) (lf 1941693))) (node (node (lf 846763051944411276) (lf 123151745236999) (lf 8191210149419573297200) (lf 846763051944411276)) (node (lf 5570617411) (lf 6711312424) (lf 5570617411) (lf 5570617411)) (node (lf 57731139018789) (lf 1103489669972656136) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490077) (lf 6125012661583527231496) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3391829) (lf 828747003226963980) (lf 4630585349)) (node (lf 57727649128487) (lf 126454307012636) (lf 57727649128487) (lf 57727649128487)) (node (lf 8634058124478226456770) (lf 105559827677236) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 893005) (lf 1130500273828397082) (lf 893005) (lf 893005))) (node (node (lf 7527046286980775231620) (lf 3539325) (lf 972878684514615316) (lf 7527046286980775231620)) (node (lf 4362477609) (lf 112163608428616) (lf 4362477609) (lf 4362477609)) (node (lf 12544308436063486623764) (lf 1053952271081603130) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007157) (lf 1130511269750145062) (lf 2007157) (lf 2007157))) (node (node (lf 10182836931262867980292) (lf 105557411561483) (lf 8560036937906308562980) (lf 10182836931262867980292)) (node (lf 1414164371814629402) (lf 85768618328092) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9224362949183415074970) (lf 9150593983432754987092) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3187075) (lf 138003205521478) (lf 3187075) (lf 3187075))) (node (node (lf 6375858207) (lf 105562445217856) (lf 1044946176573243466) (lf 6375858207)) (node (lf 55531042086981) (lf 1008911876090232872) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726957799) (lf 1130485979237498892) (lf 135805726957799) (lf 135805726957799)) (node (lf 3522857) (lf 7453223270889304653832) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13221798021) (lf 3277151) (lf 909804095509184524) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 16643981352) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713566560397) (lf 1117012562409111604) (lf 112713566560397) (lf 112713566560397)) (node (lf 909359) (lf 138000520839200) (lf 909359) (lf 909359))) (node (node (lf 1433745) (lf 11543830572) (lf 101165136658454) (lf 1433745)) (node (lf 12282388643) (lf 123159932829786) (lf 12282388643) (lf 12282388643)) (node (lf 14967054487) (lf 128649974808634) (lf 14967054487) (lf 14967054487)) (node (lf 16712130743) (lf 138002265882666) (lf 16712130743) (lf 16712130743))) (node (node (lf 10671546515) (lf 981879282806915079) (lf 8560289139485441769508) (lf 10671546515)) (node (lf 96111964126363120197550110) (lf 954848889621086236) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6376087583) (lf 1117021358502264932) (lf 6376087583) (lf 6376087583)) (node (lf 3227913) (lf 5534653800828964536328) (lf 3227913) (lf 3227913))) (node (node (lf 1335331) (lf 981896874993221643) (lf 1335331) (lf 1335331)) (node (lf 56630151028807) (lf 1053965465221333032) (lf 56630151028807) (lf 56630151028807)) (node (lf 7047274569) (lf 1103512759985618956) (lf 7047274569) (lf 7047274569)) (node (lf 3391797) (lf 855758700152176648) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548871) (lf 3408193) (lf 8560172030501967134728) (lf 548871)) (node (lf 88255274378863047984037892) (lf 123154362826848) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047159881) (lf 8633941012189639344172) (lf 7047159881) (lf 7047159881)) (node (lf 16644907208) (lf 1130531059751780372) (lf 16644907208) (lf 16644907208))) (node (node (lf 109960827576454) (lf 3457387) (lf 81368558338068) (lf 109960827576454)) (node (lf 1062952877763625100) (lf 15704342580) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040845519) (lf 7822284278442500816950) (lf 16040845519) (lf 16040845519)) (node (lf 1657385143260479536) (lf 137999715483684) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 3288604689) (lf 819211) (lf 1044936278955327514) (lf 3288604689)) (node (lf 105015777091751) (lf 1008892084880736284) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885013) (lf 8486511185782886891584) (lf 16711885013) (lf 16711885013)) (node (lf 2105595) (lf 104465953628222) (lf 2105595) (lf 2105595))) (node (node (lf 981871590588432522) (lf 136347495333899) (lf 8781559997477323096102) (lf 981871590588432522)) (node (lf 141300197695665) (lf 864785690750451752) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859683) (lf 1103472077786349576) (lf 1859683) (lf 1859683)) (node (lf 3211543) (lf 8781316786604770230280) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597575) (lf 3195211) (lf 828743704692031500) (lf 1597575)) (node (lf 127005338427555) (lf 10469310492) (lf 127005338427555) (lf 127005338427555)) (node (lf 58829979607107) (lf 1116992771199516724) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407411962059) (lf 137998776188950) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 81000834017453136398098442) (lf 3449251) (lf 7010510426915794632724) (lf 81000834017453136398098442)) (node (lf 12819226791) (lf 15033172026) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 8634112154473037873206) (lf 14698586323) (lf 14698586323)) (node (lf 2007219) (lf 1103512761596231716) (lf 2007219) (lf 2007219))) (node (node (lf 10403094675) (lf 1053928081825431559) (lf 107764488110112) (lf 10403094675)) (node (lf 136902151184567) (lf 1116978477548339228) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558297154224209946) (lf 9150639012831959007304) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 7986864191) (lf 138001460543550) (lf 7986864191) (lf 7986864191))) (node (node (lf 8117414155484147122316) (lf 128649974464519) (lf 8560262124484747264048) (lf 8117414155484147122316)) (node (lf 13624713411) (lf 1053942375476805672) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076771388835266596) (lf 1103492968507588616) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244321) (lf 792708304429383688) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483200005) (lf 3178841) (lf 738667307118886924) (lf 2483200005)) (node (lf 57727112224777) (lf 426024) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634058123378647646346) (lf 981894675969933364) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7315497005) (lf 134700509741082) (lf 7315497005) (lf 7315497005))) (node (node (lf 647185) (lf 3441023) (lf 1044916484390305812) (lf 647185)) (node (lf 106114751783085) (lf 128656283091016) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510599237829) (lf 1117004865827602490) (lf 121510599237829) (lf 121510599237829)) (node (lf 958517) (lf 1130514568285077542) (lf 958517) (lf 958517))) (node (node (lf 85771907383428) (lf 112155286634507) (lf 1044925280483098660) (lf 85771907383428)) (node (lf 12953559197) (lf 8043645193033766928412) (lf 12953559197) (lf 12953559197)) (node (lf 14832853197) (lf 1008926170010091610) (lf 14832853197) (lf 14832853197)) (node (lf 3252619) (lf 134706147213382) (lf 3252619) (lf 3252619))) (node (node (lf 12819095703) (lf 1116998269764829248) (lf 882809985267433534) (lf 12819095703)) (node (lf 117111478853827) (lf 1116998268757737512) (lf 117111478853827) (lf 117111478853827)) (node (lf 135805726941351) (lf 1130493675819008012) (lf 135805726941351) (lf 135805726941351)) (node (lf 3260715) (lf 8781388844198808289288) (lf 3260715) (lf 3260715)))) (node (node (node (lf 188423) (lf 3490145) (lf 855785093665898508) (lf 188423)) (node (lf 24741897609229) (lf 116559775957036) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472097464460) (lf 1117015860944044084) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 131407411994831) (lf 134702925594656) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695883) (lf 1138740) (lf 1044917583901933590) (lf 1695883)) (node (lf 1387172460461703188) (lf 136354072559706) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 135254830153938) (lf 9150485886046581620800) (lf 135254830153938) (lf 135254830153938)) (node (lf 2039929) (lf 134702523875376) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 1035922481624170540) (lf 792724798580326438) (lf 1269787)) (node (lf 105565935550622) (lf 981870487385358364) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101321375) (lf 137998776573974) (lf 15101321375) (lf 15101321375)) (node (lf 3178765) (lf 7010393326728413020168) (lf 3178765) (lf 3178765))) (node (node (lf 2886000675) (lf 1035940073541779532) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106405347334) (lf 1053968763756265512) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 8121032805) (lf 137998641659924) (lf 8121032805) (lf 8121032805)) (node (lf 3522869) (lf 792708305905909768) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286739) (lf 3547567) (lf 1044909887320539144) (lf 286739)) (node (lf 11074289796) (lf 1053965467436007520) (lf 11074289796) (lf 11074289796)) (node (lf 128107668906181) (lf 8634058105779951190060) (lf 128107668906181) (lf 128107668906181)) (node (lf 61030211084331) (lf 137998775877654) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 221195) (lf 3375473) (lf 738671705568083988) (lf 221195)) (node (lf 3288719399) (lf 109963377180726) (lf 3288719399) (lf 3288719399)) (node (lf 6510190665) (lf 8486367065097252634678) (lf 6510190665) (lf 6510190665)) (node (lf 958515) (lf 138001058660388) (lf 958515) (lf 958515))) (node (node (lf 11879456909) (lf 15704342539) (lf 747687700647411744) (lf 11879456909)) (node (lf 105015642841255) (lf 774704901304713244) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709622493385) (lf 9150639008433912496192) (lf 123709622493385) (lf 123709622493385)) (node (lf 2105589) (lf 16443179078) (lf 2105589) (lf 2105589))) (node (node (lf 15944730714125) (lf 100064618643510) (lf 101166881308714) (lf 15944730714125)) (node (lf 1153027620231151792) (lf 1035922479140667432) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 106993846205060452603936802) (lf 134699301552136) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3326231) (lf 7231799291609604079624) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335443) (lf 3457357) (lf 7453151215494289850380) (lf 1335443)) (node (lf 1035923583015338118) (lf 10469457948) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385788735498) (lf 116553870164020) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1126029664987136202) (lf 1103509462121775126) (lf 1126029664987136202) (lf 1126029664987136202))) (node (node (lf 95118293049477) (lf 3187075) (lf 8191102047635353419796) (lf 95118293049477)) (node (lf 1450033) (lf 16643981370) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 1008911876090232890) (lf 1728707) (lf 1728707)) (node (lf 2023603) (lf 1103478676869480486) (lf 2023603) (lf 2023603))) (node (node (lf 12013723795) (lf 94567060045864) (lf 127555697704992) (lf 12013723795)) (node (lf 16644513974) (lf 819740900799725596) (lf 16644513974) (lf 16644513974)) (node (lf 122610379350171) (lf 1035940071327170636) (lf 122610379350171) (lf 122610379350171)) (node (lf 210014640652350) (lf 1103509464806129726) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 2214846487) (lf 136348770959418) (lf 972881985465417790) (lf 2214846487)) (node (lf 15235375299) (lf 119852807700520) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 1130525561388253192) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162407) (lf 972852292208558088) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 855760899175350284) (lf 10000343173)) (node (lf 10920940892388331913224) (lf 13422362664) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 5167996941) (lf 981896874993221684) (lf 5167996941) (lf 5167996941)) (node (lf 130307833036972) (lf 1130525562596212762) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 253959) (lf 1105931) (lf 82468069965846) (lf 253959)) (node (lf 97318457409680) (lf 126457528238156) (lf 97318457409680) (lf 97318457409680)) (node (lf 9003002018649834406084) (lf 1008926169741606970) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 991351) (lf 1103509463195516966) (lf 991351) (lf 991351))) (node (node (lf 954848892909928580) (lf 9328951336) (lf 7453277329477995986980) (lf 954848892909928580)) (node (lf 35738356244527) (lf 9150449837458353291292) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101304989) (lf 1117012562409193562) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 1103512764146368586) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293663) (lf 109960223293512) (lf 8781695121958818873412) (lf 53330676293663)) (node (lf 117111478853765) (lf 1117004865827602472) (lf 117111478853765) (lf 117111478853765)) (node (lf 1108016365787996326) (lf 1130500272888872972) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3457325) (lf 7010510420318724866056) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1237127) (lf 3375461) (lf 6051207677487115059220) (lf 1237127)) (node (lf 90673421184014633310388236) (lf 126455380754476) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 647243) (lf 1117021358502264884) (lf 647243) (lf 647243)) (node (lf 1076488969238724782) (lf 16442245152) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1433759) (lf 1138746) (lf 855768595756744730) (lf 1433759)) (node (lf 1499191) (lf 136354475212896) (lf 1499191) (lf 1499191)) (node (lf 135254830153878) (lf 8633995066380284166208) (lf 135254830153878) (lf 135254830153878)) (node (lf 1693419988130267224) (lf 1103489672657010736) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 50031738740763) (lf 105562444922932) (lf 882806693175001126) (lf 50031738740763)) (node (lf 1581121) (lf 1008892085149630492) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 138001460928574) (lf 1843297) (lf 1843297)) (node (lf 3326221) (lf 666607513789169672) (lf 3326221) (lf 3326221))) (node (node (lf 12013838499) (lf 1117004867103031372) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964805) (lf 864785690750517292) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500738601) (lf 1130494775867523092) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522871) (lf 855785093397463048) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 8781695088973470040072) (lf 1106053)) (node (lf 30239321546787) (lf 126453166162020) (lf 30239321546787) (lf 30239321546787)) (node (lf 127557845983428) (lf 8634112148975479734316) (lf 127557845983428) (lf 127557845983428)) (node (lf 61030076801067) (lf 1103478675795738646) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1269899) (lf 3482023) (lf 7231862348601457147924) (lf 1269899)) (node (lf 4228243499) (lf 12214632502) (lf 4228243499) (lf 4228243499)) (node (lf 6510157841) (lf 918834386253217846) (lf 6510157841) (lf 6510157841)) (node (lf 811091) (lf 1130511269615927332) (lf 811091) (lf 811091))) (node (node (lf 1543675923) (lf 85765799510027) (lf 972867685371379744) (lf 1543675923)) (node (lf 135802505322647) (lf 819740897712701468) (lf 135802505322647) (lf 135802505322647)) (node (lf 1117015867454554312) (lf 954873078876897352) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 2007277) (lf 134704671424600) (lf 2007277) (lf 2007277))) (node (node (lf 1279038238836817932) (lf 105557411708939) (lf 855785096081817648) (lf 1279038238836817932)) (node (lf 4765294659) (lf 3892740136) (lf 4765294659) (lf 4765294659)) (node (lf 15772442819) (lf 134702523547656) (lf 15772442819) (lf 15772442819)) (node (lf 3277083) (lf 8191029983444245594120) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1089541) (lf 3244369) (lf 8781316788803793485836) (lf 1089541)) (node (lf 26940786663461) (lf 116558702215196) (lf 26940786663461) (lf 26940786663461)) (node (lf 129206375243971) (lf 900825483422728244) (lf 129206375243971) (lf 129206375243971)) (node (lf 7315742821) (lf 1130493676758532122) (lf 7315742821) (lf 7315742821))) (node (node (lf 6346382602072256233604) (lf 3416479) (lf 7969786154746709934100) (lf 6346382602072256233604)) (node (lf 4362477615) (lf 123158187999296) (lf 4362477615) (lf 4362477615)) (node (lf 1744981) (lf 1116998268757737530) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 138001058676774) (lf 1859795) (lf 1859795))) (node (node (lf 7748434236364146507923) (lf 9328558120) (lf 6494001601647080685604) (lf 7748434236364146507923)) (node (lf 34638576115739) (lf 918820090991296540) (lf 34638576115739) (lf 34638576115739)) (node (lf 120410684874907) (lf 9150639015030982262860) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018049) (lf 1130525565414785092) (lf 17249018049) (lf 17249018049))) (node (node (lf 4228112411) (lf 981890277923356683) (lf 1044942878038360132) (lf 4228112411)) (node (lf 46734143692867) (lf 128649974464552) (lf 46734143692867) (lf 46734143692867)) (node (lf 108203214782563847118798886) (lf 1130534357481406472) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309863) (lf 6493992579054663139336) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3490139) (lf 828752500785184780) (lf 11074117765)) (node (lf 58827831861283) (lf 15033172008) (lf 58827831861283) (lf 58827831861283)) (node (lf 5167947789) (lf 1008922871206674484) (lf 5167947789) (lf 5167947789)) (node (lf 7449960527) (lf 134701314785312) (lf 7449960527) (lf 7449960527))) (node (node (lf 81605370723245044590002182) (lf 10469212171) (lf 828753600967917590) (lf 81605370723245044590002182)) (node (lf 3691421747) (lf 14227898452) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834291348) (lf 123152013983802) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 974903) (lf 16845832234) (lf 974903) (lf 974903))) (node (node (lf 1252017190627065862) (lf 94561892663307) (lf 101166076182564) (lf 1252017190627065862)) (node (lf 4228341807) (lf 8486421093999130017820) (lf 4228341807) (lf 4228341807)) (node (lf 1826911) (lf 1117015860944076896) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 1130534363252768862) (lf 3547567) (lf 3547567))) (node (node (lf 10625612834976808796176) (lf 1053952273028038728) (lf 1071984262045827142) (lf 10625612834976808796176)) (node (lf 918844288368394372) (lf 1053958868151468072) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66527500755045) (lf 1130507969470382092) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211569) (lf 8191102041038283653128) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740061023700435124228) (lf 3506533) (lf 7010456383720266088468) (lf 9740061023700435124228)) (node (lf 130304007577765) (lf 12885426228) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302214727) (lf 981884780365168694) (lf 5302214727) (lf 5302214727)) (node (lf 909421) (lf 134704670638112) (lf 909421) (lf 909421))) (node (node (lf 1187857) (lf 13691314252) (lf 6493992588950267789338) (lf 1187857)) (node (lf 65425170161703) (lf 128658296356966) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769429) (lf 954868680830386240) (lf 66526963769429) (lf 66526963769429)) (node (lf 136904835801273) (lf 1103492971191943216) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85232590957989897477251082) (lf 116553870114827) (lf 999900283486847014) (lf 85232590957989897477251082)) (node (lf 1441187619047604256) (lf 1035913683048103964) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6510288929) (lf 666607519493423112) (lf 6510288929) (lf 6510288929)) (node (lf 3260687) (lf 6493920521460625080328) (lf 3260687) (lf 3260687))) (node (node (lf 1017911383462019235) (lf 1117009263874179083) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4899528713) (lf 819749696892747820) (lf 4899528713) (lf 4899528713)) (node (lf 7047028777) (lf 134702523645972) (lf 7047028777) (lf 7047028777)) (node (lf 3473723) (lf 1044936277747367944) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 286725) (lf 3309887) (lf 882780298453483528) (lf 286725)) (node (lf 55528357437477) (lf 1053962168901124186) (lf 55528357437477) (lf 55528357437477)) (node (lf 7047028805) (lf 1053936877918699564) (lf 7047028805) (lf 7047028805)) (node (lf 15638249672) (lf 909808496441638932) (lf 15638249672) (lf 15638249672))) (node (node (lf 900799099506311300) (lf 3359083) (lf 101165002129428) (lf 900799099506311300)) (node (lf 1062952877965025444) (lf 15033172020) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 7449862223) (lf 1116992771199549494) (lf 7449862223) (lf 7449862223)) (node (lf 7315726385) (lf 138004682096672) (lf 7315726385) (lf 7315726385))) (node (node (lf 2214731785) (lf 15033491552) (lf 84667093303322) (lf 2214731785)) (node (lf 105015777091763) (lf 864776894657396764) (lf 105015777091763) (lf 105015777091763)) (node (lf 1549304248956297288) (lf 8634058116775067467840) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 2056427) (lf 1130531061630828592) (lf 2056427) (lf 2056427))) (node (node (lf 8043492070650799079562) (lf 9328951348) (lf 972868784883286054) (lf 8043492070650799079562)) (node (lf 141300197744825) (lf 9150638988642703196188) (lf 141300197744825) (lf 141300197744825)) (node (lf 140752589668572) (lf 1130488177992351752) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227925) (lf 7969660047360073564168) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1138823) (lf 3293511) (lf 6124985642184786214924) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 1053968765970890854) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 981884780365135924) (lf 1663051) (lf 1663051)) (node (lf 13355938164705535279146) (lf 1130507970141470742) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 80999653353768227677749252) (lf 3375481) (lf 747678904822841364) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 13690830906) (lf 11879702695) (lf 11879702695)) (node (lf 6107586627) (lf 1008906378800791606) (lf 6107586627) (lf 6107586627)) (node (lf 2056437) (lf 1103503965503078436) (lf 2056437) (lf 2056437))) (node (node (lf 3422773267) (lf 981870490002604060) (lf 1044926379994693664) (lf 3422773267)) (node (lf 9076626847213796245654) (lf 981870486713958428) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 50033349713947) (lf 1117002666804543560) (lf 50033349713947) (lf 50033349713947)) (node (lf 1810621) (lf 1103489673596534846) (lf 1810621) (lf 1810621))) (node (node (lf 990878240020267148) (lf 6711361547) (lf 8560145030894435418160) (lf 990878240020267148)) (node (lf 6644359235) (lf 126450682724392) (lf 6644359235) (lf 6644359235)) (node (lf 59930162274341) (lf 1130511267736879112) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522845) (lf 693629114103578632) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3424597) (lf 7010456379322219577356) (lf 1409392645)) (node (lf 57727112241161) (lf 128653330300956) (lf 57727112241161) (lf 57727112241161)) (node (lf 8043708269824413548682) (lf 1035933474257109044) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 892973) (lf 138001058578458) (lf 892973) (lf 892973))) (node (node (lf 139275) (lf 3359103) (lf 1044936278552674324) (lf 139275)) (node (lf 3288670225) (lf 116561655005256) (lf 3288670225) (lf 3288670225)) (node (lf 12544308434414017740820) (lf 981896874993221690) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 991349) (lf 134701315047462) (lf 991349) (lf 991349))) (node (node (lf 10182981046450943836164) (lf 105562444922920) (lf 8781397866791225835556) (lf 10182981046450943836164)) (node (lf 1414164371814563866) (lf 1053928081825677340) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9224371956382669815962) (lf 1053958868151599188) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195139) (lf 138003608223814) (lf 3195139) (lf 3195139))) (node (node (lf 10671579287) (lf 1035933476472012864) (lf 1044953873154637912) (lf 10671579287)) (node (lf 97926090784102505085681668) (lf 105559827677224) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777063) (lf 1130488178260787212) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162411) (lf 7969732104954111623176) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 999876089398771724) (lf 7231862348606289805445)) (node (lf 1417261) (lf 11543150636) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 123152013983796) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960551) (lf 12348989472) (lf 7449960551) (lf 7449960551))) (node (node (lf 1695889) (lf 11543085067) (lf 1044936278686892054) (lf 1695889)) (node (lf 12282388627) (lf 14630551642) (lf 12282388627) (lf 12282388627)) (node (lf 16577667223) (lf 136347495727162) (lf 16577667223) (lf 16577667223)) (node (lf 2023655) (lf 138003608223786) (lf 2023655) (lf 2023655))) (node (node (lf 12282159251) (lf 1008900880973791243) (lf 8781695104366632828964) (lf 12282159251)) (node (lf 106115691372719) (lf 8486457122796149047324) (lf 106115691372719) (lf 106115691372719)) (node (lf 12913153249393756454942) (lf 9150639029324633423974) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260681) (lf 5682227753418909384712) (lf 3260681) (lf 3260681))) (node (node (lf 2617548835) (lf 1008918473160097803) (lf 2617548835) (lf 2617548835)) (node (lf 12027628456416746422278) (lf 126450683117608) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7047274537) (lf 1130534357749841932) (lf 7047274537) (lf 7047274537)) (node (lf 3424565) (lf 74771488653320) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155659) (lf 3440961) (lf 909801896486158344) (lf 155659)) (node (lf 94569074278532) (lf 123152013983755) (lf 94569074278532) (lf 94569074278532)) (node (lf 5973286921) (lf 9150449846254446313516) (lf 5973286921) (lf 5973286921)) (node (lf 1925227) (lf 1130534358286712852) (lf 1925227) (lf 1925227))) (node (node (lf 109960827576452) (lf 3506539) (lf 972858889278324756) (lf 109960827576452)) (node (lf 8707709976289488437388) (lf 16643981364) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130856783569098) (lf 8043645207327418089526) (lf 130856783569098) (lf 130856783569098)) (node (lf 974965) (lf 1103478676735262756) (lf 974965) (lf 974965))) (node (node (lf 270353) (lf 1138788) (lf 8191210137324945391642) (lf 270353)) (node (lf 105015777091735) (lf 85768618180636) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272265) (lf 9150593972437638709312) (lf 15101272265) (lf 15101272265)) (node (lf 2056429) (lf 134702926594110) (lf 2056429) (lf 2056429))) (node (node (lf 1286173) (lf 864791193073483830) (lf 8560262118987189125158) (lf 1286173)) (node (lf 869299194305118384) (lf 981879282806915112) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6913040483) (lf 1130493675550572552) (lf 6913040483) (lf 6913040483)) (node (lf 3227927) (lf 5682272789415183171592) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204363) (lf 3244363) (lf 7010429357724455305228) (lf 1204363)) (node (lf 127005875298467) (lf 94568469331996) (lf 127005875298467) (lf 127005875298467)) (node (lf 99739700883462732043010058) (lf 105557411708980) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9224444023324234498250) (lf 909809595953266710) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 95118293082253) (lf 3473785) (lf 7231871355800711905300) (lf 95118293082253)) (node (lf 16040452263) (lf 819258) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 918839882200645690) (lf 14295916739) (lf 14295916739)) (node (lf 2056439) (lf 1130534359360454692) (lf 2056439) (lf 2056439))) (node (node (lf 12013707411) (lf 1053928081825431563) (lf 12348604448) (lf 12013707411)) (node (lf 12886417590) (lf 819740897981153308) (lf 12886417590) (lf 12886417590)) (node (lf 1558295504352788506) (lf 954875277900152908) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 7986733119) (lf 1130514569895690302) (lf 7986733119) (lf 7986733119))) (node (node (lf 990895282651824268) (lf 128649974464523) (lf 8781695110963702595632) (lf 990895282651824268)) (node (lf 14161584323) (lf 105557411708968) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304034852) (lf 1130514566271811592) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3277089) (lf 101164196823048) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630683653) (lf 3227993) (lf 747674506507845644) (lf 4630683653)) (node (lf 57727649128457) (lf 12214255656) (lf 57727649128457) (lf 57727649128457)) (node (lf 8634058124478159274122) (lf 1008916274136809524) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726093) (lf 137999044624410) (lf 15906726093) (lf 15906726093))) (node (node (lf 90119) (lf 3473791) (lf 8191327227616722354196) (lf 90119)) (node (lf 106114751766673) (lf 136352864600136) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510599237781) (lf 1008922871206674490) (lf 121510599237781) (lf 121510599237781)) (node (lf 2040053) (lf 1103500667102363686) (lf 2040053) (lf 2040053))) (node (node (lf 954848892909928580) (lf 119852807553035) (lf 828759099465662500) (lf 954848892909928580)) (node (lf 12684992669) (lf 8265006121918684200988) (lf 12684992669) (lf 12684992669)) (node (lf 14832853149) (lf 8486511200076538052698) (lf 14832853149) (lf 14832853149)) (node (lf 3260675) (lf 138004682096710) (lf 3260675) (lf 3260675))) (node (node (lf 14966579351) (lf 918844284206678088) (lf 972885277557702724) (lf 14966579351)) (node (lf 117111747289283) (lf 109957874253864) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365787996386) (lf 1130494775330652172) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3309867) (lf 747672307753074696) (lf 3309867) (lf 3309867)))) (node (node (node (lf 319495) (lf 3514795) (lf 972878683977744396) (lf 319495)) (node (lf 59926403964965) (lf 119858310889516) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854107422429315212) (lf 126450683117620) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407411994799) (lf 138001460477984) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1302663) (lf 12214919222) (lf 738675003700281370) (lf 1302663)) (node (lf 11363716796102272647188) (lf 15033204832) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122060287918230) (lf 8265060184905422045248) (lf 122060287918230) (lf 122060287918230)) (node (lf 13872496543863466164312) (lf 138001058758704) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 32437539397651) (lf 1053936877918584843) (lf 7969786164642314584102) (lf 32437539397651)) (node (lf 105565935485086) (lf 8486484144393913319452) (lf 105565935485086) (lf 105565935485086)) (node (lf 14967070927) (lf 137999045009434) (lf 14967070927) (lf 14967070927)) (node (lf 3195149) (lf 630578719320277000) (lf 3195149) (lf 3195149))) (node (node (lf 3422904355) (lf 1035940073810214988) (lf 3422904355) (lf 3422904355)) (node (lf 12027736546106338197510) (lf 1117019159478976552) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047258185) (lf 1103472078591655956) (lf 7047258185) (lf 7047258185)) (node (lf 3359031) (lf 7969786148149640167432) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548883) (lf 3178821) (lf 1071931485487415304) (lf 548883)) (node (lf 94569074278532) (lf 1117015861950873696) (lf 94569074278532) (lf 94569074278532)) (node (lf 119310502109321) (lf 1008900881242652716) (lf 119310502109321) (lf 119310502109321)) (node (lf 59930565173291) (lf 1130493676490096662) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 352267) (lf 3408241) (lf 6493992585651732906004) (lf 352267)) (node (lf 4228259887) (lf 112162400469046) (lf 4228259887) (lf 4228259887)) (node (lf 630857) (lf 8633941017687197483062) (lf 630857) (lf 630857)) (node (lf 974947) (lf 1103486373316771876) (lf 974947) (lf 974947))) (node (node (lf 11879456905) (lf 16644104312) (lf 792723697592205344) (lf 11879456905)) (node (lf 105015642841239) (lf 7084324429206577840156) (lf 105015642841239) (lf 105015642841239)) (node (lf 136904298930389) (lf 918844281857867848) (lf 136904298930389) (lf 136904298930389)) (node (lf 2105581) (lf 16845832262) (lf 2105581) (lf 2105581))) (node (node (lf 18143888187405) (lf 1035927978913873974) (lf 1044931877552914474) (lf 18143888187405)) (node (lf 1153027620231119024) (lf 1053936877918584872) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15772475619) (lf 137997836435464) (lf 15772475619) (lf 15772475619)) (node (lf 3162395) (lf 675614715594063880) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597587) (lf 3490125) (lf 7969660049559096819724) (lf 1597587)) (node (lf 1035927981061849222) (lf 105563585773596) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113813212455107) (lf 123151745237044) (lf 113813212455107) (lf 113813212455107)) (node (lf 1126030764498763978) (lf 1103512760656707606) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 112710479093893) (lf 3219847) (lf 792714901499232276) (lf 112710479093893)) (node (lf 35737416622125) (lf 109964048269376) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728659) (lf 105559827677242) (lf 1728659) (lf 1728659)) (node (lf 2056419) (lf 1130500274633703462) (lf 2056419) (lf 2056419))) (node (node (lf 14161207443) (lf 94560953106443) (lf 107756837699616) (lf 14161207443)) (node (lf 136352328261814) (lf 8486322014807327686684) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245066955) (lf 1053954470105088076) (lf 122610245066955) (lf 122610245066955)) (node (lf 210014640521278) (lf 1130534361105285182) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 4228128799) (lf 900825487650652224) (lf 1044939579503476798) (lf 4228128799)) (node (lf 1017928978064244931) (lf 123151745237032) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 57731273252903) (lf 1103509461182251016) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211559) (lf 1044909887320227848) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074084997) (lf 3391835) (lf 882782497342226444) (lf 11074084997)) (node (lf 58827026571307) (lf 13690830888) (lf 58827026571307) (lf 58827026571307)) (node (lf 42336231399437) (lf 1008918473160097844) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 1130531060154433562) (lf 1957999) (lf 1957999))) (node (node (lf 385055) (lf 123154362793995) (lf 6493992586751244533782) (lf 385055)) (node (lf 105564995960976) (lf 136353133035596) (lf 105564995960976) (lf 105564995960976)) (node (lf 9003002018649834406036) (lf 119853479051322) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147495) (lf 1130534359494672422) (lf 8121147495) (lf 8121147495))) (node (node (lf 116558702747780) (lf 126453166161960) (lf 8560081973902582349860) (lf 116558702747780)) (node (lf 4362592315) (lf 9150485866255372320796) (lf 4362592315) (lf 4362592315)) (node (lf 14832804045) (lf 8634112174264247173210) (lf 14832804045) (lf 14832804045)) (node (lf 3416479) (lf 1130534361910591562) (lf 3416479) (lf 3416479))) (node (node (lf 35736342732817) (lf 109957874253835) (lf 1044946171204288582) (lf 35736342732817)) (node (lf 117111747289221) (lf 981901273039798312) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365720846502) (lf 134702523580428) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3506477) (lf 747672309632122888) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1368199) (lf 3391845) (lf 6051225691885624573972) (lf 1368199)) (node (lf 11068532859376786292748) (lf 136350985551916) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 647239) (lf 864791188308705334) (lf 647239) (lf 647239)) (node (lf 131407344681134) (lf 16844898336) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1695903) (lf 12885426183) (lf 882790193923620890) (lf 1695903)) (node (lf 34638307680295) (lf 15435874404) (lf 34638307680295) (lf 34638307680295)) (node (lf 135254830104726) (lf 9150503900445091135552) (lf 135254830104726) (lf 135254830104726)) (node (lf 136905775456441) (lf 1130511270421233712) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 50031738707987) (lf 109960223064116) (lf 101166210400294) (lf 50031738707987)) (node (lf 35738356162593) (lf 8486511165991677591580) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510338137) (lf 16845283398) (lf 6510338137) (lf 6510338137)) (node (lf 3162383) (lf 6051198663690790535176) (lf 3162383) (lf 3162383))) (node (node (lf 15235063971) (lf 1008922871206674443) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 1008900880973856812) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731139051561) (lf 137998641741844) (lf 57731139051561) (lf 57731139051561)) (node (lf 3359035) (lf 882806691161735176) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 5534689831825006821388) (lf 1138821)) (node (lf 30239724216359) (lf 128649974808587) (lf 30239724216359) (lf 30239724216359)) (node (lf 118760746287240) (lf 9150638997438796218412) (lf 118760746287240) (lf 118760746287240)) (node (lf 61030076604459) (lf 1130500273559961622) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1663115) (lf 3359091) (lf 738671707447132180) (lf 1663115)) (node (lf 7449468971) (lf 126456051843126) (lf 7449468971) (lf 7449468971)) (node (lf 12396644405983100600336) (lf 8265096208204882935862) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 811059) (lf 134701180829732) (lf 811059) (lf 811059))) (node (node (lf 1812111379) (lf 864776894657298443) (lf 1044925280483049504) (lf 1812111379)) (node (lf 135801968320663) (lf 85765799706652) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 9150566955237920948296) (lf 1794139) (lf 1794139)) (node (lf 2007261) (lf 134705074077790) (lf 2007261) (lf 2007261))) (node (node (lf 1279039888305586188) (lf 112155286781963) (lf 972878686393663536) (lf 1279039888305586188)) (node (lf 5033730115) (lf 105557411659816) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 138001058430984) (lf 15772442787) (lf 15772442787)) (node (lf 3375389) (lf 8559964864919107715080) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3260753) (lf 6051225687487578062860) (lf 872488965)) (node (lf 22542605918217) (lf 119857237147676) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314784459) (lf 918839882200645684) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315742797) (lf 1130494776270176282) (lf 7315742797) (lf 7315742797))) (node (node (lf 7526974222789667537028) (lf 3441021) (lf 855785094202769428) (lf 7526974222789667537028)) (node (lf 35737416605737) (lf 12885721152) (lf 35737416605737) (lf 35737416605737)) (node (lf 48933972369429) (lf 981894675969933370) (lf 48933972369429) (lf 48933972369429)) (node (lf 1859763) (lf 1103486373450989606) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 100064618266664) (lf 828753601907441700) (lf 1220629)) (node (lf 34638576050203) (lf 954848888547131420) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029675210) (lf 981901273710936148) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17248821441) (lf 1103512763743715396) (lf 17248821441) (lf 17248821441))) (node (node (lf 6375596059) (lf 1008911876090232843) (lf 118759604551750) (lf 6375596059)) (node (lf 46734412161093) (lf 900825483422728232) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214755541699262988326) (lf 666609718516678668) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3326247) (lf 828752500516749320) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221601413) (lf 3539291) (lf 8560027917512914272268) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 819240) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928551661581) (lf 116554944118836) (lf 59928551661581) (lf 59928551661581)) (node (lf 909415) (lf 137999849668640) (lf 909415) (lf 909415))) (node (node (lf 1187979) (lf 10470121500) (lf 747680006213517334) (lf 1187979)) (node (lf 3959857203) (lf 126458065109076) (lf 3959857203) (lf 3959857203)) (node (lf 14967054547) (lf 1035951066443415610) (lf 14967054547) (lf 14967054547)) (node (lf 7986798647) (lf 138001460477994) (lf 7986798647) (lf 7986798647))) (node (node (lf 1252030385236402182) (lf 864785690750451723) (lf 972878685588357156) (lf 1252030385236402182)) (node (lf 4228341791) (lf 9150503880653881835548) (lf 4228341791) (lf 4228341791)) (node (lf 6510338139) (lf 8634112177562782056544) (lf 6510338139) (lf 6510338139)) (node (lf 3383707) (lf 1103512766159634536) (lf 3383707) (lf 3383707))) (node (node (lf 10625756950164884652048) (lf 1117002667811340360) (lf 8781695125257353756746) (lf 10625756950164884652048)) (node (lf 954873085387358340) (lf 1053962166686400552) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 57731273498697) (lf 137998105100300) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244337) (lf 8560036922513145774088) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740205138888510980100) (lf 3539301) (lf 7231817312605183361044) (lf 9740205138888510980100)) (node (lf 130304007577741) (lf 13422362676) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989323) (lf 1008906378532044854) (lf 6375989323) (lf 6375989323)) (node (lf 7449976881) (lf 134705073340448) (lf 7449976881) (lf 7449976881))) (node (node (lf 1140957193) (lf 14228185172) (lf 738675005982015514) (lf 1140957193)) (node (lf 65424633159703) (lf 136354877866086) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426865737) (lf 9150539929242110165056) (lf 66526426865737) (lf 66526426865737)) (node (lf 9445854497302812360920) (lf 1130514568956166192) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 85232590957989897410068490) (lf 119852807651339) (lf 1044936279760633894) (lf 85232590957989897410068490)) (node (lf 175926222913568) (lf 1053928081826021404) (lf 175926222913568) (lf 175926222913568)) (node (lf 1585320401457315872) (lf 1103463281693196296) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293455) (lf 828743704423596040) (lf 3293455) (lf 3293455))) (node (node (lf 1351717) (lf 1117009265149542484) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 9150404810258172526636) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500509225) (lf 138001058529300) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506491) (lf 855758700689211400) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p38913 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e343a287490f521e640ef855f02f54bf612e92f905524bf2976c25d25f20aa497692fda57e0dba976cde704ba3a1c01a92d51cb2064c77587130e1e0a340f98ed7053601bc01c8101255a024c384870701ee07440e6844f1eba38e47ab92990246149497652fb916e1e6297cc7130e1e0a2a97bc25d0e261c3c07180e506de0b3c145825d01c603941b782cf1e160dd494a80e701be099c389870d0e121c1c059811308963a1c1cc8dbd1eae4ab4186806b01323b5c14a8243253d4bd645a881ea5e711dc03881bf25e303743bd92ef8e9a208c1f352ed82f60374418c7990ea322dc3bc400d82f61e643ce87490ea21de441880dd001a10ba12ec25d1e494bae3ce889310614ba63d481dea5c3048c03692e0a5131c4c3869288a5cf0dbc07d837508e6077406e92d3a5421ea2968c709253b02740c45297a53a064c04d8de687cb1aec357807500ee0c9c94b425d9dd60974013802900e6038407780f124fa36f41b78e59070a3a1c94e83e51e150976969825d1e160e141b780e305a10976775825d04d23abc1358de700ba026c14992d30e123a1c95692dd1b7a0f940c780bd01c64a540c482f5061e0c3472c8e391dae048c0f692d087cb01ac08692ad0526025c1f281d1039a07247ae8e391cb24a64972c12325c70374970c77b25bf1d343c7815c87cb0a4c04b837306de0c341ba8ed703da0f9296ec05d25b7044c04252d5839249f2969c25d1dd6025c07280eb05220ab41548ed71e1607b4134826b1d5e379c02e80bd031e4b541b583751d0e0f9496952d9825605aa1f2c243021a4ab403781dd0f521eb43a2874d0eee1ed43b280dd044a020c1f28f4ea5ab0394775825d05523c2c1348eaf04d6379c1568ed703da0a4407a82f5061e4b5471c52d780de088c3da87450ec2042495692d1000a01f296ac05d041e00d493e8e590376048c96892d3810a36f2968c06f0486056c11192cf8f22224c3dd52cd82b601f4965c78b258f22d43b052c58f561e1645b878484bb4b1c79283851e160db412e82111d5e08f476b92c525930c341b952c786da0dbc962c25d055a0aa476b8f0b047a084475752c39192227a95fc3851e49488604f9220a56b1d4c3de436d8d721abc0e881cd09ed097635c86af06da097449ac1d109ed09763838b9717163bac12d825d14e618f42c88933126a24dc3848b8f25620d4495a836b06de0bd407282ad05523b5c78582230f721d343bd92bf01ba040c0848de71b7a4b060298084a57f4a6421592bd8e72188c95dc8cb257322f444452b59e4a0dd43838b9717163bac12d8933126e4ac41c2929f1e150db65c58939126a1c245c787130e221c340e692a51cb205cc58181ab035204ac1b692b507324ade187816aa56b0aa408a82d4a5671ef406e87530efd0db61b6836aa54b1c2495252b1a55a3a1a108c21100460862957c417251d4ab60d88709036606d472c8e392557027495240d581ae0354954c1ed04454a9e1b68e38a54b04cc0c652a3859603743ed92a1916a1dda94fc11105961f6c3a2877701ba11dc7a7529d831e06440c98e0f1bce4a6e02d80bca533120c7a7529781de03c41b9529581c603941b9529380ee0ab4948c1f304654a3e039808aa51b13440a9528b919e226e346875b8eb6226a944c0e5022e4a1e1cc836ea50b47ac37752838072083a940c8c70ebe22e645c870aa4ff045c16a527d8e1249ee04e818ca3df1b548f7436d861e3c921b5c36d01ea0daa3fac6d107a2155c26a475d8eba1fd293cc3450fee1fe43af87570fc6229c3f882eb0de209041805263a4c61fda93bc6d10a1a1c0a93ac1f903f61b0a928c34d24a149ce36785190c021bfa938c173033149be36a8736a4db22a4935c8bd0fc949a637286cf0e7a0cb43815267a44600ea932c6dd0e6d1fbe1bd830310161f9e46487ee8eb31f9c1bd8759101d498e46487e2a4c30bb4912c70b244a1f9a92fc6c70de5211e4568846a4bb0184109525b8dfa162a92cc85d10de1ffa42ac8c910a9495e3ac87f306051e863d09255915a1f9a929c035006e1682928c55b016206aa254c34d0e510e8638588b9117e1d7c3ac8855110221e429485a90b561a641d080510b7a079c25184a9078e006c40b88b50e85493e327854d087e11aa926c6dd06b20c02925c0732493045c042524780e6106c0455245825e0532921c12b0299490666585ed199948fe20683fb202148f60a68035042948ee39d860ca4731ed445a87daa46f038c0738572a46b1b8c382523386961ca2206c40d07f24052918c825245f224c3c8522d81da03cc01d522b8c8648a636485af244f1c2c43c9225915a22fa911c1f503ee1b0a910c489089d487e37186fea43b123407d521b8aa611b290cc0730109218645a8860a42f154c238521580e6045c044521380e6484620c8088a41f127c40f88b510714836155867889eb13d435984eea4171c34388858aa41336bc2928db4a40f1c2c1bc88bb117a2032902c6530d721aac901c55b069e1ca2900c52923ff1c2c42a91fd919222e28fdc6c70de216ac8fcc8a910ef22f443b51f78e161f5444e88c0a3eb1ae435586530aa61ca28f9c5630a62120439951f1885214ba8f7c6f123db1cd48f5c8a723d3232446351e78276061a8f2c6c70db21bca258c4af096200ea8f1c2e106a60d0a377c6c70ddd478624b849b1a65) (ReplayFast.packedGroup 6 0x1c1c01b812b089e37d40d48ecd0322187c4968b7101ba14943bb8ed30e8a15cc3d4857503c14d86006937526d238649b081b51cbd4dd604b8eb2a6d303f40848d9300e64da29b0c00d1c3201b412e936d053203743bd874d0f1e4d829b9c2f526d54d869b0937180da05729b7c61f1d994db62428ec8a6d701b498a53698212040c6c992c11b9d4d8608d812326c14d9e08880dca6cb0bac9318344a6c723243fb5361a5aa38fa9afc0f706e54d7608681091b154d6e0da81bb1c754d66020807ca6af3b342dc8f428edf22dc3b7535585ea4aa29a9ce3f0b72393a8fec6a30e1647f444f5351a5021cda9a7c6c7250249ba3afc75f118e1cda9a6d1e910e94b0e2d586a3258621d29a5c05d01794d2604b806f03da4c9413093478f6e4d1645b87c8a6334c643dc534380de4c929a0c1b303260374054933f8eee22d43b6533d8136014c05e533b8e0e196c674533980ea021c99bc7130e22014c02a81aca5cb12042428f428eab20a406e87550f011d4e3da87bd0e8a1d4c3b0882725c94cd63a693338ef60372998c0dd0eee1dec3a2874d0ec2208c972d2e501014cbe1ce932d81ba0fa43bd932b914a208a994c7bd10ce209a993c06f00e23b22992c1ed04494c8e2dc92f6a6431c4c38686bb0d5e0c9c1cc836aa5ef0e8c1f752a58b720fa294ac4851df5305630f83a30a4a10d23a4c09d25490036006825d0e92305476e4e9d8236048c96a8e42982b09740068749055a1c4c3868097182a0e641b5836f05ea0c6c0d881d103923a72777c12326293a4603e800502b51f7645b87dc982b097400687491ddd2eb602a80848e934be415680770e261c443848707061a0dac94a837304660dd407480f7036207440e48023007207940f981ab089e2eb43a48e651c8a37547488edb1e063bfc0c9852504da2c623a4c06d264230543a4826904d6373260ac06d1d46305497b53218e261c440d587091ba23a347218e611dca3b9c13881930a4a2c625d6c1cd01d22eb470d531ba636037298fc8a50f1d4c76383865b17953a7614c8e231cd6391c0368123021a056c74e931b8f1e4c66452877aa62f48bc0ad400da606003298ac0dd0ef64c4e3a6878f02c11f863a987e0a6234c3c72a81c31c214c3e0dd81bf1c654b9600483e8a53f025404b8e42801b0ab4389870d001a0dbc1b9830d07311d5e45a878a801b0034156807704ba038c0d881d1039a07243ab8097053e4b949878233061a4b0494f52e59d22385c71e8e5b1d52043424392e4a61f09740068757053e025c0e681d10362038c9438e651c3e3c0c243930b1b36014c98652e580da4b92986c07701094c2e0368043020e4c1603e92eb81ba4a869508760a50f1a1412e4e9d9c463c84036848701b925961568077061a08ca3abc2ad00ee08cc1868edc801b1c4c387809b050e09743848707004600d401c92d50eae4a1c07180f70362074406080bd089e11440c7800d039a2592006c03525aa079401187130e1e0a1c03b8097053e3a74036800d182a39147818eff0246121c292861f08664bac0bd52fd91261e7260ac24904d21d240428dae8e930a7c04b87090e0e120430f8c1504c21f243a4877901ba043471d85251d0100367488e3d1cb63aa47518123021a0032943c2ad00ee0dcc1869287010a3a5494fceef0492367a74ec7130e1e0ab41438bad06e60c3418d8e22975b00d496a80390e121c1c07b81d1039a113c70f8e171c2238c471982690c3e149460a4965a53e386a3abc7130e1e0a1c12e8757061a08bc4b28e9d175a3b72943c7130e1a038c9434e9d8e0e197c5f64bbb9d3a363c1fb8ea0975b09643338bba92cb1c1c5cb866717291d5e01a92d50072008c389870f055a026c143821b0e121c1c1a8836b252a0dcc1ba80c1017a03dc0d881d1039a11440c7844f0eae387c70d8e151c66385c7088e310532025c08684870a4a09a44b292a28eaf1c4c38782870e0e01b494f92f70c3e1d5c5d652f7853e025c77f8ea31cf63d44134810d090e4a8a3abc7090e0e187c5cb8bbd17be0b8436e83010fe21d5c3fc83450a4a3aa41348f02a53f398476d8e431dce3b940868299012a048c006c4870a4a003212ec7130e1e097494f82871d5e4ac479252ed8b620fba95fc37503b94ac61c2830d06d53abe94f8eaf25da4bdc76b92b1047e4c12958d2b1257d48e691c82caa57f4a7c7578ed703ce01bc976809b25ee4bf478582a91dd6025c14d930b257e0dcc1b782f5070a088c3dc88a507ca1dec07d847301b94afe775829b012e01bc0e88f5d253203743bd874d0f724aa417a92bea6174bb474392f7020e4c166de805324314afe95f836aa5fb4a7c12e87130e1e0ad414352ad852a01bc06e92a30ef60dd43a6836b0f720bd411152a786ea0bd41b5529fa60a3a1c976825d04f63c2c9858dbd1dd63b5c03792fd0526025c13392ad254e0dac1ba929ea58f4b1c3da530ba5da017497b9218a5fb4bb412e827b1e16017497b93051dae090c97e53098376056a983c2ad064d4c16976930380ba4c060f98214a5af1d143c5815ca54f4bb412e827b1e16090c77581ed05260bd496b92a6a5ff22d43da52fda43236f2976d2ed01d24bf2976cde704ba4be474381010552024c77592ed25fa03bc0e881cd03923d7471c8e590326048c0369299255a4b8406e829b1dae08cc17a815b0f16)) (q (ReplayFast.packedGroup 6 0x16129cfc0610429146607182d685e3318c9d887130e1a0bc472285191b0e090c7238e3f061a39241ca8ae08a330bc472285191bd601cc02a808501ca4e7c3428e58a603018498042f18a3237ac17893af80e64eba178cd8727da4eb49f685191ade318c9d886bb0d5e1c1c1788325065a2acc5808a8d05be0bb43f6881511664f8a178d3ed27e20a9c3838ab30a3235bc63193b10d761abc1918e3f065a08fc1238b01151a4f0416f926d05e14fc628c8deb02564ec4389871127e238fc11f8e3d00c205340d593f3822a4f7a9f8cc630622391a9f7c84110121dd29f6d3ed05520dbc0e681d11caa391c9e18338a7db3924570c70715c14fae71e93e9822a09ec16853e7854e0b5a9f0c8930f9a09829a5c09b022a09ec9a55385a77a203a28cd3e10a324e149f2c70715662b041ab92388a334e149d8870727c2391c19c85191b0e092411f8e451c7e4ac47248ae195660d5c5604519827e1c4435387070d7201cc9f28ae109ae136c28c805901154f9603987130e2206b499b92daa7c31c1c54653858e0e2a349c28d870e0e2acc9f28e3d24720d449f053e5a7621c1c1048af8a7c31c4c38693e124960e529c2cc631c8e0cb409f8d6f27621c1c5598915151a2c049c288bd11524f8e2fd93c0a70b0b7c0358d6f18c60bd49d887e50ff20bac1a283490402081411f835d06be098471f87cb06222294708878f27094f8609f87130e221a9c38386b900ca017426d81ad151a2b865708141148d4f7e13d82d4a7bb0a9c11953db8de24f6638588a9117a22ea9ebc1dd25be1eb29eac7e90f8722743e152a181ba4a8403f53d38042014c9e4c1af0315318e9e48c630e0e0d6c55053d181c603bc5d653cf8e221c342c353cd8cee38e29e5c2a72521318e63193c98e0e2aca9e3c38506d5318e3838c6315414f0636a86f0a4f300d401082149aa74b7c3e54c75813a1c240c681890e261c4401a8021025a083c13d81ae98d71d1475b4857917a215a631c6dd05c24ec4383927918c61b341a287f70ff6200446488ad102a1f8c3f988d305d60c0c10481591aca49942ae87090d5e1c1c35c8d530abe4f046ad4c63a4f21c1c63a8c6327921fc2631c2e10dba0c0c0ac8c6324ca4f244654c638e121c1c63186af0d7215742af93c118d549e636e93b10d8e49e49e386f111524f2645e87f924114f1e38385f518e149e636382e124f14f1636c86f1060209141bc53c38aba1c2435787070d722bac2af8af32783144427853bf858a0de29dec8ad11554eee3bf80dca77339243a48e26a76f1d247234845917a21129dac6cd27670b7c17653b18e0e298a9d7c11717594eae2278f2e992f0dd43838c972755303638393ae980f1c1c603835718194ebe64b8cbaa75b0e147234c9786b61c1c1ab8c96a7570d6464253a9a64a4e9e2d88670a74b0b7c17553a39e5e120479b53a183920dca9cec5dd23f51d260e38748a51302743849288a55b0274384803f008237747009289825a06840c5520985c20d6c1a248c79192231c9374b8f9c86187c728421984324a1a1b6c0e32511086610c82b1273a0db475e823d04863a546cf8057255924ce9048d8686db0db435786bb05620dcc10c939d064e1d2494f8e9d06de0dd4384870717162e3c499867708e612349d0811125454e860ba85651ca94e76158836d06e60c6c35786b909ee4e5e3839393891a19da74ec293052a3aca537c48d0ae524d60368ee71d3a070c0b04219856a29bc3a282b127264e5c49a939d061a4e7c6c982491d16018410c539f80aa4ab29ceca6f056a1d141588707271f4e3c1b9539b89063b2249ac2b127321abc35c939b061a24d41b9539b8e261c440d48e5f1c7e37d40c88a2ea73307341878372a72f0ad43a282b103924b541b9803500420c349568d93041e0924745539582264cf29c9ca6f056a1d149c98709171e0ac4388870d01ee12341b98587061a2e442af8ed2a72729bc15a8745271b0ac49c5c7070ced4da609692d4a537038c074929aa6cb4d949b48dc30322371a9b4c197032637aa9b2cded1c7606546e452398d9a4d92537d239250e0ac4956802125aa292c11e8a6ea55b01cc383808501ce19da537ca6b0e1229bc02b93371c7a05cc5175239a4724a1c389871126ba4e3401092d5253e4e2c956824326d2362c02e8061035635ec6c08197145d4ade03a81cd256d4e369c692d5253e4a1c9ae923927164ab410c9368a7231c1c339538b9b2e090c52552ad85621c1c0f6938b25594e3694382b10e0e4e349c7c0f70ced4e3601a928705624d7491c829500de1c1c1b78375041e4da449b92a3271711cc33b5239a50e0ac414a87130e221c240d880c9270e0dcc1b782f5061e0dd49ad809d24fa062401a8029004204b40d7820f25b64da491c80d4a71339ec0da8e30a6cb0b7c9b2535ba6b638440d98e14a70f06c473081b3036a390c3a48e1aa62f4c5c335538582b6048c08e8dea8cd701bc3be87bb01ba19ac115538384c203743a887c8a70322d43e3524780ae491a3a6c06f053203743bd874d0f72197c992537f8cb62fb29bec1ed0b7208aa9bdd31925514de645287b8a6ef048c9b55369847a090c6c753618f5a4d664528764925b01bc12193588e8b097414c800d26d24dd49b08075039a0c3c1b5837306ea03ac07c8eb302d61d2471f8e5f03664db438987110e12) (q (ReplayFast.packedGroup 6 0x3cbc121829508ea4a8a15cc10702b250640d880e301d201ac1ba82b905ea0dac75182fb1c92025475492df25ae00f401f8043008a377474c8f29017e4d2c23293f91e5e090c14a847525d6020a96bd4191c92048c08381b100d601fc96b8760a6db07b476f4ea9a8320bd41b582fb1c92048c0d8806b02ba1e2c45a87611d524b7e1fe8f2c9d531c4c38894190356063c17a836b05f639240ac81d30aba041c035807f0106010c1218ea927f13a8e1ba82b905ea0dac1ac8ec08f3705e41aad2df0f350ae61ba8107283206c407180f500d60d549fb8e3f012a21cc3c58791116a224c3b687610efa4db406e82b91d16010c03e82491d6e3af416893cf04ce3a8c6e742b9820e01ac15c807d007e373c9a58e9d1d6d0ae6a0c8e3f012a0dd408380e301ea0ae475b934b05a2373c133803f1d454db69cd8ed303a23b041bb936d1d6d4fdea0c81b101c603d49f593f705ae39129fbc1b127d6041c035809510e61e44449877d0f76500464b53eb820e090c14a92cca50716c433d4ea38326029a64bc1b101ee03d43838edb03da0a6c06e822b252a16c45ddc67b1e150d561ba94190e261c440d58355192e02543898711283206ac03581b1192e21cc3c588b50ec21e4444987bb1d4608fc121878f114a1e6c091818f177605ec0bc85251d523c0c0e893b29d5303d49f48ea91d1a07449fb8e989d47041c0d880f701ea01ac38392cd00fa0a6c1518007044e16c433d8eea992f041ca0c81b1192e4b3414d8e42992f506407a8243047e3a8a5ddc1b100d62eec449879102bd2eee0838767192e2eea751d3eb1c89325e3dd877d0e261c44a0c81ab020e06c407b80e900d61c243838045192e112c2328f3908ee3b8414d80dc992f010c00380f51d464a0c1218c96a507041c0d880f701ea01ac38392cd044e0a8415185b11e5e19ec7574bbb8e261c44a0c81ab035203d4035807900fa01fc121823f17763a8c64bd3e91dfd2eee02d80f701d21c24383844b089e11945dd80bb25050d563898711283206ac0c7810702b206c407b80e900d61c243838e3f012a048c439878b0f221e3c45a8893114a1d843be879b02f205ec1aa8ecd089611947648ec507fa011403f4355812a06c435d86af0a4a3b4c0e8832b1d82325c1aa842b01b9508614e82931de5507e33b8ed6a83b0a94775541ba5223a32a0cc1cb282f1d24a0ac6af0d7213da948c0f501de4a42a09c3f707d150462d88234a81f0dd416b540d81ee03d438385c70cf5502e9548e60a59b01ac74888670f7a088c00a800725993a4603587690f263a42a04d2cf02b54c66243929884534c6411454078e120d5c63e540580d6057a9efc0e301ea041c07f8e5b27be3722a01c6771d0d4b4e06e92d303c5500607180f505ad4ffe1ba93fd84ce0b429fdc4831c594fe677982fb1c3d4e8615493a0a7ef048c0dd8097067e0bec0bc887327eb4c7c3cd53f1992e32ea3a8c01b01ba1d443a347cf90ce1f3a9f2d3e51cb14fb62278ea2a7cb0cfc77553e3889e3bfa40dc8a510354f8609592b69053202441453cf85220454759829d1d824f2e1c282d6a6db1c1c239936d1dae4f261558676a67f4cfc06e53c3916e4f063bc80dc90630cfc06e883102f14ece76d833f1de54ec69c2837ea473063c0c9934b1bb125960f989649bdb0cfc0bc4acd80d603fc5664aeb807e01046f88dc3269637ea566c0a700fe228e9ac877090e7048c0ad47f9867e097a3fbc07727951f360e486f385520dba2ffc09704bd165612887c3115d080636393c08313027438987110e120084030805d279104961ab837881970bc406581cb039206c407b8c630de61fdc19683750e921c243838aeb151a2c041008125031238ca092c1070e0e1b5455982df0d9a0bc404e93b10e1217fc08d8017002a049408e818b2766063c3f681dd102a1eb445988a3114a4f0435188730bea17a42ca45ff820e1c243838aeb122a2acc03582f1013a318c17a815b0f161e4445a88930f521df470b81e3031e157c0c58f33006e0d7422780dd08ea3d42100c7090e0e2bac74081898abe4f3c57940cb98c61bcc3fb832d06ea01ac03c82f1013a0bd49d887090e0e062493e818f023604b45598915151a2c0416f8acd1c2e37b43fc815b0f2217fc44980cb26ba1f347328c751cb6080410282611cc11fe60e181c124de0d1446587e5917a1fe22ffc04105be1b34035878b0f2222d444987610f9a01fc2ff93c1115222f445d87e50ff21c2c1758345069209bc100835d04c1385e0358107036a07740ad8ae1a63e1eb2566c6f30fee1c1c1788a8d122a2acc3a493b10e261c3470a8107159a387c1ca824906a248e2566c2f10e92385404e87090312063c1ba93b1070a31d49dc8e17036e0d74100820503ba386c9f087ae9157224c3e647f78de60bc43a4809d18c61c4c38887090d761abc3868399064a4da40e4818918ea06bc08a86bb0d5e0bc43a48c63064a0f94154832727624b5401a8235006e008404e870903920624353835100f21c343838ab3151a0b7c1a287f71192229c4558b010e0218045668af905aa082405d83dd177522ae36693c1049a3a52379d3b10e0e2b8456086f306f209249f28a8c8de71c243838aeb15660bc43a487110e1a20344078813117a22b440a87f91156234c1a286950d361cdc2ae93c30abe2c0457986f309f2) (ReplayFast.packedGroup 6 0x1d2ea1082971dbd087607b80f50e0e19dc10e472ba53e390c0f6866a86830cfc66a421d843a07341a086698cd20a8c1528ec08cd33b5c1508f368683042c10e81cd0cd20d0476b8e871e6e3d7477594191cb202540d8806b253203743bc88b70f921e6407b80e301d21c24383833f03da097c133929702f205f400b85251eae113c7a783ad1e820fdc9794341821608740e6866928320d047698f331caa3b9c19f872b090a3d1a395cee703da506472a8095036203dc074806b0e121c1c06e87790ef622dc45287c91046099430f8f51089e3d1c1cd83ad0b72504c79e4341890e042ca0c81b101ee03a403587090e0e0d04065929f171e0374227877b26a6393c1cd83ad114a392c411941286830d0410e81cd07571cc476f434182160d021d4c5b928250d0607480f70e121c1c10e81cd090e06c4035809501ba1de445b87c9105a0d04227839b0ef6229441183a91cbe39dc1fe92a48753087438380e90e1203dc0e68487036201ac04a80dd0ef222dc3e4882d0682112c2288777116a20e43988f2d0af60ff424f4341812a121c38487070e623b049b68d751e5e149430f8cdb04c210cc21a83410e560ea210ec21d0756386a335d2b304490eae10e80f701ea1c1c9e6821d1c320a6c3348e3327f619aca0c8e11012a35b40d8806b0e121c1c3a58e310a4a187c66d872b0682385408380dd0ef222dc3e4882d04c210cc21a83a98c9a0ea41d591fc8e9750647088095036203dc074806b0e121c1c2278e2d07360eb42dc8e2907ee0fa441188a50ef603740838e148cd30874a0c86bb0d5e1c1c0e881cf0656389c7088e190cd2386c19f93f91c721d2c110866719091d2e10e81cf27f2506470881d11c4e386c19f874b0ecb1adc35787070bae33a23a5c1cf043a4fe432d8e388e8b1adc35785d68cd308740e78e190cd6074471382a101ee03d403587070cd208942d8867b1c7216e4716466b83da386a334c1cf043a385408394191c22025470c81d11c4e0a840d8806b0f7a219c3bf80dd0f7222943e580f701ea1c1c70d81ed067e099433493cc843b08743a2874b0cd61d92647c4851ced19ae15082fb0cd6323ca0c8e3a8cd7506471d823f04860bec15081b101ee03d40358707012a39949ef8e6103da0cfc1b28803100a229444987b90cd608ac9418e868ecb08743b28e6e9aa703d433b4c978c3e3b7a3b2c21d1aa63a043a294191c761d9464b94191c7602540d880f701ea1c1c73583851cca0424a018e65090e1d34730476581c603d41218e6b279639923a5c21d28321d946a9874b1c75354e0e88e6e8e970dd43a2821d01c603d43a580f5043a1d9474083750e8a03dc3838c971aa64db404a81b101ee03d40358707021611e406e877b114a1ee411285b10cf63cdc2dc8f2c914322f445086a29aa70a8c33b8f36992f1d1410e80f701ea1c1c1b582f5191e0a8ca014c8f80d6048c0d8940928151d961ba8745043a506471d82fb05421d923efc1ed067e1f6e133825e8ecb048c0d880e301ea01ac0b0879111261eeca05874b84860b5c7324745843a397a15cc359280d087e3848c8f06b632ca10ec2b91aa6087410f874505ea4f1c75e47458572354c10e81d11da64e6c9ba94191c7e041c0d880f701ea01ac38388730f22224c3be80dd1d660a7ca0f421f9aa60ae410e815901ee03d43838eb7264219dc3a2421d83a2041ca0c81b101ee03a403587090e0e325c6ec87db0f5a1ebc45288930e961d943c7877d0fbe01f4121821f043a391478180950246037400d847f07364f8a3efc1b100d600140ae47db9bb2074408381b100d6078c0ee818f0fbe1e2c3c888b511261d843ed877d0f764b5c03e803d0006001c01f8deb036203dc07180f501d21c1c14a82cb01ba08941338661017a19dc6f352d783a2090c6f5c57b1e051f7e0d8810703ba063c3ef941900d64b5c71e815d023604746f5806102991f7e6ec8107283201ac11f8e8b0ec21d9445a88a50f161f7c96b8e45052a0b2c1348e42a5af06c4091815c9d47099c94d4dd9992e0bd40e893c71e4250647238095020e06c40358edd25c20a6c23c80dc992f50640d893eb192e3914723838527ed325e0d893eb020e01ac04a812310e6385c3c58791031e064c45a889327ee1d843be87bb1d16325c1c28dd89d1701ac11f804300f937666ec934b1d29354e15c8107283206c40358d531d164fac7518e491de6048c4398e170f16063c0c988b525be37743b0807f2696010c74c4ea39d16354c0ac86bb0d5e0cac15c941901ee03d43838ea3019619dc32d8e589d4706c408382a101ee03d403587090e0e025409188731c2e1e443c78893114a1df440180dd06ca19dc19f81731dd619746524e8b9aa6506415c81b100d638fc76088730f1e22944018eb3053a37d619f83649aa70564a0c86bb0d5e0cac15c81b100d63a8c71f8ec1012a048c9e78dcf25ae063c0c88df52536099c759829d067e508c9a58e8b03d2354c12f54239d821c4c3868395181a4fe432d8ed6a7f303dc07a938aa7af4d643ef52d7a83238fc0d8806b25ad4f3ea0c8e3f036201ac0c992d78f360cfc759479b824602543cd4ea3a832041c0d8806b05f639240918ea31d53063c9eb4ea3a8320bec7248095020e05640d880e301d201ac96f92d7007a00fc02180451bba3a6479480bd017e4d2c133846527f2)))) (q (q (ReplayFast.packedGroup 6 0x50640e992b102de3c5a3bfc16f039a4fe47a38f2d02e31cc47a7416fa8324a7c0d8806b27f211dc0b78e591c863a3414f80dc82df2bac9fc87090e0e05bc0b88cdb0efe074476f8f372566187c797477f982a50520b8c16f182a2bac0d8806b02e21dfc0e8879b1c4d1dfe60a847727f2506494f81b100d6074c12e877f01ba0a7c78381231c351dfe7148171982a11dc9fc81710efe07447838ea282df05bc60a8aeb08ee4fe4a0c929f036201ac6ec8c8f01ba4b84a0a4c8f982a2bac3319419043a4a7c0d88779116e1e640bd8123191e389a6ecc16f182a2bac23b93f928324a7c0d8806b02ee376406e8f0725c30744953cedf053e3cda783d419036203dc074806b0e121c1c0e9825d053e386c773852526423b943c8844f11260e6c1d6882507ce0fdc7704dd995d606c43bd88a50f1e38a42ae81d126423762714c77b114a1e3c3bb88b50f523054331821d283206c403581d3256239ac71481dd254e21ca714cc1508ee087407b80f501de03a438487071c661494718844f1e0e0eb47144c1595d611dc9fc9419253e06c40358159039a376476f8f37053e03743bc88b7105a4acc60a8f2ea567506410e929f08ee06c40358aeb27f23cdc76f829f01ba03dc07a80ef01d21c243839291889e3c1c1d68f2882df05bc3bf81d10efe0734a0a4ea38efe0734331821d256211dca0c929f036201ac06e877b114a1e3c9908e228eff063c575847727f2198ca0c929f036201ac76f8f371cde0a7c0c8819301ba38046ee877926964a6c45b8e9904ce1d1c3e4877e95d74fe4a0c929f08ee06c4035928301ba2bac746c47727f20874a0c80f701ea03bc07487090e0e4acc2278f07075a392a575d419253e11dc0d8806b27f24a0c06e877b114a1e3c3bb88b50f522bac7468eeb1cc24a443988ee69d1b2baca0c929f08ee06c403593f9250603743bc88b70f921e6433180e301ea0cfc0bc801504be396e13382d49b9b39840c88df695d72baca0c929f08ee06c403593f9250603743bc88b70f921e646e6833f02fe005c00a825f04ce0ff49704dcd831e506494f8477036201ac9fc928301ba1ddc45a87610cc639841fe81931ba24d2c746804300fd2bae0c79419253e11dc0d8806b27f24a0c06e877d112620143bc88b70f92198c15a8173263a396c998800700862bac7468dcd1d46097a998d419253e11dc0d8806b27f24a0c06e8777116a1d841fe807e8fb707a43ed532180d6057272dc1931cc2396c0f4826d04bd4c7610e92830362038c07a80ef03e608cc17a940f06c94b9607180f505a94b86a0c821d253e11dc0d8806b27f24a0c06e877d112620143bd88a51046198c07180f501de0fa42d892df84720b4417a837506c94b5e03580dd0efa224c402877b114a208c3bc88b70f920fdc1ce83e90b6208d411c81e505ea097c9ff8364a5675064952c0cb25472e3c72c52998c3e10d2948d4191c8606c403581cf1c3621cc3cd835303b94a0e14e941c9e4b1574a0a4f078ef62294411839b007201ac1fb941107d13bbe17a82329ce7113c7724e1fa5623c82647d2b11c452eee9ac883c8cc70874a0c81b101ee03d403587070cc639145dd8ef3039a07440068e1f1e0619eca0681230b623c1c77d84030906057491883ec9777198c07b80f50e0e2eec94a86771e152eee3318bbb1df510b614e833f002e00640bf842d04c92eeea0c929f0cc63b6c14e81b100d603743bd88a5104603dc07487090e0e323c783840317760fa41cd83a327c52eee07b80f50e0e16c42d98bba991f1dec452878f2832198c722821d1db60cfc0d8806b0e261c3ca068f0b1cca1cc478181cf1c3e048c0ad879b05ea063c0c881931bf6375494882872535198e07b80f50e0e19dc3314baf80d64cc2401c75507d9198e331821d001a39bc401821d001a1d2c3319419253e06c403587130e1a1c1c7438c8f01ba1dec71d8e61072a229419f8cbb1046187c5d748038cc6200c7434d0787ce0fdc7a0480380d6506410e8663001a1d2c737929f0362200c730861f191e03743bd88a510462ebe64780f701d201ac38487070cce39ec2278e7707360eb41f483f71ce5200e94f82f11cc206c419f88030f9222dc3bc8c8f01b9200e3838263057e2ef23bfcedf28324a7c07b80e900d61c24383804303d2006c130839b0c3e4eaa331c21d01ee03d407487130e121c3438787070cee00341ca874b175e198c1bb82c51e6e3b7c788877f007207cc22782871e5e187c5cb477f843a5064724929f036203d4077806b04660bd41888f2d1c4e12147774663843a03dc38380f50cee00343868713072a2ebc3a594190e1e1dfc3318e591dd635b414381f3043a50649f28e59036203d4077806b04663c9417a831106ca38e440181232625198ea0c821d253e06c407b80f501de03a403587090e0e198c95182491a0e08cca0d8c0d007207cc30f93ec9a0f506494f81b100d6198c06e877d112620143bb88b50f521c2438382f506ca196c1788d0702e607723bfd419043a4a7c0d8806b1c923cdc33180dd0efe4a8a5d7c0f70e0e03d433b82c305822ebc98e8f36975f0b041618baf05820b0c07b870701ea19dca0c931d27c91dfe124877b1d321dfc45292911c4e1e3c17a88729bd74b947a7847d1ead376679981cf1c4d35d63bb80dc9adb0ddc19f8c008eff3a6478883112521) (q (ReplayFast.packedGroup 6 0x8d40f2866704c94ffe14f80190cb609929f1cf5d1e8e12140358ed30b720fb29e7c3551dcd4f361218f02a6330ff47a352f39da63d7435b86af0e0e3d1c2eb92b38b7233a270fced31c3e003277bc16f05524bcc1b7493583663a021d4c61b23f90d56085893501863bdc1aa93cf15d60ea4794c00d1a0f1a1477943a981864c6404a81bf126a3bdc1aa93cf07522baa32cc6591e0d0ea614f806b01ba1ddc45a88390ef6229441182a727990d5608580c31dee24d49598d0715d6027c384870701f2113c1d6839b05224c640df809500d603743bd88a510460ea4154940306aa16e463543a981862bac0358f2d1d820ea47944d07813e1c2438380f9089e0eb41cd8291263206fc04a806b1a0e042c06e4d078e621dec4528823263201ac6838f4ea567042c49a80c327c64c640df809527fe500c98c8095037e2bac14f806b01ba1dec4528823280e16e495954079d8231ae6358ebca8072bac764874d1df54ffe0619319012a06fc49a93e315d60a7c03580dd0ef622944118777116a20e477b93cd82de4f349fdcf2d27ef0dbc1c28f16a7db05bc99acec1266a0dba9f5c2f506e54f8e0618ef7126a4f3e0df80950e624f3a9efc3ad022a11c29e7c10b053a4c6403580dd0eee1dec45a88a51072208c7a79319279b01ac1fe809f0e121c1c2af83e7093e0e6c228844c926b05bc35786b9279a24d476f82ad27330dcc18d84f6a66b0e1475e4f378e0e196c32f933b02e62e0a575c25d1e6d24d69e680c3263206fc04a806b1dd63acc76f82a315d6042c99a893495d7030c7758eb305463b8c77b809f0e121c1c07c8aea926b1e3c0b7837305ea24d470d93991db94f3606193ab8e623baa9cdc6851db54dd601f80aa9e7b039c16b4ef7818614947ab9319037e02540858ef71dca3cf479782ad05523b3477f874d84861d3279ec52526d93bde292810b01863d5c98c81bf012a05bc0358ee5053e03743bd88a50f1e1ee479e936d1e5e0dcc17a8ef6a6db1cc47ab531d8d0a3bfa79ec29f02de3b343988f2f06e60dbc17a8e2980d64aa41218f1b070a3bfa061c7090e0e030c714809f0916113c7a383ad1e7a01141fb931ca663122c9c5531d812a01ac085847727160a4415582af05623c0c7698f33048606f40e94e2981863d4404a806b0e0e042c23a8e2901f20a4415582af05623c0c7698f331dce090c0f681bd0efd3b1623a806b07463b1294dc06b1d8b0ff41f44e2981863d447a38ec51e663b9c714929b261d4b869548e050ea538a60b7837307fa030c7a883a308ea01ac38392e11c514bce1c28f20a5c30bd47a88475021602540358823104a2294449877b0f22037414d8ed31def0c6c43987da9d8b030c7a383fd074611d4085809500d61c1c0de8ee7053a3a8e06e877b114a208c714c3e91c0b16c4339435580d6120c99a806b10461ee41f483f71d8a3bdc0f682430449030e06182b1052203e407585250e121c1c1aa8f2d1e5e2bae227839b15d50d5606182af05560a4407c80eb0a4a06fc04a87090e0e0d54702844f07364e9c71441d383a60372714c1bf012a01ac085847915d63b2477d81ed048619aa702c06b0e0e3bfc766810b08f207b4121877fa74e19aa061c7070cee030c29286af0d72122c71484f681871c1c7508355053a3a8c29281bf0efe025403587070fb6048c085847901ba1ddc3bc877b116a22dc45288390f321f24411817925c211e408580ed01e6039c7a183fd1c0a030c12f43558a4a1c243838ee506aa027c245802d089d37866f0828b1adb09ac6b64ea380ea1dfc3838355053a3a8429281bf012a01ac383810b08f203743bd88a510463a8c970c67b0b623d0c959c4791e0f01ac1fe83ec9d470254292810b037e01ac23c80dd0ef622944118779116e1f243cc8777116a20e403a80ed01ce3d0c1fe8e0504be030c0bc8e73802e0f9a702c06b03ca00640f683e928223b32061c18f0e221c3c1338e05017a030c02f846a9c0b11e46f080a50abe127a1aac3551dc51dfe0b981771d461dfc70282b11e0e3cca702ce3302de3c1c799837306de0bd41ba8e171d011dfe70280950e121c1c739809f0916113c1cd92b305220ac43bf8f2ca5671c1c7508e72a54f09a410c4e739c0a1494751817702e605bc3ed8f2f05620dcc1b782f506ea385c73d4e058a4a1c24383833f1c0a009c01680f31ce53a8e7518f071e660ac494dd3991e413c1e19f8ee69d4701d47028f071e5a0ac47514f078a4a01d470287090e0e38a404f848b089e0e6c751829115d53a8e38385251c523a8624586769c533cbc1588e289d1b0ac433b4e29a7323c6a702c33f1dc60cfc1aac52502de1c44384870f0e0e3b9404f848b0896113c1cd83ad08e20d54575c0950eff042c1fe92f286ab0a4414b80fb022a3b6a0e9c77b26b202020b7c10b283205bc0e98e4e843b0cfc0bf41d383a60d549fc816f043a198e23d8f4e843b08740b781d303a22bac3319419253e06c403580dd0ef222dc3e4877e9bdb002403f4dd9a5623b723bfcf2d067e1dfa647ce871e6e4a5c19f826702fe005412f4c158f0203723edce330a4a38c21aac1cf03a205bca0c929f036201ac71687db02460d52575cee3053a3cb23edce2d1dc63cb40918dec8f374a0c953477f831e39dc0c881931c0a377c9a5929b0fb63a8210ec16f1dc5074e3bf8663043a) (ReplayFast.packedGroup 6 0x30c04a8017074605fc19f8ee48187042c06143a1a71a2baa061cf1b0186507c1d0800d286d0e861d08f1b02de1114061941f15d611ec04a82a7286e0dcc17a831b28623b8c716829f26ed030e22280c302de3c6c1d0943515d650dca0994398e1215cc38886bb0d5e1c34154836f06e6162c1c284e5064d50de22283a11e5950d61d08f1b088a4e34796542b81ba1ddc3bd88b5114a1d84411933b80fe3ca600483e6998b16e499d4445998a3c6c1d08445283e3ca4575444587fa11dc6628709018605bc78d85730aea0e8404a806b27162bac14c942b02ea03749778444a8571abc35b85d728554e2e1fe847700d64e2c14882b11dbe3b0477981ed048650cc1f3839b074650b479754338e0e209c43387bd274e0892a18c16d03664d6c737933586360dca662d335054e05bc38480c31e3615cca1383a1012a11dc9c58aeb198a3cbc7728373053e39ec17a831b03664ddc7184cc5874201ac78d80c30e1205bc2b98575266a0a9c1fe938b15d611dc04a87110e1a1c1c1d183e7103e208c45a88a510721dec24f84290cca03740ba8cc5285f143c2c5542d8e121c1c9f6c09f089d4cd61d08f1b279e2bac2428709018605bc2b98575012a01ac1fe9335088a4fb42dc93fb053e03740d98e5ea7db01ac78d80c30e1205bc2b9857507424f3c57583fd266a111424286af0d6e175c04a93ed26754fee2dc8eb2888b121438487070eee1dec45a88a51072208c24f83e707da11441cd844526ad4cd61fe83a11e364f3c57584850d5e1adc2eb809500d60e8c1f38823114a1dec99a93ed82ea037414882a327d93c6e1d080c3091a2bac78d93fb28271a1477d53fb82de03e41d093fb1e370e84061848d15d63c6c79480c3091a3c6c1d08aeb28260a7c2448473012a01ac35b86af0bae4c7497780dd02ea4cd632f933aa5df1dec452882328353c6e1d080c309124cd49778f2f25623c6a977d42d266a0e84061848d15d6504c14f83fd08e6039c07c80f3012a01ac1d1861f285e08d40f2826525de1f2aa17c5b11d8a208416a88b704ce1f24131542da66a030c24480f9074205bc0b98177285a3cbc1b9836f05ea0c6c1ba8e7b1c2e38c2a16c473012a0e84061848d15d6504c14f806b02ea500e06e877b114a208ca0153358742030ca09848901f205bca1693351e5e0dbc1c28f1aa66b030c24686af0d6e175c1d08aeb01f205bc383861f19d216e499a542d8742030c2468aeb28260a7c244847301f202540b7806b02ea03743bd88a510461ee49f681ed0b723b1411593eb1e5d504e061848d28260e849cd8aeaa8574cec2dc86851d6d0a6614c82a31d6d504e1d080f902de3b7c9ffc36f070a3b72998c2fb0f8f187c64243a182160e822ddc077054e03ea062c7990f9220b406243a181864cc414e833f0b7612249ff942b0742198e383847b28263d3a1d0c09f0e121c1c0618489089e0eb479c8d770736112c22884270aba025476486630cae4f3c77d824303da0114035840901021d843b188b5116e1ed43e38819044a099412f83c90b2619042ed83a0a85711dc9ff4f3b88020fdc79d53ff8e12030c0b785bb091215cc2ba809f0e0e113c1d6839b08961144998829d037a025403580dd0eee1dec45a88a51072208c9ff8f392853102424f5427813e1c24383844f075a00b4225870f054e03ec08a92168b7716ec23b8f43266216ec23b833f085611cca1393cf1bd5509e1a887130e1a1c1c77d8e77072a50961bb8cbaa847020c900d36103c516ee998829d037a025403580dd0ef222dc3cc87c9105a16ec90080c51e8548062dd80c31ae23d3c900941f8e0e504aa0ec2a7271548060618d7126620a7404a81bd0e0e3b240f68f4f24025066338940980d616c433582431df548061559200a79b06f404a93cca40335c49c58f4e9ae312347a745bba6620a7404a81bd00d603743bd88a510461de445b882d0f921e6419f80c30aba16ec0628d7907fa0f9c6b5c7c9012a00641d282650c2a4802326c0e703e303e416a40c5867e0a740de80950e0e149c216861f086209944d8826308a2193400a81e903e207bc133872d02f2063c05291fd1ad635c402e80c4a7934d5c99d45bb81861c1c2dd94091eae1234a0945bba7924cc414e8095037a01ac06e877b114a1ee43bc88b70f920cfc061855d28123b3477f81ed0486099412f93250c82164c31185bb1113222445e88cb0e654f26061870728123d5c24693c8a8134cc414e8095037a01ac06e877b114a208c3bc88b70f921e6421693fea66306f4061809528124cc4a06c4771dc54cc63848489013e1c1c227839b00d63b8c9ff8823114a1dec06e829126624a0aa04c0c3281a37aca0c82a52811506e1d193ff80d64ffa991c2a5012a06f403580dd0ef622944118ee51d663b8c0359322a833030c775940d8e0e1234a069413855e19daa06d3e328165034a04541184864b3617d92cca81b3b8c23e8ee4a8170a5c1508eb6a81306f404a806b01ba1dec45288231dc6501e0358ee528070e8c9ffc3fd07cd4f8e24693cf8e0e4f229e6c12306ab0bec9b540c381860d547a393cf02164c6479989351c3f3d7470f829f090a025403581ed1dee16e49e6866aa633042c04a81bd067e3d7498c86851e054c6698c8f5d1e8e121414f806b01ba1dec452882327c601dc3bc88b70f920a9c9ff929b0b62))) (q (ReplayFast.packedGroup 6 0x5c61fe8171091603e40b0809500d61c1ca10844501b905c62458161012a01ac76d8edf052e3c6c06e416182de05c40b084730e1211dc23a8ddf0ae6509c7a1421d8d5e1ae47a04127867e049a0b0c171054e05bc0b081bd2861058610e817102de0a9c1b9831b05ea4ac41a881610e0e21cc77b421d82c205c410e8341283e3cb4061816f0e121c1c7a385731e9e509c771833f19b6376630f8f428683087470f83411e5908760b08171018602540b7806b0e120ff47118dd90f3603743bc88b7105a087476f8aeb1e664a642b994271e5d08763bd88a510461de445b879902e2030c04a816f00d61c247138573284e0f9c91c80170439389e98c8ee69c4705840b882a700ee030c04a806b0e121c1c70f879b01ba1de445b882d06823b7c57592991e5e027c94843418aba1cc41a04e1f82c23766a0e817082c305c471392b102c23c5a439c09500d63b7414f80dd0ef622943c788731c450586713817102de0a9c1b9831b05ea0d44a18809500d60ff496b825d1e4a387c2448dd9053e03743bd88a510461e3c0b0529987464a620b0c3e7002e0e8c0b08e309bb337640b84e1f9c3e3b9a96bc6b91c4e05c40b782a706e60c6c3578f41891a13da735c1bd1e59389e7138f2d1cd6389c06187090e0e3d3c771833f1e73196c66d4e279cd605c4061809500d60ff47a081bd03763a545758e2709123cbc1d19437105e22944118f389e8339ac3cd80c3012a01ac06e8f410ef222dc41692d71e662bac2448f2f074650da96bc1711cd61e6c04a806b01ba1df444988050ef622944118779116e1f243cc8f4101ce0a9c03b80c325ae0cfc0bf8017002a4a6c12f85b104ce4b7a96bcee7091248e63bd88a51046501a7a0c3fd1cd605c404a806b01ba1dec45288231e823c9479ccf391e213d0604a806b01ba1de445b87990aba123c1fe80e701da05c4153807701861c2438393ab067e4b5c65f817d02fe1cc47a0818f0236047c1d68e0f089a018c1e8814e9e730a9c03b8311047216c41f64e6b8186025403587090e0e12342458e951cd63cb46bb8ee31e8e3d0c19f829d024f336c06e86190c421cbc3bc88b70f32049c0bf4e95837a06fc7994d518e221c342bd85871aa139ae245848d012a01ac74a8e6b01ba39bc14e8e609d2b030c04a806b0e221c342c38e6b01ba35442bd8f33053a3b9a6a8c7090e0e33546a8825b06ba3b7a735c171054e1c1c222ce050ef622944118779116e1e64762929b088a3cba0b8c16f02e239ac23984772872377a735ce9502e205bca1c82a906a21c1c7358ef78cee2baa74ace9502e20aa40b793f69cd739ac388870d0b0e3ce477b4e6b82de0aa41b783851cd53ce606187090e0e15ec79c4e9582e205bc154836f070a3a540d98e6a9d2b4ffc0b8825d055205bc1b783851d2a3af26a7ce5f0e221c2438687070b0e3b4c2bd8d510cce353a74ac16f02e20aa41b982f506de0e141ba809500d60a8c2dc80dd04521ddc11f88b51cd63a543d4923903b908a611480dca7ff05c42468935055205bc1b7838527fe3c5a49ac1bf12694ffe0b882a902de0dbc1c293ff1d79506e14d92a8a7ff05c404a941b05360aa40b793fea83705bc154837305ea01ac06e877b114a208c3dc941b25360064115541b855210ca3efcaeb28763b02094c5b92869049e094812723f910ce3838e0482e31f7c2198ec102e2030ca0d93cf15d63cb4a1dc7090d6e1abc38385b90bae50d632d8d56a837030c04a848d09123cb45758f2f0b720e8c76294371e8b2084401c8b7105910ce21987df88e611dc23d93cf1e9d10ce0b88433279e19a4384816f279e02540de806b01ba1dec45288230fbe1de445b882d0f921e643bb88b5107215cc2ba87071d923d3c9e68e2d09ca3d14207849f08a2200c7a19323813e112a401c0c3012a50ec94c8ee28fbf01ac1fe9434886706f40b8809500d61234244866901ba1dec452882308663b24a0d8ecc886702540de806b01ba1de445b882d0f921224061880307fa35c47a187df0866187c7714803812a06f403580dd0ef222dc41687c90f32123424480c310063d0c3ef943b085d200e04a81bd00d603743bd88a510461de445b87990186200c19f8e739ce605fa401d3231dd505c640181711e59377e23c8f4682e3377c40193cf02e150f603580dd0eee22d43b08081000e19aa6efc8031bbe3cb2a1bd2991dbd377e401806b0186377c0b84ded80d637b279cc65b1aa105c60b88f469bbf06f4239809509163d0c76482a101ba1de445b87990f9220b43ef9437085d1f7e15080e701da0254228845308aa3ce46ef805f1dc61f7c060543b837a0254a1bc42d1dc5200e04a806b08ee0ff440193cf0cd250ec79981bf286d50ee40193cf0cd20ff423b809500d606f4a1bc0dd0ef62294411943486831c34388858701861c247ae8e871dd615ec1a0543587ce0fb41cd83a3285a4d5c7ab480387fa11dc04a806b286a3ccc76081bf286e2bac33485b9100550de07c8477012a01ac383848b1e5e50dc7028ec4a86f208c452877b01ba0a6c76f543588ee025403581bd286a19a406e877b114a208c3bb88b50ec20ff423b933b80d64ceaa1ac48b037a0ff423b809500d63c6c06e9413853a4dde1508eb29e3701ac3bc877b116e22943cc8823088a0f9a6e6c1bd012a046c095817f02f60cfc6e64445837a) (q (ReplayFast.packedGroup 6 0x1ac04c84810c3e3acc70d82fb02b61e44449877d05720372252c3550cd2049c061816f00d61c243838a95013e112c2278451006e0e6c1d6927d1c96396471f9353008a0fdc24283ef103e208441388b5116e219c40b87470f7a0f241e380c3019618f42c88d6f00d64a7c72181ed264a4df400d8247047e0bf417b84a525852a56093870902de388c2b983550d761abc35c8d710e920cac279850f07fa2a541ad8aa49c470d5409380c302de1c243838f17013e113c01b927d1c453c5e35783550d72198c6b84e6b8e261c443848e6a9d3b386c70b8e609ae3030c952412788e603cc0768355018605bc03587090216049c6b8879b1d3a4a0c32c8749031a00d408d8ee31c5a025c06e93dd0ef60bd49894e9d8186049c6b8879b06aa19a474e4d718186032c6b884891bb23b8a74ec10b08e603b40b7806b0e1219643a4818d02363b8c7648e2d012e0bec98a4e099d3a38c232cc0c31c9d049e07c80f301da0d5406180cb02de1c2432c8749031a00d40969283024e08d42d88f1709123bdc1fe810b08e601ac2228ee51c12025c02092a09e2f0d54a0b8658824f03b4384816f031a046c3a480c30196505c24481271def070471c8e311ce7187c70d4127a506042c23980c3019601ac7398b8f012e03743bd88a50f1e049c03585b91c723a7617d815a9ce7042c239806b088a3d5c7668ee51c6207b404b82fb262d2e3e9fd8eea8cb3042c23980c3019601ac72c82a5253e2e3c244879b01ba1dec45288230cb1389e0618e239cb21cc472a487381ba1dec45288231e0d0d56061816f0e261c4438482ab02160d54724809d25a20634014812d1c46030c72492ad00d611cc2458f2f1e5a0e8c43943558e0e0aac33b8355018612343cd847301e603b4085816f00d61c247718e4f012e0a743a4818d01ba38b408d877b114a1e3c0ad8e2705f63b221aac0c3091a122c35786b906aa3944331c74909ed0d561aa80c3091a1e6c23980f301da042c155816f00d61c243318749031a00d408d82350b623b142228825053a224c70d879102b9198e061848d0f3611cc08582ab1c860a743314355818612343cd848b08e603b4085816f0e1239cc7668ee51ca20a8404b83549ce7030c246879b08e6504c1d1809907fa042c03592f09cd70274968818d005204b4711ce2301f5389e061816f00d61c247278749031a38b401a811b02b60bd49ee43558e920634718811b06a9388e08a81ae90e70ff4439807e9aef4bd43b0479b8382071471987491ca9198e3838e05088b01ac04c87551d89030e08580c286833b0457587090d6e1abc38385d71e5a16e46ab42b9820e398210fc377196505c615c821e82c34a54785412985720e5410f4127a6de3b5a061c161024e11cc23b847b1e9e198c9c68efb08ee030c3848ec91e5a090c1a0940c824f05c409381290d0a3d3a0b8c16102523bea093c12902de049c158837302e20c3478b417182c23bec9c6816f05620dcc17a809500d612347648f4704860a540df80dd26f63b8a093c12902c2030c04a806b0e121c1c2228171283e1d2c246848b1d2a35dc7a18f471e5a049c7714171825239ac09484450f36058404a87071c463b0414a81711dbd388e04a806b0252111414b80dd0ef222dc3cc879b02c2030c38386711c460cfc0bf801528123b22711c1291dc51e6e04a806b0e0e03e42468e951d923cb4150824301ba1dec45287b91c0a3b2403593251dc511160b08efa82e307b4a0c412982c2030c38486b70d5e1c1c0b88445001a3abc2eb868502523ada222c16102e2030c7118ef702e2030c0b0879a82e305c43838e8d02c205c4a0f8445037a4e2a222c3fd02c202540358445284203743bb87790ef622d445b88a50ec21e643e488231ce6389c19f8ec104863ca40404e73812a01ac0b0942101ba1dec45288230ef222dc3cc80c3276639ca222c161088a3a74a0582951d813a76222817107fa02543838eb304864e9ca1e444582c23b6a0b8c161018611140b8800d1c463a7477bc1bd1c513a760618161088a05c4006879b9c461e6c1fe809500d603743bb8779116a22dc3b087990f92377c713833f1c531a145754e2781860254035817f000a005404082c104bd388e384870727663ce47854c6b8d0a3baa0b8c44501f205bc24681711d2a4cd49874171891a111407c816f0d5e1ae49cc8170888b058406187090d6e1abc38384450bae31ac0de81bf15d61a1475b8f031db616e42448d570c3e4c72635c161088a0a6407c809502de01ac06e8e230ef622943dc8e2706e63abc17a937d18d5389e0b084450532388c04a806b01ba1abc35b85d707fa030c7138e9d1c523b4c7608ed709120cfc97793c89d3b1abc35b85d70e123adc9d98f0b0b723362713c1610532389c7148ec10e623b5a714c09500d603743bc88b70f321ddc45a8761018605b4121943d010216e40028aeb27ca05fa713cef30e623c2a14cc66905323aba711c161088a377e9cd8eea888b03e41fe816102de01ac383848d088a035c0df8e951da63c0c1b9824305ea4b84773444582c211146ef8e1f9d3a0a6c75b4ddf888a05bc07c817106e60bd41b7848b012a01ac06e877b114a1ee46ef8e291d99377e04a806b2805111607c83fd02c202542224bb5810221ce3b088b5103e0f9a222c7071db63acc14a82431c0a50f21a0c33f1769) (ReplayFast.packedGroup 6 0x30c0b782ad06e60c6c0069311176a35c2061c12702de1c2438380d5013e030c0c68037089e03e4244836f06e60dd417a821c8187030c72181290186391471f824301aa393c00680d90192035c093806b04ae09749a9932507fa1d4a12bc1270e0e0ac475040d581aa1d24093825704ba032e00680c301964e1c30f938884af049c0b7870705620dbc1b9837505ea4e4c10ec709013a05bc0c6811b25a2063c3a4800d043a385c0e18e80843b38540dc8e3281ab04a40618e3f1c8a090c0618e51001a049c0b787071ae2390c158837305ea03543de867310ce16c44138ec51c9d0036093821d0216095c12d87930019096e093821d0216095c0b782ad06e60c6c17a836f06ea027c384825b25a206343bb8e6b031e046c2458e9d053e097212dc16f024e042c32e8257843a027c0b787090e0e04a412b818d006e113c07c847309160a643bf4257843a04a409380c300d638fc7278e4504860a541aa825d090a16e4395421d8216049c1d0816f055a0dcc18d830d06de1c4c386874d07321c2410e809d02de063408d92d1031e049c9b4837305ea0dbc1ba80c301961c4c388870d1cd63a740d7829f04b6095c12e8a6b091a02ec2c38aa709322ab210ec7071ae2087433b474d824e0e840b782ad06e60c341b787130e1a1d341cc87778e1202740b7818d023600d4968818f024e0ab41b9831b05ea0dbc1ba807700d639ac74e80e708e6025c97380dd0f1638523a6c127074205bc32ec2ad06e60c340618e468743049c35d86af074219743a4881f0e971f349d08385064d197608380c31c750e86093816f0e121aec35783a105220dbc1b9837505ea197404e874925a20634193818f02360e1470f8e9c8cbb049c0b7829106de030c71f8295275a39121d0c3a1024e030c065874b0cba09723a5c3a108e64e3409343a18742025c04c8ee48743030c0658129024e0e843bf82b102ba097403580dd0eee22d43b0874b0c3e1d34766477f8e1202740b7818d02364b440c78749024e01ac1b7837306ea0bd474e809701ba1ddc3bd88b5114a1ea43c781dd02b638521d0c129024e0d440618e451ca238fc3bf847309020e823bfc2430186394404c812702de01ac06e877b1ae2390c45282b10f724d541b94129824e030c0b786bb0d5e0aa41b78373070a4edc1934127818605bc3848707024e04a47248ef3013a063401b877f1e5e113c2458e288eff030c09493b91c921c2404e816f031a046c0148035024e207c06580990efe3b0476f844b0c3e2bac15787b5152a070c7998bb5891a507a54ac06b0f1603723dac47d1e591e2e035877b114a1e3c777815a8eff030c09493b90efe06d4737477f824e04a477980c327723924384809d02de06340968e01103e24b43b088b50f16046c9904129824e04a43bf87918f261c1c384809f02de1abc35c8a950f221ed254ac7490f6b030c72c86851c891e4e245941e8eff04a409380c300d61dfc06480d90f361224a168a9507360eb43a484e51c9639147278e3f1e7601141218bb48eff049ca0580c30efe3bec7278ec902121d241218c888eff049c09487070e12027c0b786af0d721dfc3a48791831a00dc227848909ed1dfea058355018601ac72c8e451c7e4d4c242810904861dfca1683ad1c960fdca1e8753002208923bfc4891c4d0d5638380c302de01ac245942d006e0eb493e8e4b1c8a393c71f8e43008a0fdc084824301021d8445a87b5275104a609481270186032c6b88749103e3bdc94183548cb30ddc0ee43559ae21c2404e816f031a046c3a48deb0186032c0358355013203743bd88a50f1e4c84252ce731c710d560358ee51c62025c971415d9dfe3b6c30f8f0a82530d54a0f84a50cb21d2454a8127094a196404e874902de207c384818d0236502c035877f1d663864766809702ba1e44449877d025203723bfc3550e0e19c4384816f024e129432c809d0e92207c0c6811b281601ac2d88d6f04861dfc992809703da1ef4a0488670f263824094c6bb0d5e0cac09380c301961c4c386842b025135be0938efa99134b34716477fa59a386a290c52123f912961aa941f094a1d2454a8127103e502c3bf8eff1d9a50447184a95838206dc70a481f820e0424732477f874611f404c940b0e1202740b7818d02361d2403580dd0eee1de43bd88b5116e22943b087470f1e1ee43a5877f02ba38623bfc709013a05bc0c6812d02361d2403581ed003601046fd8de904860bec954474b8e1202740b7818d025a3b6c6fb892d1d6512961aa80c31ca2507c1d1847d024e030c722829702de1c4c38486bb0d5e1c3471f82431c8607b425285730e96394c272850f1c220cac1ca8e3b05f60ff41bb8c888e9701ac200943307cd12960618e3f0486390c0f6847d01320a5c084806b0e0e1e6c3bf444ba8421d2c76d4355824e1234a0b80c3091a1e6c085847300d639147288e4f052e0264a0142b987464bc2093c0c3019605bc03587090e0e0d540938e4927722bac04e818d255a00dc15c8097053e187c797844f1e5a11cc244810b1e660ff40e192a085733b7c093c35502de1c44384870f0e0e049c15c82a71cd635c404f844b089e4f7c2dd42b9824e030c0b787090e0e129415c809f089e393c01b818c857312941aa86690186032c32c8f4f1bb21d247728e1b03821c2404e816f031a046c3a480c30196))))) (q (q (q (ReplayFast.packedGroup 6 0x87403987130e221c2438683950742397c089805306ee32cc29286691da51cbe23a9366810f0fc4043472b80a601cc96d417d81920874039940b0e261c44384870d072a0e84089805302fa19a624685730b161486287808682fb044c03781bd012a0eac19f81ed0c361de445b87990f92097c133933d0a42063c0be817902461f6a30dc47501ba04440878e648a43014c089809b0e221abc38786b9267a030499c846b082e13b21d5c70d0e22161c3848edb1cc23b9c1bb85250af634021d0c70d0e2603241ca87110e121aec357870f08da06ac1d0848d067715cc2c584e506560cea1d0c7130e1e0a2c38887090e1a161c1d0833f075614945a08cc719aa32cc60180a503b237221d0c70d0e22161c76d8dd11cc23b9c22a83770af633ba10ed40b037a02540068d931b2e366c037811108ea03743be8893100a0cfc0de800d0e221c243868d8b06820ddc24685731bea162c17d84e51b090326064821d27f219721aac52507410cee38987110e1e11b40d58521067e0cec30d82fb1cbe0d546e7461b9c2a0d546e245219cc23acc6e88e1b08aa064c17d8b308757378c74083558326115459e43418e1a1c442c3800d0e1224cc6da8d8b0af6335219dc7090e0e321463e842918f1087606480f7279e08747978aeb192e1abc76080f7279e2bac79685b9001a368c35b85d70e261c44383834119d205cc5c193d10351087635780c901ee4f3c35b85d70d761c1c10e8ecd1eae4d5c19d832b1c620bec32d8cac8677073c3988f50843b032407b93cf0cd21abc35b85d71bd64c9c04a81b10e121aec383821d06560d5419d85211d66397c19f861f021e0eac66d452185f6186c19f8e1a86771c1c19d844f867e1f1a1aacdeb012a3b5c71c8e8705f6048c087936a843b032407b93cf039e1cac10e8ee6824f00ac011808481974cfc05540c98d6e1abc38380c9019619740de8f2f1d823b7c575861f0bae3cb41a085b902ea33a2065c0cb1c924f8c3cd40cba7c63a52064c355024e1974357800d0d6e1c1c2eb80c91b463cbc7608f2d15d601cc08b877681931abc09386b70bae0d5432e86bb01920cac19f80cb1d9a38c47ab935705f6320a065c355024e197419f86bb0d5e032419580cb253e5054290844f022e01cc38486af0d7215cc279850f0119186e38382fb1c5a38e425292b2889f0cfc3848707089e336c63e861f0e5e3b5a227c33f0a4237ac993861b0e5e3b5c2278e5e8e5f0bec7168e39094a16e43b2461b81ce03cc35786b70bae1c443878707190a320c30f84291dae3d3c63c85b708da11ac7b080532421148600687071b2636149988dbc86ab049c32e86bb0d5e03241958edf1dca3acc70d82fb06773bac6b987090d6e1abc3838ee30bae2e3c6418ca3195a0cf4293872d0c36184c8fe42998e5e0cec290412781921abc35c93e309ed032609380c90cba0d5414c43a18e221c341d042998d5e1adc2eb8299022e01d4383874d1e5e3b047968aeb0eef1f7c2dc861f19d205cc5c1933701091d3635786b70bae0cfc3a68ecd1e8633147ab474d8e221c24386872b0ae613942c5472b867e1cac30f873125e51cae388870d1eba14941d0c5870741197695182f086ab049c064829908e6039c03a80cb253e1c2435b86af091e157499385d70cba3cbc6bc8ecd1e860d547ab833f0b72037466c87790ef622dc4528d6b10460fa41f8808c8cbb1abc06486b7253e049c14c85d7264e11cc07380cb0e0e19747608f2d04b62bac1d185b901ba187c3bd834119d222940b9882317060fa41f893388cbb4c9c23980e70e121c1c19f865d19b6187c743810f01ba1de445b87990f92323c0be465d867e1abc35b85d7264e11cc383865d0c3e031467488b70ef203740878e5f0b7239da32ec47301ce01d476b8e8703da043c06e8779116e1e643e4825f04ca099c214929702f2001408f93411c1e379c02d92da889f043c1d5d3c301890e86384833f0e6233542bd8e868533003435b86af0e0e364c6d18daf1b7a0cfc30f85d7256636aa064c0cb053238ec08780c9279d0a669e7812701961234064825b06aa0a640878e8086ab043c73d4299867e1c242928aaa84b7043c7374257801a043c6c5421d87563baa093cee5024e3bac2408eb300de00346cb811700ea032c94f8e61043a037408092c11ba1087677584811d6601bc3bd88a510463b8c1d18b8f07dd023e02c808e824f01d49e78ee508ea3acc037800d1b2e032c94f848d024e03740828dd102df014c96d41279dca3b8c1d18e431dce149423a800d1b2e4a7c3bc88b7105a10bc22984551dc2374402c92da8197032c14e829b1d81032e9bb8ede81934c9c2468473253e03743bc877b0efa22dc45288930f321ee440280c90196049a094c5251e41049e07380d585560b5a065c48d01ce01d400680cb05ea03540938d8681ab039c03a800d01aa368c093c085004205aa06ac0e700ea00340b580211b9a021449940cb86ea4c9c06a8df5019638fa06ad3271d82032e155870703da381411540c98efa224c43284731dca390c7738e61018714942bd8566801b05bc093800d01860ab41b7837306ea0bd418d80c901964d6c10e84891cd5032e06487910185032609380c302de0ab41b9830d06de1c4c38683990192049c061816f055a0dcc18d82f506de0dd473580cb043a123412e40c9824e) (ReplayFast.packedGroup 6 0x1c243879289025a35ec145927d04d6301c60481cb1802186431082991b69096e0ae8da282e336bc0aec25b02e201cc3898711010a4b6c071815c84b704b49e8927c818b04740ad404d818a021c026800d1b4605c403b9248843f045416b404d818a013408b808702e24c320c6c2b31dcd022e01b83e0809b0314043800d1b5e022c6de800d1b2e120414e87491b0a01b46c581b70132095c06e8779116e1d1c00687491b0a01b404c809d0e121cc46da81cb031a31d46d5811b025a363c1d18d8103d2013400d408b801a362c0db8099054e01dc04e87090e0e022c12d85b10cf608d407b8035031908760068d9e818b021c062800d043a368a062c0870e921aec357832b018a0876925817180aa027438987110e124f4a0aec1af25a1032607b93ce818b05b46318749001a364c6d78d8b1b0a0a840db82fb018a36f430f8d96818b0264037800d04ae11d406e877b114a1ee4062822b03da365a062c2ab0865021e06480871ca21974727847d0746031494f8e491c7606dc72780711c860a74722810d01ba1dec452882306ee1c343898395055e01dc0ae81f325da08d20aece45055e390c389870f1c7a0a1c1348b8d2722092c2e38e56818b021c72880c90cba393c1d1847d055e3924721829d253e022c72b83fb1c7601c438381b7021e3a8a061c03907c1022e15387070b8e19ca043c0871e5e032494f80c502e21ed473781b31de604342258f2d00e203743be889310ca507c24680c31e65021e3868713018a0e54064800d0e0e021c6d78eff1cf63b943b28377067e014c0898cbb0eee2ed432d8f56810f0324062870d0e260e540ae80871bbe0cfc10e821f00ee021438887090e1a038c07385730b16143c045421f87560d5419f8f031d020ddc19e421d8e221c24387870700aa014c99b805926ca11bc5a08b4708522cf2043c0c9055e03143868713072a05740de844b253e1c1ca0f80e7091a087c1d583a10efe014c30d87790ef622dc45287990f92208c2168673074201dc2d885c7010e11d41f4868b1e9505760068d9b043a2ed43c540c5818a032400683411b450316062800d1b5e0d0406440c5819205741a0800d0e121c1c6de8d970902187c19f8cdb018a22dc4108dab09020e8c38389ad0cbe0fba0aec15d01920a9c9cb43a9821e04146e4425b801a365c12b8dab1b720a7423a807107460fec996415da53e3a540ae8f2f1e661494799847f1cde096c7968d510af601c406e877d112621942b3415d81920d040ae43a18e1a1c442c380711dc63d1c73b833f0af626921a0c71302c2045c15380770e1e0b54960828c82c3015c925415d801a365c19f83408193057472880c91c92502c7228e3b02c219747248e3f074211f472743a1821a06dc037809901ba1dec4528823091a1c1c33885b125ee393a0b0c0c902ba39243868713072a391471d83771caa38ec0068d8700e6394417887110e121c3438785870af634042148cef02de11b20aec15d01923cbc04a8e6f036605849d18ef31cde0434760806f052a03743bc88b70f922bac76f8295001a368c03981ed0c3e0984134826b1d324b746ee41719a0e2baa0b0cf111d8205c40b0417d80e6015c0444171891a1c3438983950e0e354c38887090d761abc38685730b161444272832b066d058673781b3012a3bcc086806f052a3ccc23f80dd0efa224c43280c282bb05f406487130d761abc386839502c2057477f8f571cf60ddc9b68f51039e0cac32d8c0c82bb0584064817d0742073c35d86af06561c34389839528161c1c0ae81711cbe39847438e1505f6113a0b8c171037a02541bb810d181a10ac252806d01ba1df444988050752187c9e68eb2875306f476b8eeb05f637d20aec70702ba4ecc9f8433d8e121c1c6598cbb0a4a0ace30f8f5c82c303240be816105650cee2bd81e085673bfc73d83771eae1c3438983950e0e3b9419f865b1975097e5d6936482c31c3438980c9072a05f4a0581bd012a0acc0b0878b00e60cec04d811301f611cc9938c6b067e1cbc3bc88b70f321f2412f801503da05fc0628ed684bf044c029809b0e221c3c12f826504ce187c060846b24261a2c7b0433b819205f43868713072a0584388870f051606ac19e8521019205f43868713072a058438881ab067a0cfc387828b0cd20e8438486bb0d5e0cec0f6806f281606f404a8473075222dc3bc861a87530cfc04a87c9018a097c1358de6867b1c4c387828b0e121c1c7758d731cc237441bb8193169a2c5c59d8b530a4e190419e872d07511e2e00687071b7a365c6c5861f067e50920b0d40b0e121c1c0ae8eb71db64ecc0b08f0b135a336c65d8359018a22dc3db937d1df51dfe38887090e1a399478185250b0e15ec680835719a905f6383817d01ee354a290ce5f1ada373a0bec0c902fa3b9419f800d1b5e3bfc38987110e121c341ca8e7b06ee1d9408980530eee12342b9858b00e614823bbc709196600346d780730e221c347a8855f196a14842c247659dca3bfc389870f1bc11d363be80dc87431c3438980c9072a0874395821f8e261c44387828b0356087c19f83a10cd214947408d6d1bc519a63848cb318060ddc1358dc887431c247328dd51e06064c2928b40843f1c2476d8dd11cc23b9c0c983770a4a2d3210ec00d0e12365c6cd8d8b12660cfc10f417d82fa3acc19f80c91d6e)) (q (ReplayFast.packedGroup 6 0x23063ed92e8917f13040a348bd856219e245dd37127ea05ea45bc02b041d22d60718372915b0204963872e91570bd419748a5873a0fa244fc1cd067922760dd812326e10a263ea870a850b0a2439282849127190c3a7488d9072127a443c041036601fc3b38779257e0cba442d35901051f3e3e78260910719441454881a63e4dc243dc70b0faa0dea43cc3b1075e1b0a437c05d050611a4060486d80fa4b2c396486985620dc2433c07d0ec21d5c9b8486586021f9c3f1485da5021cca429c055243121463d987648f771eec917815a909f1bac19543298dd60c8a190c3210d6a0ca2424d32907d1210603b8a9485e301ac17840cb8126032a335c06f0cd508a60378228906f04049a0444588fa11123a9c0710ea520d60da930a82bb0a740ae47f9812e1fe2419c10b285120b604c9298905711fc97b482381262b3240fc6cf246920762ec923e9033018491e40c5836a031240ac1b52641204e23b929a9013024c9ba480785364d22402c00d12651036207840c810301ac040407d80d601f203fc06b00fd020e03580828b5b1b242d6422380de088a055c0930155098604b826082f702540bd417f812a05fa1f5c07107d50fa603883e8814f024c0534431813210c21f3c07107cd0fbe03883ee87db01c41f6422780de089a115c06f04550896037822482bf01b40af415b80da056a217c099085d02a604980a8815b024c05642ef8d9a0bba176c6cd05d90bce36682f289931b2c26444c78d96131a262c6cb09890bae36682ea84cb025c1324435813210d2378c6c70de11bd636386f489871b2c2614263812e098a2d7c6c90b5d16a636485a88b571b242d5425d8d9e0972400c07517591fce45688828fdb22b43f947df915a21e23a7c8bd0e9d1f76452884e8f0f22943c347db916a35d23a1c8b50e851f6645a882a8fab205440947cd902a20023e4c8150fd91f1e40a87d88f8b20543e247a7902a1e9a3dec86f10d91ee6437885c8f6b21bc42447b390de20da3d2c86f0f491ebe44e888c8f3b2274442479b913a20d23ccc89d10f51a8e46486a28f2f23244434793919222023c8c80910d11e3e40488528f1720244204781901220723bfc8670f651df644988648ef7224c428477991261eba3a2c8b70e891dde45b88188e172314385476591861c2a3a7c8bb0e151d2e460870a8e8f22fc38546a3913e1a8a00dc74f00351d163a3801a8e871d0c00d472f80de506a396c12300da4c220bcc1b302f11c1603b93dc8e071b349d247018dc249ca37fc6e324ed1aee03092448cd301949094447813e111a060c09b018108ce03b82328893027c224444d813e1132318c7070c6108ee03b823a846f01dc11b423580ee08d211cc0770471197636786fe89af1b4426b45418e12150231ac7070c69150e38485428a8b1c242a2453f8e1214fa0b5c07502d50236039808c817f026c05f40bd813602f226ec6d109b9136636884d889ab1b4426a44db8da2136a319c7070c6518de38386368c5f1c1c317408980e60222310c6cf0e01186e36787048c331b3c3814547813a479a0c3c09d030d061604e8184831702740c545278e12151a042c4270109148602b92148a3300346de44a5801a36d2240c00d1b5d113e0068daa889700346d34433801a366a216c00d1b2d10ae0068d9287cb00346c743ab801a362a1d4c00d1b090e860068d80872f00346bd4391801a361a1c7c00d1b710d5691182168683099c107433d80ea4b620bcc095023e06440bc42f18afa103ca1142b38b3a00ea14cc89d0fa9069e084892c834b069c39381a484bf194c143425d8a26487a0c6c297021a0ddc165415d812e06f419f815d02f105c63ee87c882bb0574132416f8ae612cc2a2415d91561e72094c867100d037638c8727072103261cb871b071d021602686bb0d5e02143a4874a810b021409480dd009a0aa41b987090e0e32940e88bdf019209743a28d570442353a06ec12905e20134154808501b9032602682a901920dca094c085009a4f1c154837301ee1c1c76e861f0cee3aba06ec37303a24f1c094408582e20134357815d07ca1adc06e808502de4f8c2eb825d05e21c4c38881ab022e1c243838bad26ca3cdc5b8416f85e21c4c38881ab022e0f943848707175a4d940948b7081bb01341f2816e810b013435787130e221c2435b870f035602149f185d704ba197430f8eb31cc2374477181930b722dbc214846d16b902163898711009a06ac0b8811702ba0f94386870f010a38ec72a8dc708da161c2bd845504be2d62042c04d02e20aa40ae83e5010a1c4c38881ab022e1c2406e852504be249a06ec0ed0e0e19dc0c64085809a24d40b881170d5e1aec0ae8327039a0f94154809901f611cc0428e5f1d0239846e4806f053614941d48e7701ba11541d18781085e096e4048832810b01340b886af0d76057419381cd07ca0214026815d07ca05c408b87130e2206ac384870f1dba2eb49b28b4104b22c640b0828c810b0aa408b80fb08e6026429284291da63b9c6f1806f053604049a0803d010905c610e815d809a0aa41c2851906dd021e45a8796809b021c006825b010e00340b8804d08961c343898395010e057404c8749001a366c9ae8d851b1601b40e083770532360408e82b3039636d423f92e2856700343a48d8500da3aa49684299801a365c6cd8d690e26) (q (ReplayFast.packedGroup 6 0x3a8e2af863b1d4614a271cd2550fbe38e417643e38c86196c2c883e30c4514a62af8528a5630d3c32980bb0515022e010808aa55b0d641bd4c07813e301a90fc6cd243d4aa67e992a5a2ea0fdc8bb52a3a2d245e430f918091331f7c44c52a18e7a097294dc9590be2289294cc6e1252f1cf431045df8bbe16a2831c27120c54a5610385aea523144c30c528981d64a0e01882329dbf3b7c2bf52818a22186293bc55b08d949ce32b8734a0f7421c83d81932059495e93593b4a4a30bb43e488b324bd492e00f803120f9492604d8f3b050949163cc87e8921f17b4487523f85ba0bb28fcc34d013602748fc523d8dce13ca719c5511c6548e68418193204948d6363835b23dd392e725870aa43f489438151e7915249ac381493d927a08141058954927b479c49e52138d8e484a90ec5910b55484e9ec91fca42314242c551fd8bf61bc28fcc5550355237e46f834d0349479e1038986a1eb17c42d54f3989461312478c09f013a152c87a48df91e2237c47a802f003e053407580e906e60d6c79c519b898a0bb466cc7c91095069604d802f003e027466c81a4a1eb12b42a2508985ae0a122e0c5c10d8541f610a828c9137226c3a550558e961e642d44d9388fa364a79dc01f0062085279cc09b013a3ce479d4f618db23d8279ccf392112065482a5047a4ae233279dcf3b21e93d063e48f409ec30c0c92f8f5d8eba22ca7abc2df24c13d462598544914700fc03f88a310113d3e391872503551fbe36c82e106a61fba7a5c02f01d205aa30cc6e30c3137d66fa87469e8f391c2614f438e4e0e627a0c8b30de13cee83e8197208d3ce60c88193205d3cde965815a9e670a9c797c1f304690ebe1d784ab07c11d0e03781e70e853cb62dc83ec9e5311249f6854d1bd13c8615081c526653c6e36d87349e2f190c73b48c7918e229a785c4a30a553c0e2f685af23f21bc277fc07509e93bee22a845320613bde16192069de71a343ad88ae9aeb35d41f34eef8c6e193c2234eeb88ee0ff46c5cd8b07d93b8e01f845501513b8603081528ee74bf43b980a89dbf1ef43b248bf809e22fa76ec2ad04653b6e26085029daf047409190209da70aa41b84ecd901a0dea764c06d25c53b0603282149d6f019401d4eb38b321ba436145ff81ce039433b417185260b2c0b885fe9d5f12142d983e89d5306d498d815e9d471ee4468885b0f5e196c31186970e653a76284850f07b53a6613f82d9822a0302169c2d901ca0b4a74ad255101d096612c865b23353a1e1ad91e523d61cda740c55b017606ba73dc48d241939de2c785aa9ce716f4737c79310e939ae3de88d09ccb1cf43944e618aa213520abc12d030905460ab802102a1397e32d87349cb3190c45c4e578f5e382272ac4ad09a9394e2868e3a9ca31b2c3a54e4f8a2e38ea725c7a703393926303865c87c716a43ef888a87b30f6401283e29c8f1ed43b24e458e76390e2b485849c7f1e6c2304e3d8abe15fa71dc54b095a135a71cc69f0b5138ce255850909ad382631d8e089c6312b426d4e2d86ae0d1a320c6450e8d189e32088b90f2e189a714c6eb09ed389e37583249c4712ac26c4e1f85ba0d641814e198e961ebc3144e158956135a708c43f1aa1383e3fd92552769382632d86269c0b153421f853e9c031a043994dfb8abe14b26fbc7b51162497a6fac847098937ae36a925e9bd312cc2a04de7a70a0dea6f1c5090b09378616182769bbf05040ce4ddd8f5e1d2a6ecc7b90a5d0d2645c82df26c60d226ead3d90ddd374616f83489b8b026404b8dc49b9f4f6492f4dcd812a024c6e4c1d90335371e9de925e9b8b16443144dbd8e7e1ca26dcc4a30a5d36d6037882726564ad49998011044936be2ad9251069a03ec6d5c09b0355369e392872708d5368e2a68544975b07745d680a69b3f017c05f4d9ba6464fb41d692169b2f1dbc4104d938746100c6c7c3e91b1735dc040482b80da20ac918815a9b0f1d5c3b64d85832e029a1b2c29706ee0d926c0c5970c5d35ee2aa81ae9af301141fb83e91aeb35dc03f4d7380a602fa6b8c56f096614fa6b7c1c7026606126b6c65308dd151e29c8546917b039c07288bd0b13165c33b45838b121c642c14d6b814e2eb40ef4d69822e355e02c92129aa7071c0b54d51896615242b4853e9a9f0414025845d0155341e3b080809a03010c04042b38b3e0aca677c5a10d8533a62ac872899b720a41f34831812e0a744184cd982a615640d54cd589561352663d2c704452d665ac8226998b11e43ed4cbb80ea073407d4cad806a05321c5c38b0e51329601f840908ba01fc651c8a30151325e0e7816a991f01941f04c898c9e18d2642d2b70042486263ec1cd05520e14187836898eb0aac16a4c6b8aae1ca2631c1f7042930360e88b6e8037077c3bc801a981319e433b8c078b2e18d2601c50b09561fd2600c57d093d2f7e1ce83e6976b19441464bad8ede1eaa5c7c87907bd2dc624688bc96df0ac490e4b59a6520fb25a9c7870ee12d062cb85d296774d840ef4b3188ba02a258cc419251d2c5e2ab84d695d713441ef4ae180720852566c57d03bd2a569118214935b1bf4306428385060a043944387870e0ce24d2c5b10c1524d61c3872892674d8c45c492d80720f72464c7db182a1d8441488c8924f103c04148c98102231600483e6918715e40ef8ae126e1) (ReplayFast.packedGroup 6 0x74726904b220a442c8699111017e06d4233846508d2444c1c6809908ea44240d3829525d50a0624882f900e6113c070807700ea0074392871b0e421c9c9c885872282063c0c8840927ca412c8829111017e02f423282812226442c1c6910721fe026423a90d31f2e0a6c41a514189220be49c887270e36161c46d8575020e010403a93e5228201f43b3877903be06d40d990d2a2830d341a780f101c245029f2c56927fd450616888b71f2f4f948a0823f22a522de00e88b6892301cc03a8f9705f23ecc0da811d26e24c7c3d6810f0936077c0c780731fce043c03980751f2e06d408e9371263e1eb403b8fd701de00a404b829b1d9212440ef818503223e9aa06c197020202a29d2c5591c294336016801d0aa24e925a9c04702022d4a6bec5570956136a17cc2f91afa01cca068d7d05f24334a094fb19f620fcc7d9541380e650448038407202950461fd900d87e64032a06cff928170fcc7fb4fe385363f8a9b2c077267f1b9c2e94b3b967601f217cc40905f146ee13880aa85f30ff46be82f907e246ec20889ad23a14a369b88f8b8ace1e443ca4d7d85f200a400e928d1af90e3699f838b871a0e2a6becd7d07fa4d941fd80731f164336a0582f89afb4d9417c8d7d00e63e1420890cd28171bf44d25409870a4cfa6becd7d05f1501e35e86b109ed500e32f83591e354ffe077802924f54fee3e482f2a6cb0be4039936509a23dfc1fe90c2a6cb4fec03983fd26c94fee17c8d7d21854d969b28f7ea7f31b0435a84f685f30be42ae8efea7ef1bc49fad26d05d94fc607880ef0e7e0dc29f1c73f0b090be69f183fd05f1432e0f6866a942349142d742f985f228449f184c907e2432a9a1c29b26854f9615a824322814f8e50882f907e201cc40e93e3219640529f1c073103a0fc41fc90cb20314f7e4638200a197432c9b253a58aa60f6a9c5c457085d0da61b48ffea64f08f499352a7895639827c1c0731f0610ca8edc1b503c5461e7a0923ea1974f349bd86029f1b4a9c2164f8781e2038416a4f8381e601dc039802d285a0216042848094230be450893909ee30ff48974d8f87fa44da6bec4d126c928462849364934b0fc430648d78d360bb2271c8a924d648fa26fc0772716461a264c40f0822476a17cd39105f201cc7c28411081e102486590cd21861bf448b8e3311fe0804454884509910be61fe807305f24e9c2888f8707ea137c7c142f980e63e2424d807305f20fd47c1890709bf0fc417fce3327310be603983f11f0e137c27182f91c664e649d242f987e2285c6c7847707f60bfc6be89a511ae0be45084d7d80e6043c7ba42ff80ea01cc7b881b51ee90be60398f7f27be01dc7bc80751ee235f46bf83a100d20be417f8f8d05b617029efc07300ee3de407880e105420a547c093cb1ef90bfe999932b07de005c1d383a526d60bfc9ef42f98b720a8c999932b07de005c1d383a526d60bfc17c93df8dde1a8c45353dd904a4cac9179333001e4dc27f8c6bd0d6213ca7efcff11fbd4f4e29d8572906f025441b53d18b1e16a2966c2a125994f363739376a77349ac17945d5a7720fba2e8c5d50d6217429e4c5571c2943e620091c096a7065c5a9504ba09643e40ca9058a097065c0c8904aa78f1b5439953c38ca602ec23853b99e8a10ba9dbc35724dd4ece1d1842ea75b22a49d5d26b05d53e8610487029ed33d9c7ba8f6303263dca7b3cf671ed206547d04f67832e06447b34b5381522d4c0a353a9a7363fe26c7c0731f160fec7c240078032001c6c74f9f80ea01cc7cf83fb1f2d4db69b6851311f54a563259294a74f4db4289939111f54e969d290c987fa102486453a580e64e8e7c283f31f054e8631c8728a7370ff420491ba9b2f365c0545399805a00741ef52978c863b7a372c6e5065a4a5a9cbc6e30c414e4624d8906a71b130c3218e46a2db0b141bf4d79873a35e28a0c07700e63f5c8a0824922d94e2e03b807307f2103c7eb498f858a263a9c4cf17270f4914175536f81e603bc03a936ea6fb0d44195537b8dc64dde03a9375895613ca9b7c4f3096615ca9a0c8e1268223ba2c4c5d30b1217529b6ceff01e603bc03a85730dc64d9e25984f28c331cf430c47bb8f7608aa9b2c029003a054a9adc65f0e654d5e1ba933ea6ab0d64932935386f21f544694ff1847a3fc2740c34f1d014d2693582eca6830884488533f81e2038416b533da12e42941278f76a677153c394533999b24ed299bc243047e453a99ac66b00320fba8aec0731ff208fc8ae533188360232996d219004608ca994c767104a0ff499d4365836e0d92993c2950cd51d4e3a98224a64b1af436081fca6430e741fa83e6a63b079c98dc2a304494c660a9814d262f156426a40db87d2036c11252ed80a64bb2957c059255d4c4e1569334a6231194987c3ad088d14e629c927aa61b49d4119530b8a4a05fa984c4b5076a1b0a97bc02302994bce14d822aa5df06840ab48bb8376048c0c888baa5db044c04452e9869e06ac6bd812d24f54b9e3a587af0c454b8e3d7885aa5c32a2452192df82822b7296ec077046a00c407d52db915221dc2d452d989564b5e37586c29d47192475152338e7e48ca968c055251d4b0e3728e48a5831a7c17752bf8b2216a28cdc6990d36466a959c4b309ed3a8e1e085f30b51222631d855f1d461a7434c88890c45)))) (q (q (ReplayFast.packedGroup 6 0x146c28b89d7078a274a13bc093012e47dc34282768b031604366863913d6193c50f8ddd0132025c70445818c72189c2c086510ca627c46e2859111161f7c298894c8c4f18e404b8093041609e43e386cd0e15160631c89610c9e25bc6e2859111161f7c49b8531841243d213ac2750f3614c44bc8653092e25ea298c9850b0225ec24c85311305160613a86850d92026404b86530c9e256c31389888a6314c439187170b011e6e4ad82c1127516062b4850f0b0114c64c286390d921d94298897b21d6260c39186390132024c3d987b91cee1182298d0eb130625fc3cd897d0a2a1c8c38b8639012a026432787f5130a262425085811b8a157444787b90a611e6e31c8095013236e442d87af21d2025404c8db910b61e6c31c809308c20f144c250eb92fe025404c90eb10b637ea875c6390f5e1264874c97b0c9e26146e289889cef025404c83b9078a25f428a910709a909d638b8639127609d44c690e91312194432790ff12b626144bd87d3040e17c43ef8e770b5e441448950e99276196c87490eb12b5441e25084ad0a5e25fa882c3c1078a25e4380897c84eb09d449d50ff8c72024c04b910484eb43fc2fd8639012a026404980970daa38244c486510c9e256c4c2897b040e09d43e987d1277a1f7c42a86ef252a16ac27c83b9078a1a7424c852f12fa260c4bf84ad1cc14416328895b130a081c13a50ff8bf6222c876d3bd040143ae31c80990126025c13b87d10f2e3822874c6390ca226144c48dc50be24ae444b868ca1cb1784103864b1ced43861538238a1bf50ac00180131ae943561ef93c907b943360f98236a0b31afc2e94eef9dde18c2805c109000d1d4e360832687d70e741f5418d84d20632003c0070ea5400e2468fef83a215ca7cfc1ed25e534de31d86450c8634da695c5ef1f3d17962f785e50bf2358a694c3fd034d2f4632f865b1a51207640e85e30bf62f4240ecbd30bce34aa264c4c910393f8e08b82d6881b1324206901889930ff42644fdb9f3e349c2fd8bce9f3f17f42fc8bea913322643464539827614e25b7c07302262dba6b9c1131ae53e6e256854082af072c0ab4f978d8621e47c9c59b00753e1e36a92850e653d9e1cf8453085d14f609d853d24f52c6e24493d2962b04cc95b4b0396063d9c58a820916353d9e102820716512c0e5818b0f04162c1218fc09f00ea0c7c18c92750d860ed401d4e73804a0eb498c4e4d82560c2c0b54e178dce173a339c1cd06e119c633880f90ce536f632f8735119a1fb43f983010d3e16f25d6c58f1e2e197c7394b3b8d621aa435b86bd24ea0a9c11a494b873a11dc6a7877126560f9a483c1172661236e32485a891ab1b5c2c792db0de10eee48384fd26da245a06bc5b9263501a61dd806901ae0ff403a807307f23e6a1edc55b035d0eee03483bb07e20f6c4d68f9e80d3035c1fe806885ff155c26d42f981e603c433b406985fe01a41ed80d705f20fc446a88db1296147246dc13f01de03840398029003a12ac26d85590aae152c46d8187017e3d9a4a5c0730dfa504246ac06911aa144448b48d585fe17e403484f905f2047406b813f1c6623fc37a88a9108a0fcc23b84c30aea01cc48185692016070c94644c38946130a45bc73323d6497a17fc2f907e2126c17f89069157079c9934881827e38ca437c38b06711d1629d818689bf04045d64069877601a2248c07509ea03cc077849080d3035c1fc8068892338ec2b9406981ae11dc03982f91f6a01dc7ed83db00d20bd417d900300e6035c1f883f30936402448390cd27e2162a034c8d5036a04740348491021e4c52248c07700e63f6c14a82a11fde502480142ff827e0bfa1edc3bb00e6035c23b82f900ea3e4c08e8faf11aa06d4087888100e601d47c981b500ee3f4c0348fe326650eee1fe80d6871b06d4140c11d26e109fe0e19370834f102420891d081af124417c807701ae44bc89281a722520a047c3827f077609ec88d823f01c2007405f8e7500e6113c1c6894b0aaa12544a843bb9f0e09fc73a8073089e0e3423384de850301d486a811d00ee449402083f100d200b400e9059012603fc140886f0ee2029c054826708a222dc88d8e8b03ce1d8c3a287850776051c89b84bd07b521be140807521aa047402083f10f0e051c25e939909bf102489b428181de00a40c781852095069e24880d700ee449412188e08243190c38540d785f2124402083f100ee01d4726828109be035c0da81b721ca437c8708409081e10440d3824321d243ac87687610ec61bf497f8785273212f40a380150242088c7b0891689bf124417c810700820fc403b80750812126c0ef87ad26b21e1c43781a721be137c8c1486f80ea46a487084dfa732047425e8146850339341408491020e0be40208073089e04fc07880e100ee01d4882849b09be3c548bb90e527224e6c0da8b3b0aaa35ec8ae886f1b7a4fa226fc49b092210442078e4d05f2041c1f8806921fe06d426f838503be1eb498f88ab0189137e1f882f909223934204841109be103c87f811d26ae385a26fc3f100ee3e5c26f50ff80ea43fa70bc107008206d470b81dd05f61eb48e68787028e12f49cc51059c9a236a87fd0eb135a43b27cbc9ad2311393617c818f092210247cb8e4ca1a715342364f9781de00a40c24e4d8322063c0838073089e038403b807500d2) (q (ReplayFast.packedGroup 6 0x1f7c404544d827e4982a25c16d035151262868e14a88f180412e46998d3214aa888c74724c2211c888461b8a26186a60cc63b183118962c88624a70f081c526521da70e4872a22ce9505d9510e11085bca8830ee49f451d3865e4a42839c6c925710efe1df91d308aa41caa1fc1a9035650f602d8152a3db47b492f54258c8e178c32f9424876f12d41db5273a3d249ca652c6c7194950ee2449322a8731e14410543790aa14aa0d6c05f035950d632d86dd0e6550ce3a788cb0e7150c62448448a85722bc3ce85bca8530b749304df78db237dc261542789fa13fc5645425858250526dec6dd1b79508e15f8378a8432bd456784fb15c5507e04d809f08d923ee03488fa98e31b1c63852618d9a49828e8d32323a213daa0ec3b70075506e0a392c503bd47c645c885523e1506636a9250911310a444451a989421a848d45417a6a61cd2a0acef30401504e2ac93e989564fa28d4d1a909b550460a08e76a81b081499452db8db24b6aa04c74f101a0dfa9ffc20b0bda47ee36a91faa7570eb42264e198956386260cc6470c8630628fdc20123f622a434f93aaa7f7157c9a853f183b215fa5c8c20b04122e4270cc50d1c314fa628684d4a583495496053e58dd2166c36153d9822a02f2792c6c71e49373e3638dce9bab1b1c6ea53d3827e06729e1c3ad2763018c1ee4f25a5b61d1c34d8f24a75b08145f152ad83b24ab29cec54b095a4e66032806109b54aee366874ea307460c27645938b264aec3334b8d841608245c65227a44e4afa333c6670db61cca885c1d922154e4635286a90b9d4e261028bda92f3045c4bc537b8b1e1b5c9ce5373a48a0bca9b6c6d525b53d1e3658f46a51b4a348f2535d85e60bb4350869b098e1694378535b83b22a1a973c6d725cd4d5e27e92daa6530b741755327a7f61c2a2c9c5930cce188a98dc4fd0282444a98ac06913214c4e0ec887aa5e70d6443d487d90fa21fc3e487b525e60bba985c4fd2227466c889510b86b2442a979c6a1098d461e36b85e9230d4ba60b68de8a5cf177437852e38c9223526b5cd6b098d4b6e3668dcea5b3107402c8424a573164431e9295a44e16aa946c2dd27594a162c8863d25cd4a0637386c2a4db1b842eb526383b22bba909caef0a022b2a523c1d9148d38e671c8746a3ef190c46a4dc78ff61b546e351ef86960df24efc06913bd26de03489b6a3d71b1c366898aa3a303dc0b551cd83920dba884c643221146ee01b802502a546a609f82eca3131b3c39d8728a3071af42e7515da762497a8a0c6dd06b21cd289bc6e709d93d5e37385d69c331b8c27646918d9a3d5a314d3b524da0802230c4610d221a4c31492e30a5d118645c8e1910aa1182894c5e3220a43b687688cca24b1af435884eca237071c0998186a227497c6c2c8a924d621146c251118d42131237ad3ad0de9442e3ac923ea21317b463848d78e9e1d1c454925511ae1bc2883c58f0bb6190c82a4e479c8e131a882c6db26b543fe404868d047a16f287ac6e30a2613b26a5c65f1a95132625b86c2881b132420650eb8d7a13da874c4b702ce38a2867c141146d3e1e35e816702793e0e0b384b702793d9e01282149ccb0b3c147437d8d9e3992144c28906f937466e892630e05231e463925e9eb70f4c23844e389c64792796cde723c93c9692a82ec98c31b1c3658c609e37197c78d4f218bda3c5e3a788a904013aa60368ea89dd70504520497780d225da693c4fb09fa349a743c6430daa484a6a9c6c91aa539de0ec81989c9704b40aa4ddd9d0615ec7ad4d538c7a354a6e2d08f0af6433a6c2c4c51ad71a841764d538b22386266ac6cb0282392a652c6d51b9d32163218d6498e34f6437a4bad89fa2a3a5b7c6430c7631c259dc5db27112cc62aa92e896371b747434a0f820235aa461c1b9118520c60de883085e3042c17849fd8bb62eb246ac5dd11a927de085932893d701bc79049d7820e077a4e9c10b1dd520ae0e1882a888b042c22245318c8614c24c4c09b16dd260e02491ba92f30a9c99648898cb622224b7c1bf2615259e36892d892c712147964961820a2cc24adc0471b0925360828ca48ff30a743fc493b82b23c92416c47d1059208e01f8822926f1b1c8f7491588ea3d9a486c1cb1635222e0e58744892338cc2484869808e503242dc55b278521460e693129013176c78b47f586b249923ebc1d110d11f4e0998d528fa3045c64240c580da0312240c0ff101110ae384818b006e1c1c94e80f727da072402643a98e0e03c401480ef24fa4a7c03a807307520e44091844f005a1c2407993ed090211f47c1807708560a540dd804d26ba4dcc1b94539839614e23d9c5c316751e6e286937a8c4f1cec94045478396151a2c0c5b9000d118634e852e84f3142c66a4277812a025c6e8427584ea1f4c13a86cd0c72214432882750f6615743cd85810d9a1c8c38b86390132024c24c846104f2125c3eb858b09f21f4431389f912c627f413b85ed1f0d1f5e2c0879b093209e4391871724211f4e3cd89148fa30f1448647b384ea1e6c2c087b3093209e23d9c7230e2e161a13cc5810e4618e404c8093012e284c3288967141e082c13c87d30fa21f5c92a88550f6611841dc83c513ee1fd426d813f05e51fd604a8099094212b42978a008f37026404b879b1c111f1e0f982328f3718e43668ddc8c4f) (ReplayFast.packedGroup 6 0x1bc182552b887e368a10bc2af0471030e03280c3042d54a60328216a8db1ceca36461b8dc6186aa93c6bd0a8215141da9430aa4b12242234a7194e213f453655238cbe178c91a53ff8c8e4ffaa90c7070c9e0df2a8fccdd06b6329aa8ec4b109a91e763ce88ceaa37110c29f5519896e13caa8bcf1b269a202278bc6c71e2d545691084ec9c03232c70055138e76146c32e51a180f2520c8d055118b7216d48e0500b852a402a823c6dd208e49920e9c06b03a5543e93a8236aa1b026c1428938a9df010408f8191020e05eca77807eaa17070c140550989064c82a0cc47726414fd623e83a307cd47de08f81b302f5275e2bc81b913ad47ae0e1815a9b0f0e741fa84c1078d03164348d87018927b64f6880c9f37152c7cd50ff821202023a1c23f0e852cee1048b3a9a0f165ca824a2185be506250dc7a51ced285e37189cc93e70d4c4cd462f884e18ba4f6c7e51335277e0a0923e939f4b8c485499b85be0d124cac2e10601264e08381dd26c201fa4c5c16d241112463718a171326262c37186eb13360b744ef850b180612444f9813f144219249304993942e1b9c37586b301e603bc47580691326265c4ec850b18063bfc4f685730a96286c32492da93271acc3758a1711d601a4369899313220b744ca89cf1afa155c09f84d509f249424e7ca1711d601a44c989cf0c8a285c37588eb0d66264c034899125b603cc077854b0ae63bfc4f4c4f9194926564c983b900d247dc4ea49938dd603cc077850b18063bfc2488573027e39541dc899305ba26544f493f525cd26562a586b30c8a4b6a4c9c99325c6265250bca170dce254468389111dfe157447f84fd0cbe22da683c6e3122d285e37189170dc647ac27c91091215260635f86b1064d1d0e02187431a0d25464c08950941b0b841a983009303260450682090c864e9c50b85fb23f51fce2c786431196233446788770fe61d6c87f54158bf60b043239414aa0b1944318548586561b0427949fd8db627f24fbc47713ed51b637195049adb02ec6b652bf8aa651b24c4c63d257d260e0e889888207040c4c1495b8202256a1cbc549072d4f762a794849cab152c72a4e73876639ca443c191110d4f1636393c4a52f1b2494b484980da4f7206bc5b91092035aa83c409008a01fa6bac9f707fa48bc40a8017000a35d2167c2cf059a03eaa82c5110cb9540e02a8088aa030b1490354ff82824ed23d0c7a12769379e6f386f0a88b5114a114d3d8c76191469e54fd8abe4992732c0af1cc953ee02c928e9b5702746d554f98136027c23754f7813a027c2a254f582ce13caa79c167064d53c608980c0a9df4bec3b154ed8b9a1b0a6bdc34d1af553ae1ab8a90a9d306bc0d5812d1dc10e5e2b48de8843310cc10c8396a9cf0b7ca725195a3d21a3c39b514b8d361cda264c6e709913a561ab8e94a0c74654831914aa9bb027ca6e54e586ae0d12a71c0df01d60b42a70c339064552160c19484a5af12cc96b519f82de150a8afc2ab0c6141be8af906f04e2467a10cc21904d610b24b0c04b12c1537e0e4927a87530ea40d581af013a4b54096936900c60134a6ec3ad0075536e9b8800f0fb5536630f8260a5ab00e401a870924f64b5407b94d7a85a0132a6ac3b3088d1d663ac82ea8a471f944508523068931863668c60a9a70ab411a54d1856219eaa67c6dd1c3d508e1ab837a9d2b508c74a87029ee33dc47d754cda8621512a65c1810a81532602189d2a9431ba4a5d86c29933528464c54c7808201fa99bc1b51d913fa67f48fbf266e44faa62c20504a1530e0e884f4a9830394071836ea333467c8af8269233152fe18584f2a97b0fec2088ff8a9770b94a5d548d80ee03c4a4654b186161b0a7f4d4b11fd152ee173803aa9730abc11a54b7958e13f456451ed8daa47b245bc6d5116d52d619c821ca96715642568545034238ea64cccbd06b63262a58c249047a3f4aa57cffd23434684121917ea95b1bac25b82e70d8552ae2ac84b10076052426b484fa00615cc0e7884ea9530b7c37a5277817649da1a4c6cd0691529e27e8c7a9fd345ac99b8fe8a94b0ba443c50df80e2437aa51c06302a53236658835b191952861ac8357190d527e0b48e28a93b34242af8d0ea9371fb446654998aaa4622a4bc12f02621b0aa41d48322d6091c7f44d6d8ab635b2a4ac2df05ba31faa49d1e70401524609681aaa91f0d5c78d548d80ea03bc1b78320a91719143855489815e06aaa43c0fb015e2cc24a4c2c51291521625d8540a90709141278fd2a3ff1b2c6dc864523fd43b687693c6a4374e043d4402d803a00b403983e1083d366e39d858a886f486c6cd843724413c863648f20a9030f0c9134a1194220baaa3fc55528fb1cfc2c5547b89e6325c27652d9884a4b6490c547981ca038c1b8547786720c9a629c5ef18a551d61ac8378a8e71ceca38c5110aaa162aa37c6e10e76146c300865ca8db1cec28d858aa8d7156426b546989fa2b7296dc2dd28ce4b6a8e8d43b23a1519e27c944d09ad519637386c31f2716647c95463879e136aa30c6a10a55517609f945ca8bf1b2488448c78daa231aa2ec3b909b9516e2858e14a8b301941aa46258cb617c43125457a7de127aa2ac6bf1c2d514e42a8f0aa5731f643b646258c961b243a788b92572225c3cb868d04d21892a28ccd9098d50dea1b87e2a89f))) (q (ReplayFast.packedGroup 6 0x3f3c30f8fe08bab3f9430f9004884703ac018823b013e40047cc8fd920ae0bec4cc43bf81d603a447a83bf0dd20dca1dfc9b508460efc0ac85d90baa43ac2e745d58bb227842ea88f493c303b40758588936b027c04e852711ea27fc2ec870906d203b407580e9013e02740b787230e321b9c4da8c0907f617444f08fed0c4127fe04f809d0bb215242a286b30d7a173c2e985d59fda03b4075809f0bb2302438b862125350efe2d883690baa0efc21188f10a3e027c7cc83a308fa026c7b28033003e027425983ef1b4620841f0880327163e52211c36901da03a42ec85731416108c28783fb13c10efe2ec86e709d213941df8a0b0847108c51249f58326077a211c5d90bde10944f043bf813e026c019801f013a23c47a883971b461c641f0865d084627fc50c89f513c213ec1df45d58baa176447a80e9005e05ac07680eb0dd20c6c2c445d58b620da404f809d1f1e3e747cc852509060e8c2ea809f1f32026c22a8f6491eb23d494d4f6da6560fa2515c8290e65282e07680e928da15ca47ac5d911ea1b8407680eb2512162247ac5d90dca28ac47a8975803e00c410a809d06ae27144ba89470412282a515c01f0062085404d8f6d1fca3f041368a2b1f8203ac06f824b05ae3faa515c0eb01be0b5ca864a0b9f460cfc7dd49b58066007c478854d12630f8421043698bb2564c1b48ff912621c8c6038a2a92633f5ca7b8a0b013a3e9c7f39013136a24c419f8ffe94573dbc5154fd781d603a435986bd0ba64b2404e8fa71fce3f5c7ff4fed81d603a4964493181d603a44da836f02e647e44984fd7867e26d27b7cfe7013e403c30f901701da03ac6044369813603ac06f801f006217641b486e5042a3f0c844809b1ede3f9c13694e31272092c7f643698b62237c075803104663f5c00f95911fce09041b4934726850da67f381ed013a3e9c04d8f6f01d603a413687f906d1564eac985db0bce2552809ca25089e03b4074809f0066007c04e901302de15cc2a688f113ea0f844ff83c5200d404e04e8fa7013e404c50585278966149aac9c95701d6007c01882351fae0904ac8c2151f85563e32d9414aa7b00dc25c8da32a7a14fa7efc5f51fbd56361e88470ab170a34ac4c115017d561e31d8dceab0b1b1c2f1889a93db0d5c4f69422ab074eb46db4a9994f22a640a08a32a75b0ff47a4422783ce08fc1134f418db23d049944c679aee0fb25fbcba318ce081c5fb4ae180ca2b841ef4b9197224eb460b557f84122c4a781c6431e050bae34f82eaa8971b3c306522ba5ea2132362d56d0d8a1b3c54786d115c6130457d8a65041248aa743ca4d1d0e2a22362d44b2ada1b14abf544baada13e409f871f0e421b449708add097e13f457782011152215cac0855d0ad22b9ca25852aab031a9435584ecaaff1b5432193daaafb35dc9fa557b83ce089614a8224aaf31dbc43455778f1e1ec2abad2f5102d55ce90793f4aae311941f04d97820a4fd422a8d96a44f163c82a4de78216541a6aec63d244d352636c8de69a4f35246938d5c9a4313fcab84d1d9a42349c68e55718a023502ab7ca8f04162beaab6d56d2ade17b452f556faada1b3c532556d8be21b3c2fd8afa9b0f013c6c3556b8dd20caaab4c5970c61559e1049492a98b155ca9054438dbe510a9ead17f21ce0bec8db51fba7aa5312674c6d1069e33a21d9c3b30a6e4fb28ebc1570a7d45c636185d724ea45c2496c023125945c61568315046545168eb8e149fbf08248fd4f5d86b61b642f489951eba08027e5c4b329a9265611089948df71bec7ef8fca8df71bec121823f22ad1bee8a2824922e10e1e37d8386a35711dc23d91aaaacb01ac084956385261d329ebd54b04924f5aab0c6d10e12152c394555f8abe4f1aa0dc11d036a506aa8ec7230e4e0a2aa78c5592a39490e02994f0a3fb535c1d6804ca3bf12ac70a84d500c6490a6fbc4fd1bed476671985510a12475e03184d4a31b0d6c1708342a1e71b648fe4e8d891a3a32822c6cb0d9a2a0a820d04121e64112098c12d026215028c5c55909b5443e0d981b9036e443a820c197208932e60cb81912081325665c835b1929160624285808e6706dc0878c148d33157c8f488550d321cca8c2c55709b943de365874ea11b415c8c591d70b72477a82bd057230a16cc8c650578b6e16d48ec5049a09206540c89056a09341240cb90f6a1034204819508baaba409a5a0c677168219e283fd07f0326422a840d08d03264202aaed0790326421206bd031204e40cc24281e7073a0fd406b5045a0a6064482250f3832a43caaadd55d2ab62fac2ed8beeaabb17ec2f685e317cd2fce5f98c2b040a2ff25f9c209040e2fcaaadc5f10bce358a941d28301f5552e021954aaab3010c03f555780660f72aaad223273d554e1a681aaaaa3122429d930ea027404c292900eaa9f1224987554d8366264a9ebd3d70595552e124807caa931de40f1554785421f6aaa2c3a308fa0fa2aa1c03f00fd48462a89210aa8313e46e7553b804254eaa9fc2e1068954f60e58184aa7700dc1ee54a5807200dca5247818f021dd2a9cc057042952661a7865129312b360878accaa6f039490c5535aa1e08e409b80f502d554ce08b93e6aa6301540a9466b9b6a0fa400980190cd54d4e78d82c526a554be1558f3d241930061fc8c00a8630eb4a18552d80da) (q (ReplayFast.packedGroup 6 0x3d8c083902f036203d4815824f201e0bd4748812906ca40a419f903320424a0c0e59038a01f3d8c8178377052e041c3e39025201e4f5a420cf63020e210481081cb207240bc8199283820e06c4201848321be2ebe14e902890834a040d88f63012a40cc2d9848508062ebc420824d03e64092420c123012a06c407a8840a5030a7c81441d38216074a777c5371dde0eca783c5b11e0d492624490389d5f045c7579218a47349244124eafa03e408c91c8059205a0c3481790312076101c811810f00da045c8198477073a3abc99590d7205149b61538f330472420481247bb88ee20f499593208023070403682fb00224ccc9b59379002a08aa008c00f00221eea924d22f02bd48e60da81b7203e0c6c81752038b8e40ec07380e301ca037c9018f6321f64022901c5c72076093402185b113a640ca8f8d2c7010146868cf91a0a34b4b2ca0251a1a066408c08b8f6301fa35d28cfc477206545860dc9022a2ab40b44b29024a2a720f441c931f29b5452604f800d206a40ec87ed04f206543ee039811701f543be0c78184a1d706dc14b87daa1af025c14e9332a1970a6c8145081847e41ee8168311204d3ade43c8eb6a0b740b4188901e9d5f0fa475785b10b6e40f4813812729714166345903aa09f412c08783a300e211d404c8073209e40ac82685d5105e4ccc0d881b7037206d40d9902f2072407c810809d08ea1a1481e8c0d0bfe183c21a851f2555415ea0781e2a09f35a477d810f08ea241c81b8c010baa20f2826c2932051412e1f9903100b20fc494750178d0a40aa807c269205140360f9828508ee01c41339023021e40341a5828d0e4606bc8079013870a40b2807d029012e079401a902f20023e3e14e818527823e3c810500d83e654cc14240d78b76409c06b87d120514026345902aa00b042c0405001836e408a7ffc31120593fb624283ec9fd70c348164fe7812e432a7f2c09720513f6608882a304860ff42c04fd78a7649ea7ead32b07d93f4627283f9206d28ae51590229f9f1a1481e4a2b83661f4c81047d18fa240ec120816120491f468198d692062045c04b82a300de16e4242839d204640b43e8902f011a0fc451583e89f8316e41ce848507dd1716707899a8b8317142e04fbf87e60ff48044fbda84252dca13850115b53eee51e8a4109fa29227dcd04120f5325667e835719a132466488c9306b632da648c35906ae3202646cc9506b20d5c6414975993232341ab897506b2529a646cc8d09fa32441ad8cb49b973a6c22e8dca83bb041c0ee4fa789fa310c27e8141169d33fe67f8b5502823122538ca7114ed3e96a5d8e269f4705a47cec6eb09e128be5368a2f0282299a7ccc54f29953e5622e845320693e4619f82649b5b1c7c38a86cf0da2161c28e4da59b4a3d2c6d64a2994523c727c7d3450ff13dbe0da815e914703fc4514f6b8d9e0ce46eb4f6580b605527a5c05f0da20eb4ab84ef7841228b2764c6cf067237f26d1ca4d14b20504516474387461d0a514c6c51bf9289e799828c944b0ce47134a1d8d9e0ce46ce4a198d9e0cc47914a159d922124505c01707cd281e503916122fe08fc7fe4a07940e091c1208fbe940f44fc1268fd293ff520ca5749efa9d62a4a4f0c241048e3f324edd115048e3ea24e4c24d04823eaa4dac59724d925d61ab835918fd25b652e8a5303b228b247ac57311ea03ea37dc139030919ee37d89750cf625b437d89750cf63ef24d5cb9f171a2f1a4ccc6e30a1a19724bac6fb049609341208fd092db09147dc495987fa4032299c1170119118e23185332a9d255e31f91f0928f0764938494189564a0249cc14124c1243e21490fa801b243c00648f58e1203b4074809f013a467a418c7190e3636aa3aac26d04d6425a12cc6c92509083e3299202837707fc14241a78c8e3bda051c2df2889009e2ec8403034d003605180eb01be4a6c418800d05ae4922006c8e3001a20c406f80eb05a20934127806b013e026c048801f006202741078027229e455487e915320b6452411a8311061a11f41d1840301fe16c486b915107d206ec14e8754832b48e483b416fa09a43bc0ca9082801b20c4197800c804f03ac06f801f00620b44107867a801b009c07480ed01be03ac94188310bb20dc49cb85d9001a03b407580e901be027c04d809d0e2e1c6438d873b181205bc16b86330a860a2c8d080df01d60b5c4a3894104b224e2418c5d90dca237a33dc247049e093489e45f783b250222ead32b27e9108e0ca904e877f412c840425986ae0b0c12c91a5142a157c50343698d6a4162052d0250b4a40c2051c0a301be007c90c40a381460efc07580e90bb2029451489ab0dca0dbc4e4835701d6007c018823512ae08547ea82411f81029605183bf06d217642db80a50bc2256407580e900621b941b78235128225d47ea40a581d603a40188a2513521b941b789c506ae08d47ea40a3877e0da405185b7145202942ea8a2701d603a41b984228bab027c31987170bed029607580ed0cf1028e07580ed0cf203ac018823b013e3f6423e809b1ed602747d28fcf00e203a447a8fe10b66289c31986510c9e25b44f783730baa029405188311fa917de2db8a1d0bb209744ed85f712ad175604e8fa501d200bc091816b1f21108e7a580eb006208ec076860f0cf6108c2ea88f50b6e26641ad89aa91eb) (ReplayFast.packedGroup 6 0xa9c2dd87b300ce438411a803500724684777831f203d21b623b807b1af1029681990312046004424482ab21f63d8c23b807b014a16c46bc40a588ee01c403d8b71205240bc04b81b7053a0292433c07b206a3e5423a849e9093147c2b34835a0461726083807e876745841fe807b090a01c414f80970e9a1f6c60a922f0ec220a41d985c90b72409c79990e1204a0bd4021808124da407c50591ea8b93025c14f848500e201ec43943b380e201ec60a88291e0d0d7e03d80711ad2408c81881b907e64cba131c2a705aa099c32b87b31b863704244818d206a3b14410934510060ecc2e49029053e187c416844504c60d7c0ba902f204214e48b843b3846a40a40f281b1853e53620c6c5b1031a409c15390e105ae1814196902c831b16c42dc8e7b207903d642483e6814b4ccc9ac950680f7043c8114011a06601ec8138011203e073481782a10362071c81080952046043c037818d1ec60ff423b9333265603dc07a80a4831b0ecc0c647c787e62f7a1d9c4770022407c0e39021012a06c403d902700de408c08781cd205e0a84999932b01ee03d41f880a587da258c2d8867920790046811810f08ee01ec813806f0362038c6ba8f63002240bc0e49021012a02941d9933326560fb41f8808c876701ec094d0cb204d02968118477021e35d47b180a5206e01ec81380e3025100468118477021e35d47b180a5206e01ec81380e305420044094c5b7266240ea052d02307f211dc03d902700de06c4087857d014a1e5498f88290f161e3c1f383ed12c6127c28380130c8a4ccc14a9584814b01ec8138f6f014a04a21b2c5b720650636071808c82c7041c811412985f640ba093c10d204502960d881cd039220d480f407d8212552a03dc0a500f63d8c7ff812680f704a40529023020e071c81081cd205e01ec07180f500fa1d843b493810fc2058c11981e503e640a4812818d0ff2396c81541639ffe0292094c0a501ea03bc0748dc31b82010c0229025206207cc11a82330dd20c640b18eb6814b04a48198365024e0bd481180a5207a407c757902b021a0ecc33acfeb205d0d9609382f5014a40f480f80e301ea40cc43385b1046a008c1b280888253407c0949022814b01ec05280e30046486433a43ffa0524094815828504d22e2a094cf6300f6041c3e3903d014a07cc8129029008601f43b087690eae1f841ff902f0252063474843ff83620ffa41aced726e11f1e7b1810700f606c4396883510da000c00287c690db01ec41a8107036221b403e800f1e6d21b6035807b0362041c41a886d260a408415281c9205d049e07180f5265901ee07180f500f64cb482d8ea9024e01ea754c0f50466008c071807b01120fc48119029012e08e42d881b12066043c23b83ed142a209414e922f205e0ffe9b881c91dad049e09385b107fe171c81e903310cf038c6ab903105ea408c242839d021e0fcc1d983e9205e20940e481d1245e3b5c8f5903887ff08bc0ac903b1d5e40ac12595392049049e07180f5024e08d21b2d0230836355c81b903120663dbc918941880f703d47b1807b1e5e08e48129081203e40b4186836480f70ffc81d8f6300d606c407180f50b62171c2e4903d2066121403d901f039a071c817902120460a9404a81071af24f04818934510ce08cc0f290290ff2099c1608bb585aa40aa433c0ef01d2370c6e0822f21020c640b18eb7204901ee1ff903b0b8e40f481984851ec601ec7b180e301ea08cc0f99025049240ac16b8f63205a0924815838506cb0d94811407ba06640f42d881b105ea057c3ca882907da0fbc03d8013002e1f1e940936a87ff3d8c07a824d204a40b43e38311061a219a052c0f5046a171c81d903304660bd42d881b101c60ffc0528f6308062ed481c84831ffe407c91c83ec976b073c0e88867a03e04a481140a5a07648649578057014a297a1ffd03301ea08d42e3903b206e0ffc11982f50b62038c4338bb52072073c80f902302523dbc90c879500b220a41f59030976b40cc07a823309062ed40b4901e90cf0734a6146759ec606c40f9902500863aa433a902f039a0724811901f1dae041c4334675a04640a414e83511ec607cc7548097204a010c03581b1020e01f498287690fc206348158f910cea40e481d81cf0252407a7c8c48320653aa6812824d04923a4681d867520552ed60d880f5046a08cc2d885c705ea40cc81d815f07fe21063ca882907d920d617a9029053e025c07a823303e6409401181b101c620d404483f1206612140878a14906b3d8c41a872d890a40ca1b2c12920763d8c083902f036203d4035836505ea1f1c11c90252052171c819903d090a435c9ac83fd2ab10d96094903b1ec6041c8178365204a09248158675207a0ecc819467581ee038c07a85c718ea0b5c33a834b17690ece15284851fca3aa21b2c12920763d8c08380f503e63cbc81985b10b8e40f42428d791d8240c2094cf63020e40bc07a812906ca093481287c71e660bd42d8903308064a0c81c81cb20421cb43ca922f10521d9c03f800910250d960948841207a3d8c083902f036203dc07a806b1b8637041b282f50fee40940218217046601f42d885cd03ca40a43b0935924ea40cc14e90d72702364c241903520720ecc0e5860f1f2240821b2cf63020e40bc81984032506020c81c876103961d5c39690208253)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c7b18403008611cc6c541bd800a40f40338f6305460bdc81984850806001a002c00d00ce3d8c00882ab01f601ec208848b206640d476288290ed6001415c8d930086409479981bd204d0ae60338f63048e09348138f332049001600680671ec6122c81a90331d8a20a43b5848d2072104403d81bd204e173403f80671ec600646e18dc1000a01140219031204a1fdc0f98eb705ea0c6441541bd80ce06f47b1406787fe16c42908067057240aa033c06720b10ffe033903b07fe40cc033903b0cea409c2db9009057340cc15c903d00ce40ec006902300e60044155866b01f640d403d847707f612341d1903907d215ec995883d093e3bec33bc059243119d681982b9207a019c81d8011055e52e4290900d0d162ed2290c06720760ffe08b900885fb492481a42b980ce0bf206bc1f32a71019e819902301ae407c03d8067205641340529037083611dc0da83ff057228521ffc0672056413406b901f08ee408c0da807b014a40dc20d801301ea0ae61f994fb2061029623b81b507f202940098a14814b0fe41ff4067a046452405280672079029681180110cd619da033c5331ad2408c81980a5209e40e4033903481af408c00c801101ae06e40d99039204240cc8278fd72069035e8118011057240ac6b4811722921cb43358675207a40e42728489206e019c06b852120491cb68118677a1fa40d233ac2b92056408c8a480110cd640f415c80a5205519ae24582ab21f50ae681982b9206218b602c8b18857311dc826902300f60fcc1ce862d09ca40e42bd82b88c5b0e741f9902308ee413403d90370afa0ae681680712046006400892b7205e0f9c1bb882526561de499981e1012a0ae21ffc1b501e90e9623b83f311490c768199027052a01c403d84730d0a40f4245848d206a40e404c83a31d220c721a0d03d091640d424690391d220e8c04c807100f611cc8148293063b458497842fd8d0240ea15cd0ef2041056e0ad90e08477325c81c415ba05a0bd4188830d203e056c8174229808620d20dfc243024e22120bfc16b09c2139ca584129855e171c96e4019a06611dc8118fe500f6006480f812902364cda014cec520690066819801902fe40f41579027055640ac094806f024e00a40999021012a06fc23b93c0837f00640bf903d05560ac40999021205e40a419f802101ca40ac1579027037e0ffc0f68035268a0d043fc41bf848648647b1417f805200640999021012a04a4342902b054e40a4813817f0f6e06fc2d893430fa23d8c819902700de12140b193c0837f0064342902b054e409c0999021055240bc814833f206616e4558417f8266408400c868520560aa48179029067e0a9c81381ed005203e4094811b006e4d1497d826502fe183c30f851f27da40d2014c133074a408200cd033003240f417e802f0052004415c80fb01fa08ec81381332042025409485b9090a408c0d98db52669006615c86791b82370c0088135026e00648178229063a40d42d881bf20650c76316831d0d8508a615c8676837f0bf4017802900220ae407d80fd003240bc11d902702664084094847d037e40e411483a58366408a114cfd10cd506fe04a81bf27d608a217ec02f0052004415c80fb003240bc17e903d0d0a40ac816830f070a51e217ec02f0476409c15c82fd207604dc09a8dc31b82170433c431d863a0dca15cc019205e08ec813806f0266408404a812908e601ec81982b90d0a40ac63e902c857340f4246848b207240d40df8e9105710bde0b18f6284570c3c51541bd848e020a00cc1332042046c00c822b25fa06f4246848b207240d44b7833f205106f611592fd003201ec09990210476409c09b8135005e370c6e082f70b621704819903b05fa40a40de8129023600dc0f6833f1fce4d0c0bf847d0f6e147c81a934527da183c13242fd80220914123902b21f63d8a17bc679003108ae03d8133204206f411d902700de0254094919f0e99006603d903d026640840de823b204e01bc04a81291b7e19d439693bb26664ad499590330b723f044b183ef20620fc400c83a7074a08ac17e82f729f640b43518f63114e100420186ef206e40ec37e8afe8ceb1b9c81e8133204206f411d902700de025409b81350252046c01b8dc31b821b0c2cb902903da0cfc33a82650c3e40d4396874d25fa05fc28f92210e6240e233ac09502524d1439693c084773ffc01a8232825304a41488035046604a411d903d054a19d211dc1290522046c01a8e7b091a122c8199039206a214411d82f51d222ebc80f91eb24624fd25d7c03502520a44428823b06362ebc8174e9187fa412c7b148519cf616c42459035091a40e481981290522046c0089029053a40bc1b9885105ea20ae415901e9cf704a41488029005e00d400880fb20520a7481782352406455272dc5cb29d919ce1878291209a40ac1c286729717122c3168f2890e71814aad903a82b707040ad91a500f601fc1fe903282b7070400480050086056c81287951e6620a42d88813206521b60379029012e1d843ed835fa00240ba18fc24321fd029632f903308ee1a0481d86651fca0d7a033d03120660e7423b8071013e0fc403d80110912029481e902300ce045c87d85bb0552409c814902f0b7206dc7b690d680cf027c24480a5207a40cc81880111b8637047b1842110da16c42dc90271e66) (ReplayFast.packedGroup 6 0xd4432b87b285f303841a6867506fa4e9c39d82f90ca231d492d83988f972dc4158848d00ee1b9c5a047b7856207441b747b3926e245a3bfc4771ae91dce0da81de8e6346ec223472daaa60dba33ac54f0aaa400a339c1d10562303404e836f2aa647e42a78a6e8447088c2d0925325ed18de16f8a108b9b18f4a4042178b8e085a2dcd26f119615ae3f2885728c20d12113c489044d14860c2818b039614fa273c06323760f7a135c0a104d6418a270ca4515be05045454445a86a4d344c440d98a0621343ee92f50f5a0f9c06c80cd03bd10d620589d726c21722201cacd258a22fa1ffc56b09e90ece32891ee86cb475c7a8435f825a061a1a0c05b017d0c7631a828d09164c4217ec5e510390bee17d82fd1f5a08fc89042fd849208f47d542fba22e3ea412191148573012c08081930ee605ea157c057251d0a8e2f886470cbe226487242958d9a481a13ec27d2326459c11f901c84fb27847f0824d228d0996132827d13b615ec8a182471f9109f64e4824d048215ec7ee426584ca447c2bd916484cb099411f91270af64642132cfb70af6406a11dc3c511b508ae1eb82fe8453190c7ef4227875a4fb2111c037004a0532093c12720d6417c134906883e3072c93d41c39f7e102480841bf869a06120dec6510c69063621f8c8882ff194c93b41638d7e1ac4191415b88ca4eaa094c9ef06b20d6c5514127824e465c1369156824f09c4135914c80f7043c662406780be5372014c6710cf2122c31a4019820e35d2003c64f1b0100168cf8007203e001407e80671ec6408c6ba90328023144c19c40078052409c008919f000e001481180fd00ce3d8c035902d061e40bc0db82a11fca1f6a008c0110052409a008d033000a408c07e80671ec600641fe847720520a6c86f81b90475001e03d80671ec6370c6e08007204e056c3738011206e138493a8705000e41ea008c00500ce3d8c03d8007204e056c373876101fa038406f80191b86370420782292a0e409481887f703e60c6475b400790721d8400280fd00ce3d8c0038247047e40ec812902d002240dc2079029053640cc23b90df04560d7a008c005204603f407380671ec600640088dc31b82138427384e50dfa05fc819922320720ff423b8ec10af6127c818845110ce21cc1da85970891001e002902301fa019c7b18927206e1394819903908ee06e400382a1205a19cc817407b80ce04640024007800a03f40338f6300d60ff40034029803200447ff816a800f2324001818c800b40cc814807b204e019c7b1800504860a5423b812707fa001c2d88fd9207a0c740f68029205e0ac40948163203e32ec04e809f204240d41d194d1037e183c3e5882f04ca05d421a416383862dc481c412980f6409c04b847700ce3d8c1fe8005052a090c093806b119100a603d902703da025c23b80671ec60ff400282950486049c03588c908ee019c7b183fd000a01ec8138295048600a411187bf25fe1d8418f800919b500a60e0802880f7001403d82af1f9d03560f98ec080f7001415a807b201240ea03dc00500f6171c7e7407ba066001415a8011202e0d0496e4005a05640a4819816300ce3d8c03d90351d8a209c95a80d5000a409c14d8f9f03e21114014c2f51456407a002d03302c6019c7b1807b206a3b1441088030052001481d80110f6604a42dd8637207a027414f861f105a408422281751361035603d9035206603549f3902681ab058c0338f631d8a20849a281ed0536111406a903d06be06c415493fc80f740cc23b80671ec60ff403d816300d606f481482d7055240bc1af8fd521ad06f60148011013e16ec813903302c606f481e82ab01f601d480f902903e311dc0338f6300f601ac8168385205e0d7c17d90d726f23e7a0dec47700ce3d8c1fe807b02c601ac151902d070a408c81781b7205221b486b932b1bda0fa2014d03301f206f416b847302c6019c7b181f1204e408c0838227207a12342458029207240d4995809913d6404c817422780ce3d8c151902d070a40a41af83b3088a0bf2014c0671ec6122c01441f183e21c9c39180052076289c2e382272079098e3fb828c844f001481d80671ec6098c11341bd81f20b5423980f900ce3d8c03580190022099c0de872505ae09f48149025012e07a48168385204606bc8178107036e3e3a0dec0f905ae370c6e081bc844f40e41d99028837b0e2c816418d87fa40120b1c18d01aa40f40b181bd204d06360b19027031a31d4113418da06600140b1902704ce16c481d85b908ee063481e82b920510c4eabe8080857340e403d80671ec601ac04b829b03da404c81781c50ce24eec30787ce841b08fc0f38043200a08343bf8768844f40f40dec5b92065058e2d88005207640a40b1903d2066019c7b183b3031a40e20b1c2a718ea0b5c1a58a270ca219c2002c0671ec600142d883ff06ca0012006c227008647c2002d02d000a003407893ca801b019c7b18077204e091c03a8163203e40bc0e092cc800b00340338f63003200446e18dc1000a091c1269027204a40b42dd87f703e60c4c239830902c63adc8188d792065001600285d9037a17440de8005001a176400885bb206651540338f630806003400c8dc31b8201ec15c90250fee07cc3748eb720620e9402288290ed640120dec0671ec606f41ffc15b204d0bde93a82348573)) (q (ReplayFast.packedGroup 6 0x29f24c5c6dd06b61c9c463925f0aba22a46f487e513151e861a58b23152506663d0819896470d3c00c8151069607e456b836b065e0d6c85f90cf15712b5e5518ad714f6286c5488aad221628d256bc36b09f214441998ad7184231ec6438a1b22252b5e53d815114360d6485f4a1b946a0504554467386a60b8433987f4902b15a427741f9803219141a7834b0e4e1c6c0fc44819ade13c217fc55d25d107e6321863b03f232745ad8cf118b234bc0a0910b1c8634c20fcc1f905fe10fc5b78cab16fe351c0a0910b1c86356a17fc4b30a7e15146a8855d02da0bfc6158ca1166a320450d8ca685ff1fd4465926b0fca482461c8cd113be2d120fcc4b319fa22f46888cb7192631140a0952b02da383c904401989661c9c1a7801900fb143461240198696006403e948d0e261c84393834f15ae387c59186eb096653dc0fc82ff279208ac735803b29763e94193813d0462473217fc727069e12cc1b28ad7087e30ca0fcc01900fa1c4c3908727069e2b5c37584b3181239ac95982ad0ae21beca958c3280fb0d2c19c401986960cc456b86450e4a1c9c1a5834f00320dac259812905fe20648ad912b00fa438c6b7812b192e150203ecc0325a23fd41a7871304ce041c03e87610ec61d5c3b788150902046c83680b9029901f603e8e8b233a45cc870870503f207ec4a042ff897a12cc9e482ff1cd611945a9401986d6300c25985451ade316c09491b32256438c8d88ff508fa006262dd2ed21a52d4e1b58129217e44ac871906d023a2d4a619c6430c762be2591c6eb09660b9493a83271cd6302256bc6450e362c8c4cc8ad6967b190c5694ad795022b4c56b8aa71bda295a591c71b0e4e0d2c1a786451646142c286860c964717642598e3b1c8604fc6048c2518b62c8c59e4c258dc6477c2794c099c7612cc37584f30256302259ecc3f0c5232ba591cb3d164630946198c5706ae07646a44b3d8c52332463c910b1679316e62d8b5f199a33dc73d8d32853b0a8414e91689d6f12449bb44ef896637a46b784ee9d5f0644a114ea986ae231a751cb51028233f2748ca431cf707640514e6b89ca35bc6f44e6596fe2a346ad8d652636351a50dd4e70282286c3ff41318e4e0d3c0988c0899cf30e46688cdd168a4c6c6734e55aa7e0d0c44e92cf2685148629085449c9b0d6c93249f5836627d25c5c1b329dd10d60228434876b0ed45c540a5821e02924acc3fb12b1250636889409c3f10eca9e4ded8bea559a0eec1b503b9375604b95649b870d347324dc188fa4eca3a9c4110ea5161639f858487671c1c1d947c788ee1f1a335c09f0cd536fe2ab946284334be410c4db58e0e52626c9c1f72a51362e07f95429b0306448fb4d75895647626b4c1c72555252e1f9894a910f041c4434d678c7a4872427c48d109d336e365922487531c4c1d44cc58e124b5a65dc2e527c90a067c5828098fb54741084c7580c2499a4fac10113e930260a6815100c639525dac05f075a11941ee475380860934802438387060e2439446b38d661d4a0e1c1c307f23efa0e1c1c3080a103c80341c38386473a5d7c14b02923e4a5a0c41910b5291e5238ac096331b1c3a5874f0f3222a437886970d3616a493083b9027e1362575c6c70e8e37543ef86971d4521c628681cf0dfd1cb63968870945739ac9f849958dbe2652513c55904f12846300929893df195c87645478a8e13ca4f5c2312725278611781fc93b754cc8d649d78db6272632f87f3220926c677986f093131b9c8c1496f8cbe24da4b1c6e7095613b22c2c5550b09249e33f837891b7163ca2148c9a70a508a2d5c1f7273d06660a08198867b16ac92288348637196c32f8d66839b073418d833c917b190c5a848bb8ae23e62151c2c10545229636786e31f961b0a44ac55709a9139e26884e6910b025c9c1487380c62baa436c5090ad2160a433c4f3025651ea428c80d02491e7632f8f1b0f3a16f241ac2df05dd0bde10493730a610ab61928327055a0bda417c2c50bed20b628692689057163c11d481d8d9637d20e7c4ab1c2a135403183dd006e0ec41d684ed09e6073c95b816b1c9a01344b347f98d8e4f6a3e8c7c1101a09441bc821b26f91f3e10482ea8f6f1b2c3a787b68f9712cc70247b7919615dc88247b38d9a1d3c9a7936d101a15e41bd475f8daa0b7c381846f0eb21f8c2bc875e8f03012c1e3878101510bae366874b0e161e643e482eb0b551cc616f872728cd1cb63ea94228ce7411c46588d324d61f943ea8673276919d636e835905ba1b343a7870b26a249843f8880d0f9a157c70f8673a84622eca72446fa3ce37aa18ac5011bd50316852911f20be436c8b184550189046608c86d10e3a0ac40e886750e5a1edc1a681af025a0c54339890d294611ba339c7150da21c74a1784e708e10c5608c871d0562074433a872d0f6e0d340d7848d062a243460443158da21c74158848d0ad21cc460441198562074408c837285f34a2c39c41198562074433a872d0f6e0d340d7812d29be0be4339936902322dc445e92d7062a0da208cc6eb0562074433a872d0f6e0d340d7812d29be14ec29c82f90ce64da404e86570aba2dc445e85c1062e0b9427987b30bb254c408c83510f9622548f487388f970ad41c493a10d191ece0a584d128390be615881d10cea1cb43db834d035e1f2c9b482f90bb2) (q (ReplayFast.packedGroup 6 0x4fc452442898e4e12cc2a081bb06960d3c00c8c610e8e495414485cd19790a261a78019037615743968ab518c20d5ca198a4918c2076434282888e5b31843a392551a8a31b467094ff16f5120692a85cc83f31c9c25981570a82157400c86c70daa1d3c396834b03f21edc24084fd15711ede0fc834b154600643db813f13d238ea3dbc1f9069629f416f801924c11cb67008c7089030d2c55e81f983f21c9c25981570a82157400c8a7b06ae4d3a0fcc7270966055c2a0855d00324d3c78b835703f217ec5db41f989661c9c0ab854100323c5c2ae86c703761d3c454934f0daa0c549ab835703f22aa46018499248107e61ab8aa482af055c00c86d52a820d3c6b7936682af0d3c24081570aba05b40dd834b003207e22c9c35711724d449b1869b29c907e63db8e3b09f20a040fc8593189107e60fc8c6d165a4fc40ec872c83f30d5c36681f88503338465e8b491876076414047b798c21d3c3a388b90eca232c92a93630f4a1edc6708cbd169230eca088cd28f6f17343d0c357229653922e6ccff276a31222c9c6cd11724d8c56194e7156915fe6528b2c890312cc1a78d6f09ed0bfe499920885f30be46438c9913350be69048cbd255a2d2211dc5ed18a507e6499899a83770d3c0dd86e309660e5c2b48511090106ee393834f03f215fc00c834b05f206ec6178b1f186a30dc87b81d9101a0dfc1628b9c83770d2c1a7801903f20be451a823b0d9a0d3c393857f00321c2c3e487a70faa0d2c6588ccf03b20dfc15a8a1b033e0bcc05081ba84770be411d8caf093232d211dc71b05f228d40a086cd0dc61d2c3b289390f321ed434f86a1098a13e432e85d905fe332411d8cdc85ff1b3438587d503b245b452842f98e361c9c2bf82f91462164c17f90f7101a4d6ca1142ff98ba0d5c0ec942310f62034405868f0d2a1f948f4873705fe53922c9cc3f18863104365874b0f32125461e944704ba311462385d910550be617c857f896601f217cc2df0d9a0be449c857e85f31e8451e41f98dc600641a7834b0e3607e44cc865d28da13e417c85930b9a1e8616f89390d96487c38592610faa28dc9709423041225b22e6d0f7101a28c454384ef14f9164e54186cd0aff1c2c3ea8a3d15722b6c277c1d928450be65548a7b0d96286c88842818d9a3b7a0fcc34b069e00640fc84ef0afe144428687271cd61b8c25982810aba13da140c1f90bb241142e686e309661c9c390871305f20a04213853f0a8a14842b886fb00422e3c6d342f9955a29741ab82f915e50a063db90450b9a1e84140882f0b251ede53f849b150d173655f8ab71572173456047a194b2295453185cd14bd15fe28686e309660d3c39087131c0a54ac2b886fb030a00845c7924e89df07e439386e309661edca9584b30dc613bc3db8f51084e20542ae85d90f422a3444d857f13e6126c628457f974615fc61b49f38cb6096244dcc3d0936310a3d0c5d90f42226c3e78bbf09362f1244dcd0b093633aa3d0c5d90d9a0a042c9889b0f4220bc6ad489b97c6126c5e747a18f42330c24d8cdc8f4317642bf42f9858a196c17c4593961e2d145bf857f858a196c1ab82f885030a042c985910f422d0c2bf82df0412359a3d0c7cf09362c222c9cb11168e2de410482df06ae291c3ac42818d9a0a042c981d90f9e21ec1ab8bbc8b271f3c5f242818b220a043e7857f976e0d5c32d92bc85031b340ec887b1dbe1f3c6ae8357080a2ec20fcc6e309661c9c38d851304ba2054591889b084e07e42ae84811bd107e612e85d9288e300c0fc82810f42164c5f68be917ba2f942bf8b108b27196c2c9825917cd226e25987270a8a1ede6b784f28f431b34162889b0cbe196c6af85f717050a0654687a1174a0b1414047a185020b145d38b0517422e8c2bfc7b703b24a5a140c65b05f21a341ab889721ee30d20fcc25d0bb2511c0fc8b9f188e275c62241f9980609742ec94470d9a22e438591e90f9207e43e792e1276a32da0fccbc90cce2f2a00cc34f0e3619140fc86eb0f42006412e8b3d164630ca00cc98b0e420d2c1a7801903f215fc2b4857113e612cc3898ad72a560a0256bc6eb15ad27ce4f98280964712cca95924f1ade10542794ad79ade1bec19c82ac8f43262c00c84b30f4230ca549d2ed29f611c24f9c4b30b2e54ac37d8cc49317191459e46218c0e18823d0c34f0e4e387c21f852100420f7c92746739b8e539a2bfc1f9069e1c9c00c8645069612cc29f8de91ade3e742bf8511186610fc3218ccb19e24b8462c8e911a6115fe27c857f087e190c9708d391a5e444c62c457f89f22dbc32192e10c7632148898d468503190c31d8e6483f307e400c834f06962b5c3d083570e4e1c6c14085690b0d0a062bf898b0f420d2c1a7801903f22b5c259851f0e4e0a040ec89f3133605b42a0855d0ce628ca4f9c34f0f4228cc3f2880d0f9a234c493914085030b7c28f8a9b0ce615740dc8de902da27cc3fd87cd24aa1fb446982ed299e450424382808aff0d2c1a7801903f22b5c4c582df0f4213e4259851f0e4e0dec406881124d61f943de82ed133605b41cb85410aba15fc54981410ce62cca549c673193d262e4c58a78919323246f5498b86960d3c00c81f915ae13e44c581f9152614445474a93950e0d3c51881f90f4207641a5834f00322b5c1a9836b065e44aa3d0c34b0f42) (ReplayFast.packedGroup 6 0x17ce376834f06962c8419c904086870d2c17081d5003600641a78727027e516c70a84f9097e12ac26d83b9006e0eb40c58343151a15846278c4d1642312c0ec8173121d158654486c70be6357225fcc3d187e07ac62243438e4a04fc39384ab09b60eb41d8863483d717cc3248aea83b7007caab41d583aa0b8400d834f0696076c25e8fa702823a8c58385f5041252a20edc1d50696076c55f813f0e4e385427c945e83b70d2c0ea8cfd0c863f7c5e041d585c204fc363801b00321c9c25f945b03aa05040ed81eb0bee05cc69f8fdf17ad07ae0ea813f097e1c9ca2d864325bd076e6a0822917b107560ea813f0e4e13e470a82e100320d3c1ab81db09fa1d7c58581eb0abe2d820f5c357276e4f7c46987d5049604920edc2e100360d3c5868ded16e9075617082df0d8e006c00c834f04ce07540ed892906ae1b544648ea91bd647b42b1846f0ce606cc45488b30fca1d3c29187d5068607ac30881250526043444241db869e006400d82e10c2e075616f8923124a2dac1ab88c91d5237ac2b0867303aa076c45488b3023e05ec3f287d525fa0d0cab181248c2f157c75445f78bee487c38582b503fe1e9c14280a11b9112fe09f86ed00361c9c25f84f91c2a3ef225fc34f097e0b8416f8a43069e28e42f98ef70de912fe25f82e103b2232225fc2e1003600641a78ae5148205cc33942e185c21b1c8848aae85c30d3c09f872709f2385400d82e1143630d2170c4fd1686050461b4241869e090451a872706960d3c1208aa305ea04fc00d81bb155a38540ec84f902523cb2120c6d90d8e006c1a7834b04820b847d391091b9e12fc0a08c44897f0d3c1a588bc85c300641a5834f048204fc36384bf22120b845a844bf8e4e0d2c36384f91c2a12fc45490f3178112fe3a783038c8633f2170c6d924be22a43f282f505c204a4a9f42e182e62aea120c2e10db2099c1a9824123ca3cb47b088a9114e0e343f287e70f1a478c1809345053607b4ac3826084830d4c17086d9027e1b1c00d834f0e4e099c27c8e15060649ac3f2874f23c654fc33a8d4906f61fbc407880b113a1fb43c68301268a0a6c0f682610c2e1a8c25f868704824ca4541468780321a1c0b98bd68d0f0d3c585467586a60c0c3f2953f0dda06447dd430386a60b8436c86c70fe2203445493c506020c0c1bc86f10bc61a1c4998e548c2b122c22345dd88160fd47c245cd858a04922dcc56d1f4515fe1628b128acb08d415382848a830d5c1629353024a13845459257101914be2f68fda898700dc0128154877b1afc7c341438c861914665401b803613e40a14397a95a05321aeccfd17820d1632187ce833305cc0a08198866705cca1b93b485f30be43d642e381d652ec17142f9a63e2272171c6eb260e3e92144c4ab2479075e56c8141150906ee50d8a7a8037006c0a1c7270e36162a065c4ab1849006e2ba8019069e144428785090196075c14482e30daa497c45488b3147e28f451a88dd11b228e40dd87e5108a1f5409884c302860b7c1ab846f119204940bb83bd021a006a171cb7305022da40988b4885132cb458f86d51b9e497c1ab88b323da1f5433f812483af032c288850900320d3c1338289150a29ec547835702e616e42b285630daa0d5c47488c9194a497c8f681d711521f94a72834705c60a7c30a888485130a241408141143619cc0b98ad885130a245718a2115510a268898aed156a3ce416f817310864d8ca7241f98bf231c2098d3391e71006e1a2834302ea07a400d40cb8a12144400c834b069e099c53e8ac3146e318436a8abb11ee2ae45518173094605042628df51086212c8f4885526c61e9c3e4852f0a5647cc4cd92711bbe20d42b2835d08b2012408080ca803304c40fc84f9003232920ddca310ce628d2098c34f03761c6c393813102ae0e5c6b78569069612cc714815106d60ccc64c90bf05032b8c5248141151d07e638d87271c8604c20abc5091c8504c61a5834f03760064259872702ae1b9c375828105f20a2409881f90a8215fc96d8b2e8aff1cc465245418d8e4c4c78b8c8d0bba32420fcc6c7194a13e426a83b903f24c4c1ac8357184107e659588d5165104c61a5834f003206ec0ab86eb05020be436386d303f232946178c2309f20d6c9a88e3b0aba04c20fcc4b30e4e07e496d8c7685130d2c1a780190376055c375828105f21b4c2a0834b069e00640dd81570dd60be437382888a831c9c25981f925b631fa0fcc2df03f2373a17ccaf519320dac17c854115864c4c33a4541965a4c4c62442f986663c32140c1570dd61b4c0dd834b069e00641408c610a820be439685cd0afd1cb65aa8675969219d459c457f8afe13f4652457f8f662d2a17cc7270e9e22e440693630e5a17349a8855d1bd205b417c899b194a13f4658454198c215042bf872da626173664c8975194915fe596857f09fa2c922a0cc49194a13f462042818376055c37386eb050231b4144cc69186e548c614428182ae1bac1a78019292a0a045a18939199d0a060ab86eb292a06ec1a780190dce0a0449c8b7b16ee2ccc7ae8b0c8503055c37581bb0dce35146a18c9f1eba2f620fcc4f9289a38ea0abc15703760d2c00c81f905122b0c14084b3156a1cc454742818e4e12cc2a0855d03760d2c1a7801905020d5c2e6868f0d9a1cdc6368a2b1659173657a874f10d6)))) (q (q (ReplayFast.packedGroup 6 0x190c5c040a397021b343a387df170a51342c784ab28b6136c5ab83b90bbd006e03e81d5069e12f414081d5069e01f400c81eb169209049da926b101a15fc09240198036075403e8af503aa01f455a807d03aa006457681eb09de090203ec24103d60d3c393872500fa0cf4051845903322aa40f58241067a028c2778458833307640cc81410946076436684810fd61f243d287b50e16067c26380a10772117c2388aa6890305041798a5104122aba22cc241069e1c9c065807d145a150451a40a380320d3c51f8727069e01f400c8ad9067a090400c834f019607ac0a081d90e4e01f40a8908708b2028c27d908f0dfa424457485eb14b5116638d825d0bb2296c1a28ae6814705040ec80a3197d0cf600c801b069e032c12081eb15ca1c9c03e833d19be2d0c6678141176e33741dec58f05ed0cf6371871b067a2d8c77584590bb22dd41a28b0c867b2b6c0b983bd29fd09060f580cb03aa006c1a7834b0e4e090465a8b4f1a1e343403e8cfb02820cf468544598cba13e4098433d8b1e0cf45e2424180320d2c1a781eb0196075439382411a122d346828cb300fa33e40a08d031786163c19ec2090bc2190c19e424186960754561872706960d3c120807d157109061a5834f03d61c6c22c84f909021b8c32e85d9154609040b9819929fe15e4a2987e2890312f40ea801b00320d3c1a58cbd16aa05cca4e8f0b0902216222cc34b069e07ac55190cf02610b8666c8f3883d70d2c53e80cb003607ac1708a4c86ff29fc54384fb15050b8616282e086071b2444942e194f62a1c54581d906fe202c8f4948e8277062c88d813b09ed0a263648d5c8197075400d801901960a246368c650abe0754065828918760b8400c8c6502e60d2c624801b18da0764181856b1d990e5e0e5929c860730ec1ab8c4885130d2c0ea80cb051232f417080191a1205cc00d8d0f0606190c689435da4b237ea181c34b197a1b341a4876511721ee434c8dfb0cae187c6838d1485130b8400c81d501962bb455a817300360d7457a40cb85c21b9c00d834b0e4e1c6c39283970196116414484f90cba176418184bf027e0504a2485f51a820d145ec45f58e4e0d2c00d82e1072e032c22c871b05121c9418184ef82e60d760ec89ec86071b9c27c865d0bb205cc16f944706ba4ed43f187eb10aa1e94938819d01420c0c5e283451a150c0e2bc92611e1614b4213830308da21c21aec13f028251241ae428988b2032c1708397069e0d2c39384ef051204fc0a0944915710a260988289157113be1cb82e108b2032c25f82e10196006c393813f0282512456d8727027e512406582e102821c6ca23849b158d116600d871b155a511c24d8aa48197006c38d80cb186e511c24d8c3081971c6ca238a7f06960d3c00d82e1072e2a243938459019617d436486430e9e13ba2fac6c91746190c2f9c3572a01032e27c8c4309f6032c62044598e4e1164144c50d23be0a2222cc6c90936317425183c327190e5e00c834b1576006c00c82e1150a2b9452d81d915ce2aac16f820906ae1d62170c01b069e290438d834f03aa28c4170944716922e04321957f243d0b861a782e080fb12ac03e42e1893628e2120cb07117a1f3c5a8423b8db24fda0eac23b0482075431485f90476090416f81d5069e0b841cb84591cf628e460192611476192452144ef901a13ba22cc23b03aa09041cb93b50fd61e941708019069e17cc4a384588be7075411d82e1069e4c2c12082df24c2190c5b24459a6164ed4935880d09de2d821cbc2e10476090416f81d5069649849858459072e0c0a22cc64319d50e5e11d81d504824ed43e488b300320d2c1a782df24c21c9c390871304f20f54a2d8c0308b217cc55f86490c7a4b9c67a8cf30b2e0e5a22cd3b50fd61e943f1885505be49841a7834b0db249443218b511a0633c40b99271033a15e422c852c8be7324c3248c8a85c308ec12081d5003600641a7834b05c2342c5ba8d4d097f05cc9da83bd8fc64d8ca7342e18c8608ec12081d50d21090617084ab0476006c12083bd198217e425f8cdc8ac31b1c46b44bf8d8e442432184f916310ef6255850b1806050c66e85ed16310b8611d801b0482075466782e10c863372170c6c70e9e1d1c4549255108e4d7466e42418482075411d834f00360ef417084fd0dda2ecc1148ce685c30d3c8898b3f03b20b821dec241047607541a5930b196109061a58aa3069e28d411d81d503b20904170c2e106fe4574406869b26910b863448f2484831c9c27c834f0a0212ac26a83b91c2a018c552814d180604ac5538aaf25c648f4558423b83d6006c00c834b03aa29ec5428a8714fa05cc73b87a5102213ba0f5c34f1461075e285815083ab07ac0ea8019069e090411d81d7164d09060ea81eb150508ee00d81d5150e0b84376834b175a185c53e41eb803600640ea82e1048204fc1a587271c2a13e40f58c29184e185c61141eb8e261c9c1a780190dda04fc0ea945b12ee12ac26d83b90d8e1c940f58561077a12fc5468c51047635722b0d29d0396527a25fc4ab0e4e136ca2d897707721c4c39283bd0ac22a321dec4ab0456136c1e7941f29760d0c1de8966868752ec01d859f12cd07ae393834b069e006400d813f05c2075425584db1c2a13e4a2d84bf06860f74010805f031617cc0f58c550c2e315a0f5c1eb1511) (q (ReplayFast.packedGroup 6 0x28c249aca4324c62afa3f7c6b50fdd24ce1a5948889df1444277490f8db6243a47fc10f11fd0cee087833a8eff041c3bf43a98e220ea2494c4af1b7d249638989238e1e0a3218ec31d0c61245e3648746922300dc73948718dc621c2036c06d22a51fce2f887f2921f17c44e4426b856a09aa1b2c4b306c9242e08690ea80f706e403d400d847e0032481c411275923fe23b8c00867706e419d48fd8c8618ec65548fba37a0fcc8e048f58172018c23848ef8dce12ac285947a844f013411384f6816302c41ed48eb8e2e1c6c14342d984f60b62293c4b30a4d055e39f81568a4f1b9c29387d309ed23a62a888d891cb1b6436b8ca88847422c65c842321e123862ac88d98dce142c25588d790ce516a46ac037096a51ea120c6530481204644084e28e631b443984027804e0fec20390068ae312ac2a5853f0a8a20442b886fa91931b5439a48bd82a2001245dc4ff15b922e608a834090d712dc43544a98aaa1cfc25444b9897214fa450c235054e0a1a1c0c3811269226e0b3832a9127039405f486b8dd653d242cc6eb0956135a425d46915dd18461e68610908f15243944843895613da420c50b25b120d625988ba905f12cc2b8949e902b12ac40a482b8a16258a40ac50b09b1135e36886c30e22135a408c6d10e1212b43614219810a08623f8d14500751fbe360831909ed1f8e395863f80320a32248c63f09223492240c28709020a2a31fc4910c7e345a3efc16702991f466ba850907ba4a9a235c5ed0fa10d0e383834287970f2c23547d18bf6297a3e7c5fb17c51ede2fd8b0e8d0f12d434341578aa2055a3d9c509254d1e6e2a88de28f1b154c2c54765869e02ec2ad81aa8ebf0d6c8f4936324ca1574a9f816d1f350bfe0b982fe8e6f07fc39b4759959e2b2c2f68acb0cdf190c78b466d8cda19bc07d47558d92415239bc3b91e051cc625586868e5b12c426b446988d2504a37ac52501451b4ea5283dc8d6702848694177869e05da265d2231d81004600884ca8973004425c434380220d0a351c01118e90b8e00882e28d3700445d7469980223e4a343c01128c9019e00880668ceb0044a504673802223d2311c01129e10b3e00882ce8c3f0044a6e4611802252aa2fbc0112975168e00894868b1300447cb4581802236ba28ac011181903ee00880fa8077004401d44b1802212c2248c6490c7a34621ddc5f106890b461bc82b525610b2632991ee857f0d342ad952082ef194c05d828c82eb05d40bb87508567004425c951b007508a6361821380220aca078c6510e5101a61e78894802301a407885111dfe1574a3685d90022189c19688fb11de2384a3786dd1222272448540f1a74e01a2070c39d078d01a603488e080ef18345034075847a3642039c2210bce36f2034c90b122e08a4475402da1523df411f90968057146c934401d8a9638c2008c8fb05920eec1a8802d0592242c03488fb11c2004407880e100ee01d4039801d005623941688213057e081c33d913d0dfa1bdc300948526810eee164890b00d223ec470801101e2038403b807500e6007401583bb11ca0b4410982bf040e19ec89e91510bb21bdc30089112682202418388770fa10eee16488fb005b01d400c85130f361b8c27993a70e7647d4016432188ee0f9a164c33900d108ee16e823a81e70d3c05d8653051d01a647d806901e6245c47f82c90a2a300c95393cd11fa0ee44e78910859303cc47f88fb0a163ada079c8eb11f60fc40348011064212444a88917077603cc2ae86d524be229c8f482c881e71b2c03a80f309ee23bc25084b30db20b748f28903115237dc3a788a10b46242a190c50f06410dc60dc81de859301dc03a88c70fea0d44164432180ee01d448b8eff1fe215742fb89110bc64f7c1a8835905930c8447740f380ee01d43598e2881df1344a514069a91a03cc07785890bb2004403489d50c860b248a088cf0eb6252434642c980ee195c32f865b13b226d44ee40f3a62a03be2c4860101e203cc33c80e105ae03bc4cb893f0cbe263c8d140ef8022162430080f101de0dc4079867901c20b5c1f8835900ee01cc8ce91b923623fd48b982c5057a0b242c045898c3603c4077837100d227542c48069132227642ed86108b1303cc07880770dc21622008c0f101c20074015894305ae0854008807700e63fa230bc58f2855184603b807527a9004630b8611002226da308c0751dfe3fc42ae936f0c22285a30bc9b70a1e26dc03a8eff1fe2157430889cd28da1ceca2385d91286271c4eb89c08c2317dc89489c68bef01dc9b28f570bb227ba0d6c063035917d636491068bd734a44ac90148a5f336c17686a11c8d132e3689497099631d20cacb9117ed05be0ca816f032e064481f44fb8a5e34ac7ed85f117a503d627d815e8027285400980f48a6f14dc24494d48bbf2f542f88d388aff11d422a849f27de02aa25cc4bb097200ea2b5c653242d15065cc82c3179913ee242884089df152472244bf88ce367a240c05d04290a6e0f6829b04c1117e328859f0c6111661fe900a867b116c229862284831b4463541eb80b20f820eac2fd0c06471a0cfd1cb2a2245fa0ccc75500090496918889c8197025c1499332814737047a293f480fb072c244927d006e50b2003c43f000d006e2f887ce80330d3c39381d5019607ac03e801916920b7c00d8b690146) (ReplayFast.packedGroup 6 0xbce422926b05e643da2f3c5e7058208848fd940c932b0d6c4ca42c385862f1c1608c0a932f1f543e487cd132d2fa64ee807e947f28fc7db4be7820e020a5f2c6eb29092f863b8932b074a16c43024bb3825621e435149ab976606ba4a1c943135631141028c0a97bb304c9c48c5e97af019402f828c97ab11ac78b4b118c862c425e9cb5b20e52f3e35f81bc8bc31b3499345bf8bc2163c2df454989f2152446d884a8a9315a42a493e2979b24b47604bcb88ba483c1d24bc99152229c42b91e90a512f1623a84531065282e3ab92f50906282c13f4abd95360d6455e40f981f23cf251bca3714652f0e870828487bf00841ef4bbfa612111a5dec72b16860232258c4b109b12ecea4895309617106c5854a77aade29da5d8c7191e852ebe24685d6975b11ac49b4ba78cbe1382191d21901ae0db41914621a5221882161c2c505862e4a5d1cb0f07e60efa5a6c6eb0bee2d3401d4ba18e1215341644b918dd62e423cec6db0f392e7e5a5885a973b0b9c7c14b998c8e2fea290c54d087e1482256c4ad0e121b449ce835496af2d5c1f2469d9e8e1a743aa4b97951a0824546820b172d0666002819904e242da5bcca57078a296237dcb79149608245334325aa5638146b781cb0df60c925c8c2e729e52e3e86493a2971b4c2422647258e2e1c941cc46118a162e1430841ad8ab2052c0d6918a970b052c1ea918a96f72c5c1ee84d89627190c5894b7984164e1a5b0c20b0d922d825bbd57501c12dbe2ac86e928b6142c0a5869b0ba608bc30840f18e0e03c25a4c0b516910f4e05c83d30ad5188e8398a8c8c2318443114b4b81760d3c2ad8e81169606aa5b5c5970cda385a5b4c55b016e3d6a5b1c43d00750ace2a793dd05652d863a392c115c52d6e0ff817696af3e342194b4b825a528a58ac6a313c300e47b3488da7c22c540d4462f8fb22232294d55f0c5e14a248bc8a9116649ac3f287d5132d169e5a5828c85e7050417985a71ad5236e235866e8d2f1b1c48b869720a921062f088da8a8b152c2a2445984861162257c59b13c101a6257806882eb02540ba454381ce2102159c5430565116623b84588377063c0dd42b983660ae25aac1af025a537a377c4ff0ddd2d4e235898b1e2d2d4632492ba916b039445a8394968f19445a34b4f8bda17ec5c94543813a027c2a14aed869a2bb225cc61f09712d360b382ac8aff04142bf462f8cae18ba5a5c05b15d12d262ac814b035d2b1e02683850439278617289e08d0f2b1c3434b47906a153c1a78adb059e0a1a377c1412336361437749df828251444ef4b43822e0a3a4acc6d912b12cfe8d883fd1fe92cf637586c309e60c3c0264b398a1e51fa599c73f108d2cbe8568f81047e426a114c70704512c86123916e8a832c842a04b2da55e2cb2019c09b01be03ac8444031806200cc2d04b2d8e4e1c9439584708e5f1cac0b0828a85371cbc9a3829a9653126452b4b21858a2c82593cd391aaa10a46b24b25a44633ba16cc05d05b12c8e3228d3096430b046074b198c8e190c5c94b138bde1d2a588d44f0e8d2c3e824907f0009285e60f8289183516de2db8a16961b066484a49c18426270401d4b0b88321352584c6430c8e3012583c6c9244d2c1667692f319352c067d884091b1d2bfe6968d1b0852347a4f7c4d113dd2bd632d8b0095872b0c52449ef898627ba315c59f0c552bce323864314e518ae315863295e3196c6a54aed8e124cea33cc59d138118ae33882130c5603ac33c4aeb9a3a34846934ae9ab160a1a50dd1e114352b9657f951715f52b0e57a81d91585211e384884695c71b2494a49b7936e3eba33cc59d0c6648b433c49c1887a322244fc89f13823fbc27b4adb888235c256bd4070d0d2b4632386450c863042563c6c109ed2ab63068aac958b07444e08572958347741fe901c95770c6c8e54ab98ce22f448e54ab78dce1a642eb4aad89f60e3a555d47b006e5452552d1d1006e1132211c4231ed127264e48bf095431b9c4334a3f87fa44ea51cc7070b2e1a1a51bc22114891a1e2648687007528d63838597128128ae7bb823d1ef10f7e01b83de9437346c24c8d22942f2b1424c8ac8884705bc11f8422939f273c50d45b78936125c56845b5942e3f4a2d9c5b30b6a16dc8e145b3a2ee16cc8c04a1ba37e0ff47fd4a1787fa45da50ac0290c6118ce3188633013e084a4f9c22108451c163828edd072927be03183de938f0f644e349ed82024b4a136d13f20c209b48b449e985624e3a4eec041007e00122f5c10703c5009e01385ea93b343e47fe49d7859e0a124eac44b07e6113a203c9d50822101c7fb49d59ffa10248de49cda97a27324e3c9c72751273e20783f91ff127367fe83fd238127265ea842917c1271e9cd940a938303e49af49b7881244b24dad4d3064d1d2e365874b0f320f0c2d4869d1e8d25de2a8851b0956516c37188668a8b12b44bb83ad0a89266e75986990ce9265ea738eaf276923f623586c704024ef447e8746922f1bc49de8916898f1a74263499181360a324c7d2ed1fa50d4e1a993be92ef12b4a668f9a92eb258c550896308d61b6456086f1114e22cc8f487d5228251d433f8f1692c711ac31d8f1692b30b7444093f692a318ec3a7494995e2126456a4947a5da4b440d7417f90b6187c0bf4943971a26ac1038bf4927f043ca0d4939a6b6))) (q (ReplayFast.packedGroup 6 0xae407083de8573528c070c0e122f60ae43a28ac901c21ad48bd47458002101420791751fa6018c04446f58efe448a15cc2b907e203848bd84bd000245dc3a28a271aae1bd23a2c0e1057245dc60183f122f612f4000834120c210748ba84190deb3f4c4fb877b0d6a140a20ec7c7009611745bb42b981c2109407082b908391ad62be912281c3142c070445b90a63f4a070c0e10a1a116a070c4d122ea18bc25e80012a063f4c02280e11bcd18be1f9917688b713448ba84f9027e117422d906125da3f4c2048a7f1e4a2b3a2bfd22b0a0903868bb87630eee0382275d4a322e90cee28481508573000433b42b788aa1bd20c9c4552ae5061679d8b14825f04ac077410384ce15fa06fc863102d032e0009218815b04ac07792a48003000483081131fa604548b5810322fa448c5f780fd22d201ac0dc857b08f23754065877926b2078c1628be68003040c8be91230af611e45f780fd012604bc24f883b107220fc3b7877901be0cec0548001009200fc03d913f1fa605848b582b70159037e0c290ab2246037c071818f03260ae2097c45d025e45d20c2c10322fa448c2bd847917de03f4023819709d245d40979457015104be06f80e708a21154987917881bf147c27581852206037c83081932245037e08180df0a3e06147cd910309d6063c8918191215604bc7b2418581be13ac0c7813901c60612275d123020645f423c80fd0af606e42b387910f62077a274c45d28ae25821d7c07122ed078620b92d08207040c8ba81e11fa6379c3b0835fa5ea1f1c8bb41e1a2ee040c8ba811320c2012c22e87c71042200c3b7835e820713a4081917b255e3f4c08c91228207040c27c80df0d6a1b0427980df0d6a1b0418b813528f5040e891917303c23f4c08b80c902060bc6957917a820707847e9811722d60ddc14b81b7020641842be809311ee27b20f0c1b7020641840498bef01fa01ac01f85c90ec20a743ed410397de03f408981151fa645ac8918377036e04648bd82f10206000c0844119981645da081c57d2402172206fcbef01fa040c8bd81191fa60784830811522d6448c2be84e901be0ebc2e491730ece0ddc0db954889d311dc8bb43af83c24184317917500be040c8bd81191fa6448c2be811522d621245f780fd1d763af406f85c90ed61a14345878b230245fc24f8b7108a20ebc2e040df8c5e45d489181191fa6212406f8ebb1d7a010402190ab227e45dc3bf90dd09d613a45d9410980d606dc48581088c5f07845b490608a6f11d48bc41e1a24604647e9803f020645ec4248bef0afa17243b187670ed61dbc3bc878b13ea440c0f091750a6e114422a8c1e8a6f2fbc07e80e310d202a424f90ab08ea1d120f0c1191fa6040c8bd803f17de17243b5878b0ec61dbc2be884901c611744b08bc510d22fda0bdd1790a3e11d43178914823345dc08990610126448c08b916b020645ec42480fd01be3aec08c917500b21e04228845522f20eb429b94312a9e1af428f9103032606cc0f0817b0236048c11484eb21b9078623b80710afa4bf4043874d0f520af40f0478188ee448c081917b10922fbc47f883d10764cac401876f118a0d7e0899061224621a485580fd01c602a460d818f0326147c15cc35f22050466891811320c211743dd88fe820721248bb8c1120c230346139175022e45ac600807108ee1174081917317de03f408c90030aea053e612849e8207448c08b916b0126242c3b6868b020645fa08cc45d073a11dc0388bef0a3e0464881853b014645e208cc04b08ba448c08b916b17de03f40c9883705721e0414b811b023e12f48b990ab023201540a74c27a55e30368bb8c0d1091308e6118770984b20f4611d32b0f8d30868818c1faaa245e260dc0fd01c621a40548dc117ed30464249177022630367e99123181713943bf90dc96d3044c7e9917717de03f4022807f0ec2218e97a87c6909345f4424857b224521268be9177181a4184891809300e211e45f780fd0372212403d93331072304424f8fd308a2115422e811722f245d48b580590d1645fc20c8b68909321247e98117181521260dc847917de03f40738c11107a218c24f845108aa11748bc917510924c3a608cbef26b2362a607d32b1fd930368bb917d224606e408a916b00e211e407e8c0d26b2032c8b44c0da24606e408a916b00e211e407e91690196303c9958c0c981f448c0898fd317de00242e44c0d97de11e41f34c0ba2d60a4c8b44c098326440a603c3f922ed3006342918097ef42ac3a2c74522f12fbe1f885b522ee0fcca7d917496d30eb41ee41038206491c89f4b4b880245da3a2c18f0326440c096874492cb1b2472c41098f5204242be82c503c521f67068e0b0e5115ae05d86530aa656345a5856a8977060c25d952a865317dc1944219809a08644b2821c8b5b358c5f78c7285a33a0409f93b524d62034168452f8d9614ba0bfc65316d205fa263c6dd06b64fea177c2ef10fa1fac2d687b5098d2fbe1dd8bee961b4b8446d82808daf326446d8c908cdb301c33646bd8a76549209ec6bd0d7e04f230bc6d70c2e4b9a0ccc199161928fe0118cac9307260c51f4bf597ea0ff41fc8fb497eb3ecc207913893070fec2088fb28233260c08c4bf18a2a026c08c4bed832641c25e3c21114ee3aaa4e4cb53139121c62ac8870908b1b74180949b24c9) (q (ReplayFast.packedGroup 6 0x29e2bc800921560e6c1d6917522ee13041fa80d8802f002485580172245029600490ab002f065c00b408fa65654248bb403fa2f645e400490ab1fa60104207857700fe1d843b3877b010e00fc76d9174810f4bd48bc848b22ee460432f8fec807f45ec2bb8fd3081e11e400490ab008201fc3b5878b093e1144987851f1c760f647e9917b081e0024855804100fe1d8443092f50aee11e48bb84250bb20c841f68567074e07143ce4017802e16d400b8fd3021200248558087023e440c02380a508a211548bc83ad0d7a00fa00bc109002e019400490ab010e047486e811f2206071c02380010cd245fc04483f1082e448c8bd857d0d021a2c8c0916b0cd60aac8bc810305a9005e050826d020a00248558047014e1dc499580a922fe04240478059010e047c881809d002e000404483f1082e448c8bd91770afa283c23b83e9036e06e42d991730a2a45f2054c08f021200046ab408f811e3f4c2da8822810f00248558047021203bc8bd8c07010e3f4c6c587630f0a051c25e882304ce029422880c3011f02841364087821203bc8bd808f180e002485580470152114408c81470f061e24043878f024645f42bb850282470eb400490ab0d7a553c881851f1b02448a08cc08f02120eb40548451097a07aa054d17701de45ec08280092156011c05487750f1623fc891408f81de45ec08480092156011c000917908aa04647e9812307e2023a091c0092156011c8bc8d9722ed046620780a481df03bc084d17522ee308c4b040ff81fe11940008d9f00124e9423283ad00be0f8207fc46500be0eb474e85b700be11941d6850b07c103be07783f1082e45dc0848fd281df03bc07f8fd281df03bc8bb81098dea4374272803fa2fa448c00490ab032e15ec01f40ff8002023a077d17707f20bc42da40e185560ac48b59173021a1962041d509287222fa025cde717762f12004c083009600243d98150819701142e44083a2ee020c8bd804b00020fe4065883d26b203848bc80ef20c2362c22d40ef88ca0d02065d177019603bc041917b07f211dc03180090aea03fc7e9810b093e11441f040ff8002214a077c04b09850386041917b07f21752065d177010645ec1fc8477009600242ba800101960eb403491791b3e41840828192819712f48bb808322f60fe423b80090aea140c42687dd25ea20f49fa91790b0615a42449525262211448308105093d020e004833b009700242ba818f0096418402d81a12246440c0d9808322ea043c0ef87ad26b2379c0658fd28107012c83091230342440c0d98095031e00242ba810f03be1eb43d893590f1645dc03884771182020c7e985b517ce556405682bb227e0b648b54083a2ee11dc89180090aea063c087800103c245ec1fc8082815b11442328537093d012e004818f0aea012c8ba80ad1fa6448c0709103025a00fc20780ef22f500fe07f8d8b007e1d9c8be877906e1038689180ad1fa600242ba89f50f5a4d642da8d8a815b448c004804b22ea041400081e122f6063c2ba917707f211dc041c08310024372041c1b50ee6020c3d4404b81c2063c00485750002012c86e80ad2a0645dc1f8847709d102b61dc818f0aea3f4c89187730f5a4d649548d8a8097012c8bd8009031e15d400084e522fa20047e991230372077c3d69359015a362a025c10921ba063c8bb83f508ba012c00080a510023f4a084c109104a50648bb4109831e00242ba87790ee6448a070c101224502966c580ff194501b614880fa801304648bd86b500da45d408c917b05720fc40009123021e002420c880122ee45fc86e8477014a06d414880830f52476c34583751fc645aa041d2f50eae0f9c00b93708013448c070917d00da45d4031811922f60ae41f88fd302b2002409190608013043c000809b068211442329179013211d424f883d10764d6440185c901065564004913f08624d2c951916b0a2a04248b941599fa6448c070917d00da45d415c83f1031e00fc0ac9060807f043c01f8d8b0ec61d9c3b7877901523b8c4fa8451184105660c78fd3023245ec0d0910303662b343bc89f722ed0386070815921ba04ac03684ea82b304640ac812f8aba13d2091c0e11c963024520406d823245ec15c83f1000205ec8be857708f2448c03690dd10023f4c6f384350ed6063c3c5812f106501b60dc810f08f215dc17c85670a3e01b48818123113a230c3ca818f0f1604bc24f406d825a124c0978187093e072441e806d22e64c7c1b0815e8927063c0d084e920c10be6087877d0f2220fc3d8849f09261dca0bdd1230772046415c800102f64374400841e82f704648bd857d021e0ae41f882f9025e18bc881812d0396222c0bd81868c5f04948bb42f9836a04648bd818f159a1eac3b7896120c2068417c91028927063c09742d7a2fe3f4c99593591b1601fc0419061001227fc50388130b660aac9f941198002046422d4125824a1f1a08cc11905ad04be000845108ba0d048304119825e45d46f387670ef2448c087818f129a41840d091030366077c2bd811922f904be8918493025e4372249c2b922ee105c3bf8fd28573448c15c82d781c2054215cc0012a063f4c15c9175031e0b5c4a6906085af18bc0c7800100b6068488180950366022408780011fa601ac0228de713261d843b383750ef2077c24987db05220af416b916a8573) (ReplayFast.packedGroup 6 0xa1a08ccb8716e610a45af410fa21a2fb489a4109a36a46c42008ff4820716cc0cf410197e62e6c5c4820b175503fe53b8e9280a71bec029406980d21fc207dc6e711de142ca8c40ef8a1a207a074c2811179038692189aa81bf4bb44d540d989462f22065c05b025a06840a640c386ae29ea056ca7d015a29ea003c35114f60d5c1ad8a7d14f212cc3758e050186157454793c70cae001c8828a8a81870afc196832481833a1c54740b7896654ac0b68e050aba02dc3ff88d10f4229ea05bce11096654ac0b6843f0c9e23b406084bb087e193c86980b704260632060c7a5127228c4359819a815b411438587d50b9a2932054d0a3216a08fc7c44087810e190c544408795e6190c4c58aaf010e28849708b5b08dd021e3218aaf18661c1c579898b0c72212c2a98087157e48cc362846b0c51021e3218aaf06ae11ac04340a78aa64622052cc5d1a820eec5ec408f82e64822043cbad040222cc3ea892681070d64a0b407b88ee2f2a025c07b007e012c337407b858608441698339229e014e5398a89040a297a027c55316a5012e235803f85a608442a08a770672453a00bc2eb0c45003e33a930c8017002c007901d0492459a007c24f04963f32005d1af1fe609348ac400981d2072c09e803a8003448c0529061002e0004035898e8003003c087800b22f211fc0dc8099000200249994001809643740008009802e0294830917700124bb42da4009801617548bc4001814a418401f917500be026c007857b021e06e42ae800b001242ac00087ad03be078c0c78191057a02f425f910322d609ec099911b09724c9429f404b8522003c2bd810f03720004025916b009e4c7c3d69056809f00241c690aa80970024855811d001e15ec08781b9057a078c3d6931f04fd00fe00b80a520c2003c2bd800b22f2012c4c74017a2ee0fc40529061001e15ec08781b9001645e400083a3009e45d400b917b064220949958779107a00fc566404f801645e41d1800f0af6043c23f8453093e20f49958320802f0fc40529061001e15ec08781b90002105c20a82d70f5a20f401f81de802b4ae4217400f801645e4007847d22ed003e0079173021e0ebc14e917d002a4604246800f22e606dc00b917b001645e404c8009215600043ed87a9014a418404d804f0322440c0e580fb055645ac1bb857d03c5013e0db800b22f202643ed87a91599005600a80a520c1005600b917b002a2d2c0294015802a45d40079173054a005c8bd917700e206dc005917901320004087857d0e6623043c5803f831e02b46cf4015875e002c8bc8099002e45ec0079173036e0a9403d8fd3001242ac00a803f20c2040422b95792781005600b917b001e45cc087800b22f202640db82a500f63f4c1cf800921561304027933327821e1c40d9345078e114422b90611ae6490c0c78267117e00540d8916880f701ac205810725d6032a007c01722f645f40059179001242ac00080a5021e15f4830809b0a2a46040078fd30082012c20785c922ea1d843b5868500be4e043c5916b015a030416c826722d244fc036c1e90361003e00b917b001645e400490ab22ee01b48ba8453001e01ea036c00122fa0294830809b0a2a4604340917f083201b203dc4531b0d01b6052807a802f45f40368017014a16d403dd2ed20c1005e8be9177001645e40048017215501b68bb800b22f2002485583f1002f13949fa806d21b9002e005801720c1014e7e9803f87e24bb2005d177001242ac891800b220606440d9811f012a020c029803f08a201ec8ba809f00023ae4043829101f6074414e9172810f0fcc23b839d00e2043c02787db26661d443c18817265605141e483a504062c42005c08300a601ec8ba83f308ee448c087800b013e00040e580fb0522139486e81b50025020e01f807b22ea0fcc23b9123021e11448be857b029d014e01f807b22ea0fcc23b9123021e114400490ab091210e48be8053037215ec0ef849f031e064441c91031416446c86e403fa24601ec8ba800b001242ac01f84e522ee437423b83f317be01b6918838c807f448c087807b22ea45f40dc857b00a6077c0c78d731fa6379c01f876080a71ea401fc07b06be45d2005c01720c200fc029917b001242ac0009177001602fc228846500da45d2005c08722fa45ec8bb80092156002c881811f002e41840c7808301fe45d201fc08722fa109c01f4087810e005c830846522ea11448bd8009215601b48bb4087801242ac03d91750912002c881801720c245ec043802500a6111c7e9851f08162e2c891408780f645d400b9061000202fc0c79123001242ac8bd800b2206047c0d9840280f7005c07f906080db037c6c3400b801645f429d81cb00da063c94e406da2f6005c830800b22fa122429d931122ea002485584c1009e01b486e91230afa24fa036c00b22fa14ec6b4400f903620f447f400b802e41848bd8427001242ac2bb803f011e448c0dc80a7021e077c3d687a9263e542c86e81c70266002c8ba8465180e021c04f800101f602a4224400b821e15dc0dc81df0f5a1e1c3d4809f084e00248558001080a22fc005800f010e01b403d408f802e4184213803f22f615dc23c818f1ae611442329175080a030c24f808f1079030e0879122807f3f4c085803e8153183c1488053248600ec13381e508be45a4130921b01c1))))) (q (q (q (ReplayFast.packedGroup 6 0x78215dc55b287e11a47a741e183c2051a151c73d288e51fc2db40178546001c00b8af724d22a7c93482bb15be0824321873d0dc619742ec8ad5078a16bc43f87c9281a29d44a4873d0dc619742ec85851b6a15742228afc802f005c00342e18e5626aa00bc2bf0e7a1b8c32e85d915ee0824321801685470a8c2d882c78e7a1b8c72442a3800e4a84163926907e20a8c2ec8a69002629ca151d2690bce0a8c54e42c7a4d20b1c1f880070e7a09742ec8b4128fe0b5c0098a9b09322a5a16bc2d715a50b6600290b1129642ba163c61925421bdc2ec83f1000e0b1c009807306a20b44569947f05af126457742d18e7a49a4367820f057e48145d08aab00990b1e163926915390b1e2c7853110ee225c104864324d2197c487947f13fa1a3454d85770af6090c7da401384420b7436f858f041214c443a887f0fce1e4c3e28301060a16f42df825103820a9433082c700250aee37182ba857b31f414742bb89560984a3542b9a4f23b82158d09d080a428214ec64328510a462fa85ac85130cd458690c684ff0b1455f402d805a28ac1248243212509b633d80ee8433086452a42618956219a126caf7148627cc54e424ba7922f34711421992da260a105c7030245080e0f191d508124b4480e41ef85ba219491f41eb877603ba0a3c00701de0eec557402b83fa07aca378ab103de00ac54880ef04422abc0a389fc83df07f40f5946f15622abc2c78007154607bc321865f01de14c4162889883d72abc1018553000e078c0f781fd03d6082c3258b61245204fc1dc83c31552145c26e41eb83d607f2101c1e3092e2a9a0f7c1ef155d07f655786431e422ad20f7c5f101dd07ae0f586cf0aa61cec32986e30a22189c00c80f1014e47d4423865301de2a4c10483e513c249e4a8a804d04324adc13d84f108663a3494341eb83c62bcc2f786fb03de0ee41e181ea83df18dc53541eb8f6629b20f1c0ef15960eec00341478412001a077ca5f03de295c32480ef1e422992077ca5f028e07bc0778b790512298c52c8a570c92001c91480530a5e368c6da824c828f297c0f786e303d60932077c0ef09f207bc52b8a5f028e07f40f18a610dc2092c2ec81eb04061972125ca5f03de295c0fe81e314c2092c38c82608497297c0f78a570c921b240a381fd0e16092c0298a2d000e09b41448a630766294c4cb8a5084db51040fe414781de13e452f81ef14ae19240038559028e29942f6856128ba1a5a0a3ca5f03de295c0f18a6104da51bc0a3424b94be07bc52b864905d6001a077c1fd14be07bc52b86e301de07ac13640ef83de295c077813f049638cc136c49914b9098638081468497297c0f78a570c9229645bc869c81df09840778a5f03de295c32480070d923c9453294490dc6143438c8e230cba0ee42ec8e3883f3512438c86fe81df07bc52b81f914ca092c13080ef028f125c52a40ef94be07bc52b81e314c2238c38086010e7a051c077426194be07bc52b8649000e29645bc852e84b3142c2db424b83f2299452f815103de295c0f18a61000e092c126cb2914b9080e52e8a2d0e7a080a125c6e10c921b24a3781eb14aa0f0471c41fd83fa29920fcd45f14bd07be0f78a53000e297c36481f914a20d5c1688a2d132e04820fcc00714be292c029864b03f1080e5298a5f0d92190c989835714a107be52f81ef1496014c32581f9000d07be0fe8a6503de28b40038a5f0d922e8452d820314c618f438587c90496293c9348a51276a14346d1424b94be1b2417f8a50840707f45328ba114b60d2c32981ef145a1c1ca6280a714b2368c52e84a30abe001c1998a5083fb236c52f41ef83de297c15f88db14c907be0038a5f14c618f40f7805303f3487c52841ef94be298c0f78a5d0ad629542f78bd283df297c5318bd314be298c31e86c90bb211ac53286e51742293c52d84c714a107ae2ec85ef2a2629520f1c5db0c9214342558b0709320ee47308a5c83c3014c90f41d185c248fa0e4c3f30839071e8668bc283630d3c5a44189a5aa062410a419f8dce1a1a0cdc59b03f9065e328831c832712d4279413b872e04ea0c8c6471bc106362cb862a830f191c0fc417b8e7a51c20b9d4490e3226620acc46b0401053e37780a4828f2dbc19741458956184209ec643164504b638587cd0b26539471685630d4207bc4ab88848207472c081937e8247337461b83bb176d030e1448aae8183196c34640b7867226d2056c8db25c1001e0608007015a2a1c39d9210815b02b424c8a80815b001c601849b14fd001e0568a8911b62a3c541800715020f143228a4d0be202dca378a8b0db6197c08f87f314f21cd401580c314f902de0038a8109322a1a056c0071502125c53f4007818202dc0918a890c86293495f8a87000e02b2091ca4d151217c409140b79512030405b837f28da176409640b795062a2405b8b1314fd02de54480c10a2629342f88123257e2a1c0038a7d058a02dc542855f121e2a2c3008597267e276c21240078be2144c39e9269288e29e454586dd0442197c487858f0fe61e742af80071509048e546865b027a048c533413d8c4a2932096c8db151e190c09684f90a36145c53f874b150504b62a988db1b362a3a091ca8d20e607fc14483b90d9218ec3a7889712ca1e5c2c88259067a1a342138a81056a369c12f411f908239bc9e8411da526) (ReplayFast.packedGroup 6 0x1bac25b816709ee03744358415082e49e403983b90116038c5ce853b0ade14d4287851309f2072c01a80bd0ce603ac0748235172102f60b382e7004200d437580e506ce0cac11882a7017a11b42b2955b0c72193c6528127142d03ae5ce853b0ade14d4289850f0396059c17380350dd619cc074823501c3038419540e981d203ac2cb8c8881d7318400381fd00a61c0c3e48c190e1503a600c865301660a32071c6eb096e059c27b8073072e2e72070c38504d9031602980c481bb142c435407382ce1bac0399518816f059c17380350dd602dc512407383ae01ca054c8c7158501e67fe90e7226a1dfc8e0407382ce00dc37588732a3100b603c80a900e625e401680d7000a1cac12f80dd01c218b45d883db28fa2c3414480e903322d3a070c02d0e5625e45d8872508e103768c283d129f501e6039802d12f2038407182331dba03ac06e807881c725e408e802d004608b490c80e306e60322070c97901ae1cac1428005005a2d4c054807317620384a3e80e9961a03a485c90c5213209c453841259bfa37fc394411d846e08e4011953681530d2c1a6939500e625e401680d706ea02a401180352432038c0df816b1f722c0c8a7909920ba436488c826b008e06d426f40a992f200b476e80c880f3137402c872c80e725e401680c900e60d34054407392f200b40648725023a25e401680d707321cfc10d8bb101920d44039807911b604944259198824b035c0928c030956490c585846b024d0496976921320dd02a651f8edc80f325e4016821b01920d4403981cd027e001403c8c2d0c8e498416f8c8680f304fc10d80050dba07bc5cc812f24ca211446586950e9d01ce09f800500e62ffc5fd86dd03dd01ce46d8a72805b001419a401797c2353a009c2e102a100160778007000a1cf4370865d0c02005c934802d1596004c039853329f60234968928f055e039401182b104660aec11e90bd080a42ea039c07300f21b849ba40798026054439e86e10cba01cc3008acb24d22b7454e8a43247e1fac3da923d0942277c2ee84c480e71cf4370865d00e601e43c692690e7a1b8432e801300e618040a88acb0152325c1ef8b8e815305445658aef17ea15f46e240798c022b2c1ec81c280e7004c39e86e10cba180493488d504c2477c2a585510aae1c9c25592690fa61cf47118b7b049624b4a9d805f192e1c1421180a916ea157c5b640138e7a1b8432e860124d204fc00992e0805b00b40024049a92e0ba2016c6e10e7a19742ec8344802712ac9e48e232a7651ea002c2c7002e49a43718013005a098460184ab0e7a097437183f10c3249a436783752892388c388841907aa543c039947b24f209541c2958908462cbc002807900922c0c1338125036e137a092d085047e3dd208fc06f2a8d01e67bb908320ee2774aa6402d80261b8c00b92690d9e054409287d3005a1cac03c821102ba047c6f8953480f30b1c39e825d005a18b43959269024a1f4c00b81510026176403c86b90e12482c0b78ac521e905be00c873d033a05841ca411f823e05bc522419d8e561f4c0a8892500f105760b78b02805b186493481250fa6005c0a880130dc61b3c1d09535033a0844016838525ca2cbc0b58035004200dc08d84b7026a1b0c11085a105b2183c0f681bb02ba4f6421141bb9ee608fc83b419d8d9e186493486e3024a004c00b8151074254d43e9873d003206ec1c2819d26962cbc11081c7000d088683c90a7067e051a0e3c1c704420d6c1dd8ca884430b7c1108b3b1539071e0e38ce3053a320a0e3c221077a32020cec00702a249a436786e3074254d41dd819c83770e5412a92b6833b1f4c0a8824c824b49a400b815100260b1c37183f10dda0dd40928007028e06ec133819d038e001403984f309ea093425084b30aba0a0c7bc8f69146d0a0e16f88a310460a8c1998ad8833b05441d0873d0d9e06744f0805d0506107c23383e0833b028400c8619000e4ed43f587a524d20af41c290e1165e0b440ce833f214e0b667bd823f212906ee1f8821100a63ddc850908320ea06d42be85072aee17aa092c01702a2004c39e82c704ba176437192690e5618b403984f30d7201e4108816f1606427484f9077024a41d203cc00504ce00640e382d9037601e41108b1d077a2cd215ec02d046e08e40e3825f0046224a12ac03524f208dc016407980f22d9c5be8b37165608249dc82dd0f820a8c12a8b5d056a194c15e82c883770efc4a58b0e82df0844029816e823f0014108811f212605bc51b411f96062fcc110955c80e71f4c2a384f480271cf4163825d0bb20fc400b9269027e047c71184e115324b84009926915320bac03981ba85d72c7c039c35b00e5047e39e82c704ba176400b926907720bac2708a9925c2190c5d3811e85d749a437182c70e7a097420c801705d604fc1f884bd12ee12ac60194491c3213cc23187d305de001c10482d685df186493482ef1f8e4404443911c85df1bb41778fc31f8a15fc9fa42ef8a0a1dec3b3810b298d0bae0ff927905d612aca3d42eb89c22a64970822113f902f605e80bf0032097a168c35b14650afe1308150857742cc20290ae8547082432483c505dd005e30c8007002e0a8c15f8385256218641a686e30e7a511c2ad8947070a2234a8c926904222d5c1be82bb28f614e427a42bf8dc60a8c15f82d11832)) (q (ReplayFast.packedGroup 6 0x18fa061c55711e9030602e860c817f22841c3832a817308741b6808880bb02e4a24850d0956451402e8055003a01cc05f870d0d6e1c2437f80c101760ea2060c4ab0da24eac59e40bf817214346cd805509561b44375805d0a1a02e48a2944900e655540bb80bf0e2e197400e8967224a50c42ec8d370b1a04fc06082852966038469b83b901861a443aa8a88818734dc3aa8ccb19ca222466b40c180aa12ac36886eb00ba143405c9145289201cc0029555006605dc05f87170cba259c892855d0bb200740a4899b0b1a04fc1dc82b50182030c55940c19a6e1a4454680eb119e04bc2d48877112e0302097c66718dd03ae3ad80c0817f006405c86d1017e12ac37594492aaa0174286914500aa01cc43c817727621ca414386f9275e1092070c0070d22048a05fc0550dd61b4402e887912ce512428684ab228a00640398149000a1bfc0758dab0e2e07dc0fd8329050e2604154816906dd01ce039814c817301742868055003a1bac00c84ab0da21c8c38c87110aae1564269896710f201dca238bd716f501de2d08b2500462ba202ec50d00aa006425593e92826225471187230e22259c2d585a680ab01dc02a82e7017e02e42858815144e01740a640bf80ee015417384ab0a1a017498c8e22817301dc02a87b3023901de02a82e705ca1afc25585570ca653e405c8d7d007605341db87650876038202ac2e705ca04ec02a809b00760f3c1e68077017e20b408e40bf80ee04ec17282e700aa026c01d83cd079e007437584ab025e143405f8e1909e6032c0b48319061615145378ab70c0e207a097c13b05ca0b9c02a809b00760f34976801d067218344e6812f00b501de09d82e505ce015404d803b079a4bb41e7801d0dd614242a881cf0c4e162c4e7805b247604ba02ac13b05ce12ac02a85090b7238cc4368b3102990156375815d095604ec17282e700aa00ec279830b06320f3403b89e1251e3fa44e78a5480ef1bac0ae84ab02760b941738055007613cc1858319079a00644f08533051a273c38b8a550dfe01da02ac2e505ce05740b7813b0032076c0d2814d00aa516a0b7c0190956155c329924b00d1057609d80190a161434268815d04b224a479d85f682bb0a34329811c827735d405c83d500ba143408e40b9803212ac32980b904560184146412f86d251544f587ee824f34cc24b8d2281c71834203405d803212ac8a287230ab22f5c71186bb0b4d016e17e86031571015639182151321007602a805d05ce007417280e30c3e027c0a69413028a1ecc35f805b0239038e5e7805c811715a42d1405b8ca218d404f8b6280ab0074328806300b601542ab847080ab007402e806300aa4fa428687190dfe0c2c184830717c9015600e806300aa022c285841e81172d4c6ba8a1a803b194402e86bf01160094255822b003a019e31886150c69007602e80bf011606c400f8e3305ce0b9435f86510dd600642a58571105e0074ab08adb273a019c14782cf0e81022e02e82e705ca1afc328808b0c3e18d2070c2e703e2527c93d40bf8dd612ac28694bf03f102f69768b430111022e02e82e505ce0064328808b132200ec05b89291c661bac255801d09b612c48c587190a1a2d4c0f180bd251e049c27b831706160e4a05ec1e305ce062c5a99237017e2e8c52440b7879a2052045c05d05ca085202ec0b7017a1434285808b01c638cc3838967146a1bac07085570ab2152c266813b18c6017419c860905fa043c8de9135126a078c1e08a3a81c302f4286808b01c638cc00c86d10e8203c205bc0bd0a1a022c51a86510dd6006425586d11322038405b822881c302f4286850b0116038c7198651003212ac11580e123162ef45a981e3024f2b0c58040e18ca2017c31f40bd81c638cc38389670b3a167c51a8651003212ac7118b171c2a1c6405e81671d8226445a9803b07aa4b0c50d40bd8e0e3fc44b3408b81c61c1c4b3859f017a388c76080e3017a388c255946b0ca21bac00c86d11322038404583d50451038605e886b024d02f6416870712ce16742cf8a350ca21bac00c84ab0da2142c05e802f0042059c93c88a10c124a3c0708b4c817b142c071870712ce167c255812703fe085411580bc824f20b40718e330ca21bac00c84ab0da22644114822b023b2d4c50d40eb807606940a640e38dd61c1c0718651003212ac3688185132208a4074c05b0c7d038e383896702ce3fc451a850d0da212ac3838967099e02dc0b3859f0ca21bac00c80e306564c0445040e38e0e0e0415640bd828e001c4c5921e801f059c1738035003212ac93c800f00f2142c3d9881504f248f409f87230e22228414789670e56163405e896d126a0bdc00340bd85f603ba007c1670dd6003c2869518801f00840178037017a4a3c3d9927902ce12ac36886eb016e0ce41718b91043a003c2e180e316a62b0c89689b7226a4464072c5a51595038e00c8741048103160398b9d039602a42b9890d00f20b9c0b386eb065601cc0b9802f05ea038c16785bb022a12b427d80c481c701e4010928f00e605cc37580bd095a13ec06e84fb03fa001c57a8053292503760058ac114a902f600c80352a76194c24040a980e62e740e5856f253901e6435850b00e61bac25b816709ee144c287841509f202f4045855d05ce0ce4713807906a211ac0548281210d02f620b95188117) (q (ReplayFast.packedGroup 6 0x2b4c47286452ab61fe2012c50b001212ac00286e323a61c6446b400f902a003c5138818801f09e43918c03102a289c00788b90c7d003e00c82790e460a1a005c6510b3e019a004c4ab003a0154004800b1806142c00783cd004a1c24226804d0dd613cc03286eb02ce032c1878322804b0024368801d00aa002c00786eb0956132a007c279102a289c388806112ce088c28584ab0fbe48f2005c6d109561bac00e80550012002c02e800f05fa1824157838e801f2784592400b80120174005806500ae1834007400b89561b4400586eb152a0022007c02703c5002e004805d003a1bac25586b70e22002c01280312602136a005c00909561c44157821d00164c0418691fd09b5002e00484ab0e22007402a805d001600dc15780390e121adc38786eb0032175c9e7939f051638cc26d8bb5109e03ac421400b89561c449cc86b70da2003c01894d7285a002c2848b3d017100c638486b70dd6039c0be821d004a0c341888226804b18342e9400f8e221adc37584ab0f66136c26a800b01ce540c10e9301135a174a005c7090dd6535ca168fef21d2210c15780ea8013015400e86eb09561b440198009013600c449286c2801300240128a27079a12ac5c2800f0292002c02e86eb0da200ec02d927506721c3c3f1821c80b7002c02e80550dd651dc00e8009004a289c019800b00ba01540b486eb06725384a6086f30cee3fa4302955b01b900ce0048025144e0f342558b85001e052402a8033007608bc0cd4033801600ca012c009001e142c255802509aa451403940258012003c60180190049003e2858c0300aa0074375801909561b44a2d80b7102a2164a3587230e220f5403c89910e6201da005c0090a16300c02a801d0dd6006425586d10016003c4b3805b28b602dca35872300ed016e00e800b00aa003c4b380310012142c60182230ab2016c41a9527224a4bbc2b789d680b712ac37580090a1613cc368801d001e1bac0048c0300aa2e3400589670062088c0a281fb0ab201746b489331002181460180c2801f00242858055003a1bac255870f0d6e1c4426b84d5228a01cc0a48dc309e62004065400b8012142c6018055003a1bac25586d1247a20ac0b3800b0d6e1c2426b943b167a0134075836d1001002e004850b095648f40b38c0300aa00643688eb31976002c007814513364514012c7230b4d003e004850b095648f40b481671056007c07688f1029a2ce42b9400b8032516c40a872307aa264401d400980ba002c71980091afa0472004c00b1c66017408e802500b608bc060800929f6006402a800b1c66017400e84ab0da2155c329822b1252264401d8167010a003c1868bb50176013472d80c515ad0216329855700aa0064368821d1c4e09041c188ea80b7009400494fb00ba006402a800b1c661bac25586d1023a155c329822b1322016c10e8b910b11016e00c865313221bac556838111361622007c28f155a0e2a004c00b1c66002432985b68013030402e800b1c6612ac004918b1afa2d4c5618afb067244b489a85a522310026060802500aa002c719805d09561b4400487110aae15642668eb316a643545618059067244cc567913508263eba004c0191322009402a805d0dd612ac3688009051e4bb402f805b0e1a3acc2c483dd01e6003a02dd4b50e51002600c89910da218fc9768bb500121ca410e8085061a0132004c025095e2ed402f811525da030402a800b1c66017437584ab0da21c344b38eb30b120f740b380bb00b602a405e80090b76174205ec0550e1a501c4b340a98152123a02dc5cb017d009602e8609001638cc02e8055003a006425586d100b6155c329822b125202f40128967048216840fd828702ee02fc1c5838902c502fe19c8a0704310096005805d05fa009202dc00b1c66017408e4025803212ac3878711071e136c02c80bc8017017402a801d0dd612ac36880bf0e1e259c02d927501c2180c2d0802510f2194c96885652972009c74c8bd100162952070c055017e1c3c329805d09561b4475987d10239016e05f86530e1e017402a801d09561b4402d8eb327621f4406085d10bfe540c0138a550cf60aac9c98b5304ca049a06ec6710205016e00e80bf0dd6017432986030e464b4402d867105fa180c0e784e716a60c6c10140c396a6030a02dc9cd00b5030e33885ad0636423413e89c8817f03a4061801900ba015400e86eb09561b4406e80e112ce02fc07292750b42170c27984cf09f604bc713886f050d04be18688fb03c5039606186eb00aa0cac07089671302006425586d109e6133c1c38728817f015407089670186006437586d1007216640c984cf0e5203944c086eb00aa006405f40e58032038402a89670b3200e445040e1803202f402e8aac81bb1bac25584d109e5030e00c8055003a1bac25586d102ce030c2688063017a032c43c83dd02ee01ca065c70901d60eb4a8a40c38196059c00c85a701860532065c0c10f66059c00c899100ba015400e84ab0da2156498b814b09ca02f407080e501d6266c674863f02ce006405e80eb1ada032c06e82fd238223ec88691bd1ffa47148e4913509222b2c022810715fe14941898fdf1899037605e82fd004e19c43a08bd107160372075c21d256e0132072c019017a015400e86eb0da218fc05d8b8d13aa0f9422580e5071d03860b48f9b25de) (ReplayFast.packedGroup 6 0x26404b805c8007000c05780bb00ae016404880950132025c24d849913a2267c71687fd0f9a1ebc4698e091e3627c448988350c022daa02cc0bb09320d5c4cf4057812a025c4dc899d0c8a00961a48972801712644dc4003800602ec4f38645137e025404b81231c5a1f3404a80971c821c2a001c0950132025c02b87170016000c0c1802500b6060c02c8025816a0092001c00b034202ec133818f012a026404b8d690006017624c89b9133e27941ae8e2c8007031c00180cf01a2034c04a8099137e279c50081230c8a04b43658e791c5e506c703405981760162005c0bb00ba002c02b890d0e1a1c5c05a80bb00be4f741598441031a07d4452405f80ae02ec386890d1ad21b3c37193f909ee2efc07b853c8017015c02f800b006e110c93d940111d5002e02b805f121a1c5c05a80bb11d6002c15980f9088d002e05780bb0016117c0c084410cda483202fc0bb00bb016404a8099012e016e4df8a131c1222443e68e2d0245016624c80950132025c4dc89f11c1222443e68e2d133d015e0d1834f0d9e015c13a872880af4a7c3a48099012e386c772893b00fa3b9a01dc42b253d00e601c803b00931444002403980722424024898d1412025404c8dfb10be1f3413b89b28093001448280490a1a240202ac513000901260038099012a36e442f87cd04ee23ca01cc03b000a1cf436780390092015428689a080ab25c404a809319aa09d4576891c8093191c322895d1742267a01cc73d0d9e012413a8aed000e0254049809704ee1ffc3d28ddf125612641a486470071012600280490a1a0292024c00500921264286827726c6025404b89e3069225945d0864712d10126002850d12f9011e72b87fc8077263404a809713660d243218a22807324845d0891a8067478c5068353100d00c6376804a805f191c5fc4027800e4ed40a34015802a21b432987b30a12003c0178bb5004e10dc2c1402790da38cc3d98009003212ac368870700621b9c2cb8a35004e0122018c00f0012180c17e836b066e1b5c8db402f802a194c71985090022002401786350d620afa017c009001e0054719802f0a120dac3ac80b312ea326419b9503021100be00a86530aa211b2012c18d0c6900560048331002a003c004802509a24ec49e183b100621d641b58c99005d00c60de8974805f46c41fc91b4804b00bc00887b3004900be00a802f001e00247338033159600c446d8649160900ce00790530022099c89783f9129644cc4f7912c80632b2c46d8d1a802b00bc008800904ce38cc19b8025210e414c023912f006244c423e83a30066147c0828455002a02aa019c009002238cc19b8025210e00bc829912f006244c41d1847d008e099c25e8033020a115405587710eda4cac3ec832107de10c41fd860f12ea34f45838b26806707248294031801200447198025066e00bc8979053001e12f4018953b006500c6004800f002238cc0128337005e44bc82984bd006200ce0e4912c806324b430f80591ee21d62017c0111ae6003c017803300721ecc018403989a2273c0f1403380120cda017c009066e38cc008800f001235cc0178031804a26dc3ac402f9ae6026ca9d892d00be367c5da803b28f20ec40f18b3f1ee22af456181bd12c6291a008c02f00660024008833500c9004600480570da2003c0188033007200642ac84ab035a015498b805b0ca205240c6805d11be1b9c03094a500222d1a032c00f006200cc00c8559095606b402a80570eb217940ea860313b10186004801909561b443738a35004e0ba202ec05d02520dac19b813f1fea46d40f1800703fa104c314405d86d60cdc02e405b80ae00640078559006212ac0d680550066002402d833712ea0dac02ecc991fea46d420781e280b712ac02b93170032003c2ac8031035a015401c803300121b4402d94a50dce1d64301840c80b712ac00c8031035a0524004805711be00ec98b800f0eca24b202bc4d10032003c2ac8031095606b402a803300121d6419a80e280ab022408981aa807300c400484ab0072142438486af0e0e227c0268765154900e635788668067156400484ab0a1a1b8c43394488063002425587d30062143437184f2806300bc0a4814b013a003c00486d1006600e437386990062485410e894105d207d40bb87590da6038a018c019001200bc0d08033007200c402a897506d6015c64c8f1080af0274017814b02921a640d0800912820ba40fa828480ab1c941454039805e003c968800f03c6003c01c860b0066101a01cc02f0296003c26880390c06078c90a840c807300bc01980310342002400780190ce2180c17e8039019225d455d403986a20a1414581ff0e4a25d4572403380120cd2018c03100121f4c284802f07fe052404e814b0426006432881a11106457c27a856d011500c60178149013a052c10986d10032156407886510e0e068400487d309561d0444186350c7e18cc166890d00521b9c911819e805f003c719802f125216da017ce810956462c00781b107b9009e911859f032d009656188db1269003e0078c0300120094470882b11d2142c2558aa11c7648dc6cf88ef01f605942b988d90e32511c01a813507aa1b440178a390fa60ee419a8fb916a62e042858e3b18060cd42a18fb90bb22e1c08c83e2804b009c46d8027004a003c1dc8290804f0094601800915f6)))) (q (q (ReplayFast.packedGroup 6 0xfc35486a5015201ec2e940a98e3e1b3c3688f1d14520544a1e800b0a92021203dc07f09ca36b4010838500fe139478f8f151cd2041c02b8001013a0d9c17a803f0b620fc420a800d1e263a4c2bd93f300f6375a03fc057013a008401f86a50d5a0c9c1c2956a80af015c2ec803f013a08bc10d82b50d9e01fc18881670016001c07780c10412014c0548b5302fe183203fc03f00ae171c04e82f50b621b3c355923d00fe02fc0618d831b7636a40da80bc81871b3c20d860c80ff015c2ec821b056a1b3c03f80c1801603bc2ca815880ff01fc05fc03f00ae171c04e82f5004216c43678e691cea3a1470983851cda070405ec60d07e203d203fc03f00ae171c01086cf020e01fc7108e2b1c6e0e142428e25036e0a9430683f121bd01fe083804300ae027417a86cf036a057c9178767134a01fa02bc09d04360bd40108375056a1b3c3688057070a0c44ab68f351d0638d40db800b000e03bc0af8159263e22bc3d687c304a2094c10485eb03ba4c6c56e40578d9e015c79140b78d9e084407f409d813a02dc46d80bd16a61b3c0bb8335015102f646d803f0d5207fc3fb8f570cae02fc49b80bd18560d6c61c40bf8d52176499f40bd91b6524c7a08c80816f1b3c0054021818202dc05f871d0e4250043678331007e1aa435286a70d560aa410f82631eae02f43eb84f7004205aa060c6cf016e0cc436b8f0e817f5004367833104223a4c4a181011da60d6478740b78d4a1ab436780b705520a9ca7040b7807e1b3c025821f1fc6099c05b85b10d9e1b441f88339143a3dac7348f1508ee252c3bf83ed1e26388441081670ede528c4ad8ec8817b1b3c05bc60d09f60ce4791403f8d9e181401f40a98e3e1c8438a86d10e3a4b840a88124807f1b3caad803f015202e416686a90e3a285405b40b98d9e2f1a01fc6cf2ab602a401f86a92a5e541405bc6cf0ce20c6c7af40a98d5202a438e915f142902d60f3823f198e3402059c65b1ac102a6368846b0ce23d7c578865f0cb62a346b093ff0daa080460e88a916a20bcc69d8b8302ee1cdc42d40a394ee37ba04fd58303c502763678211066a014c749409b98de30ac5d28995187102668af888280ef500c03b4097a63605046538be3230e356204ac007029e2dd2049c159115249ac01787031611024604f8c8881170c0c3238c128113021c6384085869a2d54aa9407d832a082c0034079917638cc9094077a2821fd4243835905ba1f543e4875d06f20dec994924d021a06e402d406799fa2f041dd8c4080cb4984350881c805f190c01740618da2488ca2c925d09b1000e001811e80bf000c0e9405d80061cca02dc003115501660018c14806f000c3a6403580064cca010c059026a04dc099812b006a13942858020806b0fc42d88a290b8244348e08425238e4b6423b83ed0e5603f4412810f226a1de42be81b303bd008609a8137026604ac87a8021076a1324390871f1bfa06a45864021826e44dc02c83f102ce04cc01b8021006a44348e091c523920adc292907101461cac2288930806b000c1f88137026a046c01080350836085c2e080011e2a367478c82151d26042c3a140598bb2186c02bc46b0015011e004851c80773b8436886a2807300e4121824f231d00e659091ac805711ac1404025817635ea005cafb000e0eec532400380060564454830311521f944c28277134d000e01c88f900b2239c0128909001600e404a8097000626f4501897f134638b43fd92551f42253a001c02b12321cec02386cf012a0264001803b003203c42a891ff13f100ee02e801901e21544480400380b6217c3d380190ca22464001803b012a024c05380571bbe25ea02dc095013236e400c80578ca2246439d86cf000600ec07880a70aa2278a015c9190e76002c04a8099012e00ac44787b900ae016c31d846080b7002c04c80971aa6280a015c9190e76002c04c80970056382402bc095013228146dc852d13f615743cd402b8132025c42a8e0912ca287a012c00311ba025404c80251b9a1e7c42a8dfb0f4e002c02b8a02804b00e447c400b92321b3c00180390122009402d800b0a9a10fc25983651ea238142908e530272157401a8021137628e436589131386197c36d864310b9002e02d8039001600aa02ec099012619241e28e3f1ca1016e04a80970056011c6e6879f26c638b43d389a700af1b24090404780062372015c919000600e404a80930056247c4df899d12e609dc3ff87a51bbe26ec9e98e4e8057246401584ef024500ae04a80971c5a1f944068357123213bc9df8952804b000c04c809700560094497804700ad009604a8099012e00946e687a30f3e1ebc9b18e091c5a26ba012c039012a025c4ce89cb0c760092015c02b00b5015e0018039012a025c48e8e2d123d00ae04c80971c1222443e6802b0072015a015c099012e382444887cd012a38b4015812280b724642778a128007246401c94730006016c02c88e680b7000c4af899d012a025c02d405980b223ca02dc9731ba208144a2405986ae025404b83470ffa0a640498190800701640018093012e016c83380030126025c828857b1211016e04a8093012e243482140598006024c04c809720c9015e4ce827712e5000e05d8267018e033c06880d3012a026404b800300ae26fc4f38a0102461914716812d0ffe1a4c6ec4057812a) (q (ReplayFast.packedGroup 6 0x46cc8ed91d6a042c9a192ff0ec200341f88d2b0c1a3c12006c0030da234040408e8f007a010493c81531bf1000601a8021002e003401d800302161c74390821109020794011826724f216c4368804300020dd401f80810082054c6f984591c0500fe3b0876925fe1f8411282cb05263ac2000c0430d9e1c740018721042212040f2802324f216c401f876125fe089419c800080871b3c1f8860d120500fe36880810082054c764403b8e3a000c390800d042212040f2828b0d9e00d401085b1002e364434582251b6e1efc306882907e2011201ac021002e000c39086cf0e3a00d4108828b007e010c6c88d9d1b2a00ec6db860d07e216c4367833505ea3e7c3df88290089010e38e80030e42084424080230516278493c86cf0216093c1218ed50c1a0fc42d880431d86379c3b092f5074a3b1a021c6d11e96323c7638ecb01763b140aa8829008637ca01fc71d00061c8400b803504221204011828b13c249e401085b10d9e1b446cc8ed91d6a3bb4085803b1e0a18341f8803f1dea3be47a58c8f1dfa02ec7628155105237e4021c76b298d00fe2d880030d9e3be41d28827256a0cd417a8f9e801b1b3c00b8035004216c400187210e3a00fc0218d910d1655ec6db87bf0c1a003441483f1051e01166d49545074a3692021c0210d9e005c01a803f0b62000c390871d0216010c3458ed50c1a00341f8828f1d8e34043b092f51d8a0e947658f4b1d85010e01086cf002e00d401f80430b6255ec97f8761063e34ac02b403f8b62005c01f4035806a01146c682431d1101161248074806b000c6cc8e8f047e3ad2006c0210b621b3c30683f10bb2005c0018b19006a36647478eb5021600346808a770db21d844d892ff263900d62ec85b10d0a00d401fcd8d1d12116474f403582221b3c53b893721da0a5c23c81c500b63644021805e8043005c36786052ab636dc76a809f07e21b3caad860500063c1412186851ebe1a24085871f0e421c54368871d1dd200d40f6802103fe00fc2d68beb101221fc3e4804505ea22b402082b910f901163678ba900063c1450c83750e0605c201fc6cf0c0a556c77480350ce2080430788a7100e0a6c3f3937b05ea3d0404d4021806a000c39086cf0e3a3aac143820d11b629da00bc0030e421b3c38e821b002e1814aad8db71e0a00d40108eab050e092453b8b9517261a1430b403584ce08440018f051d5609a47744017802e01ec01f807b006a011400b40578d9e0fc43069582808b08442d880450b8e3d2475582492991011610885b10d0a3ab4124804313a63d3201ac01700f600d401fcdb70b8e1a146dd4035802e01ec01a8f490b8e1a147a64035802e01ec2d880030e421c7401f85c72b06078c21080d5051e3aac7a5804300ae00d47a9403f84ce005c2d886a90d4a1b3c2e7860d07e200fc0358f3f008a0e9441088290ede1dac6a780571bca4c0c756406b8d0a005a01fc0030e421c7406a828f1e961a147568f550086015c01acd771d89005e03d80030e421c747828ef9002e0a1c00185b100f636647828ef90b8e3c2403f8dd3002e3a3c8d586cf14ee2d4c7768451007e00d477a8f4b1dfa3b144108ed9268a01b201ac06b0216000c36783a526560cd418683110cca3bc470e81c1006900fe0018d9900863be41fe81e3021616c401f84151dea0e741d2882110521ddc3b583c9040e020201fc0031b323be41fe81e30b62107c7a58efd1d8a0e8c410803f1006563c218407f80063c1408580171d1e010c1fe87210d9e1c74050828f14ee2d4c228807f04e63c5a03fc0ab181e1dc200bc0030d9e035498182111dea374c133801680f7000c3458d990822078c2ec85b11df21084208800301aa3a3c3a9847718cd01be35486a50d9e173caad405996a6002a02bc24921fd00fe02183f10b62000c02b876125ea4bfc1f4803f090a3ad42e38f0880af0fc400185c91cc500fe0f380da8077000c12382451b31008600187210e3a07cc2408210803f1b3c2ef4003807e16c4367809d05ea015c03f807b003e01bc05a84e50c1a0fc420a8021020e000c0068ec71da23b0c2418d78804301ac72e8e751cda39fc73882a1038a120c08583eb10520162001c0b500de008404e80570d4a01ec36786a9007e01fc7ab860d082a0fc415584e50bb2007c035816702d216c415a871f0e421a9c36886ab01523cec9f989e1042200ec05e94e904ce11cc6b7910f017e000c06040bf9e4e3cac4a58dda8007041c001876117d102a67448ea71d3e3a5c74d8483054202a41f540b580de007c010809d00ae1a9403d807f02ce05a417a8375007e16c438f86a90d9e1b4438e86ab226e2ebc30683f1017a02d436280bf1bde50f4a51800b08e22d4a05fc6c50da2010c05f8e5d1be63afc0a881b7031e264a05fc1e7047e0034066810716b239d205ace7d1d9e3cc47528107054202d205ecf3b059e0842037c0570d4a00fc35485d2803f015c352803f0d52174c037809d00ae1a9403f8169007e1aa436786ab1eae44dc1558baf0c1a02f408b9219003e43ea05ec09d00fe059c3688db10d8a35fca51841e80df015c03d807f007e16c436784e5120e36cc6c88d891b523684241806f054218341f883ed015320a402e407b80fe015c010803f0d521a941c2807b1b3a045c4008a29120e174a03dc09d00420e1403f816700ae) (ReplayFast.packedGroup 6 0x13e4044403991b64b840a8802f00ae1c1c37690d1218e212c0188338806f157c026402f800203bc46d802f17f25094637402f80a603bc2fd800111b6524c6719425180900065a988db0002004401786ed006e154c287947d009500de02b864f005e236c00080112ad2195c60180ef006e00e427e87cf2a3e24da01cc8db282a304a01bc0570c9e0004ab486571bd6229c8f488db116e47b42ae951f0f96557c006402f80ae000446d80371a0e195c07785fb0e0e2d4c0188201114e47a4017951f21da557c2ae800d087e149a01bc00111b63244017c0ef005e195c2fd8936805f341c02b40138d8e050c3a3400196a6015c00980390b2e0244017804503c61c1c2a982e70d821ba401b80bb069e05dc00081ae808b193c1e980450bed00de0ac80470072015c383802f006200dc46d806718be01445b2403788d613fc044402f91b6015c0098039008e193c16d8159115249ac38386ed009600dc5ea802f01260bb45ee81411605011e01c855300ae165c048801305ce0b94360850900d100e600982e705ca056445391e91152215c93593bd00ae165c3638b530122193c01c807d1912270421f800d0e8e14a406c802f0116155c1eb91a880732d4c009805b0012078c23588db0dda2bac01c849b012900e6376860d00ae1c1c01a855b0e82015c327846b0e0e03bc37680471526471c80c8309006600e202dc46b11b6300c42580888027015c2cb87071282004a02bc96311b62be2028c91719a100f610088a924d600f45a9404f8aba01363e5800c808b154c21e83ca80870114387834d050e01141a68923059a011401280bb0e5610b4395870700860f9435786b90cc60eac25281e90e1200343838391100a4c8c0ad8ea1089a113c2398257089614641cd80710af6014414f81750245011602281610e221c24386834d072a1cac0424045843a01140268057009d01669cf81ae80af1c441a6827b031206aa027c7090e0e10cc958932309161a1428c40458e221c241a68085070a22340578433250e2fc438386b91c5227a2021c70928762b1a012c049004a0162020c37b10f6465440540318ca6154c018403f8ca62a4a01ecb5b0e0500060008184807700041c04037800212a201ac001041d00ce000838a80630004919402d80021ca2011c0010d85007e00086eb297e1b0a00ac54d0019004601181e3003e00546498c45000600b468585010022250c946402d80460054622801f03c6324c2fc8958805700049cc8354802b00540118030802b008c376801f03c600ac0018b351856320448b8315002a329a015c011003f008c0f188bb005630ac01181e3117600ac62281e3117637ac1ac801e805737ac45988a723d22a7403b8abe8047078c011802b11b622ec36a8af31b9d00ae00388db0dda078c0158079153a04fc27d823a805700ac003881111b62a72015c8db0046078c909802b030e2ff2015c1e311b6001c011802b001a484c0168deb11621ef445387e723d222a442b93bd0d8e1b6416e952d006a1d1c2af8b1b006500d693593290fca305c091918d04de4aea019c55f29fa557c71e849506c60d8423d849d00ba00dc12d92fd02f237ec2958613094e10c2016cdeb115249ac9da84e311b63202015c8db02ae484c01588a71bd500ae37681fd0ebe2a72011c8db0046078c24d8aee8047008c5a980258002155439f834b0ca6009410780bb0eca23d496a907c80470004011846b0696001c0158b530ca62ccc006802d040222a43f2808f028d00b601188fc805711ac46d8b3516fe0b7410088a9114e47a45a980010fca1b541a586c70ca62ccc5a2800d246a39341ad918d0c3a148a011c0010e7e0d2c02780f080431bf41c7400d800e0034077401f8d8e22a445388b30e9e47a43ea89271191005e31d80648027021c5ea400d87762b9a001c8db157e000c17a89750c1e236c36c800d003e004c3fa88cb119a234c3f287ed0faa0b0c13385fb00662ee2009c8db001a007c0098017255a15743e783590d0647b427c8582802f0d6436c880b24e6005a00fc6d928ea4d540418657002f203c9de91e50aba13e42ec86ed1312556a009c8db0f6d00361ac86d90d8e1bc449b88a911661f541bc867f0e9d000e1ac85e312dd0006000801709f21a9435584f280030004354800d003e1a9436780030e3a18142eb80d70026005c27c871f0e421cac238828f009600b45a98311016d004e010800d0002000c36784192722556c0094021801a078c00b86cf28964e4417e83f91e91007e006801f001a01ba00bc00d002e3d6400186851e01005e00686cf002e4e44aad800d003f000c009401781860002009cf5f0d0a3c12006c0010e3a1c84006872f04210036010800d0002000c38f87210d9e1c74009841708361cac1478471017229dc6e5801e8027004c362800d0002000c39086cf0e3a3a9453b872b051d004e000871f0e421b44009871d00061c8400b828f001a1b3c0514021801a0004001871f0e421b3c368871d055e4bb406f828f05020084051400d801a157432b846b21d9003600686d100021c7c39082e0802f1cac000400d8042005c006800100061c7c39087150e3a560420d80231bf21a2c43e40238d9e1b440158ddd014a3bac00340218da2054200bc00d0d4a1aac27686cf0da21472006c71f0e2a161a000c01700061b3c01085b1006a))) (q (ReplayFast.packedGroup 5 0xb400f85b68017000439e834d07260e64154927f005a007c001800a803f000439e834d00560e4c1cc82a906a2001c32682d525ca160400f816d027e17140a3402b80021cf402180348043154c000800302a20b2401f8020803b000401186e500061cf401d8033005a03bc0158a99003a00f2015c001004600cc001815123de00ac077402d80aa0002015c21100a64cf2011c00100aa000438986e50046000439e8533116a0232010c00300420e82011c031071d00361a6800d0059007e1a680b0802700bc860400983d6001a001c00100121b8c286800304c10026286800500060cbc0fc4003801212ac00187190e22155c000850d0dfe26642ec801f15a2014c3758ae30b1a004c011401f80061544000850d000a1564004871109561bac030893505a60b0c029911680271afc00f4003801200042868005008a000c4c3896b138a255449e8e951351000e022803900024fa4009814900c614340028009095600ac025869b1b26084c16982c30ce2000c02991588057001c02280010a1a0014004802b05a60b0c029821122ad00ae00093e9001200ac108862d00a60f92015c04d0dd612ac004802b007200049f48013008e0114286800505a60b0c029914f0df2007c016869b009101362558009007200049f480130a1a04fc38d86ff003e1a6c3038c0315a2014c2f040498c0e300c32a4045895600049f4850d007201142c6804b00260124003404b8dd6176440f865d0e1a007a024c0450d3e00e409f80010a1a0024255858d05da1fa43cc859127d20ee402586ff00921c1c00f404b808a164400093e9077200e40048831008e012660c8b970b5d01160228006808f0524031850d0686084c33c8911079a18d438b8870808b00e409f82f701dd00e6a248000805f3dfc01790c2806f220401b8038807b0e541a58a2f0582469c1ad8146807301245864021961a368c002821d003a008201bc17b000100c622783fb03c500be1fb81e28053126c0f1401d8bfa078a006c54f0019004e031807280231b8c310400f8aba00da005c9c703c50006000800a8007197c0594001800600bc02b80010022003c00080ef0bf6080445391e9277a236c36380130c8234d4a478cf0801f0d3c2ad80bb02ee003c02c4011800203bc2fd8201114e47a4017800300ae236c0128b53000e00f467181230cbe44a4aaf804e801f19442cf845f013200a2001c007000203bc46d801d0072003c0018ca90bd218a4640400f80ae00bc46d801d0022003c3838039000e0004376955b0476158459a8ca10c8a025c0188c9c8073236c017801d0022003c056401d96a6015c017801d08d6000437686050072) (q (ReplayFast.packedGroup 4 0x1400d8008800b000c077898b208a17cc0a340018002001c006814101de0eec004800500150036077800d000d00060018000801b0eec521400b828e009c9358850800b001413f4009800a2afa000ca3d000a00240058c95000a00048228c5f00ce0b149df880d10161f548f480131a8e1c1c14a81a7291618e46098d2f0032029c05281d9001a003a009c9510d1e397a007c0410cfa1ce2006c00f1a5e4114a45400b80122f6a002c0050006002456e4005801600144c5803705ae001c00d80ee80170014005800d00230784003400d800a001c077800300560eec970400b8006190c579802b25c10016000800b065a0044323864300262ff40008639000a002c37e8023000e13e439e81d1001a2b4400a837d165a0072009c0010c86191431c800500161bf4011800709f247bc00981d1002a2b4a009c00100160cb4003800509f2004c00a81311901004e000800b065a3272008c001000a13e4032800680170004005873d0021002e07780250002004c0008a110016001c104801f004200a43138001000e001427c8065002e048c0ca813d1ab604c400a83b28043001c366800319a22f749da87c9291634bc01080290149007e00382090016007a009ca110016000c0a8909915c20abc00940258016001c1dd801f80064b82005c00b004a) (ReplayFast.packedGroup 0 0x1c0018005173e0002003caf3002100164c5800701de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38913 : (runProg 6 (evenMask 217) (s38913,get4 s38913 0) p38913).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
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
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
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
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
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
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h40 h46 h56 h63 h64 h76 h80 h84 h85 h90 h93 h99 h107 h114 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u104 := (R u40 Z2030 40)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38913 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,Z6850,(R u1 Z3 1)⟩,⟨Z866,Z4623,Z866,Z866⟩,⟨Z1827,(R Z5222 u93 93),Z1827,Z1827⟩,⟨Z2700,Z6136,Z2700,Z2700⟩⟩,⟨⟨Z164,Z3784,(R Z7061 u99 99),Z164⟩,⟨Z1119,(R (R (R Z4788 u12 12) u76 76) u90 90),Z1119,Z1119⟩,⟨(R u7 Z1993 7),(R (R Z5425 u93 93) u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u56 (R u40 Z2884 40) 56),(R Z6340 u80 80),(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4011 u12 12) u76 76),Z7316,(R u7 Z336 7)⟩,⟨(R Z1363 u28 28),(R (R Z4899 u12 12) u76 76),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2259,Z5625,Z2259,Z2259⟩,⟨Z3119,Z6518,Z3119,Z3119⟩⟩,⟨⟨Z629,(R Z4286 u90 90),(R Z7596 u28 28),Z629⟩,⟨Z1633,(R Z5045 u114 114),Z1633,Z1633⟩,⟨(R Z2501 u104 104),Z5960,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3390,Z6739,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3644,Z6885,(R u65 Z21 65)⟩,⟨Z926,(R Z4686 u114 114),Z926,Z926⟩,⟨(R (R Z1867 u99 99) u104 104),(R (R Z5313 u90 90) u93 93),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2738,(R Z6194 u28 28),Z2738,Z2738⟩⟩,⟨⟨Z247,Z3835,Z7091,Z247⟩,⟨(R u7 Z1146 7),(R (R Z4809 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,(R Z5467 u114 114),Z2083,Z2083⟩,⟨(R u57 Z2947 57),(R Z6376 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4079,(R Z7412 u80 80),(R u1 Z395 1)⟩,⟨Z1388,(R Z4940 u90 90),Z1388,Z1388⟩,⟨Z2306,(R Z5687 u114 114),Z2306,Z2306⟩,⟨(R u126 Z3206 126),(R Z6560 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z683,(R Z4383 u93 93),(R Z7695 u28 28),Z683⟩,⟨(R u1 Z1668 1),(R (R Z5078 u84 84) u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2556 u114 114),Z5994,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3454,(R Z6764 u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3696,Z6919,(R u1 Z37 1)⟩,⟨Z974,(R (R Z4744 u12 12) u76 76),Z974,Z974⟩,⟨Z1911,(R Z5342 u90 90),Z1911,Z1911⟩,⟨(R u62 Z2781 62),(R Z6245 u85 85),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z296,Z3877,(R Z7129 u28 28),Z296⟩,⟨(R u56 Z1195 56),(R (R Z4834 u12 12) u76 76),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2151,(R Z5525 u93 93),Z2151,Z2151⟩,⟨(R u121 Z2963 121),Z6416,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z459,(R (R Z4136 u84 84) u93 93),(R Z7494 u99 99),Z459⟩,⟨Z1464,(R Z4971 u93 93),Z1464,Z1464⟩,⟨Z2344,(R Z5768 u114 114),Z2344,Z2344⟩,⟨(R (R Z3315 u120 120) u127 127),Z6628,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4446 u114 114),(R (R Z7752 u28 28) u99 99),(R u7 Z722 7)⟩,⟨Z1724,(R Z5117 u84 84),Z1724,Z1724⟩,⟨Z2640,Z6030,Z2640,Z2640⟩,⟨Z3509,Z6797,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3750,(R Z6961 u28 28),(R u65 Z69 65)⟩,⟨Z1046,(R (R (R Z4763 u12 12) u76 76) u84 84),Z1046,Z1046⟩,⟨(R Z1949 u46 46),(R Z5380 u90 90),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u56 Z2831 56),(R (R Z6304 u80 80) u85 85),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z3978 u12 12) u76 76) u84 84),(R Z7241 u99 99),(R u71 Z319 71)⟩,⟨(R u57 Z1248 57),(R (R Z4864 u12 12) u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2219 107),(R Z5570 u93 93),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 Z3046 121),(R Z6464 u85 85),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4211,(R Z7529 u28 28),(R Z519 u43 43)⟩,⟨(R u63 Z1571 63),Z5013,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u63 Z2409 63),(R Z5853 u114 114),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3351,Z6712,Z3351,Z3351⟩⟩,⟨⟨Z782,Z4508,Z782,Z782⟩,⟨(R Z1763 u114 114),(R Z5170 u84 84),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2670,Z6080,Z2670,Z2670⟩,⟨Z3550,Z6817,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3613,Z6859,(R u1 Z7 1)⟩,⟨Z879,Z4643,Z879,Z879⟩,⟨(R u40 Z1831 40),Z5239,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R Z2716 u84 84) u114 114),Z6148,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R Z190 u84 84),Z3803,(R Z7073 u80 80),(R Z190 u84 84)⟩,⟨(R Z1125 u85 85),(R (R (R (R Z4793 u12 12) u76 76) u90 90) u114 114),(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R u71 Z2018 71),Z5431,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u56 (R u40 Z2894 40) 56),Z6350,(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4023 u12 12) u76 76),(R Z7346 u99 99),(R u7 Z340 7)⟩,⟨Z1369,(R Z4909 u84 84),Z1369,Z1369⟩,⟨(R u107 Z2269 107),Z5630,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6530,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4299 u90 90),(R Z7616 u99 99),(R Z649 u93 93)⟩,⟨Z1641,(R Z5058 u84 84),Z1641,Z1641⟩,⟨(R (R Z2505 u80 80) u104 104),(R Z5970 u80 80),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3420,Z6745,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3651,(R Z6889 u85 85),(R u65 Z25 65)⟩,⟨Z942,Z4704,Z942,Z942⟩,⟨Z1879,(R Z5320 u90 90),Z1879,Z1879⟩,⟨(R Z2744 u61 61),Z6204,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z269,Z3859,Z7096,Z269⟩,⟨(R u71 Z1163 71),(R (R (R Z4816 u12 12) u76 76) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2102 57),(R Z5494 u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2951 121),Z6392,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4093,(R (R Z7437 u80 80) u99 99),(R u1 Z405 1)⟩,⟨Z1392,(R (R Z4946 u90 90) u114 114),Z1392,Z1392⟩,⟨(R (R Z2316 u46 46) u61 61),Z5698,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u126 Z3210 126),Z6572,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z4400 u93 93) u114 114),(R Z7705 u99 99),(R Z701 u80 80)⟩,⟨(R u1 Z1677 1),(R (R Z5086 u84 84) u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2581,(R Z6002 u99 99),Z2581,Z2581⟩,⟨Z3469,(R Z6779 u80 80),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3713,Z6924,(R u1 Z41 1)⟩,⟨Z982,(R (R Z4749 u12 12) u76 76),Z982,Z982⟩,⟨Z1920,(R Z5350 u90 90),Z1920,Z1920⟩,⟨(R u62 Z2789 62),Z6260,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z304 7),Z3881,(R Z7145 u99 99),(R u7 Z304 7)⟩,⟨(R u56 Z1202 56),(R (R Z4842 u12 12) u76 76),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z2162 u46 46),(R Z5535 u93 93),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6424 u99 99),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z473,(R Z4142 u84 84),(R Z7501 u85 85),Z473⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z4977 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2377 126),(R Z5777 u114 114),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3320,(R Z6646 u99 99),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z745 71),Z4452,(R Z7766 u28 28),(R u71 Z745 71)⟩,⟨Z1735,(R Z5122 u84 84),Z1735,Z1735⟩,⟨Z2648,(R Z6044 u80 80),Z2648,Z2648⟩,⟨Z3519,Z6803,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z88,Z3757,(R Z6980 u85 85),Z88⟩,⟨Z1077,(R (R Z4769 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1969,(R Z5398 u90 90),Z1969,Z1969⟩,⟨(R u63 Z2839 63),(R (R Z6310 u28 28) u80 80),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z3985 u12 12) u76 76) u90 90),(R Z7265 u99 99),(R u71 Z324 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z4878 u12 12) u76 76),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2228 107),(R Z5577 u93 93),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u121 Z3059 121),(R Z6486 u85 85),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4231 u114 114),(R (R Z7568 u28 28) u85 85),(R u107 Z538 107)⟩,⟨(R Z1600 u93 93),Z5019,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u107 Z2428 107),Z5874,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3357,(R Z6716 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z817 1),(R Z4530 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,(R (R Z5179 u84 84) u114 114),Z1788,Z1788⟩,⟨Z2675,Z6104,Z2675,Z2675⟩,⟨Z3568,(R Z6829 u28 28),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3618,(R Z6865 u99 99),(R u1 Z13 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4654,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u40 Z1837 40),(R Z5262 u114 114),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2720,Z6172,Z2720,Z2720⟩⟩,⟨⟨Z194,Z3809,(R Z7080 u80 80),Z194⟩,⟨Z1129,(R (R (R Z4799 u12 12) u76 76) u93 93),Z1129,Z1129⟩,⟨(R u40 Z2035 40),Z5436,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u57 Z2935 57),Z6360,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z4030 u12 12) u76 76),(R Z7370 u99 99),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1375,(R Z4917 u84 84),Z1375,Z1375⟩,⟨(R u107 Z2274 107),(R Z5639 u114 114),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3198 126),(R Z6536 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z653,Z4322,Z7630,Z653⟩,⟨Z1654,(R Z5066 u84 84),Z1654,Z1654⟩,⟨(R u57 Z2512 57),Z5978,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3427,Z6751,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3666,Z6893,(R u65 Z29 65)⟩,⟨Z961,(R (R (R Z4735 u12 12) u76 76) u90 90),Z961,Z961⟩,⟨Z1894,(R (R Z5328 u90 90) u93 93),Z1894,Z1894⟩,⟨(R Z2767 u85 85),Z6212,(R Z2767 u85 85),(R Z2767 u85 85)⟩⟩,⟨⟨Z288,Z3863,(R Z7100 u99 99),Z288⟩,⟨(R u71 Z1175 71),(R (R (R Z4821 u12 12) u76 76) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),(R Z5511 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2955 121),(R Z6402 u85 85),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4116,(R (R Z7447 u28 28) u80 80),(R u65 Z422 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z4955,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2321 u61 61),(R Z5732 u114 114),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u63 Z3231 63),Z6586,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z705,(R Z4408 u93 93),(R (R Z7734 u28 28) u99 99),Z705⟩,⟨(R u65 Z1695 65),(R (R Z5103 u84 84) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,Z6014,Z2613,Z2613⟩,⟨Z3475,(R Z6785 u80 80),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3729,(R (R Z6934 u80 80) u85 85),(R u1 Z45 1)⟩,⟨(R Z992 u28 28),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1924,(R (R Z5357 u90 90) u114 114),Z1924,Z1924⟩,⟨(R u126 Z2807 126),Z6272,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z308 7),Z3885,Z7168,(R u7 Z308 7)⟩,⟨(R Z1229 u84 84),(R (R Z4852 u12 12) u76 76),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2177,(R (R Z5545 u93 93) u114 114),Z2177,Z2177⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6438,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4162 u84 84),Z7513,(R (R Z489 u76 76) u90 90)⟩,⟨Z1553,(R Z4985 u114 114),Z1553,Z1553⟩,⟨(R u126 Z2386 126),Z5819,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3324,Z6664,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z751 71),Z4471,(R Z7801 u99 99),(R u71 Z751 71)⟩,⟨Z1749,(R Z5133 u84 84),Z1749,Z1749⟩,⟨(R Z2662 u99 99),(R Z6056 u85 85),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3527,Z6807,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3764,(R Z6999 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R (R Z4777 u12 12) u76 76),Z1088,Z1088⟩,⟨(R Z1976 u104 104),(R (R Z5404 u90 90) u114 114),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z6318 u80 80),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z3992 u12 12) u76 76),(R Z7294 u80 80),(R u71 Z328 71)⟩,⟨(R Z1313 u30 30),(R (R Z4884 u12 12) u76 76),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u107 Z2238 107),(R Z5602 u114 114),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6498,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z606,(R (R Z4259 u90 90) u93 93),Z7586,Z606⟩,⟨(R Z1604 u127 127),Z5032,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u107 Z2440 107),Z5898,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3375,Z6731,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z830 1),Z4539,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1818,(R Z5188 u84 84),Z1818,Z1818⟩,⟨(R u56 Z2679 56),Z6116,(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3574,Z6837,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3633,Z6879,(R u1 Z17 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z4668,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1860,(R Z5299 u114 114),Z1860,Z1860⟩,⟨Z2729,Z6184,Z2729,Z2729⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3828,(R Z7085 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z4803 u12 12) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u56 (R u40 Z2044 40) 56),Z5441,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u57 Z2940 57),Z6368,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4043 u12 12) u76 76),(R (R Z7401 u28 28) u80 80),(R (R Z386 u80 80) u104 104)⟩,⟨Z1381,Z4929,Z1381,Z1381⟩,⟨Z2282,Z5659,Z2282,Z2282⟩,⟨(R u126 Z3202 126),(R Z6546 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4352,(R (R Z7648 u28 28) u85 85),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1658 u80 80),(R Z5071 u84 84),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u121 Z2547 121),Z5986,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3443,Z6758,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3689,Z6898,(R u65 Z33 65)⟩,⟨(R Z968 u84 84),(R (R Z4739 u12 12) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1899,(R (R (R Z5334 u90 90) u93 93) u114 114),Z1899,Z1899⟩,⟨Z2772,Z6232,Z2772,Z2772⟩⟩,⟨⟨Z292,Z3873,(R Z7118 u28 28),Z292⟩,⟨Z1187,(R (R Z4828 u12 12) u76 76),Z1187,Z1187⟩,⟨(R u121 Z2126 121),(R Z5516 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2959 121),(R Z6409 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4124 u84 84),(R (R Z7470 u80 80) u99 99),(R u65 Z430 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z4964,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2334,(R Z5741 u114 114),Z2334,Z2334⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6604 u99 99),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4427,(R Z7740 u28 28),(R u7 Z714 7)⟩,⟨Z1712,(R (R (R Z5109 u84 84) u93 93) u114 114),Z1712,Z1712⟩,⟨Z2632,Z6024,Z2632,Z2632⟩,⟨Z3501,Z6793,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3737,(R (R Z6939 u80 80) u99 99),(R u65 Z65 65)⟩,⟨Z1032,(R (R (R Z4758 u12 12) u76 76) u84 84),Z1032,Z1032⟩,⟨Z1934,(R (R Z5367 u90 90) u114 114),Z1934,Z1934⟩,⟨(R u56 Z2826 56),Z6292,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z3973 u12 12) u76 76),(R Z7205 u28 28),(R u7 Z315 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z4860 u12 12) u76 76),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2186,(R Z5561 u93 93),Z2186,Z2186⟩,⟨(R u57 Z3022 57),(R Z6450 u85 85),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z493,(R Z4184 u84 84),Z7521,Z493⟩,⟨(R u63 Z1560 63),Z5005,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u126 Z2393 126),(R Z5838 u114 114),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3333,Z6698,Z3333,Z3333⟩⟩,⟨⟨Z774,Z4494,(R Z7822 u99 99),Z774⟩,⟨(R Z1759 u114 114),(R Z5150 u84 84),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2666,(R Z6064 u28 28),Z2666,Z2666⟩,⟨Z3534,Z6812,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z141,Z3778,Z7055,Z141⟩,⟨(R Z1101 u30 30),(R (R (R Z4784 u12 12) u76 76) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5420 u93 93),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6325 u80 80),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z3999 u12 12) u76 76),(R (R Z7300 u80 80) u99 99),(R u71 Z332 71)⟩,⟨Z1355,(R (R (R Z4890 u12 12) u76 76) u114 114),Z1355,Z1355⟩,⟨Z2242,Z5609,Z2242,Z2242⟩,⟨Z3115,(R Z6506 u99 99),Z3115,Z3115⟩⟩,⟨⟨Z620,(R Z4267 u90 90),(R Z7591 u28 28),Z620⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5038,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2461,Z5930,Z2461,Z2461⟩,⟨Z3384,Z6735,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z851 65),(R Z4567 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 Z1823 40),(R (R Z5202 u90 90) u114 114),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u56 Z2683 56),Z6126,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3591,(R (R Z6841 u28 28) u99 99),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3609,Z6852,(R u1 Z4 1)⟩,⟨Z873,(R Z4627 u114 114),Z873,Z873⟩,⟨Z1828,(R Z5227 u93 93),Z1828,Z1828⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6142 u99 99),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R Z166 u12 12),Z3787,(R Z7068 u80 80),(R Z166 u12 12)⟩,⟨Z1121,(R (R (R Z4789 u12 12) u76 76) u90 90),Z1121,Z1121⟩,⟨(R u7 Z1995 7),(R Z5426 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u56 Z2885 56),(R Z6342 u80 80),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4018 u12 12) u76 76),(R Z7322 u28 28),(R u7 Z337 7)⟩,⟨(R Z1364 u28 28),(R Z4904 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z5626 u114 114),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3120,Z6524,Z3120,Z3120⟩⟩,⟨⟨Z632,(R Z4287 u90 90),(R Z7605 u99 99),Z632⟩,⟨Z1634,Z5047,Z1634,Z1634⟩,⟨(R (R Z2502 u80 80) u104 104),Z5962,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3412,Z6740,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3645,(R Z6886 u80 80),(R u65 Z22 65)⟩,⟨Z938,(R Z4687 u114 114),Z938,Z938⟩,⟨(R Z1868 u99 99),(R Z5314 u90 90),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R Z2740 u61 61),(R Z6196 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z263,Z3841,Z7092,Z263⟩,⟨(R u7 Z1148 7),(R (R (R Z4813 u12 12) u76 76) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),Z5483,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6380,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),Z4089,(R (R Z7413 u28 28) u80 80),(R u1 Z398 1)⟩,⟨Z1389,(R Z4941 u90 90),Z1389,Z1389⟩,⟨Z2308,Z5691,Z2308,Z2308⟩,⟨(R u126 Z3207 126),(R Z6562 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z687,(R Z4391 u93 93),(R Z7696 u28 28),Z687⟩,⟨(R u1 Z1672 1),(R (R Z5081 u84 84) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2566,Z5996,Z2566,Z2566⟩,⟨Z3455,Z6765,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3707,(R Z6920 u85 85),(R u1 Z38 1)⟩,⟨Z976,(R (R (R Z4745 u12 12) u76 76) u114 114),Z976,Z976⟩,⟨Z1914,(R Z5345 u90 90),Z1914,Z1914⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6248 u85 85),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z297,Z3878,(R (R Z7130 u28 28) u99 99),Z297⟩,⟨(R u56 Z1197 56),(R (R Z4836 u12 12) u76 76),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2157 u46 46),(R (R Z5526 u93 93) u114 114),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2964 121),Z6418,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z460,(R Z4138 u84 84),Z7498,Z460⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z4972 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2345,Z5769,Z2345,Z2345⟩,⟨Z3317,(R Z6632 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z723 7),(R Z4447 u114 114),(R (R Z7753 u28 28) u99 99),(R u7 Z723 7)⟩,⟨Z1726,(R Z5119 u84 84),Z1726,Z1726⟩,⟨Z2643,Z6032,Z2643,Z2643⟩,⟨Z3512,(R Z6799 u99 99),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3753,(R (R Z6972 u28 28) u85 85),(R u65 Z70 65)⟩,⟨Z1047,(R (R (R Z4764 u12 12) u76 76) u84 84),Z1047,Z1047⟩,⟨Z1955,(R Z5393 u90 90),Z1955,Z1955⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z6306 u80 80),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z3980 u12 12) u76 76) u84 84),(R Z7248 u28 28),(R u71 Z320 71)⟩,⟨(R u57 Z1253 57),(R (R Z4866 u12 12) u76 76),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u107 Z2221 107),(R (R Z5572 u93 93) u114 114),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z6468 u85 85) u99 99),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z531,Z4215,Z7555,Z531⟩,⟨(R u63 Z1572 63),Z5014,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u63 Z2415 63),(R Z5855 u114 114),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3352,Z6713,Z3352,Z3352⟩⟩,⟨⟨(R Z783 u12 12),Z4515,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1764 u114 114),(R (R Z5172 u84 84) u114 114),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u56 Z2671 56),Z6092,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3563,(R (R Z6819 u28 28) u85 85),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3614,Z6860,(R u1 Z9 1)⟩,⟨Z882,Z4644,Z882,Z882⟩,⟨Z1833,(R Z5241 u114 114),Z1833,Z1833⟩,⟨(R (R Z2717 u84 84) u120 120),Z6162,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3805,(R Z7074 u80 80),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1126 u85 85),(R (R (R Z4794 u12 12) u76 76) u90 90),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R u71 Z2019 71),Z5432,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u56 (R u40 Z2897 40) 56),Z6352,(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R (R Z4026 u12 12) u76 76) u114 114),(R (R Z7355 u28 28) u99 99),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1370,(R Z4911 u84 84),Z1370,Z1370⟩,⟨(R u107 Z2270 107),(R Z5632 u114 114),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z6532,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4306 u90 90),Z7621,(R Z650 u93 93)⟩,⟨Z1643,(R (R Z5059 u84 84) u93 93),Z1643,Z1643⟩,⟨(R (R Z2506 u80 80) u104 104),(R Z5972 u80 80),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3422,Z6746,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3661,Z6890,(R u65 Z26 65)⟩,⟨Z943,Z4716,Z943,Z943⟩,⟨Z1885,(R (R Z5321 u90 90) u114 114),Z1885,Z1885⟩,⟨Z2746,(R Z6206 u99 99),Z2746,Z2746⟩⟩,⟨⟨Z270,Z3860,(R Z7097 u28 28),Z270⟩,⟨(R u71 Z1165 71),(R (R (R Z4818 u12 12) u76 76) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5495 u114 114),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2952 121),Z6394,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4095,(R (R Z7444 u28 28) u80 80),(R u65 Z415 65)⟩,⟨Z1393,(R Z4947 u90 90),Z1393,Z1393⟩,⟨(R (R Z2318 u46 46) u61 61),Z5700,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u63 Z3228 63),(R Z6574 u99 99),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R Z702 u80 80),(R Z4404 u93 93),(R Z7717 u99 99),(R Z702 u80 80)⟩,⟨(R u1 Z1678 1),(R (R Z5096 u84 84) u114 114),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2582,(R Z6004 u99 99),Z2582,Z2582⟩,⟨Z3470,(R Z6780 u80 80),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,(R Z6925 u99 99),(R u1 Z42 1)⟩,⟨Z983,(R (R (R Z4751 u12 12) u76 76) u84 84),Z983,Z983⟩,⟨Z1921,(R Z5352 u90 90),Z1921,Z1921⟩,⟨(R u62 Z2790 62),Z6264,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z305 7),Z3882,(R Z7154 u99 99),(R u7 Z305 7)⟩,⟨Z1203,(R (R (R Z4843 u12 12) u76 76) u114 114),Z1203,Z1203⟩,⟨Z2171,(R (R Z5536 u93 93) u114 114),Z2171,Z2171⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6426,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z484,(R Z4146 u84 84),(R (R Z7502 u28 28) u85 85),Z484⟩,⟨(R u126 Z1541 126),Z4981,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2380 126),Z5779,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3321,(R Z6648 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z746 71),Z4455,(R Z7768 u28 28),(R u71 Z746 71)⟩,⟨Z1739,(R Z5123 u84 84),Z1739,Z1739⟩,⟨Z2652,Z6046,Z2652,Z2652⟩,⟨Z3521,Z6804,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3759,Z6990,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R (R (R Z4770 u12 12) u76 76) u93 93),Z1079,Z1079⟩,⟨(R Z1971 u104 104),(R Z5399 u90 90),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2842 63),(R (R Z6312 u28 28) u80 80),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z3986 u12 12) u76 76) u90 90),(R Z7274 u99 99),(R u71 Z325 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z4879 u12 12) u76 76),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2234 107),(R Z5592 u114 114),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6492 u85 85),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4232 u114 114),(R Z7578 u28 28),(R Z540 u76 76)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5029,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u107 Z2432 107),Z5878,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3359,Z6718,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z821 1),(R Z4531 u114 114),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1789 u43 43),(R (R Z5181 u84 84) u114 114),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2676,Z6108,Z2676,Z2676⟩,⟨Z3569,Z6830,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3619,(R Z6866 u99 99),(R u1 Z14 1)⟩,⟨(R (R Z913 u84 84) u114 114),Z4659,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1838,(R Z5271 u114 114),Z1838,Z1838⟩,⟨Z2722,(R Z6174 u80 80),Z2722,Z2722⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3823,Z7082,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z4800 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 (R u40 Z2038 40) 56),(R Z5437 u114 114),(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨(R u57 Z2936 57),(R Z6362 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4031 u12 12) u76 76),(R Z7377 u99 99),(R u71 Z361 71)⟩,⟨Z1376,(R Z4919 u84 84),Z1376,Z1376⟩,⟨(R u107 Z2276 107),(R Z5641 u114 114),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 Z3199 126),(R Z6538 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z654,Z4326,Z7632,Z654⟩,⟨(R Z1655 u80 80),(R (R Z5067 u84 84) u114 114),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u57 Z2518 57),Z5980,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3428,(R Z6754 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3670,(R Z6894 u99 99),(R u65 Z30 65)⟩,⟨(R Z964 u84 84),(R (R Z4736 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1895,(R (R Z5329 u90 90) u93 93),Z1895,Z1895⟩,⟨(R Z2769 u85 85),Z6224,(R Z2769 u85 85),(R Z2769 u85 85)⟩⟩,⟨⟨Z289,Z3864,Z7103,Z289⟩,⟨(R Z1177 u85 85),(R (R (R Z4822 u12 12) u76 76) u93 93),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5513 u93 93),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2956 121),(R Z6404 u85 85),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4121 u84 84),(R (R Z7449 u28 28) u80 80),(R u65 Z424 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z4959,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2323,Z5736,Z2323,Z2323⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6592,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4415 u93 93),(R Z7735 u28 28),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),(R (R Z5105 u84 84) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,Z6018,Z2619,Z2619⟩,⟨Z3495,(R (R Z6786 u80 80) u99 99),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3732,(R (R Z6936 u28 28) u80 80),(R u65 Z62 65)⟩,⟨(R Z995 u28 28),(R (R (R Z4755 u12 12) u76 76) u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u40 Z1925 40),(R Z5361 u90 90),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u126 Z2818 126),Z6280,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z309 7),Z3886,(R Z7181 u99 99),(R u7 Z309 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z4853 u12 12) u76 76) u114 114),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2180,(R Z5549 u93 93),Z2180,Z2180⟩,⟨Z3018,Z6440,Z3018,Z3018⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4163 u84 84),(R Z7515 u99 99),(R (R Z490 u76 76) u90 90)⟩,⟨Z1554,Z4987,Z1554,Z1554⟩,⟨(R u126 Z2388 126),(R Z5824 u114 114),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3326,Z6666,Z3326,Z3326⟩⟩,⟨⟨(R Z754 u80 80),Z4475,Z7804,(R Z754 u80 80)⟩,⟨Z1751,(R Z5136 u84 84),Z1751,Z1751⟩,⟨(R Z2663 u99 99),Z6058,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3530,(R Z6808 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3769,Z7012,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1095,(R (R (R Z4778 u12 12) u76 76) u114 114),Z1095,Z1095⟩,⟨Z1977,(R Z5410 u90 90),Z1977,Z1977⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z6320 u80 80),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z3995 u12 12) u76 76) u93 93),(R (R Z7297 u28 28) u80 80),(R u71 Z329 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z4885 u12 12) u76 76),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 (R Z2239 u99 99) 107),Z5603,(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6500,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z609,(R Z4263 u90 90),(R Z7588 u28 28),Z609⟩,⟨(R (R Z1605 u93 93) u127 127),Z5034,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2451 u127 127),(R Z5906 u85 85),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3376,Z6732,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z840 65),Z4546,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u40 Z1819 40),(R Z5193 u90 90),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2680,Z6118,Z2680,Z2680⟩,⟨Z3575,Z6838,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,Z6881,(R u1 Z18 1)⟩,⟨Z917,(R Z4674 u114 114),Z917,Z917⟩,⟨Z1864,(R Z5301 u114 114),Z1864,Z1864⟩,⟨Z2731,(R Z6188 u85 85),Z2731,Z2731⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3829,Z7086,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z4806 u12 12) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 (R u40 Z2047 40) 56),Z5452,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u57 Z2941 57),Z6370,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z387,Z4055,(R (R Z7404 u80 80) u99 99),Z387⟩,⟨Z1384,(R Z4931 u114 114),Z1384,Z1384⟩,⟨Z2285,Z5661,Z2285,Z2285⟩,⟨(R u126 Z3203 126),(R Z6548 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4362,(R Z7659 u85 85),(R (R Z676 u30 30) u46 46)⟩,⟨Z1659,(R (R Z5073 u84 84) u90 90),Z1659,Z1659⟩,⟨(R u121 Z2548 121),Z5988,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3445,Z6760,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3690,Z6899,(R u65 Z34 65)⟩,⟨Z969,(R (R Z4740 u12 12) u76 76),Z969,Z969⟩,⟨Z1902,(R (R Z5338 u90 90) u93 93),Z1902,Z1902⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6236 u80 80),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z293,Z3874,Z7120,Z293⟩,⟨(R u56 Z1189 56),(R (R Z4830 u12 12) u76 76),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u121 Z2128 121),(R Z5517 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2960 121),(R Z6410 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4127 u84 84) u90 90),(R (R Z7472 u80 80) u99 99),(R u65 Z431 65)⟩,⟨Z1458,(R Z4966 u93 93),Z1458,Z1458⟩,⟨Z2336,Z5743,Z2336,Z2336⟩,⟨(R u126 Z3302 126),Z6616,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4431,(R (R Z7741 u28 28) u99 99),(R u7 Z716 7)⟩,⟨Z1713,(R (R Z5110 u84 84) u93 93),Z1713,Z1713⟩,⟨Z2633,Z6026,Z2633,Z2633⟩,⟨Z3503,(R Z6794 u85 85),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3738,Z6948,(R u65 Z66 65)⟩,⟨Z1038,(R (R (R Z4760 u12 12) u76 76) u84 84),Z1038,Z1038⟩,⟨(R u40 Z1936 40),(R Z5371 u90 90),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6296 u80 80),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z3974 u12 12) u76 76),Z7213,(R u7 Z316 7)⟩,⟨Z1235,(R (R Z4861 u12 12) u76 76),Z1235,Z1235⟩,⟨Z2187,(R Z5562 u93 93),Z2187,Z2187⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6452 u85 85),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4191 u90 90),(R Z7522 u28 28),(R Z514 u12 12)⟩,⟨(R u63 Z1566 63),(R Z5006 u114 114),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2394 126),(R Z5839 u114 114),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3335,Z6702,Z3335,Z3335⟩⟩,⟨⟨Z778,Z4496,(R Z7828 u99 99),Z778⟩,⟨Z1760,(R (R Z5151 u84 84) u114 114),Z1760,Z1760⟩,⟨(R u56 Z2667 56),Z6066,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3545,Z6814,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z160,Z3780,(R Z7058 u28 28),Z160⟩,⟨Z1114,(R (R (R (R Z4785 u12 12) u76 76) u90 90) u93 93),Z1114,Z1114⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5421 u93 93),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R Z2877 u127 127),(R Z6328 u80 80),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4002 u12 12) u76 76),(R Z7301 u80 80),(R u71 Z333 71)⟩,⟨Z1358,(R (R (R Z4892 u12 12) u76 76) u114 114),Z1358,Z1358⟩,⟨Z2253,Z5610,Z2253,Z2253⟩,⟨Z3116,(R Z6508 u99 99),Z3116,Z3116⟩⟩,⟨⟨Z621,(R Z4271 u90 90),(R Z7593 u28 28),Z621⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5040,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u40 Z2463 40),Z5956,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3385,(R Z6736 u85 85),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z853 65),Z4575,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u40 Z1824 40),(R Z5206 u90 90),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u56 Z2684 56),Z6128,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3593,(R Z6844 u28 28),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3610,Z6855,(R u1 Z5 1)⟩,⟨Z875,Z4635,Z875,Z875⟩,⟨(R u40 Z1829 40),(R (R Z5229 u93 93) u114 114),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6144 u99 99),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3789,(R Z7069 u80 80),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1123 u85 85),(R (R (R Z4791 u12 12) u76 76) u90 90),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R u7 Z1996 7),(R Z5427 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u56 (R u40 Z2888 40) 56),(R Z6346 u80 80),(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4019 u12 12) u76 76),(R Z7325 u99 99),(R u40 (R u7 Z338 7) 40)⟩,⟨(R Z1365 u28 28),(R (R Z4905 u84 84) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2266 u12 12) u43 43),Z5627,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3121,Z6526,Z3121,Z3121⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4291 u90 90) u114 114),(R Z7612 u99 99),(R Z646 u93 93)⟩,⟨Z1637,Z5049,Z1637,Z1637⟩,⟨(R Z2503 u80 80),Z5964,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3413,(R Z6741 u99 99),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3647,Z6887,(R u65 Z23 65)⟩,⟨Z940,(R Z4688 u114 114),Z940,Z940⟩,⟨(R (R Z1869 u99 99) u104 104),(R Z5316 u90 90),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R Z2741 u61 61),Z6198,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z267,Z3854,Z7093,Z267⟩,⟨(R u7 Z1149 7),(R (R (R Z4814 u12 12) u76 76) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2093 57),Z5484,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2949 121),Z6386,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4091,(R (R Z7416 u80 80) u99 99),(R u1 Z402 1)⟩,⟨Z1390,(R Z4942 u90 90),Z1390,Z1390⟩,⟨Z2310,(R Z5694 u114 114),Z2310,Z2310⟩,⟨(R u126 Z3208 126),(R Z6568 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z699 u80 80),(R Z4393 u93 93),Z7702,(R Z699 u80 80)⟩,⟨(R u1 Z1674 1),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2576,Z5998,Z2576,Z2576⟩,⟨Z3456,Z6766,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,(R Z6922 u28 28),(R u1 Z39 1)⟩,⟨Z977,(R (R Z4746 u12 12) u76 76),Z977,Z977⟩,⟨Z1918,(R (R Z5346 u90 90) u114 114),Z1918,Z1918⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6252,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z298,Z3879,(R Z7133 u28 28),Z298⟩,⟨(R u56 Z1200 56),(R (R Z4838 u12 12) u76 76),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2159 u46 46),(R Z5528 u93 93),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2965,Z6420,Z2965,Z2965⟩⟩,⟨⟨(R Z461 u12 12),(R Z4139 u84 84),Z7499,(R Z461 u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z4973 u93 93) u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2346,Z5772,Z2346,Z2346⟩,⟨Z3318,(R Z6640 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z725 7),(R Z4448 u114 114),(R Z7757 u28 28),(R u7 Z725 7)⟩,⟨Z1729,(R Z5120 u84 84),Z1729,Z1729⟩,⟨Z2644,Z6036,Z2644,Z2644⟩,⟨Z3515,Z6800,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3754,(R Z6976 u85 85),(R u65 Z71 65)⟩,⟨Z1049,(R (R (R Z4766 u12 12) u76 76) u84 84),Z1049,Z1049⟩,⟨Z1957,(R Z5395 u90 90),Z1957,Z1957⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z6308 u80 80),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z3982 u12 12) u76 76),(R (R Z7250 u28 28) u99 99),(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),(R (R Z4876 u12 12) u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2222 107),(R (R Z5573 u93 93) u114 114),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u121 Z3048 121),(R Z6472 u85 85),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u107 Z532 107),Z4221,Z7564,(R u107 Z532 107)⟩,⟨Z1574,(R Z5015 u114 114),Z1574,Z1574⟩,⟨(R u63 Z2417 63),(R Z5858 u114 114),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3353,Z6714,Z3353,Z3353⟩⟩,⟨⟨Z811,Z4523,Z811,Z811⟩,⟨Z1771,(R Z5174 u84 84),Z1771,Z1771⟩,⟨(R u56 Z2672 56),Z6098,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3564,(R Z6820 u85 85),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3615,Z6861,(R u1 Z11 1)⟩,⟨Z887,(R Z4650 u114 114),Z887,Z887⟩,⟨(R u40 Z1835 40),Z5243,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6164,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3806,(R (R Z7075 u80 80) u99 99),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1127 u85 85),(R (R (R Z4795 u12 12) u76 76) u90 90),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R u71 Z2023 71),Z5433,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6356 u85 85),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4027 u12 12) u76 76) u114 114),(R Z7360 u28 28),(R u7 Z342 7)⟩,⟨Z1372,(R Z4914 u84 84),Z1372,Z1372⟩,⟨(R u107 Z2271 107),Z5633,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3195 126),(R Z6533 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4307 u90 90),Z7622,(R Z651 u93 93)⟩,⟨Z1650,(R Z5060 u84 84),Z1650,Z1650⟩,⟨Z2507,Z5974,Z2507,Z2507⟩,⟨Z3424,Z6747,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3663,(R Z6891 u28 28),(R u65 Z27 65)⟩,⟨Z956,(R (R (R Z4733 u12 12) u76 76) u84 84),Z956,Z956⟩,⟨Z1888,(R Z5325 u90 90),Z1888,Z1888⟩,⟨Z2757,(R Z6208 u99 99),Z2757,Z2757⟩⟩,⟨⟨Z271,Z3861,Z7098,Z271⟩,⟨(R u71 Z1172 71),(R (R (R Z4819 u12 12) u76 76) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),Z5499,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2953 121),Z6398,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4105,(R (R Z7445 u28 28) u80 80),(R u65 Z418 65)⟩,⟨Z1427,(R Z4950 u90 90),Z1427,Z1427⟩,⟨(R (R Z2319 u46 46) u61 61),Z5703,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u63 Z3229 63),(R Z6576 u99 99),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z703,(R Z4405 u93 93),Z7728,Z703⟩,⟨(R u65 Z1692 65),(R Z5098 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2585,Z6006,Z2585,Z2585⟩,⟨Z3471,(R Z6782 u80 80),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3725,(R Z6932 u80 80),(R u1 Z43 1)⟩,⟨Z986,(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),Z986,Z986⟩,⟨Z1922,(R Z5355 u90 90),Z1922,Z1922⟩,⟨(R u62 Z2792 62),(R Z6266 u99 99),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z306 7),Z3883,(R Z7156 u99 99),(R u7 Z306 7)⟩,⟨Z1210,(R (R Z4845 u12 12) u76 76),Z1210,Z1210⟩,⟨Z2173,(R Z5540 u93 93),Z2173,Z2173⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6428,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4147 u84 84),(R Z7510 u85 85),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 Z1542 126),Z4983,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2382 126),(R Z5817 u114 114),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3322,(R Z6650 u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z748 71),Z4462,(R Z7769 u99 99),(R u71 Z748 71)⟩,⟨Z1740,(R Z5125 u84 84),Z1740,Z1740⟩,⟨Z2657,Z6048,Z2657,Z2657⟩,⟨Z3522,Z6805,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3762,(R Z6992 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R (R Z4774 u12 12) u76 76),Z1082,Z1082⟩,⟨(R Z1974 u104 104),(R Z5401 u90 90),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2863,(R Z6314 u80 80),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z3988 u12 12) u76 76) u90 90),(R Z7276 u99 99),(R u71 Z326 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z4881 u12 12) u76 76),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 (R Z2236 u99 99) 107),Z5596,(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨Z3071,(R Z6494 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z599,Z4236,(R Z7581 u99 99),Z599⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5030 u114 114),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u107 Z2434 107),Z5886,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3372,Z6722,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z823 1),Z4534,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1790 u43 43),(R Z5183 u84 84),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u56 Z2677 56),(R Z6112 u80 80),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3570,(R Z6832 u99 99),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R Z6867 u99 99),(R u1 Z15 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4660,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1858,Z5288,Z1858,Z1858⟩,⟨Z2723,(R Z6176 u80 80),Z2723,Z2723⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3826,(R Z7083 u85 85),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z4801 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u40 Z2041 40),Z5438,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u57 Z2937 57),(R Z6364 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4035 u12 12) u76 76),(R Z7398 u80 80),(R u71 Z363 71)⟩,⟨Z1378,(R Z4921 u90 90),Z1378,Z1378⟩,⟨Z2279,Z5648,Z2279,Z2279⟩,⟨(R u126 Z3200 126),(R (R Z6542 u28 28) u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z657,(R Z4346 u114 114),(R (R Z7633 u28 28) u85 85),Z657⟩,⟨(R Z1656 u80 80),(R Z5068 u84 84),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2530,(R Z5982 u85 85),Z2530,Z2530⟩,⟨Z3430,Z6756,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,Z6895,(R u65 Z31 65)⟩,⟨(R Z966 u84 84),(R (R (R Z4737 u12 12) u76 76) u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1897,(R (R Z5330 u90 90) u93 93),Z1897,Z1897⟩,⟨(R Z2770 u85 85),Z6226,(R Z2770 u85 85),(R Z2770 u85 85)⟩⟩,⟨⟨Z290,Z3866,Z7104,Z290⟩,⟨Z1182,(R (R (R Z4824 u12 12) u76 76) u93 93),Z1182,Z1182⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5514 u93 93),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2957 121),Z6406,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4122 u84 84),(R (R Z7451 u28 28) u80 80),(R u65 Z427 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z4960 u114 114),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2325,(R Z5738 u114 114),Z2325,Z2325⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6594,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4416 u93 93),(R Z7737 u28 28),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),(R (R Z5107 u84 84) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,Z6020,Z2620,Z2620⟩,⟨Z3498,(R Z6789 u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,(R Z6937 u80 80),(R u65 Z63 65)⟩,⟨(R Z996 u28 28),(R (R (R Z4756 u12 12) u76 76) u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u40 Z1928 40),(R Z5365 u90 90),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R (R Z2821 u114 114) u120 120),Z6284,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z3895 u12 12) u76 76),(R (R Z7195 u80 80) u99 99),(R u7 Z311 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z4854 u12 12) u76 76),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2183,(R Z5559 u93 93),Z2183,Z2183⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6442,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4168 u84 84) u114 114),Z7516,(R Z491 u90 90)⟩,⟨Z1555,Z4989,Z1555,Z1555⟩,⟨(R u126 Z2390 126),(R Z5826 u114 114),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3328,Z6670,Z3328,Z3328⟩⟩,⟨⟨Z768,(R Z4490 u114 114),Z7817,Z768⟩,⟨Z1753,(R Z5146 u84 84),Z1753,Z1753⟩,⟨(R Z2664 u99 99),Z6060,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3531,Z6809,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3775,Z7039,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1099,(R (R Z4779 u12 12) u76 76),Z1099,Z1099⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5413 u90 90),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R Z2874 u120 120),(R (R Z6322 u80 80) u99 99),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z3996 u12 12) u76 76) u93 93),(R Z7298 u80 80),(R u71 Z330 71)⟩,⟨Z1341,(R (R Z4887 u12 12) u76 76),Z1341,Z1341⟩,⟨(R u107 (R Z2240 u99 99) 107),Z5604,(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6502,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z615,(R Z4264 u90 90),(R Z7589 u28 28),Z615⟩,⟨Z1606,(R Z5036 u114 114),Z1606,Z1606⟩,⟨Z2454,Z5918,Z2454,Z2454⟩,⟨Z3380,(R Z6733 u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z845 65),Z4548,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1820,(R Z5195 u90 90),Z1820,Z1820⟩,⟨Z2681,Z6120,Z2681,Z2681⟩,⟨Z3579,(R Z6839 u28 28),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,Z6883,(R u65 Z19 65)⟩,⟨Z919,(R Z4676 u114 114),Z919,Z919⟩,⟨(R (R Z1865 u99 99) u104 104),Z5303,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2732,Z6190,Z2732,Z2732⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3830,Z7087,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z4807 u12 12) u76 76) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u40 Z2048 40),(R Z5458 u114 114),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u57 Z2945 57),Z6372,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4067 u93 93),(R Z7407 u80 80),(R u1 Z389 1)⟩,⟨Z1386,(R Z4937 u90 90),Z1386,Z1386⟩,⟨(R Z2294 u76 76),(R Z5666 u114 114),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u126 Z3204 126),(R Z6554 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4371 u93 93),(R Z7688 u28 28),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2550 121),(R Z5990 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3446,Z6761,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z35,Z3691,Z6900,Z35⟩,⟨Z971,(R (R Z4741 u12 12) u76 76),Z971,Z971⟩,⟨Z1903,(R Z5340 u90 90),Z1903,Z1903⟩,⟨(R u62 Z2777 62),Z6240,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z294,Z3875,Z7124,Z294⟩,⟨(R u56 Z1191 56),(R (R Z4831 u12 12) u76 76),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2136,(R Z5519 u93 93),Z2136,Z2136⟩,⟨(R u121 Z2961 121),(R Z6412 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z436,(R (R Z4128 u84 84) u90 90),Z7490,Z436⟩,⟨Z1459,(R Z4968 u93 93),Z1459,Z1459⟩,⟨Z2339,Z5748,Z2339,Z2339⟩,⟨(R u126 Z3303 126),Z6620,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4439,(R Z7746 u28 28),(R u7 Z719 7)⟩,⟨Z1714,(R (R Z5111 u84 84) u93 93),Z1714,Z1714⟩,⟨Z2635,Z6028,Z2635,Z2635⟩,⟨Z3505,Z6795,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3739,(R Z6949 u28 28),(R u65 Z67 65)⟩,⟨Z1041,(R (R (R Z4761 u12 12) u76 76) u84 84),Z1041,Z1041⟩,⟨(R u40 Z1937 40),(R Z5375 u90 90),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u56 Z2828 56),(R Z6298 u80 80),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z3975 u12 12) u76 76),(R Z7217 u28 28),(R u7 Z317 7)⟩,⟨(R u57 Z1239 57),(R (R (R Z4862 u12 12) u76 76) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2188,(R (R Z5566 u93 93) u114 114),Z2188,Z2188⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z6456 u28 28) u85 85),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4199 u93 93),(R (R Z7524 u28 28) u99 99),(R (R Z515 u12 12) u43 43)⟩,⟨(R u63 Z1568 63),Z5007,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2401,(R Z5841 u114 114),Z2401,Z2401⟩,⟨Z3339,Z6708,Z3339,Z3339⟩⟩,⟨⟨(R Z779 u12 12),Z4498,(R Z7832 u99 99),(R Z779 u12 12)⟩,⟨(R Z1761 u114 114),(R Z5153 u84 84),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2668,Z6068,Z2668,Z2668⟩,⟨Z3546,Z6815,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3782,Z7059,(R Z162 u12 12)⟩,⟨Z1115,(R (R (R Z4786 u12 12) u76 76) u90 90),Z1115,Z1115⟩,⟨(R u7 Z1990 7),(R Z5423 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u56 (R u40 Z2881 40) 56),(R Z6334 u80 80),(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩⟩,⟨⟨Z334,(R (R Z4006 u12 12) u76 76),Z7309,Z334⟩,⟨Z1359,(R (R Z4894 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2254,(R Z5611 u114 114),Z2254,Z2254⟩,⟨Z3117,Z6510,Z3117,Z3117⟩⟩,⟨⟨Z623,(R Z4275 u90 90),(R Z7594 u28 28),Z623⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5042 u114 114),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u40 Z2472 40),Z5957,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3386,Z6737,Z3386,Z3386⟩⟩,⟨⟨(R Z859 u85 85),Z4583,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R u40 Z1825 40),(R Z5216 u114 114),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u56 Z2685 56),(R Z6130 u28 28),(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3594,(R Z6846 u28 28),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3611,(R Z6856 u99 99),(R u1 Z6 1)⟩,⟨Z877,Z4636,Z877,Z877⟩,⟨(R u40 Z1830 40),(R Z5231 u93 93),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6145,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R Z189 u76 76),Z3801,(R (R Z7072 u28 28) u80 80),(R Z189 u76 76)⟩,⟨(R Z1124 u85 85),(R (R (R Z4792 u12 12) u76 76) u90 90),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u7 Z1997 7),(R Z5429 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u56 Z2891 56),(R Z6348 u80 80),(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4022 u12 12) u76 76),(R (R Z7336 u85 85) u99 99),(R u7 Z339 7)⟩,⟨Z1368,(R Z4908 u84 84),Z1368,Z1368⟩,⟨(R (R Z2267 u12 12) u43 43),Z5628,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6528,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z647,(R (R Z4292 u90 90) u114 114),(R Z7614 u99 99),Z647⟩,⟨Z1639,Z5052,Z1639,Z1639⟩,⟨(R (R Z2504 u80 80) u104 104),Z5968,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3415,Z6744,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3649,Z6888,(R u65 Z24 65)⟩,⟨Z941,Z4696,Z941,Z941⟩,⟨Z1871,(R Z5319 u90 90),Z1871,Z1871⟩,⟨(R Z2743 u61 61),Z6200,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z268,Z3858,(R Z7095 u85 85),Z268⟩,⟨(R u71 Z1161 71),(R (R (R Z4815 u12 12) u76 76) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2100 57),(R Z5488 u114 114),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2950 121),Z6390,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4092,(R Z7421 u80 80),(R u1 Z404 1)⟩,⟨Z1391,(R Z4944 u90 90),Z1391,Z1391⟩,⟨Z2313,(R Z5696 u114 114),Z2313,Z2313⟩,⟨(R u126 Z3209 126),Z6570,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z4399 u93 93) u114 114),Z7703,(R Z700 u80 80)⟩,⟨(R u1 Z1675 1),(R (R Z5083 u84 84) u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2579,Z6000,Z2579,Z2579⟩,⟨Z3458,(R Z6772 u99 99),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,Z6923,(R u1 Z40 1)⟩,⟨Z980,(R (R Z4747 u12 12) u76 76),Z980,Z980⟩,⟨Z1919,(R Z5347 u90 90),Z1919,Z1919⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6256 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z302 7),Z3880,(R Z7135 u28 28),(R u7 Z302 7)⟩,⟨(R u56 Z1201 56),(R (R Z4839 u12 12) u76 76),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R Z2161 u46 46),(R Z5534 u93 93),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6422 u99 99),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4140 u84 84),Z7500,(R Z462 u12 12)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z4975 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2347,(R Z5775 u114 114),Z2347,Z2347⟩,⟨Z3319,(R Z6644 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z742 71),Z4450,(R Z7764 u28 28),(R u71 Z742 71)⟩,⟨Z1734,(R (R Z5121 u84 84) u114 114),Z1734,Z1734⟩,⟨Z2646,Z6040,Z2646,Z2646⟩,⟨Z3517,Z6802,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z87,Z3756,(R Z6979 u85 85),Z87⟩,⟨Z1076,(R (R (R Z4768 u12 12) u76 76) u90 90),Z1076,Z1076⟩,⟨Z1968,(R (R Z5397 u90 90) u114 114),Z1968,Z1968⟩,⟨(R u63 Z2836 63),(R (R Z6309 u28 28) u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z3983 u12 12) u76 76),(R Z7255 u28 28),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z4877 u12 12) u76 76) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2225 107),(R (R Z5575 u93 93) u114 114),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6484 u85 85),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4227,Z7566,(R u107 Z535 107)⟩,⟨Z1584,Z5016,Z1584,Z1584⟩,⟨(R Z2423 u43 43),Z5864,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3355,Z6715,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z814 1),Z4527,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1787 u43 43),(R (R Z5178 u84 84) u114 114),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u56 Z2673 56),Z6100,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3566,(R (R Z6822 u85 85) u99 99),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3616,(R Z6863 u99 99),(R u1 Z12 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4651 u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u40 Z1836 40),Z5245,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2719,Z6168,Z2719,Z2719⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3808,(R Z7078 u80 80),(R (R Z193 u76 76) u84 84)⟩,⟨Z1128,(R (R (R Z4797 u12 12) u76 76) u90 90),Z1128,Z1128⟩,⟨(R (R Z2024 u99 99) u104 104),Z5435,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u57 Z2933 57),Z6358,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R (R Z4028 u12 12) u76 76) u114 114),Z7367,(R u40 (R u7 Z343 7) 40)⟩,⟨Z1373,(R (R Z4915 u84 84) u114 114),Z1373,Z1373⟩,⟨(R u107 Z2273 107),Z5636,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3197 126),(R Z6534 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z652,Z4318,Z7628,Z652⟩,⟨(R Z1653 u80 80),(R Z5065 u84 84),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u57 Z2509 57),Z5976,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3425,Z6748,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3665,Z6892,(R u65 Z28 65)⟩,⟨Z958,(R (R Z4734 u12 12) u76 76),Z958,Z958⟩,⟨Z1893,(R (R Z5327 u90 90) u93 93),Z1893,Z1893⟩,⟨Z2766,Z6209,Z2766,Z2766⟩⟩,⟨⟨Z287,Z3862,Z7099,Z287⟩,⟨(R u71 Z1174 71),(R (R (R (R Z4820 u12 12) u76 76) u93 93) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),(R Z5510 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2954 121),Z6400,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4107,(R (R (R Z7446 u28 28) u80 80) u99 99),(R u65 Z421 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z4952 u93 93),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5711 u114 114),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u63 Z3230 63),Z6580,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R Z704 u80 80),(R Z4407 u93 93),Z7732,(R Z704 u80 80)⟩,⟨(R u65 Z1694 65),(R (R Z5102 u84 84) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2586,Z6008,Z2586,Z2586⟩,⟨Z3472,(R (R Z6783 u28 28) u80 80),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3727,(R Z6933 u80 80),(R u1 Z44 1)⟩,⟨Z989,(R (R (R Z4753 u12 12) u76 76) u84 84),Z989,Z989⟩,⟨Z1923,(R Z5356 u90 90),Z1923,Z1923⟩,⟨(R u126 Z2806 126),(R Z6268 u99 99),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z307 7),Z3884,Z7167,(R u7 Z307 7)⟩,⟨Z1222,(R (R Z4847 u12 12) u76 76),Z1222,Z1222⟩,⟨Z2175,(R Z5544 u93 93),Z2175,Z2175⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6434,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4159 u84 84),(R Z7512 u28 28),(R Z488 u76 76)⟩,⟨(R u126 Z1546 126),Z4984,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2384 126),Z5818,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3323,(R Z6652 u99 99),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z749 71),Z4470,(R Z7799 u99 99),(R u71 Z749 71)⟩,⟨Z1743,(R (R Z5132 u84 84) u114 114),Z1743,Z1743⟩,⟨(R Z2660 u99 99),Z6052,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3524,(R Z6806 u85 85),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3763,(R Z6997 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1083,(R (R Z4776 u12 12) u76 76),Z1083,Z1083⟩,⟨Z1975,(R (R Z5403 u90 90) u114 114),Z1975,Z1975⟩,⟨Z2864,(R Z6316 u80 80),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z3990 u12 12) u76 76),(R Z7293 u80 80),(R u71 Z327 71)⟩,⟨(R Z1312 u28 28),(R (R (R Z4883 u12 12) u76 76) u114 114),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 (R Z2237 u99 99) 107),Z5601,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨(R Z3092 u64 64),(R Z6496 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z605,Z4239,Z7584,Z605⟩,⟨(R (R Z1603 u93 93) u127 127),Z5031,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u107 Z2438 107),Z5890,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3373,(R Z6724 u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z828 1),Z4536,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1791 u43 43),(R Z5185 u84 84),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u56 Z2678 56),Z6114,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3572,Z6835,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3632,(R Z6868 u99 99),(R u1 Z16 1)⟩,⟨(R (R Z915 u90 90) u114 114),Z4666,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1859,(R Z5292 u114 114),Z1859,Z1859⟩,⟨Z2726,Z6180,Z2726,Z2726⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3827,Z7084,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z4802 u12 12) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u56 (R u40 Z2042 40) 56),Z5439,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u57 Z2939 57),Z6366,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4042 u12 12) u76 76),(R Z7400 u80 80),(R u71 Z366 71)⟩,⟨Z1379,Z4924,Z1379,Z1379⟩,⟨Z2280,(R Z5657 u114 114),Z2280,Z2280⟩,⟨(R u126 Z3201 126),(R (R Z6544 u28 28) u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z663,Z4350,(R Z7641 u85 85),Z663⟩,⟨(R Z1657 u80 80),(R Z5069 u84 84),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u121 Z2544 121),(R Z5984 u85 85),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3441,(R Z6757 u99 99),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,Z6897,(R u65 Z32 65)⟩,⟨(R Z967 u84 84),(R (R Z4738 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1898,(R (R Z5333 u90 90) u93 93),Z1898,Z1898⟩,⟨(R Z2771 u85 85),Z6230,(R Z2771 u85 85),(R Z2771 u85 85)⟩⟩,⟨⟨Z291,Z3868,(R Z7107 u85 85),Z291⟩,⟨Z1184,(R (R Z4826 u12 12) u76 76),Z1184,Z1184⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5515 u93 93) u114 114),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2958 121),Z6408,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4123 u84 84),(R (R Z7461 u80 80) u99 99),(R u65 Z428 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z4961,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2332,(R Z5739 u114 114),Z2332,Z2332⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6600,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4422,(R Z7739 u28 28),(R u7 Z713 7)⟩,⟨(R Z1706 u99 99),(R (R Z5108 u84 84) u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2623,Z6022,Z2623,Z2623⟩,⟨Z3500,(R Z6791 u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,(R Z6938 u80 80),(R u65 Z64 65)⟩,⟨Z1027,(R (R (R Z4757 u12 12) u76 76) u84 84),Z1027,Z1027⟩,⟨Z1931,(R Z5366 u90 90),Z1931,Z1931⟩,⟨Z2825,Z6288,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z314 7),Z3947,Z7204,(R u7 Z314 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z4857 u12 12) u76 76),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2185,(R (R Z5560 u93 93) u114 114),Z2185,Z2185⟩,⟨(R u57 Z3020 57),Z6448,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4172 u84 84),Z7520,(R (R Z492 u76 76) u90 90)⟩,⟨(R u63 Z1557 63),Z5000,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u126 Z2391 126),Z5828,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3331,Z6672,Z3331,Z3331⟩⟩,⟨⟨Z772,(R Z4491 u114 114),(R Z7821 u99 99),Z772⟩,⟨Z1756,(R Z5149 u84 84),Z1756,Z1756⟩,⟨(R Z2665 u99 99),(R Z6062 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3533,(R Z6811 u99 99),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3776,Z7054,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1100 u30 30),(R (R Z4782 u12 12) u76 76),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5418 u93 93),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R (R Z2875 u120 120) u127 127),(R (R Z6324 u80 80) u99 99),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z3997 u12 12) u76 76),(R Z7299 u80 80),(R u71 Z331 71)⟩,⟨Z1352,(R (R (R Z4889 u12 12) u76 76) u114 114),Z1352,Z1352⟩,⟨(R u107 (R Z2241 u99 99) 107),Z5606,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3106,Z6504,Z3106,Z3106⟩⟩,⟨⟨Z618,(R Z4266 u90 90),(R (R Z7590 u28 28) u99 99),Z618⟩,⟨Z1614,Z5037,Z1614,Z1614⟩,⟨(R u40 Z2459 40),(R Z5926 u99 99),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3382,Z6734,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z847 65),Z4563,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1822,(R Z5201 u90 90),Z1822,Z1822⟩,⟨Z2682,(R Z6124 u85 85),Z2682,Z2682⟩,⟨Z3589,(R Z6840 u28 28),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,Z6884,(R u65 Z20 65)⟩,⟨Z922,(R Z4679 u114 114),Z922,Z922⟩,⟨(R (R Z1866 u99 99) u104 104),Z5308,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2735,Z6192,Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3833,(R Z7088 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z4808 u12 12) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u40 Z2052 40),Z5466,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u57 Z2946 57),(R Z6374 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4071,(R Z7409 u80 80),(R u1 Z392 1)⟩,⟨Z1387,(R (R Z4938 u90 90) u93 93),Z1387,Z1387⟩,⟨Z2295,Z5685,Z2295,Z2295⟩,⟨(R u126 Z3205 126),(R Z6558 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4379 u93 93),(R Z7693 u28 28),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),(R (R Z5075 u84 84) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),(R Z5992 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3451,Z6762,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3692,Z6918,(R u1 Z36 1)⟩,⟨Z973,(R (R Z4743 u12 12) u76 76),Z973,Z973⟩,⟨Z1905,(R Z5341 u90 90),Z1905,Z1905⟩,⟨(R u62 Z2780 62),Z6244,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z295,Z3876,(R Z7128 u28 28),Z295⟩,⟨Z1193,(R (R (R Z4832 u12 12) u76 76) u114 114),Z1193,Z1193⟩,⟨Z2140,(R Z5524 u93 93),Z2140,Z2140⟩,⟨(R u121 Z2962 121),Z6414,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z440,(R Z4130 u84 84),(R Z7491 u28 28),Z440⟩,⟨Z1461,(R Z4969 u93 93),Z1461,Z1461⟩,⟨Z2342,(R Z5762 u114 114),Z2342,Z2342⟩,⟨(R u126 Z3306 126),Z6626,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4443,(R (R Z7750 u28 28) u99 99),(R u7 Z720 7)⟩,⟨Z1723,(R Z5115 u84 84),Z1723,Z1723⟩,⟨Z2637,Z6029,Z2637,Z2637⟩,⟨Z3506,(R Z6796 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3741,Z6957,(R u65 Z68 65)⟩,⟨Z1044,(R (R (R (R Z4762 u12 12) u76 76) u84 84) u114 114),Z1044,Z1044⟩,⟨Z1943,(R (R Z5376 u90 90) u114 114),Z1943,Z1943⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6300 u80 80),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z3976 u12 12) u76 76),(R Z7220 u99 99),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),(R (R Z4863 u12 12) u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2216 107),(R Z5567 u93 93),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u57 Z3033 57),(R Z6460 u85 85),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4203,(R Z7527 u28 28),(R (R Z518 u12 12) u43 43)⟩,⟨(R u63 Z1569 63),Z5010,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u63 Z2404 63),Z5843,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3341,Z6710,Z3341,Z3341⟩⟩,⟨⟨(R Z780 u12 12),Z4506,Z7842,(R Z780 u12 12)⟩,⟨(R Z1762 u114 114),(R Z5168 u84 84),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2669,(R Z6076 u99 99),Z2669,Z2669⟩,⟨Z3547,Z6816,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3783,Z7060,(R Z163 u12 12)⟩,⟨Z1118,(R (R (R Z4787 u12 12) u76 76) u90 90),Z1118,Z1118⟩,⟨(R u7 Z1992 7),(R Z5424 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u56 Z2882 56),(R Z6338 u80 80),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4010 u12 12) u76 76),(R Z7313 u99 99),(R u7 Z335 7)⟩,⟨Z1361,(R (R Z4896 u12 12) u76 76),Z1361,Z1361⟩,⟨Z2256,Z5615,Z2256,Z2256⟩,⟨Z3118,Z6512,Z3118,Z3118⟩⟩,⟨⟨Z625,(R Z4283 u90 90),(R Z7595 u28 28),Z625⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5043 u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5958,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3388,(R Z6738 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z864,Z4584,Z864,Z864⟩,⟨Z1826,Z5220,Z1826,Z1826⟩,⟨Z2686,(R Z6132 u28 28),Z2686,Z2686⟩,⟨Z3595,(R Z6849 u99 99),Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38913 ok38913)
