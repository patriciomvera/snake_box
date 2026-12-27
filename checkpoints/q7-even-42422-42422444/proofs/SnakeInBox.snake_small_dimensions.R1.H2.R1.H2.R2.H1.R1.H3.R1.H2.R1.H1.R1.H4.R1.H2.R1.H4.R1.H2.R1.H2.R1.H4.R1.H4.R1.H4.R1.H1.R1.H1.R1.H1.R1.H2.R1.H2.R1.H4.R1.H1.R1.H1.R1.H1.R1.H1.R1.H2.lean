import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s24589 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 868404) (lf 155653) (lf 155653)) (node (lf 105015777091735) (lf 1026943867054456890) (lf 105015777091735) (lf 105015777091735)) (node (lf 140752589668560) (lf 1130511269750145062) (lf 140752589668560) (lf 140752589668560)) (lf 3211615)) (node (node (lf 5436219409) (lf 136354475212896) (lf 5436219409) (lf 5436219409)) (node (lf 13624713411) (lf 9150620998433449492552) (lf 13624713411) (lf 13624713411)) (node (lf 1630361895557480490) (lf 1103509465611436106) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 7822122132363240767512)) (node (node (lf 10470252690) (lf 1035922480751755308) (lf 10470252690) (lf 10470252690)) (node (lf 13691871426) (lf 125352782151780) (lf 13691871426) (lf 13691871426)) (node (lf 2056411) (lf 8560054939110678544396) (lf 2056411) (lf 2056411)) (lf 94568469331996)) (node (node (lf 1400875) (lf 9150449851752004452406) (lf 1400875) (lf 1400875)) (node (lf 2023647) (lf 1130514567077117972) (lf 2023647) (lf 2023647)) (node (lf 3326235) (lf 936839987327451174) (lf 3326235) (lf 3326235)) (lf 7527172387765978988572))) (node (node (node (lf 106663500726404) (lf 14227767354) (lf 106663500726404) (lf 106663500726404)) (node (lf 136902151184537) (lf 8043699256020504772672) (lf 136902151184537) (lf 136902151184537)) (node (lf 1603336999258325028) (lf 1130514568553513002) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375473)) (node (node (lf 14161240211) (lf 1035922479140732972) (lf 14161240211) (lf 14161240211)) (node (lf 117111747289283) (lf 8486511192379956658252) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449747505) (lf 936831191234035720) (lf 7449747505) (lf 7449747505)) (lf 125354526933016)) (node (node (lf 846763051944411276) (lf 918839882200645684) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1062963875027697860) (lf 138000118136840) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17249018081) (lf 101165136347158) (lf 17249018081) (lf 17249018081)) (lf 774704901707366428)) (node (node (lf 95119232770189) (lf 954863183674900534) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295834777) (lf 1130514567211335702) (lf 14295834777) (lf 14295834777)) (node (lf 3391789) (lf 882809985267433534) (lf 3391789) (lf 3391789)) (lf 8043735265026314502172))) (node (node (node (lf 9740205143287027277828) (lf 12885934144) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 35738356244535) (lf 8412724209487914467392) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731273252903) (lf 134702926594110) (lf 57731273252903) (lf 57731273252903)) (lf 3416479)) (node (node (lf 7822122132367603810436) (lf 94565114003500) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 56630151028807) (lf 981901275455766612) (lf 56630151028807) (lf 56630151028807)) (node (lf 2056439) (lf 12348604424) (lf 2056439) (lf 2056439)) (lf 8412535036313332006936)) (node (node (lf 2886000675) (lf 1117004865827602484) (lf 2886000675) (lf 2886000675)) (node (lf 5436448841) (lf 134706147213320) (lf 5436448841) (lf 5436448841)) (node (lf 3449251) (lf 828753601236353050) (lf 3449251) (lf 3449251)) (lf 819740897981153308)) (node (node (lf 1564843) (lf 900825483422728250) (lf 1564843) (lf 1564843)) (node (lf 1126021967331868874) (lf 1130534358689366042) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3522871) (lf 1026906484061798428))) (node (node (node (lf 112711552966797) (lf 13691240524) (lf 112711552966797) (lf 112711552966797)) (node (lf 106115691389105) (lf 9150539933640156676168) (lf 106115691389105) (lf 106115691389105)) (node (lf 66527500755017) (lf 1103496271069052996) (lf 66527500755017) (lf 66527500755017)) (lf 136347495333899)) (node (node (lf 18143619768329) (lf 954857686116761644) (lf 18143619768329) (lf 18143619768329)) (node (lf 57729796874249) (lf 9150593986731289870426) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121147495) (lf 666609712812425228) (lf 8121147495) (lf 8121147495)) (lf 900803496814116888)) (node (node (lf 125905692565637) (lf 126452293746740) (lf 125905692565637) (lf 125905692565637)) (node (lf 14295916739) (lf 1103509461450686476) (lf 14295916739) (lf 14295916739)) (node (lf 3211535) (lf 8560054952304818077732) (lf 3211535) (lf 3211535)) (lf 1008892084880883740)) (node (node (lf 3959873587) (lf 954875276826345530) (lf 3959873587) (lf 3959873587)) (node (lf 69825498701915) (lf 1103478676735262756) (lf 69825498701915) (lf 69825498701915)) (lf 3195205) (lf 123156845821996)))) (node (node (node (node (lf 286731) (lf 105565330604086) (lf 286731) (lf 286731)) (node (lf 105015642841255) (lf 125351439925306) (lf 105015642841255) (lf 105015642841255)) (node (lf 6778806339) (lf 1130514568285077542) (lf 6778806339) (lf 6778806339)) (lf 3490145)) (node (node (lf 5570207763) (lf 136354743648356) (lf 5570207763) (lf 5570207763)) (node (lf 1017928978064244931) (lf 1117002667207360584) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1957999) (lf 1103509466014089296) (lf 1957999) (lf 1957999)) (lf 9150287705672744402968)) (node (node (lf 1286173) (lf 918834384642424884) (lf 1286173) (lf 1286173)) (node (lf 1679437) (lf 136347898544234) (lf 1679437) (lf 1679437)) (node (lf 2105589) (lf 828744804740546580) (lf 2105589) (lf 2105589)) (lf 105563585773596)) (node (node (lf 10994736873683535806474) (lf 8265042165009354391606) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 135254830104726) (lf 1130531059751780372) (lf 135254830104726) (lf 135254830104726)) (node (lf 3277089) (lf 101166881488944) (lf 3277089) (lf 3277089)) (lf 8412616103305648078876))) (node (node (node (lf 2483101701) (lf 15435874362) (lf 2483101701) (lf 2483101701)) (node (lf 1116998273120780440) (lf 918839885556187200) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 128108474425509) (lf 1130534359763107882) (lf 128108474425509) (lf 128108474425509)) (lf 3359091)) (node (node (lf 29139004497941) (lf 7527091331768779194412) (lf 29139004497941) (lf 29139004497941)) (node (lf 125908377215173) (lf 1026932872340865100) (lf 125908377215173) (lf 125908377215173)) (node (lf 202317522141232) (lf 4697882632) (lf 202317522141232) (lf 202317522141232)) (lf 10201579544)) (node (node (lf 53330676293661) (lf 105561572507700) (lf 53330676293661) (lf 53330676293661)) (node (lf 5436465227) (lf 138001460477960) (lf 5436465227) (lf 5436465227)) (node (lf 3162371) (lf 828759098526138390) (lf 3162371) (lf 3162371)) (lf 774704904928591900)) (node (node (lf 130303739076749) (lf 8412697182392592056374) (lf 130303739076749) (lf 130303739076749)) (node (lf 1117015867118911640) (lf 1130534358420930582) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3244337) (lf 936856480001867844) (lf 3244337) (lf 3244337)) (lf 9150539909450900865052))) (node (node (node (lf 106507) (lf 123158724870216) (lf 106507) (lf 106507)) (node (lf 1432179870104240182) (lf 1008911878103760960) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 131407277777063) (lf 134705074077790) (lf 131407277777063) (lf 131407277777063)) (lf 3441023)) (node (node (lf 954848893111279748) (lf 8265006130714777223212) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1468229558850879559) (lf 1008922873220038740) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 2056419) (lf 882809985133166600) (lf 2056419) (lf 2056419)) (lf 954846689523875864)) (node (node (lf 12013838499) (lf 1026937269984591924) (lf 12013838499) (lf 12013838499)) (node (lf 101553310987325458780586000) (lf 1130485979237498892) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3383707) (lf 12348604448) (lf 3383707) (lf 3383707)) (lf 7822239228152575868956)) (node (node (lf 1958079) (lf 1008911876090232890) (lf 1958079) (lf 1958079)) (node (lf 794715) (lf 138001460477984) (lf 794715) (lf 794715)) (lf 3473723) (lf 1035913684658733084))) (node (node (node (lf 112161730035853) (lf 126458065109076) (lf 112161730035853) (lf 112161730035853)) (node (lf 141300197695665) (lf 981894677043822664) (lf 141300197695665) (lf 141300197695665)) (node (lf 8121032777) (lf 1103512763743715396) (lf 8121032777) (lf 8121032777)) (lf 109955995090955)) (node (node (lf 10268893333) (lf 8412697176895033917484) (lf 10268893333) (lf 10268893333)) (node (lf 15638012101) (lf 119855224012890) (lf 15638012101) (lf 15638012101)) (node (lf 16712130743) (lf 6493920523659648335884) (lf 16712130743) (lf 16712130743)) (lf 8412670144302153367576)) (node (node (lf 125355399856260) (lf 918834384642457654) (lf 125355399856260) (lf 125355399856260)) (node (lf 1728659) (lf 1130488178797658132) (lf 1728659) (lf 1728659)) (node (lf 3326223) (lf 8560226089090658467876) (lf 3326223) (lf 3326223)) (lf 1116978477548388380)) (node (node (lf 169328347856932) (lf 112157300195386) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101321435) (lf 137999715713060) (lf 15101321435) (lf 15101321435)) (lf 3227975) (lf 136350985551916)))) (node (node (node (node (lf 548899) (lf 123157516910646) (lf 548899) (lf 548899)) (node (lf 135802505322647) (lf 136347495776314) (lf 135802505322647) (lf 135802505322647)) (node (lf 15369789603) (lf 1103509463195516966) (lf 15369789603) (lf 15369789603)) (lf 3457381)) (node (node (lf 10134659219) (lf 15436071014) (lf 10134659219) (lf 10134659219)) (node (lf 55530505183301) (lf 954875278302806092) (lf 55530505183301) (lf 55530505183301)) (node (lf 8523735143) (lf 1103512766159634536) (lf 8523735143) (lf 8523735143)) (lf 100065759117336)) (node (node (lf 1946378261) (lf 100064014286900) (lf 1946378261) (lf 1946378261)) (node (lf 44535388872717) (lf 137998775795720) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007229) (lf 909808493555613716) (lf 2007229) (lf 2007229)) (lf 119857237147676)) (node (node (lf 26941055131685) (lf 7822338321638029361206) (lf 26941055131685) (lf 26941055131685)) (node (lf 1745049) (lf 1130493676490096662) (lf 1745049) (lf 1745049)) (node (lf 3260711) (lf 104465953243198) (lf 3260711) (lf 3260711)) (lf 7822338307344378200092))) (node (node (node (lf 4630814725) (lf 109964048269376) (lf 4630814725) (lf 4630814725)) (node (lf 1414164371814629418) (lf 8486457142587358347328) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 130307497435301) (lf 134701986136112) (lf 130307497435301) (lf 130307497435301)) (lf 3408249)) (node (node (lf 83418980732527781374738436) (lf 819749697295401004) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 125907840311429) (lf 1035940072937799756) (lf 125907840311429) (lf 125907840311429)) (node (lf 974899) (lf 101166210138120) (lf 974899) (lf 974899)) (lf 954846689523826712)) (node (node (lf 53330676293649) (lf 1008916274136809524) (lf 53330676293649) (lf 53330676293649)) (node (lf 5302214727) (lf 16844898312) (lf 5302214727) (lf 5302214727)) (node (lf 3252619) (lf 882787995034877974) (lf 3252619) (lf 3252619)) (lf 864776894657495068)) (node (node (lf 8707709976289488486540) (lf 1008906379203444790) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107586635) (lf 1130496975293464602) (lf 6107586635) (lf 6107586635)) (node (lf 3391797) (lf 1044949469739221062) (lf 3391797) (lf 3391797)) (lf 981870487788011548))) (node (node (node (lf 1155085) (lf 136352864600136) (lf 1155085) (lf 1155085)) (node (lf 12886466742) (lf 8265060189303468556360) (lf 12886466742) (lf 12886466742)) (node (lf 9076870068535266394278) (lf 138001460543550) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 85765799510027)) (node (node (lf 152835740336151) (lf 8043699245025388494892) (lf 152835740336151) (lf 152835740336151)) (node (lf 57729259987013) (lf 1035944469642133588) (lf 57729259987013) (lf 57729259987013)) (node (lf 1859763) (lf 936856480001851400) (lf 1859763) (lf 1859763)) (lf 83571339903000)) (node (node (lf 15235113123) (lf 1117012562409111604) (lf 15235113123) (lf 15235113123)) (node (lf 14027423944) (lf 1130496974353940492) (lf 14027423944) (lf 14027423944)) (node (lf 3260681) (lf 107756837699616) (lf 3260681) (lf 3260681)) (lf 819740901202378780)) (node (node (lf 4362477585) (lf 954873077803057210) (lf 4362477585) (lf 4362477585)) (node (lf 794709) (lf 138002265882656) (lf 794709) (lf 794709)) (lf 3350935) (lf 11543150636))) (node (node (node (lf 2214731789) (lf 123159932829786) (lf 2214731789) (lf 2214731789)) (node (lf 1153027620231151792) (lf 1008916274808094792) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1117020816129425608) (lf 138002668585030) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 126452293746699)) (node (node (lf 1269787) (lf 1008900881645305900) (lf 1269787) (lf 1269787)) (node (lf 58829979623499) (lf 1035951068054077536) (lf 58829979623499) (lf 58829979623499)) (node (lf 2039929) (lf 666609715362562060) (lf 2039929) (lf 2039929)) (lf 8412724187497681911832)) (node (node (lf 161631833481250) (lf 1026920777309962294) (lf 161631833481250) (lf 161631833481250)) (node (lf 5704933445) (lf 1130496974890811412) (lf 5704933445) (lf 5704933445)) (node (lf 3277079) (lf 882806693175001126) (lf 3277079) (lf 3277079)) (lf 7822284264148849655836)) (node (node (lf 1499191) (lf 1026937269984591930) (lf 1499191) (lf 1499191)) (node (lf 6510338081) (lf 1130534359360454692) (lf 6510338081) (lf 6510338081)) (lf 3408201) (lf 12885426228)))) (node (node (node (node (lf 1597573) (lf 12214845494) (lf 1597573) (lf 1597573)) (node (lf 9076653868811560468630) (lf 8486403099391829803072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876069) (lf 138001058709546) (lf 1876069) (lf 1876069)) (lf 3391851)) (node (node (lf 10403111059) (lf 819749693805723692) (lf 10403111059) (lf 10403111059)) (node (lf 97926681079912863791333380) (lf 8412697194487219961932) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69826438324303) (lf 1044916484389896200) (lf 69826438324303) (lf 69826438324303)) (lf 112160387203096)) (node (node (lf 86322065875085) (lf 119852807700532) (lf 86322065875085) (lf 86322065875085)) (node (lf 112713566560397) (lf 134701180551176) (lf 112713566560397) (lf 112713566560397)) (node (lf 1720444884563640414) (lf 8560081965106489327636) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 10469851164)) (node (node (lf 1351106279510458404) (lf 918834387998048310) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1646745) (lf 138001058545686) (lf 1646745) (lf 1646745)) (node (lf 3195179) (lf 114361557975110) (lf 3195179) (lf 3195179)) (lf 8486421093999130017820))) (node (node (node (lf 11074183301) (lf 123158187999296) (lf 11074183301) (lf 11074183301)) (node (lf 12953559213) (lf 8265123235300205346880) (lf 12953559213) (lf 12953559213)) (node (lf 9003074083391570215076) (lf 1130517867491098672) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506553)) (node (node (lf 117108525703317) (lf 954857684640153644) (lf 117108525703317) (lf 117108525703317)) (node (lf 8412634141899923931268) (lf 8265123246295321624660) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2023669) (lf 101166881308680) (lf 2023669) (lf 2023669)) (lf 83571339853848)) (node (node (lf 1335331) (lf 981896874993221684) (lf 1335331) (lf 1335331)) (node (lf 7449731143) (lf 138002668584968) (lf 7449731143) (lf 7449731143)) (node (lf 3318163) (lf 8560226081394077073430) (lf 3318163) (lf 3318163)) (lf 1008892084880834588)) (node (node (lf 1450151) (lf 1026920779055136822) (lf 1450151) (lf 1450151)) (node (lf 52232909905947) (lf 1130511268944838682) (lf 52232909905947) (lf 52232909905947)) (node (lf 3522869) (lf 8781695136252470034526) (lf 3522869) (lf 3522869)) (lf 8486511165991677591580))) (node (node (node (lf 81000834017453136398098442) (lf 123158993305676) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 175926223028256) (lf 8043735289215570313288) (lf 175926223028256) (lf 175926223028256)) (node (lf 7047274597) (lf 1103509464806129726) (lf 7047274597) (lf 7047274597)) (lf 868363)) (node (node (lf 100065759912082) (lf 918828890439909420) (lf 100065759912082) (lf 100065759912082)) (node (lf 57729259986953) (lf 1117009264277127252) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007269) (lf 1044949469739221000) (lf 2007269) (lf 2007269)) (lf 864774699795087384)) (node (node (lf 29140078338053) (lf 1117015860944044084) (lf 29140078338053) (lf 29140078338053)) (node (lf 6107603027) (lf 134699570216972) (lf 6107603027) (lf 6107603027)) (node (lf 3195149) (lf 127550328717344) (lf 3195149) (lf 3195149)) (lf 900805692213379100)) (node (node (lf 1466419) (lf 1035937872303685690) (lf 1466419) (lf 1466419)) (node (lf 696349) (lf 134706147213344) (lf 696349) (lf 696349)) (lf 3473729) (lf 109962706092076))) (node (node (node (lf 3288473609) (lf 14630764634) (lf 3288473609) (lf 3288473609)) (node (lf 4765294659) (lf 1026930673317609544) (lf 4765294659) (lf 4765294659)) (node (lf 61030076604459) (lf 138004682096710) (lf 61030076604459) (lf 61030076604459)) (lf 702645108243398680)) (node (node (lf 10404368996933625331722) (lf 1026915280154820652) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 99740291233317385788735498) (lf 1035953265735155812) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 25233924200) (lf 8559955859918876213260) (lf 25233924200) (lf 25233924200)) (lf 1026904286380720152)) (node (node (lf 15503515811) (lf 7822284278442500816950) (lf 15503515811) (lf 15503515811)) (node (lf 117112149942421) (lf 138001058529300) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195163) (lf 999900283486847014) (lf 3195163) (lf 3195163)) (lf 8486367050803601473564)) (node (node (lf 105015777091763) (lf 1008926169741606970) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101321425) (lf 134702523793446) (lf 15101321425) (lf 15101321425)) (lf 3342673) (lf 14630469684))))) (node (node (node (node (node (lf 286725) (lf 16643981364) (lf 286725) (lf 286725)) (node (lf 135802505339063) (lf 123152416636986) (lf 135802505339063) (lf 135802505339063)) (node (lf 1859683) (lf 134701315047462) (lf 1859683) (lf 1859683)) (lf 3277151)) (node (node (lf 1204243) (lf 15033417824) (lf 1204243) (lf 1204243)) (node (lf 14161584323) (lf 1035937873914544200) (lf 14161584323) (lf 14161584323)) (node (lf 15906676941) (lf 1103512764146368586) (lf 15906676941) (lf 15906676941)) (lf 8043483061248158040088)) (node (node (lf 14631010459) (lf 1116987273641803820) (lf 14631010459) (lf 14631010459)) (node (lf 14631403723) (lf 1117019159479009382) (lf 14631403723) (lf 14631403723)) (node (lf 2105595) (lf 828759097855049740) (lf 2105595) (lf 2105595)) (lf 10469408796)) (node (node (lf 58827831877675) (lf 7527172402059630149686) (lf 58827831877675) (lf 58827831877675)) (node (lf 1826967) (lf 1103496267847827476) (lf 1826967) (lf 1826967)) (node (lf 3178785) (lf 8560226090190170095654) (lf 3178785) (lf 3178785)) (lf 7822320292945868685340))) (node (node (node (lf 1089541) (lf 14630469690) (lf 1089541) (lf 1089541)) (node (lf 136352328261814) (lf 8265060184905422045248) (lf 136352328261814) (lf 136352328261814)) (node (lf 1603338648727093284) (lf 1130517867088445482) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3408241)) (node (node (lf 7748434236364146507923) (lf 1116987273641361452) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125907840311491) (lf 1008918473831350348) (lf 125907840311491) (lf 125907840311491)) (node (lf 7047094321) (lf 1044917583901540360) (lf 7047094321) (lf 7047094321)) (lf 126454038577176)) (node (node (lf 103364630315148) (lf 954868679756480564) (lf 103364630315148) (lf 103364630315148)) (node (lf 1062963875027697804) (lf 134701985955848) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17249018049) (lf 1044917583901622294) (lf 17249018049) (lf 17249018049)) (lf 7527046286976412385308)) (node (node (lf 97318390243469) (lf 9150539923744552026166) (lf 97318390243469) (lf 97318390243469)) (node (lf 16711852185) (lf 1130517865746268182) (lf 16711852185) (lf 16711852185)) (node (lf 3457325) (lf 7674728344649111994430) (lf 3457325) (lf 3457325)) (lf 8265096193911231774748))) (node (node (node (lf 1188989885118226436) (lf 112163608428616) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 69823350956091) (lf 8486511185782886891584) (lf 69823350956091) (lf 69823350956091)) (node (lf 61029808136231) (lf 134703329247300) (lf 61029808136231) (lf 61029808136231)) (lf 3359103)) (node (node (lf 954848893111279762) (lf 1116987273641410604) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1468216364308684866) (lf 8412724220483030745172) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 2023651) (lf 114361557975048) (lf 2023651) (lf 2023651)) (lf 819738703521300504)) (node (node (lf 3422904355) (lf 112158642372660) (lf 3422904355) (lf 3422904355)) (node (lf 6510223437) (lf 138004682096648) (lf 6510223437) (lf 6510223437)) (node (lf 3482023) (lf 1044925280483049504) (lf 3482023) (lf 3482023)) (lf 7084369465202851627036)) (node (node (lf 1958059) (lf 918839882200645690) (lf 1958059) (lf 1958059)) (node (lf 1126021967331868826) (lf 137999849668640) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3359035) (lf 1026906485403975708))) (node (node (node (lf 94568470126724) (lf 119860995244116) (lf 94568470126724) (lf 94568470126724)) (node (lf 141300197744825) (lf 954873080621727816) (lf 141300197744825) (lf 141300197744825)) (node (lf 8121032805) (lf 1130517868833275972) (lf 8121032805) (lf 8121032805)) (lf 1008906378532012043)) (node (node (lf 18143619751945) (lf 9150539918246993887276) (lf 18143619751945) (lf 18143619751945)) (node (lf 12101532530700077006856) (lf 1008926171754922074) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 8121147447) (lf 6051198665889813790732) (lf 8121147447) (lf 8121147447)) (lf 8265060162915189489688)) (node (node (lf 94569074278532) (lf 8456585268) (lf 94569074278532) (lf 94569074278532)) (node (lf 14295916691) (lf 1130534357749841932) (lf 14295916691) (lf 14295916691)) (node (lf 3244303) (lf 828759099465662500) (lf 3244303) (lf 3244303)) (lf 1026906483658801180)) (node (node (lf 12282388643) (lf 981896874993221690) (lf 12282388643) (lf 12282388643)) (node (lf 69825364451407) (lf 134702523777060) (lf 69825364451407) (lf 69825364451407)) (lf 3227973) (lf 125355869110316)))) (node (node (node (node (lf 548875) (lf 109963377180726) (lf 548875) (lf 548875)) (node (lf 105015642841239) (lf 125352782102586) (lf 105015642841239) (lf 105015642841239)) (node (lf 7181492323) (lf 1103496269055787046) (lf 7181492323) (lf 7181492323)) (lf 3514795)) (node (node (lf 1812127763) (lf 15301853284) (lf 1812127763) (lf 1812127763)) (node (lf 1613893) (lf 8043735291414593568844) (lf 1613893) (lf 1613893)) (node (lf 7449960551) (lf 1103512764549021776) (lf 7449960551) (lf 7449960551)) (lf 702645113209454616)) (node (node (lf 18143888236565) (lf 954863182198259764) (lf 18143888236565) (lf 18143888236565)) (node (lf 44535388921925) (lf 134699569741832) (lf 44535388921925) (lf 44535388921925)) (node (lf 2105581) (lf 8559964871516177481748) (lf 2105581) (lf 2105581)) (lf 109961632350236)) (node (node (lf 10994736881380117200906) (lf 8412616117599299239990) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1843413) (lf 1130534358286712852) (lf 1843413) (lf 1843413)) (node (lf 3162407) (lf 936849889374634032) (lf 3162407) (lf 3162407)) (lf 900805694495195164))) (node (node (node (lf 4630585349) (lf 868410) (lf 4630585349) (lf 4630585349)) (node (lf 136352328261784) (lf 8043735284817523802176) (lf 136352328261784) (lf 136352328261784)) (node (lf 130307497681093) (lf 1130507971886301232) (lf 130307497681093) (lf 130307497681093)) (lf 3391859)) (node (node (lf 46731190542357) (lf 7822239236948668891180) (lf 46731190542357) (lf 46731190542357)) (node (lf 125907571875973) (lf 9150611993433217990732) (lf 125907571875973) (lf 125907571875973)) (node (lf 202317119488048) (lf 114354578259976) (lf 202317119488048) (lf 202317119488048)) (lf 774702702281457688)) (node (node (lf 35736342700049) (lf 918844280247222324) (lf 35736342700049) (lf 35736342700049)) (node (lf 5436465223) (lf 134703328296968) (lf 5436465223) (lf 5436465223)) (node (lf 3187075) (lf 8560081966206000955414) (lf 3187075) (lf 3187075)) (lf 9150359765465805717532)) (node (node (lf 6936768500368374268044) (lf 981884781439172662) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1794139) (lf 137999044313114) (lf 1794139) (lf 1794139)) (node (lf 3260721) (lf 1044942872669372484) (lf 3260721) (lf 3260721)) (lf 954848891365916700))) (node (node (node (lf 221195) (lf 125357748158536) (lf 221195) (lf 221195)) (node (lf 1432213955031851066) (lf 1035933474525855808) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 131407143526567) (lf 134705745166440) (lf 131407143526567) (lf 131407143526567)) (lf 3539327)) (node (node (lf 1237015) (lf 8412616112101741101100) (lf 1237015) (lf 1237015)) (node (lf 1468229558850871362) (lf 1026937270387376212) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 2056403) (lf 104458302767112) (lf 2056403) (lf 2056403)) (lf 1008889885857628184)) (node (node (lf 15235063971) (lf 1117009263874179124) (lf 15235063971) (lf 15235063971)) (node (lf 123709085556937) (lf 1130488178260787212) (lf 123709085556937) (lf 123709085556937)) (node (lf 3178761) (lf 114361557975072) (lf 3178761) (lf 3178761)) (lf 8043600157037493141532)) (node (node (lf 1450033) (lf 105560230330426) (lf 1450033) (lf 1450033)) (node (lf 745557) (lf 134703328296992) (lf 745557) (lf 745557)) (lf 3522875) (lf 1116978477548781596))) (node (node (node (lf 918828892453707908) (lf 14227947604) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 869299194305118384) (lf 9150566955237920948296) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 128108608659657) (lf 1130534361507938372) (lf 128108608659657) (lf 128108608659657)) (lf 7114014731)) (node (node (lf 12416393367) (lf 8486484153190006341676) (lf 12416393367) (lf 12416393367)) (node (lf 15638077641) (lf 9150612004428334268512) (lf 15638077641) (lf 15638077641)) (node (lf 2023655) (lf 828743704692031500) (lf 2023655) (lf 2023655)) (lf 9150539907251877609496)) (node (node (lf 1026915284114751620) (lf 954863182198292534) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698569923) (lf 137998641659924) (lf 14698569923) (lf 14698569923)) (node (lf 3178773) (lf 828755801064947750) (lf 3178773) (lf 3178773)) (lf 85770363158556)) (node (node (lf 169328347856916) (lf 112158642372666) (lf 169328347856916) (lf 169328347856916)) (node (lf 15034212570) (lf 1103496268921569316) (lf 15034212570) (lf 15034212570)) (lf 3260743) (lf 11543756844)))) (node (node (node (node (lf 9518817198302440800260) (lf 125356540198966) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 9076653869361651925158) (lf 8456585274) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15504007363) (lf 1130534359494672422) (lf 15504007363) (lf 15504007363)) (lf 3539301)) (node (node (lf 10403094675) (lf 16643981418) (lf 10403094675) (lf 10403094675)) (node (lf 55531042054213) (lf 9150539935839179931724) (lf 55531042054213) (lf 55531042054213)) (node (lf 8523735119) (lf 1130534363923857512) (lf 8523735119) (lf 8523735119)) (lf 10201022488)) (node (node (lf 18143888187405) (lf 105557411708980) (lf 18143888187405) (lf 18143888187405)) (node (lf 114912724082885) (lf 137999044263944) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941693) (lf 1044916484389994516) (lf 1941693) (lf 1941693)) (lf 123155772080156)) (node (node (lf 26941055131661) (lf 8043699250522946633782) (lf 26941055131661) (lf 26941055131661)) (node (lf 1843401) (lf 1130494776001740822) (lf 1843401) (lf 1843401)) (node (lf 3309863) (lf 107764488126532) (lf 3309863) (lf 3309863)) (lf 8043699236229295472668))) (node (node (node (lf 10000375941) (lf 112163071557696) (lf 10000375941) (lf 10000375941)) (node (lf 1414164371814629402) (lf 954868681233039424) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9003074085041039229124) (lf 138000521019440) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3424633)) (node (node (lf 86321931657363) (lf 819749698637578284) (lf 86321931657363) (lf 86321931657363)) (node (lf 125908377182341) (lf 1117004865827848268) (lf 125908377182341) (lf 125908377182341)) (node (lf 811059) (lf 882796790993436680) (lf 811059) (lf 811059)) (lf 981868287690702872)) (node (node (lf 10625612834976674545680) (lf 1026930672914726964) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 6375989323) (lf 134703730999304) (lf 6375989323) (lf 6375989323)) (node (lf 3260675) (lf 7674728322658879438870) (lf 3260675) (lf 3260675)) (lf 918820090991247388)) (node (node (lf 8707709974640019669132) (lf 9150593966940080570422) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107586587) (lf 1130500273828397082) (lf 6107586587) (lf 6107586587)) (node (lf 3424565) (lf 1071984262045827142) (lf 3424565) (lf 3424565)) (lf 9150566931048665137180))) (node (node (node (lf 80999653353768227677749252) (lf 13422805064) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1581121) (lf 8412634141893413404744) (lf 1581121) (lf 1581121)) (node (lf 1108013067185963174) (lf 1130514569895690302) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 11543085067)) (node (node (lf 152835740327954) (lf 8265060173910305767468) (lf 152835740327954) (lf 152835740327954)) (node (lf 40136939708425) (lf 1035944470984310868) (lf 40136939708425) (lf 40136939708425)) (node (lf 1728691) (lf 1044942872669356040) (lf 1728691) (lf 1728691)) (lf 7822284261949826400280)) (node (node (lf 8338730055520019054755) (lf 119855223881780) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15034097868) (lf 1103478675124649996) (lf 15034097868) (lf 15034097868)) (node (lf 3293449) (lf 936856480001851424) (lf 3293449) (lf 3293449)) (lf 9150404801462079504412)) (node (node (lf 1369129474381414416) (lf 981894675969933370) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 794701) (lf 134704133701664) (lf 794701) (lf 794701)) (lf 3375425) (lf 100067101294636))) (node (node (node (lf 3288473613) (lf 125358956118106) (lf 3288473613) (lf 3288473613)) (node (lf 1153027620231119024) (lf 9150593976835685220424) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 136355080093896) (lf 138003608223814) (lf 136355080093896) (lf 136355080093896)) (lf 136347495776267)) (node (node (lf 32437539397651) (lf 9150593961442522431532) (lf 32437539397651) (lf 32437539397651)) (node (lf 58829979639883) (lf 1117015860944126048) (lf 58829979639883) (lf 58829979639883)) (node (lf 206716307161192) (lf 7453151215494289850380) (lf 206716307161192) (lf 206716307161192)) (lf 9150593950447406153752)) (node (node (lf 161635054706722) (lf 100062672142390) (lf 161635054706722) (lf 161635054706722)) (node (lf 5704818709) (lf 1103478675661520916) (lf 5704818709) (lf 5704818709)) (node (lf 3293463) (lf 101166210400294) (lf 3293463) (lf 3293463)) (lf 8043645193033766928412)) (node (node (lf 34638307581975) (lf 116555346772026) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332689952801) (lf 1130496976098770982) (lf 53332689952801) (lf 53332689952801)) (lf 3195211) (lf 13422362676)))) (node (node (node (node (lf 1335443) (lf 12885426234) (lf 1335443) (lf 1335443)) (node (lf 106115288719513) (lf 9150485886046581620800) (lf 106115288719513) (lf 106115288719513)) (node (lf 57731139018789) (lf 1130507971483648042) (lf 57731139018789) (lf 57731139018789)) (lf 3441003)) (node (node (lf 12013723795) (lf 94561892728876) (lf 12013723795) (lf 12013723795)) (node (lf 97926681115941660810297348) (lf 8486484170782192386124) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 69826438291535) (lf 101165136265224) (lf 69826438291535) (lf 69826438291535)) (lf 116558433779736)) (node (node (lf 103914386137229) (lf 123151745237044) (lf 103914386137229) (lf 103914386137229)) (node (lf 130306155323589) (lf 137999715434504) (lf 130306155323589) (lf 130306155323589)) (node (lf 1720444884563640382) (lf 855785094202769428) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 136349911810076)) (node (node (lf 1351106279510458380) (lf 8043735279319965663286) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 2039961) (lf 1130507970141470742) (lf 2039961) (lf 2039961)) (node (lf 3244331) (lf 127555697705030) (lf 3244331) (lf 3244331)) (lf 918820093004709916))) (node (node (node (lf 13221666949) (lf 125357211287616) (lf 13221666949) (lf 13221666949)) (node (lf 12953559197) (lf 8412697187890150195264) (lf 12953559197) (lf 12953559197)) (node (lf 9003074085041038983332) (lf 1130525564072607792) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3539321)) (node (node (lf 117108257235077) (lf 981879282807029804) (lf 117108257235077) (lf 117108257235077)) (node (lf 8412670170696942895236) (lf 8486484175180238897236) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2056437) (lf 1044931877552914440) (lf 2056437) (lf 2056437)) (lf 819738698957897752)) (node (node (lf 2617548835) (lf 1008918473160097844) (lf 2617548835) (lf 2617548835)) (node (lf 7449862223) (lf 138003608223752) (lf 7449862223) (lf 7449862223)) (node (lf 3326211) (lf 8781695096670051434518) (lf 3326211) (lf 3326211)) (lf 1026906483658752028)) (node (node (lf 1564849) (lf 1035927978309894198) (lf 1564849) (lf 1564849)) (node (lf 52232909840411) (lf 137999044624410) (lf 52232909840411) (lf 52232909840411)) (lf 3359031) (lf 1008892085552283676))) (node (node (node (lf 95118293049477) (lf 125358016593996) (lf 95118293049477) (lf 95118293049477)) (node (lf 175926222913568) (lf 8265096218100487585864) (lf 175926222913568) (lf 175926222913568)) (node (lf 66527500755045) (lf 1130534361105285182) (lf 66527500755045) (lf 66527500755045)) (lf 16643981323)) (node (node (lf 1253401) (lf 8043735273822407524396) (lf 1253401) (lf 1253401)) (node (lf 57729796874309) (lf 8412724223781565628506) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007253) (lf 1071984262045827080) (lf 2007253) (lf 2007253)) (lf 7527172385566955733016)) (node (node (lf 55528894341157) (lf 123153758814260) (lf 55528894341157) (lf 55528894341157)) (node (lf 12470404363979179180050) (lf 137998105100300) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 3244301) (lf 1044949469739221024) (lf 3244301) (lf 3244301)) (lf 918820090991296540)) (node (node (lf 3691421747) (lf 109958276907066) (lf 3691421747) (lf 3691421747)) (node (lf 630813) (lf 138004682096672) (lf 630813) (lf 630813)) (lf 3522881) (lf 112161729380396))) (node (node (node (lf 5435957257) (lf 125359358771296) (lf 5435957257) (lf 5435957257)) (node (lf 5033730115) (lf 9150611991234194735176) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545429098570) (lf 1103496271471706186) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 702645108646051864)) (node (node (lf 10404369013426366930954) (lf 9150611975841031946284) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 120410282221763) (lf 9150621013826612281444) (lf 120410282221763) (lf 120410282221763)) (node (lf 17249018041) (lf 8781316788803793485836) (lf 17249018041) (lf 17249018041)) (lf 1116976278525526040)) (node (node (lf 127005875298467) (lf 8043645207327418089526) (lf 127005875298467) (lf 127005875298467)) (node (lf 14295802005) (lf 1130507970007253012) (lf 14295802005) (lf 14295802005)) (node (lf 3244315) (lf 1071957877524906022) (lf 3244315) (lf 3244315)) (lf 864776897476165660)) (node (node (lf 101717107957927) (lf 1035947767908483130) (lf 101717107957927) (lf 101717107957927)) (node (lf 17248821471) (lf 138001058676774) (lf 17248821471) (lf 17248821471)) (lf 3277139) (lf 15033172020))))) (node (node (node (node (node (lf 548869) (lf 1032244) (lf 548869) (lf 548869)) (node (lf 101717107859607) (lf 1117015860944044090) (lf 101717107859607) (lf 101717107859607)) (node (lf 6913040483) (lf 137999849930790) (lf 6913040483) (lf 6913040483)) (lf 3318163)) (node (node (lf 1543675923) (lf 126459138850916) (lf 1543675923) (lf 1543675923)) (node (lf 15235326147) (lf 1117002666804592712) (lf 15235326147) (lf 15235326147)) (node (lf 15906676909) (lf 1130534361910591562) (lf 15906676909) (lf 15906676909)) (lf 8264843990133075312664)) (node (node (lf 119857237680274) (lf 94566456573996) (lf 119857237680274) (lf 119857237680274)) (node (lf 119860459299010) (lf 126452293779558) (lf 119860459299010) (lf 119860459299010)) (node (lf 2056429) (lf 8560081960708442816524) (lf 2056429) (lf 2056429)) (lf 100066027552796)) (node (node (lf 58827831861283) (lf 7822320307239519846454) (lf 58827831861283) (lf 58827831861283)) (node (lf 2023575) (lf 1130517865612050452) (lf 2023575) (lf 2023575)) (node (lf 3211553) (lf 8560081977201117233194) (lf 3211553) (lf 3211553)) (lf 8043681221830785957916))) (node (node (node (lf 872488965) (lf 15033172026) (lf 872488965) (lf 872488965)) (node (lf 1116998273120780440) (lf 8486421113790339317824) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 130307766132963) (lf 1130525563669954602) (lf 130307766132963) (lf 130307766132963)) (lf 3457393)) (node (node (lf 1220629) (lf 94566456131628) (lf 1220629) (lf 1220629)) (node (lf 125908377182403) (lf 9150593979034708475980) (lf 125908377182403) (lf 125908377182403)) (node (lf 202317522337872) (lf 12348293128) (lf 202317522337872) (lf 202317522337872)) (lf 10201415704)) (node (node (lf 35736342732825) (lf 1008911876090232884) (lf 35736342732825) (lf 35736342732825)) (node (lf 1062962225558880396) (lf 138000520839176) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17248821441) (lf 8560027923010472411158) (lf 17248821441) (lf 17248821441)) (lf 7822194192156302082076)) (node (node (lf 130304007577741) (lf 954863185017077814) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101141145) (lf 1103509462121775126) (lf 15101141145) (lf 15101141145)) (node (lf 3178801) (lf 936853181466984510) (lf 3178801) (lf 3178801)) (lf 8412670146501176623132))) (node (node (node (lf 1188989885655097348) (lf 116561655005256) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 69823350956087) (lf 1008911876761583680) (lf 69823350956087) (lf 69823350956087)) (node (lf 108203214782563847118798886) (lf 16443179078) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3383707)) (node (node (lf 954846693886673028) (lf 94566456180780) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12027736546106405347394) (lf 1008922871877861460) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 2023635) (lf 127555697704968) (lf 2023635) (lf 2023635)) (lf 864774695634288664)) (node (node (lf 11208532131) (lf 981901273039798324) (lf 11208532131) (lf 11208532131)) (node (lf 6510223433) (lf 1103463281961631756) (lf 6510223433) (lf 6510223433)) (node (lf 3514795) (lf 101166210138144) (lf 3514795) (lf 3514795)) (lf 7379517370382741323804)) (node (node (lf 1564839) (lf 954868679756480570) (lf 1564839) (lf 1564839)) (node (lf 1126021967331803290) (lf 138000118136864) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3391803) (lf 1035913683316555804))) (node (node (node (lf 112160656171140) (lf 123159530176596) (lf 112160656171140) (lf 112160656171140)) (node (lf 141300197744817) (lf 8265123239698251857992) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047258185) (lf 1130525565414785092) (lf 7047258185) (lf 7047258185)) (lf 100062672109579)) (node (node (lf 1261025489527668744) (lf 954857687458938924) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 14027399365) (lf 1035947768177016922) (lf 14027399365) (lf 14027399365)) (node (lf 8523800679) (lf 6124985642184786214924) (lf 8523800679) (lf 8523800679)) (lf 8043735262827291246616)) (node (node (lf 125355869642914) (lf 136347898544180) (lf 125355869642914) (lf 125355869642914)) (node (lf 1794259) (lf 1103464382010146836) (lf 1794259) (lf 1794259)) (node (lf 3260687) (lf 8560081973902582349860) (lf 3260687) (lf 3260687)) (lf 1035913683047759900)) (node (node (lf 12282388627) (lf 1008918473160097850) (lf 12282388627) (lf 12282388627)) (node (lf 1576312652513886286) (lf 1103489671851704356) (lf 1576312652513886286) (lf 1576312652513886286)) (lf 3162439) (lf 126455380754476)))) (node (node (node (node (lf 286739) (lf 112162400469046) (lf 286739) (lf 286739)) (node (lf 100617327796375) (lf 126450951569466) (lf 100617327796375) (lf 100617327796375)) (node (lf 15504023779) (lf 1130517866820010022) (lf 15504023779) (lf 15504023779)) (lf 3391845)) (node (node (lf 3422773267) (lf 15435907174) (lf 3422773267) (lf 3422773267)) (node (lf 55530236715075) (lf 8265096220299510841420) (lf 55530236715075) (lf 55530236715075)) (node (lf 8523735147) (lf 1130534362313244752) (lf 8523735147) (lf 8523735147)) (lf 94568200896536)) (node (node (lf 18143888236557) (lf 981884780365135924) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535388921869) (lf 137998104625160) (lf 44535388921869) (lf 44535388921869)) (node (lf 2105533) (lf 101165002129428) (lf 2105533) (lf 2105533)) (lf 112160655638556)) (node (node (lf 11544125602) (lf 9150485880549023481910) (lf 11544125602) (lf 11544125602)) (node (lf 1745097) (lf 1130488178931875862) (lf 1745097) (lf 1745097)) (node (lf 3211559) (lf 1044936280431722544) (lf 3211559) (lf 3211559)) (lf 9150485866255372320796))) (node (node (node (lf 2483134469) (lf 16643981370) (lf 2483134469) (lf 2483134469)) (node (lf 34638576115755) (lf 8265096213702441074752) (lf 34638576115755) (lf 34638576115755)) (node (lf 125909316706469) (lf 1103489672657010736) (lf 125909316706469) (lf 125909316706469)) (lf 3252619)) (node (node (lf 46732801155093) (lf 8264961094718503436332) (lf 46732801155093) (lf 46732801155093)) (node (lf 125908377247941) (lf 1026932873683042380) (lf 125908377247941) (lf 125908377247941)) (node (lf 974947) (lf 127550328406024) (lf 974947) (lf 974947)) (lf 8412490000317058220056)) (node (node (lf 53328528744465) (lf 954873077803057204) (lf 53328528744465) (lf 53328528744465)) (node (lf 6376005711) (lf 138001863180296) (lf 6376005711) (lf 6376005711)) (node (lf 3195139) (lf 855785094336987158) (lf 3195139) (lf 3195139)) (lf 819740897712701468)) (node (node (lf 8707709976289488486564) (lf 981884782781349942) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6376087627) (lf 1130493676758532122) (lf 6376087627) (lf 6376087627)) (node (lf 3309873) (lf 8560226106682844512324) (lf 3309873) (lf 3309873)) (lf 8265123215508996046876))) (node (node (node (lf 352267) (lf 126457259802696) (lf 352267) (lf 352267)) (node (lf 1432213955031851062) (lf 1116998269160849472) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 135805726941351) (lf 134706147819630) (lf 135805726941351) (lf 135805726941351)) (lf 10200743947)) (node (node (lf 1252030384833749010) (lf 8486403088396713525292) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 1646665) (lf 9150611997831264501844) (lf 1646665) (lf 1646665)) (node (lf 2056371) (lf 936853181466918920) (lf 2056371) (lf 2056371)) (lf 1026904284635545624)) (node (node (lf 15235080355) (lf 116556688949300) (lf 15235080355) (lf 15235080355)) (node (lf 123159329734856) (lf 137998104789004) (lf 123159329734856) (lf 123159329734856)) (node (lf 3211529) (lf 127555697704992) (lf 3211529) (lf 3211529)) (lf 8264961085922410414108)) (node (node (lf 4362477613) (lf 1116998268757737530) (lf 4362477613) (lf 4362477613)) (node (lf 745549) (lf 16442245152) (lf 745549) (lf 745549)) (lf 3244351) (lf 85770363551772))) (node (node (node (lf 148439304372234) (lf 136353669906516) (lf 148439304372234) (lf 148439304372234)) (node (lf 9445602264933595545776) (lf 981894678385999944) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1117020816129425608) (lf 138002265882694) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 136347495383051)) (node (node (lf 12416393365) (lf 981879283881033772) (lf 12416393365) (lf 12416393365)) (node (lf 127557309112516) (lf 1026943868799320160) (lf 127557309112516) (lf 127557309112516)) (node (lf 16577781943) (lf 7010429357724455305228) (lf 16577781943) (lf 16577781943)) (lf 954846692342661144)) (node (node (lf 125355869642884) (lf 981884780365168694) (lf 125355869642884) (lf 125355869642884)) (node (lf 14698569875) (lf 1103473178103300116) (lf 14698569875) (lf 14698569875)) (node (lf 3162391) (lf 828759099599880230) (lf 3162391) (lf 3162391)) (lf 7379562406379015110684)) (node (node (lf 1387137825643986964) (lf 981901273039798330) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1843297) (lf 1103509463061299236) (lf 1843297) (lf 1843297)) (lf 3293511) (lf 12214255668)))) (node (node (node (node (lf 1204357) (lf 126456051843126) (lf 1204357) (lf 1204357)) (node (lf 9076653869361651925142) (lf 136347898544186) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504007331) (lf 1103478677137915946) (lf 15504007331) (lf 15504007331)) (lf 3457383)) (node (node (lf 12013707411) (lf 1032298) (lf 12013707411) (lf 12013707411)) (node (lf 55531042086981) (lf 954875279644983372) (lf 55531042086981) (lf 55531042086981)) (node (lf 69826438324327) (lf 666609712007053320) (lf 69826438324327) (lf 69826438324327)) (lf 105563317338136)) (node (node (lf 2214830101) (lf 109955995090996) (lf 2214830101) (lf 2214830101)) (node (lf 130306155323595) (lf 16441933832) (lf 130306155323595) (lf 130306155323595)) (node (lf 1153058959936815292) (lf 828753600833699860) (lf 1153058959936815292) (lf 1153058959936815292)) (lf 125354795368476)) (node (node (lf 24741897609229) (lf 8265060179407863906358) (lf 24741897609229) (lf 24741897609229)) (node (lf 2040033) (lf 1130496975025029142) (lf 2040033) (lf 2040033)) (node (lf 3326247) (lf 936856486981271620) (lf 3326247) (lf 3326247)) (lf 8265060165114212745244))) (node (node (node (lf 11074117765) (lf 116561118134336) (lf 11074117765) (lf 11074117765)) (node (lf 1414164371814563866) (lf 9150539929242110165056) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9003074085041039229092) (lf 1130514568956166192) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3449251)) (node (node (lf 117108257235091) (lf 900814488306401324) (lf 117108257235091) (lf 117108257235091)) (node (lf 8412670172896167502018) (lf 112158642618444) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 679987) (lf 91264163037192) (lf 679987) (lf 679987)) (lf 1026904284635496472)) (node (node (lf 10625756950164750401552) (lf 1117002666804314164) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 7449731147) (lf 138002265882632) (lf 7449731147) (lf 7449731147)) (node (lf 3285391) (lf 8560172038198548529174) (lf 3285391) (lf 3285391)) (lf 954848888547082268)) (node (node (lf 8707709976289488437388) (lf 1008906380545622070) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107521051) (lf 138001058578458) (lf 6107521051) (lf 6107521051)) (node (lf 3473717) (lf 8560226109981379395658) (lf 3473717) (lf 3473717)) (lf 981870489130188828))) (node (node (node (lf 81000833945388945089052676) (lf 116561923440716) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35738356162593) (lf 9150503904843137646664) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720846502) (lf 1130517868430622782) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 13690830859)) (node (node (lf 12282175639) (lf 8486421102795223040044) (lf 12282175639) (lf 12282175639)) (node (lf 57729796874311) (lf 1117009263874359380) (lf 57729796874311) (lf 57729796874311)) (node (lf 9224480056518695862450) (lf 114354578571272) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 8265006119719660945432)) (node (node (lf 1351717) (lf 1026943867054456884) (lf 1351717) (lf 1351717)) (node (lf 15034097864) (lf 1130500272888872972) (lf 15034097864) (lf 15034097864)) (node (lf 3326217) (lf 1044942872669356064) (lf 3326217) (lf 3326217)) (lf 819740902544556060)) (node (node (lf 12953460909) (lf 1008916274136809530) (lf 12953460909) (lf 12953460909)) (node (lf 794653) (lf 138002668584992) (lf 794653) (lf 794653)) (lf 3408193) (lf 11543199788))) (node (node (node (lf 5435957261) (lf 14630600794) (lf 5435957261) (lf 5435957261)) (node (lf 1153027620096901296) (lf 1008916276150272072) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 136355080077512) (lf 134705744511046) (lf 136355080077512) (lf 136355080077512)) (lf 136347898544139)) (node (node (lf 50031738724379) (lf 1008900882987483180) (lf 50031738724379) (lf 50031738724379)) (node (lf 99739700883462732043010058) (lf 123153758896224) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 206716307161192) (lf 7674512144379207122956) (lf 206716307161192) (lf 206716307161192)) (lf 1008889887871205400)) (node (node (lf 161635054829607) (lf 1116992771199549494) (lf 161635054829607) (lf 161635054829607)) (node (lf 14295916741) (lf 1130500273425743892) (lf 14295916741) (lf 14295916741)) (node (lf 3490073) (lf 909828290939273254) (lf 3490073) (lf 3490073)) (lf 8265006121918684200988)) (node (node (lf 11437512784544503578662) (lf 1117009263874179130) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510223393) (lf 1103478676869480486) (lf 6510223393) (lf 6510223393)) (lf 3342667) (lf 13690830900)))) (node (node (node (node (lf 1597587) (lf 13422362682) (lf 1597587) (lf 1597587)) (node (lf 136902151184567) (lf 900825487046672448) (lf 136902151184567) (lf 136902151184567)) (node (lf 1603338648727339076) (lf 1130511270018580522) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3457387)) (node (node (lf 14161207443) (lf 918828887084269612) (lf 14161207443) (lf 14161207443)) (node (lf 117111478853827) (lf 981896876067078220) (lf 117111478853827) (lf 117111478853827)) (node (lf 1958118) (lf 882787994900283400) (lf 1958118) (lf 1958118)) (lf 119856968712216)) (node (node (lf 103364630364308) (lf 126450682773556) (lf 103364630364308) (lf 103364630364308)) (node (lf 114912724033677) (lf 134701314785288) (lf 114912724033677) (lf 114912724033677)) (node (lf 1720444884563509310) (lf 936849887495585812) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 10470015004)) (node (node (lf 97318390292645) (lf 8265096208204882935862) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101239497) (lf 134700241305622) (lf 15101239497) (lf 15101239497)) (node (lf 3260715) (lf 1044949475108126800) (lf 3260715) (lf 3260715)) (lf 9150503880653881835548))) (node (node (node (lf 13221798021) (lf 12885770304) (lf 13221798021) (lf 13221798021)) (node (lf 12684992669) (lf 981890278997311552) (lf 12684992669) (lf 12684992669)) (node (lf 1892455) (lf 1103509463866605616) (lf 1892455) (lf 1892455)) (lf 3187075)) (node (node (lf 117108525670533) (lf 1008900880973905964) (lf 117108525670533) (lf 117108525670533)) (node (lf 8412670172895966150788) (lf 981901274113589332) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2007267) (lf 104465953177608) (lf 2007267) (lf 2007267)) (lf 7084369463003828371480)) (node (node (lf 2885984291) (lf 1026932871938015284) (lf 2885984291) (lf 2885984291)) (node (lf 1712209) (lf 134705744510984) (lf 1712209) (lf 1712209)) (node (lf 3350935) (lf 101165404782618) (lf 3350935) (lf 3350935)) (lf 1116978477548339228)) (node (node (lf 1958065) (lf 100064014712886) (lf 1958065) (lf 1958065)) (node (lf 12765570287405265141786) (lf 1130514567479771162) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3408183) (lf 9150593952646429409308))) (node (node (node (lf 112710479093893) (lf 13691076684) (lf 112710479093893) (lf 112710479093893)) (node (lf 106115691421881) (lf 8412670170690432434248) (lf 106115691421881) (lf 106115691421881)) (node (lf 8121032807) (lf 134703328313412) (lf 8121032807) (lf 8121032807)) (lf 1032203)) (node (node (lf 18143619768341) (lf 8412670155297269645356) (lf 18143619768341) (lf 18143619768341)) (node (lf 44535120437257) (lf 8486511200076538052698) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023543) (lf 5534689831825006821388) (lf 2023543) (lf 2023543)) (lf 8265042148516679974936)) (node (node (lf 55528894275589) (lf 125352782102580) (lf 55528894275589) (lf 55528894275589)) (node (lf 1745107) (lf 1103496267310956556) (lf 1745107) (lf 1745107)) (node (lf 3260685) (lf 1071984262045827104) (lf 3260685) (lf 3260685)) (lf 954848888547131420)) (node (node (lf 3959857203) (lf 1117002666804314170) (lf 3959857203) (lf 3959857203)) (node (lf 12839366270349736509468) (lf 1103473179177041956) (lf 12839366270349736509468) (lf 12839366270349736509468)) (lf 3547567) (lf 116559775957036))) (node (node (node (lf 3288604689) (lf 126458870415456) (lf 3288604689) (lf 3288604689)) (node (lf 5570601027) (lf 1026930674659786824) (lf 5570601027) (lf 5570601027)) (node (lf 1630363545429098538) (lf 1130517869235929162) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 7084252369413516525592)) (node (node (lf 10404369013426299748362) (lf 1026915281496997932) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 119860459299010) (lf 1035953267077333092) (lf 119860459299010) (lf 119860459299010)) (node (lf 16712016057) (lf 8560027917512914272268) (lf 16712016057) (lf 16712016057)) (lf 83571340296216)) (node (node (lf 15503646887) (lf 8265006136212335362102) (lf 15503646887) (lf 15503646887)) (node (lf 1098995421161226388) (lf 134700107087892) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3277083) (lf 882796791127900198) (lf 3277083) (lf 3277083)) (lf 9150449837458353291292)) (node (node (lf 101717107957911) (lf 119853881704506) (lf 101717107957911) (lf 101717107957911)) (node (lf 141302345490641) (lf 1130507971215212582) (lf 141302345490641) (lf 141302345490641)) (lf 3539291) (lf 15301640244))))) (node (node (node (node (node (lf 155659) (lf 12214288438) (lf 155659) (lf 155659)) (node (lf 135802102669479) (lf 123153758814266) (lf 135802102669479) (lf 135802102669479)) (node (lf 7181475939) (lf 1103492970520854566) (lf 7181475939) (lf 7181475939)) (lf 3408225)) (node (node (lf 1812111379) (lf 15301689444) (lf 1812111379) (lf 1812111379)) (node (lf 15235375299) (lf 109959619362888) (lf 15235375299) (lf 15235375299)) (node (lf 15906480301) (lf 1130525566220091472) (lf 15906480301) (lf 15906480301)) (lf 8412417942723020161048)) (node (node (lf 14631002258) (lf 900819985864507444) (lf 14631002258) (lf 14631002258)) (node (lf 14631395522) (lf 1117019159881777254) (lf 14631395522) (lf 14631395522)) (node (lf 2056381) (lf 1044936278015803404) (lf 2056381) (lf 2056381)) (lf 10469457948)) (node (node (lf 10994520700901422022666) (lf 8043681236124437119030) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 16577716375) (lf 1103509461987557396) (lf 16577716375) (lf 16577716375)) (node (lf 3244321) (lf 882806693846089776) (lf 3244321) (lf 3244321)) (lf 8265042150715703230492))) (node (node (node (lf 1409359877) (lf 15301640250) (lf 1409359877) (lf 1409359877)) (node (lf 136351858475160) (lf 918839884214009920) (lf 136351858475160) (lf 136351858475160)) (node (lf 128108474425541) (lf 1103509463463952426) (lf 128108474425541) (lf 128108474425541)) (lf 3482023)) (node (node (lf 29139004465171) (lf 7379517379178834346028) (lf 29139004465171) (lf 29139004465171)) (node (lf 125907840344261) (lf 1008918475173527628) (lf 125907840344261) (lf 125907840344261)) (node (lf 202317522337840) (lf 107756703186952) (lf 202317522337840) (lf 202317522337840)) (lf 136349643374616)) (node (node (lf 53328528777241) (lf 1026926274868150324) (lf 53328528777241) (lf 53328528777241)) (node (lf 1062963875027648652) (lf 16845832200) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 141303889002688) (lf 828753600967917590) (lf 141303889002688) (lf 141303889002688)) (lf 8043555121041219354652)) (node (node (lf 103915460010125) (lf 8265123229802647207990) (lf 103915460010125) (lf 103915460010125)) (node (lf 16711950489) (lf 1103512760656707606) (lf 16711950489) (lf 16711950489)) (node (lf 3211569) (lf 8560226103384309628990) (lf 3211569) (lf 3211569)) (lf 954848890023739420))) (node (node (node (lf 1188989885655154697) (lf 119860189937736) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 69823216705591) (lf 9150593972437638709312) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108608643239) (lf 138002669437008) (lf 128108608643239) (lf 128108608643239)) (lf 3408255)) (node (node (lf 954848892909928580) (lf 7822284272944942678060) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1468229558448218178) (lf 9150593983432754987092) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 2023603) (lf 130854232637448) (lf 2023603) (lf 2023603)) (lf 900803493190123544)) (node (node (lf 11476967587) (lf 1008922871206674484) (lf 11476967587) (lf 11476967587)) (node (lf 5436416017) (lf 1130484879725854732) (lf 5436416017) (lf 5436416017)) (node (lf 3547567) (lf 107764488110112) (lf 3547567) (lf 3547567)) (lf 7527091322972686172188)) (node (node (lf 1958055) (lf 981890277923356730) (lf 1958055) (lf 1958055)) (node (lf 1126020317460381850) (lf 138000520839200) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3440955) (lf 9150620974244193681436))) (node (node (node (lf 112161729912964) (lf 125358553464916) (lf 112161729912964) (lf 112161729912964)) (node (lf 106115557171377) (lf 8412697192288196706376) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500738633) (lf 1103509465208782916) (lf 66527500738633) (lf 66527500738633)) (lf 100064014286859)) (node (node (lf 101715094462613) (lf 8265123224305089069100) (lf 101715094462613) (lf 101715094462613)) (node (lf 128107132035269) (lf 1035947769519194202) (lf 128107132035269) (lf 128107132035269)) (node (lf 8523800631) (lf 6272559594774731063308) (lf 8523800631) (lf 8523800631)) (lf 8265096191712208519192)) (node (node (lf 1026915284114751620) (lf 900819985864540214) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1728707) (lf 1130485979774369812) (lf 1728707) (lf 1728707)) (node (lf 3293455) (lf 1044936279626416164) (lf 3293455) (lf 3293455)) (lf 85769020981276)) (node (node (lf 100067571941522) (lf 1035940071326974010) (lf 100067571941522) (lf 100067571941522)) (node (lf 1576329145188302926) (lf 134701180829732) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 3211591) (lf 11543593004)))) (node (node (node (node (lf 548883) (lf 116560447045686) (lf 548883) (lf 548883)) (node (lf 105015642742935) (lf 126452293746746) (lf 105015642742935) (lf 105015642742935)) (node (lf 15369789635) (lf 1130525563401519142) (lf 15369789635) (lf 15369789635)) (lf 3424613)) (node (node (lf 5570256915) (lf 136354877866086) (lf 5570256915) (lf 5570256915)) (node (lf 46734412161093) (lf 8486457149184428113996) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449960527) (lf 1130534363252768862) (lf 7449960527) (lf 7449960527)) (lf 10200973336)) (node (node (lf 2214830107) (lf 1008906378532012084) (lf 2214830107) (lf 2214830107)) (node (lf 5436448837) (lf 137998641561608) (lf 5436448837) (lf 5436448837)) (node (lf 2007277) (lf 81368558338068) (lf 2007277) (lf 2007277)) (lf 116558702215196)) (node (node (lf 1417261) (lf 900819989488533558) (lf 1417261) (lf 1417261)) (node (lf 2040021) (lf 137998775877654) (lf 2040021) (lf 2040021)) (node (lf 3227943) (lf 882809992917844030) (lf 3227943) (lf 3227943)) (lf 900805695837372444))) (node (node (node (lf 4630618117) (lf 1032250) (lf 4630618117) (lf 4630618117)) (node (lf 34638576050203) (lf 8412670166292385923136) (lf 34638576050203) (lf 34638576050203)) (node (lf 128108474179749) (lf 1130511270421233712) (lf 128108474179749) (lf 128108474179749)) (lf 3375481)) (node (node (lf 46732801187861) (lf 8412535047308448284716) (lf 46732801187861) (lf 46732801187861)) (node (lf 117111747289221) (lf 1035940071595622476) (lf 117111747289221) (lf 117111747289221)) (node (lf 974931) (lf 1044925280483049480) (lf 974931) (lf 974931)) (lf 83566776451096)) (node (node (lf 53330676293657) (lf 981894675969933364) (lf 53330676293657) (lf 53330676293657)) (node (lf 7449747535) (lf 16442245128) (lf 7449747535) (lf 7449747535)) (node (lf 3219847) (lf 1071957876451164182) (lf 3219847) (lf 3219847)) (lf 85765799706652)) (node (node (lf 8707655931444491223180) (lf 8412724203990356328502) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6376087579) (lf 1130494776270176282) (lf 6376087579) (lf 6376087579)) (node (lf 3375413) (lf 8781695121958818873412) (lf 3375413) (lf 3375413)) (lf 8412697168098940895260))) (node (node (node (lf 614411) (lf 13422641224) (lf 614411) (lf 614411)) (node (lf 12953575607) (lf 7822338331533634011208) (lf 12953575607) (lf 12953575607)) (node (lf 1108016365787996386) (lf 138004682702958) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 85765396856843)) (node (node (lf 152833727062034) (lf 900814491930394668) (lf 152833727062034) (lf 152833727062034)) (node (lf 44535120453701) (lf 1026937271729553492) (lf 44535120453701) (lf 44535120453701)) (node (lf 1859795) (lf 107756837699592) (lf 1859795) (lf 1859795)) (lf 83569997725720)) (node (node (lf 12013887651) (lf 1008926169741606964) (lf 12013887651) (lf 12013887651)) (node (lf 123159329734856) (lf 1130494775330652172) (lf 123159329734856) (lf 123159329734856)) (node (lf 3227913) (lf 130854232637472) (lf 3227913) (lf 3227913)) (lf 8412535038512355262492)) (node (node (lf 3288702993) (lf 918844280247222330) (lf 3288702993) (lf 3288702993)) (node (lf 745501) (lf 16844898336) (lf 745501) (lf 745501)) (lf 3277119) (lf 1116978477951549468))) (node (node (node (lf 1140957193) (lf 14228111444) (lf 1140957193) (lf 1140957193)) (node (lf 1153027620231151800) (lf 8412724213885960978504) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 136355080093924) (lf 134704133701702) (lf 136355080093924) (lf 136355080093924)) (lf 1008918473160097803)) (node (node (lf 101165338640532) (lf 8412724198492798189612) (lf 101165338640532) (lf 101165338640532)) (node (lf 1663051) (lf 1035951066711900256) (lf 1663051) (lf 1663051)) (node (lf 2023607) (lf 7231790286609372577804) (lf 2023607) (lf 2023607)) (lf 8265123213309972791320)) (node (node (lf 1368103) (lf 1008906378532044854) (lf 1368103) (lf 1368103)) (node (lf 1744981) (lf 1130494775867523092) (lf 1744981) (lf 1744981)) (node (lf 3227927) (lf 855785095410728998) (lf 3227927) (lf 3227927)) (lf 7527136358968959959068)) (node (node (lf 169328347742228) (lf 1008922871206674490) (lf 169328347742228) (lf 169328347742228)) (node (lf 6510338129) (lf 1103512761596231716) (lf 6510338129) (lf 6510338129)) (lf 3342663) (lf 475188)))) (node (node (node (node (lf 1335429) (lf 12214681654) (lf 1335429) (lf 1335429)) (node (lf 9076626847213796245654) (lf 8412616123096857378880) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1035953273856082082) (lf 1130500274902138922) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3359083)) (node (node (lf 14161191059) (lf 16644030584) (lf 14161191059) (lf 14161191059)) (node (lf 97926090784102505085681668) (lf 8265123241897275113548) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61030076833871) (lf 101165002031112) (lf 61030076833871) (lf 61030076833871)) (lf 109961363914776)) (node (node (lf 1946329101) (lf 116553870164020) (lf 1946329101) (lf 1946329101)) (node (lf 114912724082829) (lf 16844587016) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438225983) (lf 828759098391920660) (lf 69826438225983) (lf 69826438225983)) (lf 126454307012636)) (node (node (lf 26941055082509) (lf 918834386655871030) (lf 26941055082509) (lf 26941055082509)) (node (lf 1843353) (lf 1130500273559961622) (lf 1843353) (lf 1843353)) (node (lf 3162411) (lf 1044942878038360132) (lf 3162411) (lf 3162411)) (lf 8412634117704157593628))) (node (node (node (lf 13221601413) (lf 119859653066816) (lf 13221601413) (lf 13221601413)) (node (lf 1414162721943142426) (lf 954868682575216704) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9003056068993060733092) (lf 1103496269726875696) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3473785)) (node (node (lf 117108525670547) (lf 918828887084318764) (lf 117108525670547) (lf 117108525670547)) (node (lf 7822338331541218279556) (lf 1117004866230616140) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1666396739890462770) (lf 936839987327189000) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1116976278525083672)) (node (node (lf 10625756967207516209168) (lf 109959619084340) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 6375989319) (lf 134704133701640) (lf 6375989319) (lf 6375989319)) (node (lf 3293443) (lf 936831191234428950) (lf 3293443) (lf 3293443)) (lf 981870486713958428)) (node (node (lf 1450155) (lf 1026920777712959542) (lf 1450155) (lf 1450155)) (node (lf 52232909905995) (lf 1130507970409906202) (lf 52232909905995) (lf 52232909905995)) (node (lf 3506485) (lf 8781695128555888640080) (lf 3506485) (lf 3506485)) (lf 8412724189696705167388))) (node (node (node (lf 81000834017446539126980612) (lf 119860458373196) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 175926223028272) (lf 918844283602698312) (lf 175926223028272) (lf 175926223028272)) (node (lf 1908841) (lf 1130525565012131902) (lf 1908841) (lf 1908841)) (lf 15435874315)) (node (node (lf 12282159251) (lf 9150503889449974857772) (lf 12282159251) (lf 12282159251)) (node (lf 44535120453641) (lf 116556689129556) (lf 44535120453641) (lf 44535120453641)) (node (lf 2040053) (lf 127550328717320) (lf 2040053) (lf 2040053)) (lf 8412580072309605793816)) (node (node (lf 55528894275619) (lf 1035951066443415604) (lf 55528894275619) (lf 55528894275619)) (node (lf 1728595) (lf 1130507969470382092) (lf 1728595) (lf 1728595)) (node (lf 3178765) (lf 114354578571296) (lf 3178765) (lf 3178765)) (lf 864776894657544220)) (node (node (lf 12886352044) (lf 1026930672914726970) (lf 12886352044) (lf 12886352044)) (node (lf 696397) (lf 134705744511008) (lf 696397) (lf 696397)) (lf 3440961) (lf 105564659515436))) (node (node (node (lf 2214731785) (lf 136354072559706) (lf 2214731785) (lf 2214731785)) (node (lf 1597507) (lf 8486529204579442917448) (lf 1597507) (lf 1597507)) (node (lf 61030076801067) (lf 134706147213382) (lf 61030076801067) (lf 61030076801067)) (lf 85772107743256)) (node (node (lf 10404224881745549475850) (lf 8486529189186280128556) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 99740291179273090748661770) (lf 1117015861346893920) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 25233924214) (lf 8191020978444014092300) (lf 25233924214) (lf 25233924214)) (lf 1026904285038542872)) (node (node (lf 1324114369164140578) (lf 7379562420672666271798) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 14295916693) (lf 134702523645972) (lf 14295916693) (lf 14295916693)) (node (lf 3162395) (lf 936849888703545382) (lf 3162395) (lf 3162395)) (lf 8412580074508629049372)) (node (node (lf 11437512784544503578646) (lf 116556688949306) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1585320401457250336) (lf 1130500274633703462) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3178833) (lf 14227767348)))) (node (node (node (node (lf 1597603) (lf 13690830906) (lf 1597603) (lf 1597603)) (node (lf 136901614297241) (lf 7822338327135587500096) (lf 136901614297241) (lf 136901614297241)) (node (lf 1603338648727339044) (lf 138000118366250) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3285391)) (node (node (lf 12013756563) (lf 1008900880973856812) (lf 12013756563) (lf 12013756563)) (node (lf 125907571876035) (lf 981896877409255500) (lf 125907571876035) (lf 125907571876035)) (node (lf 7449944113) (lf 82468069883912) (lf 7449944113) (lf 7449944113)) (lf 123155503644696)) (node (node (lf 103364630364300) (lf 8456192052) (lf 103364630364300) (lf 103364630364300)) (node (lf 130306155323533) (lf 137999849668616) (lf 130306155323533) (lf 130306155323533)) (node (lf 1720444884026638398) (lf 8560226080294565445652) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 6715389547731715719196)) (node (node (lf 97318390292621) (lf 8412670160794827784246) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101239449) (lf 137998776188950) (lf 15101239449) (lf 15101239449)) (node (lf 3309867) (lf 1071984267011932264) (lf 3309867) (lf 3309867)) (lf 918820094346887196))) (node (node (node (lf 1188963496839159812) (lf 136352327729216) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1564735) (lf 981890280339488832) (lf 1564735) (lf 1564735)) (node (lf 61029942616103) (lf 1130534360165761072) (lf 61029942616103) (lf 61029942616103)) (lf 3219847)) (node (node (lf 702645114753925252) (lf 1026915279751823404) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 8412670172896167501956) (lf 9150566961834990714964) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2007219) (lf 107764488110088) (lf 2007219) (lf 2007219)) (lf 7379517368183718068248)) (node (node (lf 3422855203) (lf 1035940071326974004) (lf 3422855203) (lf 3422855203)) (node (lf 5436465225) (lf 138004279394312) (lf 5436465225) (lf 5436465225)) (node (lf 3416479) (lf 84667093221402) (lf 3416479) (lf 3416479)) (lf 85770363109404)) (node (node (lf 1400999) (lf 1116992771602710582) (lf 1400999) (lf 1400999)) (node (lf 122610245001371) (lf 1130525562596212762) (lf 122610245001371) (lf 122610245001371)) (lf 3424567) (lf 1008892086894460956))) (node (node (node (lf 112711552835717) (lf 136353133035596) (lf 112711552835717) (lf 112711552835717)) (node (lf 106115691421873) (lf 954873079279550536) (lf 106115691421873) (lf 106115691421873)) (node (lf 7047274569) (lf 138001863196740) (lf 7047274569) (lf 7047274569)) (lf 1026915279751708683)) (node (node (lf 13745439023113) (lf 8486457131592242069548) (lf 13745439023113) (lf 13745439023113)) (node (lf 57729259970569) (lf 1008926170412744794) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523817079) (lf 5682263784414951669772) (lf 8523817079) (lf 8523817079)) (lf 8412616101106624823320)) (node (node (lf 125905692565667) (lf 126450951569460) (lf 125905692565667) (lf 125905692565667)) (node (lf 14698586323) (lf 1130525561656688652) (lf 14698586323) (lf 14698586323)) (node (lf 3162383) (lf 828753601907441700) (lf 3162383) (lf 3162383)) (lf 981870486714007580)) (node (node (lf 3557187603) (lf 109959619084346) (lf 3557187603) (lf 3557187603)) (node (lf 1826911) (lf 1130494776941264932) (lf 1826911) (lf 1826911)) (lf 3178821) (lf 119858310889516))) (node (node (node (lf 5436088337) (lf 15033253984) (lf 5436088337) (lf 5436088337)) (node (lf 5033746499) (lf 1035937872572366920) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545428901930) (lf 1130525565817438282) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 7379400274593406222360)) (node (node (lf 120407060603027) (lf 1035922479409578028) (lf 120407060603027) (lf 120407060603027)) (node (lf 119860459299010) (lf 1117018059967381604) (lf 119860459299010) (lf 119860459299010)) (node (lf 9445854497302812360888) (lf 828753600296828940) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 1116976278928293912)) (node (node (lf 126456052375714) (lf 864791191127326774) (lf 126456052375714) (lf 126456052375714)) (node (lf 1728663) (lf 137998641971220) (lf 1728663) (lf 1728663)) (node (lf 3293467) (lf 7674728331454972461094) (lf 3293467) (lf 3293467)) (lf 864776898818342940)) (node (node (lf 105015777091751) (lf 119855223881786) (lf 105015777091751) (lf 105015777091751)) (node (lf 17248821457) (lf 1103489671985922086) (lf 17248821457) (lf 17248821457)) (lf 3342685) (lf 15435874356))))))
set_option maxRecDepth 524288 in
private def p24589 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39ee280810b01c62cd423c83831bba1ec273bce71162e042c099449b8abe162c0368e4f092e126c44a4e1b81e6071473d8e7f1d0239dc0b68201175e09445e1825303822fcc74180d901b6039c5b7810b1c353a0e0b68baf178639ec2838501003a02441838b6f023a302408584790f6201b41dd855f181e14ac1f5858307da04da73bc1c51d0239fc73b4e81809a07045f94e7f80f22c7a73bc1c5172603cc73d806d0ac614c42b78bc31cee038458f4e779cee033a73ec479181139ee19c8c049cef020c0458e769cf319142e14e778a922eba5adc50106062d6c18b8c709ceb01f403c8b169ce7381c27a4e71804e00fa2d8c5b103d139be604844318d9390672080568ab318fc2ac4e6d975e110c5dd4e6b89222ba62458ae89cd300d40314e67809a050472781891ccb1634731c63f0b3138e671c858e9cc3043472fc06d00aa39762af863d0aad1f2624687c8941f283c2468a0c920312344804e33866a0ce4636453d8bde01b429e85688a73162c2c9852b0a72152c2f68e329cb714c472cc56300d9395e036855f0ac614ac298854b0bd238ce71980429cab01b416285631ca718b42f44e518b2618142f64e4f828205ca726c4431c91392e28084ba9c9309fc1654e47867230ca722c03f00020332721c05303a639062ac85a78c7e169a71dce3b00d938fe316856e9c7b12343544e3b8ade38e631685629c6f01b42b185310ade034a71ac4a1167116b629c85ac9c6700141624e3188f221d2716c04b009a2ec2708c63d0ad923ae01f806d11d6152a46ec61f0af916ae2488894830b060c4178495105103ce07981bb187d03ce07981850a0e14140e581c1035909ee03688f70ac6094c29882510b1e07c40b840f3838a2f6c7168185034630fc5a18079034230a460981411c2204240818bc1006a0194026818f11ba094412981d30b561694646852b063a0c5c294859718d632140c3802b04f603cc0094e158a6a162a708cbdb168638b40c281a1185207146098141034630fc02688dd04a2094c70a48dd9c5a06140d18c3f034230a40a081f11c222372717c63d0b1538b60c281bb1c5138ae31f85789c53141c28281c10361389e18c831718f231ac6468279059e388a712c63d0bc9388e1958e2180da158c29885e90585387e31f85608a5f03e42bc852f189f15840364185830a313a70ec5830269386e099806d11d6160a081c5010205386603685631c2714c42b780ce830b06140e08c29009a07140dd8c13187e05040c8819317e22d8c01a80630212384c128825317b62d0c70ace1501b6038c0708b8b1752385e04880d89c2b01f409985830b0e14ac298855f0b16153c0368173008e0b0463c4e13838230a40c281bb187e06445f8819316c60714609814103e208047098ba89c2305c42c5852b0a9601e470880e1000200fa709c03502c6006c2a48bc101162f6c5a18e1181c203340b88e0f8ae2187c2c84e0d819a00fc329c56d0a6b18f42a544bb862e0c0a1acc5390b2506163f387d5038230a40c284bb06b2101c32985010fbe1fac11f853504a207c40e281bb182630fc0b8858f0a62158c706806d00f22d0a706c5c105e6147c23d8df98c8e186632086188a6b313c129865304c22f6c29a8c3e9b97164c03685390acd05b628088f882cb059400b816c91f705040b848dd91ba2ea247cc099020d23de0e9806d0b4a23ae31e855e8b5702040e985a50a56157c036832b18f114d6280807d03a616942d5852b0a6a157c2c4806d0b82323c1f583ed026e0424312810317811896084810b021a2e2c5b1803300c5170619b8c788977170431285050992130425d84350866324c01e8163028a304c22887e5088231e2312c4fd189d150e2a186248b8317043f48457047e14fc3f548cd9b8e13ca2e0c7e911ee324c25d8505099210cc260845d089e140446688ff11d60a9c14f85c111a923de2348c9291d3006400f81628b830c141788c848a931404083453f89be372a1acc23f11fa0d6429f88fb09be146c32185490c5e17040ff8c4e91bb080462745c191fa137c26484c109ea115c228845d11ed14fe1ca853e86b314fc1ac839511f514fe28088e911fa23bc1f08df9191d0d6645788fd047e139c28d86430a92071431784c909820d6447b845108ae13d21acc8fd047e22bc273851b0c8e14fc31588bf03c2140447488f9081612dc1ac838b11b9151e2a385c09be737cc2e14e0b9bee380e70186429bf337e447d8e0b1bfe23f2705c23f07be18bc2a4864311fa382626f851c9be337c42e14e078c62381632085b08a8318cc2a085d704ad380e2a4862f09ed380605281ea9bf323bc1c78df89bff137c27b4dfd9bbe00826fdc5490ba537e61e888dc9bef139c28e4df5825e09622ddc6450b7516ce2d982590a82175a6f9c6450b5d15d60ed81ea8a8b15142ba4df18c8a18ba6f7c5410b7e07da6f6c6350b65188628c84a50c8619143104deb802a007415b4de9812a02fa6f3c63d0b49379611c85149bc717ac6f0c61f0ae1377e0a4814b09a90ff61fe85149bbb2cd41dd8b3a9bb70a0418982fe9bb308f428a4dd7847614526eac4f5083e374e318860d8c8218326e8c4870a29373e04b8dcd814204726e5c4f51b93146c6e3c62f1b8b19143214dc389c613da6e0c36106c600826dfc1cd095536f60f08241046136ee1a083451549) (q (ReplayFast.packedGroup 6 0x1440e48e231d593b560e48c529d9f08bc7678ed38386307a768c43d1b953b3e1178e61866e0eec02585011d9e0cf40e18c21178a3b141818077004a0c247304ecf877614042828ecd06060c1c13b8281064e014471181c31d89388e025807b05ae388a766c1c318413b2e2b1854f00853b265af8e4b190d3b1e5b18e4b19193ab662b8c5516ae0eec7564ec5984a2d4461183bb1c963082761cba918b6022c11780fc9d8331e45e78e33065e04345ad462597b6316c312822f031e03f400681868ad315a403643e78a2e0f9a75fc30906053af606f80ce9d7703840674eb985a6010a70fc0591c3e2f0275bc47905f13ad608687589d670b6472b45ab84ee0a042d582c29d630f3c07b4e819d022e52719ce3318f20cc46424eaf8abe01b2756ce4b18a53aae7168bb11d5305046e5cdcb02e518ae320862b096d28fe1218806935b14044d68241048a27fa4bdc50112f628fc12389c69d4f022c0674ea5845e0922751c02903a600fc2a785a88a3f042428f4ea180ee011a74fc029007d3a76012803e9d3700ac0204e4582da13042658388820b00940138b4f020a2dba706ce450c0a164c0b8800d00063832722c5530ae639122e0c33b0b8138e671c8174935b14044d6824312d9093628b824c9d33187c2e744978206140408380830212050402680cd0ada15c431e861f0b0615942c8813500da05dc1f68501092e0fac0de85c1191d3a1e71f857a8b3f18142cf4bab828e2eaa2f1c62d0bc53a160a381b09cbb06dc5f94e13812214d22f7c5d10bdd37ee72e806c9bcf00d40d0814702c52ed660b822f18552eae0ce818c973739dc099464d807219325ccc54f0ab52e3e1178186971b01340c345b18c8216c25b5c5490126048a5b4c24304ad196612d85db09f2177431d46338c8e171632085c48bfb187c2ce45c38a92024c0b68e8716ce038c5c745bf834639a22dec4af0bad16ae1698bb88acf18ec28e451f8266384c2c3451d89be13d2257c6350c650f862b3806c843f2edc0b68b9a80b320ac44a85070a06016411f8243048e20f440b826f043a086c449880109be077410f83e104421a9428380a50152038c38c811d02da2c421f0c21b0d4a200428f8e070b55087e415889500b2091c40b85070a0608fc121883d04de20040ee821d1126137c10d8bab02da2e3c10f822183d6032e2dc85dd0c7613da02cc82b00b22eac0b68e1b171e2dac065821f8d4a037c58b405980b2379a065c4af07c1016606d80cb00b2087c11080e30a3a0804588451d9056225440b81e109ce07dc2de86410b8a08ca110c22102da080406c809116d108865c68e1b16cd087e5cc816d1769032e28088750442032c352812f043e21fa257c6470c821714742421f87160f2c43540cb80b20884129825103e220ac44a80cb0a0221d432c84cd0982071410b821f0bfa224c40085c30b96137c0ee86450bba16bc2e9864b03d6095c28e808500fa12ba110c059107a08842df8de78d4a0f8432386410b8a17f22dfc0dd176a386c5bc43e18a0221d444a839b112638241f0839710fd16ae06e81ea844320ac2fe85c30442191444985af0b561a9440080dd077b07740f542218b7e200202cc82b0a0e140c5db8bc902da2e6c02c81cb077a20f41378de70442200444985bf111b077411945bf912a20ac26484c10b86171c2e586450c6a177431785bf0c96147c40b81e109ce07d40b78e7b0a36115c21f848908a222326f3c6a501c22ca228fc21d1bfe224a1dec82b1bf63a1202ccbc90a0e140c1388c2b107a0734615807d176e05b45cd850110ea225432c85070a0a1f9c1de81b1020a2dec04285fd0b9601642ee864b0a3d17f6742882a8a3f146c28f84e7095f0f8c71b43bd9056060411a80590386316a02cc5cb0bba192c2fe850110ea225402c833b066a147425783bc80b31f9c28088750cb201b42af863d0aae0f3c1e6871910ba01640308b568b2f165c6f381d29bf7095c6fd85c29d2f062c2cd8e958c5a163c749ce4f1d2310f424e4e8f83ba07a2746c18d1d17006c2a441058a02024c08c81049d13078412382329d0f038406f8b6a9d0b08cc0ee88008c8719143218e088a6307242984e7b83ba08cc2e186450c5e13d270fcbb108f22ef26eecddd1625386e04985488c9b05140b145ab8442087c128453584020362298c7eb1cf603ca295c18900da387c2cc449b87f20faa13dce8501e6386c29a827b09360ce4598449b81e6386c29a8e8504f601f40e08b21009a061213dc1c100fa14c413d832f066a0ce460f849b0a56152c2d58ba101c21aa424c86a48b572d6c5cf802501c200fa298c04d0c9a03845ca427b80fa01b42af85630a5614c42a5858f030a2e54070803f0d521a94001849502e5061603685630a62163c0a08e4f04f610f40c285aa9d0b386c07981c50992130422a8bcf0886223424688909d0718b42c74e81811638da73fc0df019939ee24687e68a6b08041288253038239d40b68e2d0a0e14d45d88bc501d603640488b71023a2c8408580e30ced39de2c3854f8c5a153a29ac16d1cee2eac73d80db01ce2c4c24d8b690a6a39c273dc16d0a02036400e8091060e2da45898bbd01c611e43524e7782da141c28080eb01b200740488307023a126c295854b0b063a0473b8e7f170139de73d8e769d0314045e88e7f88f220ac43a80f50e31) (ReplayFast.packedGroup 6 0x5c40e485f787f2315217ec5f702e20bf40e38bc318b50bf616b832b0a02092c1f583ed02e2012c6318c5b00da2e8c17e4c6385ae0cac0e481c318362ff40a08c63058609dc13f8c5f18a5318e2f686050b263a440b945f7837205c4125804b037a316c19c85f70a7b14f45e8c3390a020fac5e8827704fe317c7378eb10591317e280830697a30ce428083eb0596110c76d45f7849614041f583ed02e206f462d82d717a20bf419c804b00d90bf619c85010abe158c31e862d0bee17a41a482c305920c2413b82fd1cdd2f4616b8171037a316c19c804b04fe38825e7c4a118652f0e0e284a118552e8e2b1862d0bd20b5c5c2c27f05852d364f489eb092a279a0b8c17100ee2f3c0b8807700de01ec5a68079178e1c8411781b9170a392c5ea4b85899213040de845517a22f6c5e1847914191c860db8bc4876b06dc61141718a0e14140b88181045e0ed475c8b850e4206e46198ba316b6071c7308051032631e424c81b111892e8e1978ed88e431404183828118be09dc1818309030203c42838505174606f46198c6316b601440c981b1179e047c086872098c700ac16e80430a9a18fc2f083cb052d2e8e07885070992130463c8455065e2d6c0288ec1023e388c3b54b859d72092c1da8171045e0ce41958c6b038e14a62808307050209dc00e83eb07f2012c6068c63028200ac16980430a9618f4294858b002623ec043808b03e22e145d180d901ce311a635c50104960c1c14083eb0606012c078850718d6389c7638c8d05a60d2c5ed811f1d693ae6280824b076a0fac1f68307050209dc181830902e2012c036855f0ac618f431685570bee17a475c8c5f00563b7460281b918663b845ad819300ad3b8616e83489dbb0ed4280824b060e0a041f58277009601b42b1862d0bd23ae4720ce4107062e7a75ccedd05860b4c1fc8c62876b092c1da8be918da092c0b883b517d208bc1798eb89db3071c63c4eb99cc206f47194e61847e141c2818c33179e09c472bc25513952fa628083eb06620cac73043b5876a2fa2720c04b1cad0ed60b8804b00da158c31685e90ac218fc117824b0a020ed41f58eb11c820b0a758c2d71cc30fe463e4e418af2012c0078eb098030fe464641718496012c2808eb906060c1c184801f050205c45a881c3031a06dc0c78c0118f230cc62f832f00562d6c7208ee098030ce41958c6b1d8e2d540158b9900ad2d46280830705020fac181823f01e2141c2818c1f183a0ce419582d31852308c725834b16a2047c0de8bc504e2043460b82550ed905c62808307050209dc73081bf038606dc036855f0ac618f4316854b0bd22d5460081711809300616182cb05a6110c6004e618a020c1c13b8c1f0a7a398275cc24b1d7238cc125804b00da158c31685e91db206fc6108c1f037e09fc730c50107d60b0c16b8e609dbb0b5c1614ed99db2092c76e8be9876a31b20b8c5630c5a163c2af863d0b4a152c6198ee1031e063400d8139028e05c45f481f103e63a7c5cf80db01b13b860e98255179d3b76025806d0ac618b42c785e91dba302473781731dbf00441654edd809601b42b1862d0bd2140413f8e5f07d60b0c16b8edb87f2303272fc27f00da158c31685e91cbd3b661258eb9190a38cc025806d0ac618b42f48c790a0209fc16182d71d93126c6464ec5836e30a275cceb91da63afe1988ecc9d73012c03685630c5a17a4769850107d63b3413f82c305ae070c730c3f91845395e04581f31c6d092e12583af1cc2395c632ceb90096319275cc06f00f63b22632cc8f0a0231cc19c806d0abe18f42ab8c65187612846438e4b1cb62d7a632cc65191e31cc19c806d0ac618b42f481b9191e31cc19c8c0f1d2f110c1644e5784960ebc6478e6118e60ce40258c25037e303c2218e57075e309403c81b71875395e6328e5718e531962808c7305a60b5c6328ddb190d28362218a0c9cc30ebc1da8c7e9cbf110c1654e5b83263afc2cd4e23891a124450780f50f89316e0798c5a96ab31e4635802b1d71166e01280568497012c2808e5f04962d540e1830718e630941408c6500560b4c7118c871c962d7c03781bd038e30ec60781930282061c021854f0b35388e025807b06563b2a5aac24b1cbe012c63f81bd038e070c61d8c0f184a01e40a08ed505e63a5a2e6c32904fe0b5c162424b809614041dd81bd038e07240e18e230496306c6288c5318560c0c189830700f209dc7488e5a8497388c19e81c3038e06f41dd8e5f009614042e683031c960c4c18382771cc22d5424e843d1cb630141258c329cb70cdc72d8ec496ab01e40378b549d8b17a42c782c505a6393c6004e6180963b1460f8c1d00de009419b8eda8b9b070c0e381bd184230d4604807904950f8e03c833708823aca125c141093a10f40b98dcb0b1e0f8c316859b0b9a061c0e6824a9c47071c0de83bb009614047308ed9060e09dc1408e911c453b6e1698ecb9d9601b2711c04b1c4630e46388c6300f20cdc1698e569c47012c03d832d1c463aa46024ed998fa302403d832d1daf050476ace911b953b3e00782c29cc3070c7308c1e9d5b06442984e5f9cbe3ab40e48c569d5b08bc0e18c249cbf3b3c72f81c918a1397e76783bb01ea012c28083371daa0cf40e48ead18a601bc01283030612397a76ac3bb1d9e14042828ed506060c1c13b8281064e))) (q (ReplayFast.packedGroup 6 0x122623c8b9487c707cc73f43b582da0e2217ec07700f62f52125c5e50081061e712854a82e3061c03b8079178e06ec1da8171030e01e4037807b04960bf428083e316ae316c7258e3118a50f8e28081711cba0ed60c3807900ee2f1c0c380770e410bf628084c9098230e462a8c8d076a08bc4fe89ff092a27ec0dc8454849706f40c380790a0205c47378e5d1855061e0b8818707c607240c3c18705fa05c428385010a06092c29483e7091208bc4fe89ff093209c45ed85c184aa271a244c1870a5217046358c5b0912315a294c1c70a523144125822f02e2140441145298bee17cc12581870a020cdc294849b18ad14a60c38337066231ac17e8171045e18942948be88c4b060428385010a0a31fc72581b116be064c45d45f7849631ac6388187038e31ac198833718fa14a464345f3838e0bf41258c33030e31ac17e8331066e30d42948c3a8497061c63582fd02e2092c2e083e70af20ce463945798a0e14042818c5b04e22f6c12a883689130ce45e743e79c8e30fa125c1870386306c60f83371d7e2d44612418782e2061c12583e381e6140443c848d10e9092e0e48187891231ac0b8804b00da158431f85790b320f8c12585f318a2012c280822f13fa03f407d800d010e04240c3818f032606445ad8e2707cd17ce12583e318d6012c244806d0ac218fc2f9855f0c7a155c0b885010bee315462d8c0118a6392c72d8b568bef092c1f1804b091201b42b1862d0bd2158431f85990af205c4280822f13fa27fc07e80fb001e00340438109030e063c0c9819107ce125416543e797162d8c5f8803900c5092e12581bf1832092c0df8c1b05fa05c4283850307ce16964d6827112f50f9e0df804b03e2081474043e3838e092e244804b049601b42af85610ac618f431f862d0a9615e42cc858f07c60f9c628817118d6012c280822f13fa03f4006818703262d6c2d28e7d182516960258171045e03f400080830a0227fc47d8e4f007e07c424880db01b23b0a1f3c3e318a20f8c60283e30096092c24481710a0216941f38e6b18f116961f18c1e87cf01b42af863d0b4a2ba46e581f1027226b40c6818f03a50f8e260824b099211540b8850107c618945fe43e382e231ac125804b00da159430f86030ac618b42f483e318262f441f38c0e87c7092c26084c908aa05c42808ae502e231ac2fb804b00da158431f85f30abe18f42a584890a0239045aa8c8f1bb60f8c6428c9304fe0b9c57345f78982132422a8501181a2b94646424b8096092c2fb8ed717f917de025806d0ac218fc2cc8579091205c411780fd01f600340848187031e064c0c88ed5169d092e769824b091205c4025806d0ac218fc2bc85990bee2ff411780fd01f600340848187031e064c0c88b4f969e39a45ef45f79d2a158a125c171009614042fb81c3183601b47488561059a0b4c31f8c1d0af217cc6ed824b1d9a2b9e17a830906a117de63581c31845122617e817115ce12242fb8c32976b137c73945f7838a2fdc7118c3e89132b9c11f84890bed2b9e17e8c3305fa012c5da806d0ac618b42f485610c7e17cc6358c3902e2140457381bf182e38e424d8c6495cf30fc5e88ae6976b0bf4025806d0ac218fc2bc8c3305fa05c402581c3182e2ed463180fd01f60b4c0418087011604246178b75172e03a401d837b018131ae75a832b065e31e40e4832f06560ca463c8c6b02e214046288c6d038639745a84eb59d6e3ad475c84a118f13ae617e8eb518653ade0e481c700963adc5fe81c31dae306a75bc04b1d6a01b42b0863f0af205c424e8eb7045e03f40068ed118093ade75a8ed295cf130426484550a0230ac5fb8c3f1876145c2218ae69d6b0b5c0258ba380da157c2b1863d0c5a152c2f48ba30085318e02582fd00da158c31685e90ac218fc2bc818102e22ed46314e9180962fcc7488bc89cdf070c60b4e39985638e461f4e61808617962a5863d0bca0b0a72ec22f10450bf60dc82fc98e72f3c6394e398a0208bc28b89fe9c4f11e46364c6582e2012c6478c2518ca31fc600c27f1d6d0bf60dd82fc95d338e403642fd85fa389a312cae518b50bf617e81710c4a2ba40de8bcf0a020fac19c8c0095d306f42e08c8f06722ba2312c62505fa012c0de806d0ac618b42f48e4117a22f3e2808bce9c831404764462582e214040de8625181e304c28b89ff045e3972312c04b037a01b40b885010992130422a8ae90c4a2b962218ae48c4b158431f85990af205c40258ec5045e189407d42fd85fa389e5fe8171037a316c6288e238a021324260844308aa2b96573848d15c938862f3853d8c7e17ca17ec2fd06560cbc0de8c7885fb14f40de804b00da158c31685e905fa390460242fd85ae0bf2631cecf01f914f629e8c6318a131ae1968c7298c714f40b881bd15d3140426484c118e631e422a851715d22b9a5e4c06d0abe18f42a580430006372a29ec1bd05ae0cac025806d0ac618b42f482fd85860b2413b827f18be39bc642424b82e2012c007827f01fa08bc766417182e2092c03b8079179206ec5e3424b8a7a0bf4280824b179f0fac1fc8c708bef072462d453d85fa05c42fb8c5b0a7a06ec5e745f7839214f617e817118a10bf6125850107d605c417e853d038a17da5e1c04117470014161453d85fa05c4125804b1746316c19c853c97470bf4125850107d6) (q (ReplayFast.packedGroup 6 0xdf626d837c89ff135c27f45cf85de12222e1c0e71c2517060828b3a8b57041459c45a7820a2cc22d2c1051659168e0828b1e8b33041458d4597820a2c5a2c7c1051621162e0828b0e8afb04145864579820a2cfa2bbc597031115ce24185148ae32e6c01f40f78096021c08580f68adf16d42b6c6270b45159624381ac8ac701f412a81d28ac3169c2cc455f8a4a08e46e842738bfa15f2135c2730a1a09aa28fc5d10be912260dd816c843f18f42bb416d820a2ca4244821f02da04145928e7516222c5c12a8e1b161e021406e810502da2c4428f81028a73021406e80cc893704145934489843e03c402c8105166a06f45a184790911087e29481051652041459a821f0a72140c28382710935155e0a28168893706fc0828b25038e126a29cc1b9043d01b603685650c3e180c1f2421f843e14a60828b12843f087c1f1451787ce0ca60828e34843f041459a821f065204141f38b17020a2c7c1da804b00fa0cd403685630c5a17a40828e4d1661126e0828b4316422c5c23c822f1cad0ca60e1810506522cd21f3c10516490ca6194850109360f9a24bc56500d90f9e2818507043e09c4082850116422c9458b8ddd045e1702194c21f0096041458f8b3916422c94040832900da159430f85cf045e041458b83e704aa3a940f98383162112260db8b2087cf140c20081050a02377459d8b39162e0fcc4fc43e3820a2ca21dac1051685087e0db821e84ef37ec02b421f82e206f470f81050992130458f8b29166a2d0c117847908aa28345984185820a2cd20bac105162e01fc59c4171964204160828175038a05c20bac277020905c60c2850107ce061410f810502e22ebc5dd817501e60ce422181c11d55061608281c5020a061413bc1bb0ce106160c2810502e2016413b848f01e509de0e48104830b04140e08185009a013c610418582e2016410f810504ee07040e4857101e601b42af863d0a960ed423c8185181109de08281c1039217ca10fc1bb020b09dc0828171043e2edc280810701262dec06f86711ce2152c31e856d0106033a082c277020a0f8c0df81c70a0205c424b850107ce05c45d98e2d178201e419c806d0ac618b42f485ab18bd0f8e13b850102e20f8c6198bbb180a01e40b6810701261c821f1c277020a14041f183e7820e007418343e382ea05c45e08bb3175e39b419c807918be0a045dc82d305fb2f2429c82f3801205ca0bac1710386317c00e82810a922ee45d98bbb175e2ec401582d300f2010c2a5863d0b163a4a082c56118da145c08281bf0be614040838093010609dc338816d009e05d4719806c82eb05c402c81bf0911041613b85610a52140408380930ce205b445d851704ee1584294816d099a130410c817100b20bf408283e7066a0bcc2bc41059d1a013c28081070126020c338816d00da157c2b1863d0c5a152c2b785e507c605d40828b9316de037c01f4175809e01b42b1862d0b1e157c31e8557031e05c402c88f7091626b46e5817505e2000c09d81f300ae2e440d08b4887c72e5c5ba83e317ed0bf617e8c788ac3145c13b8561037e19c42b9459384aa04ca2b9c5f30a02041c049808302da38cc0b880590ae6013c03684898ac618b42b784890b2611e475e8b8a8b273af45b8448989122ea22b9cc2117422e0402680df1c3115c661a8c1708f230fa2b0c2770a2e158428084cd098205b410c86711c6615c41f5839307f20e5c2e185f705ae3ac46468c0d009e397a2b8c51704ee39142b0ce3302e22f045de8baf009e05c45d980791cbd145e0e382770a2e14a40b686710a02041c04981c3010615845f98b9316de302402680df019e15c430f85650b4a01b22b0c49d0a0209dc28b852902da19c408380930386020c21e85611c9e01340a085931da218142b985a5174207cc06945a5899a130410c827702e20164283850305e61692390cb9f0e422dfa2b0cb710e422e5228bc1c70a2e05b413b86710a02041c04981c30ac222ee6048ba117021c860f980df1c1919c603b8079178d158613f8331009e14040838093010605b4036855f0ac2158c31e863f0c5a152c296856f0b1e0ed43388b931d7a2dba338c501020e024c041816d0282004c0138b670c4b07cc47d43b58a02041c049816d16e20ed45ca451782e22ef40e3827702e22ecc0b88baf03862ec40a08331009e01e476a43b581be39c213bc17100b214040de8277176e316c083801d076a11e41838c52876b09dc0db8c1a84ef06e40b8850104ee0ed424bc3071776007408343b584ee06f40b880590a5206dc63c8e2718420bf628081070126020c0b6817100b2013c19a847917e62dc45ca80df03e603342b8861f0aca01b403b8bc484ef06f40b8850105fa0c1c00e82770a922f045d78e6d06720b2c2f686050b2606dc0b88e4f17610bf628083b507d606f40b88059099a130428b816d043206dc1fc839707260bf42e184970bee0b5c7588479184517de35f86e1048e1b1a24bc5c302da05c402c8ba91852304c5ed81f3092d145e719817117822ebc5de85f3088609fc5d582cb175a17b409d86050b2605ca1dac4c1037a132422a81710a020ed4183801d04ee0a042a48bb917822efc73682d30672145c16286710bd218b42b1806d00de0bf47258b4a876b13040de84cb076a06dc2f9c1711c3d17965d48b8b07c6304a294c1711775) (ReplayFast.packedGroup 6 0x396e428884d88ba213272bc84b1ca311a44444e4d852a0a4c4214a8188b211942318a8094ef29ec22e8a769c8f0d7c1e14e4580ea0cbc13b4e4389aa0a0c720c4150041233626f88cd0a3138ee04c85348e031c0438a815b0e0538e6275844e986b13842028c3509e938d622181729c07380c28c413b8276372a719c26704552ede5c6859f176d08460388210819f02140674e31875e03e26d5c1cd04b536a66d482dd05be36c26d4cda905c236aa716c2df18b90ffe1ff85148a5b01340a0852c9c4f10cc711c4cf06f9387e1d48e1d86ba0df2653cca719560b3c6544ca1859e3282668c2d519a1384e5cf84a484d318dc27c426784d2099a706c1831b79382e26784c30711382626984c70711381e27a8e0703d5108e5f984229bf7190c28e4d539d5a05c26a8cd5105ae354a6f7c6311c0a15d2668c2d119a137a620684349bcb11d4239840d08713776202841c9ba338140f74d9385a63652690c4071a1b30d427c4b4f86ba2d3a684c4df0a3103460f980d09937121c03083269927090c7044c8f84fe0bd2646c5b10c61302660484f8990f056c2114c8589fe330263fc5b3077913fe16b82dd1b2513a6274821d09fd18d60ed863495cf09e45734c7d97e607a263cc0dd193531ce63980e101c63422639cd0d01be34822c8c59102ed31c6248851898db095c2ed864a96eb08f45ba4c6b9c0a07aa632c0851c31318e76f8dca98af10342294bc38aa217ac16b8bc298ab04ec0b94c538632314614082fe987f0d9c14384d49877046406446178116042c06e86168e772c9427c43c581e20bbc1e245d18ba216ba35ac6b50e761a1c05687a48e7702a405786e88d6b1ad439d80ab129130d6318860d083930ae1ae8c2989de1352612c5251bc9308e1498c21880e107260fc3650711307614884670839303e2068c0e9837142c1ff8326857f123420382bf08f5306611e848700c206c260bc29f05560082609ccb11ae20b4c6b944ff8a4613fa607c46b086530361a084a48197032c1de4c098c6238141de4c05815a0882600c4d9090a14525fec41f17e717a42da4bf183b602a40f54be9848e14fa5efc6311c0a3a3a5edc407083d2f562fa85c896230cc45884bd1881a13525e7c40708c6107a5e2c4e317892f266f786488a8f151c0fb4bc583ee13dc2a3c5470c752efe1b283c68ca7194c0664bbd806e019a5dcc86710aa0a4442241518a12140c0a7c14f02a213525dbc04d07c12ece033823d00c90be6198827f0596388417c4bad89ca146a321c6430c5d2eae23184231753374c27a4421880e10825d0c4a7173f150c31b4b9b86560b5c58682c8972f00e40624b959732014a5c9c0850116337a5c8c03d085e05a25c7c41309da13522b0c1d30ac22e32035c43909061214035413d827a06440c440d19c7603425c5c4ad0a312e061c58393056d2dfe0d280668baf37b42eb4b7b848e382a5bac06102452dc64018b6f88c61ff25b3c5230a29032604981008187032400a80c296c7123428d45f98bea2ce215fc41d0bf2186a15ac2b500320afa5afc54309552d6e01b831905020ada5abc35f06f92d56121823480930124026819a96a30d7c5a7c2ad06f92d2e2778388969313bc10a4b43855a10e259fc3e907852cee1ef83c29673123423f4b358c6213da598c4d90ae52cb605e837c965310442078020964f0d941e14b258b7a09620cdc1cd03352c860ee8236963f013c02683588bdb12bc27b4359880e1202179c5ed1ca60d641798e58963700540b14211826608440294b17806e0192589c03902d12c4613f82d9161f0b14586c18700852ba626c816895cf00ac16982c5030e0102572c3650781283604c810093ff121c19249fd83e603324fdc36507d20f0202bc075005e0c4402b49ad80c2047a4bdc029008522ee20b84d48e430a0c15b41af834a06ba133c2670a29039e01c809101ce02fa338c2650a290b0e13c82c2842315642c2420b8422082c26a46459cee04d210fc21f01f1190621484d48c7f0774118463d9d1e37cc118463583d238142ea82568c5b13f423a41a78352069c28a426384c608aa314c2630a29189e00f82b88c3f177470e461d87f20d5230bc0cf1d0e03e230ac0431c2a23ea308c279058906be18f8066835706bc28981aa82d7006c0b5460f87da0ea2305c31d00cd15de2cf8188850b01340c8813d0aed0a0e142828309a917fe039802d032e17fa2c8c5911bc2034a304c4fd08e5181627782188c073944162459d8116034a124c59d1d320922297c04f0a5d17fe0248e4284ef012413b45fd89c639ea2fdc04d171d166e024859a80af012402b4189809a062207cc04b01f103f602580fc80a7012402942f7809e0bda07dc04b01f50bd602782f480ab012402a418b809a062a17cc04f05f117e631a860e8b4319042d045dd8c7a3aba2edc5dd0bb5172e2ee85ca8b7317742dc45f78c1618222fac6270c3917ce31386148bd3189c30844b78c8a12da2e8c6450c2d0f762e883dc8bc317442fc435b8c3e0d6a2c4c61f0b1114b631f852c8a7718fc2f044b78c5212da1eec5ff07b90d6e2fd835a802714ec00945378a6e004a299c533002514b629680128ae301dc2b845e5807237a221ac4d908690f0e28083c2878b14041e243c78a020f1a1e0c501078110ce26c84328877136421d443789b210da21cc4d90871)))) (q (q (ReplayFast.packedGroup 6 0x3eee0ee81db12dd3ee65ef851c9e2b090c5d64d3386da0f0a59fc0ff06da2cfa31ac2410c6934c61c984728a33146478a4621891a18820f7c15b03dd108e21181e8993b34cc64e82d71a6130762038c1c9f6f060417784809f6b119449a4fb3880e11ea73dceab0c3608fc73d4a9d87960f5c54e4fb18796254a2d8c15b0b613ebe0ad8e6f9cde12cc7d34fad852a3eb275fc60d1d7d3eb61498a549f570f4c4a04e4189d61354209c4131c813ea6150837c8c87137c3214fa784d2107a47bc08111ed31f61e88862884331f42104fa5891a11f27d1c2ef177d3e861b384131ddd2bae57583d11599158604085609f3f134471c42698bd209a26e9cdd309f13e760a08bb6966b138c59a4f9b89e6374e6e98bda9f3321641e688709eef12347bb4ed183b63b427cbc15b0fd53e561e8894c9f2703c408e416b807205aa5c5cb8b08f93e46203847c9f1f056c7c6cc7d17b53e2e6fa85d78bae07aa7c4c11d023e3e1e01980c49b93372427b4f85839a20d241bc1cd106d3d3e1b384d48c3712347a743ad875a186a7c1c2ef05160c827c0c03702413dfe2468ece9efb07342534f7b855610da7bccac907ae2a9a7bbc48b15e13dd628582748be712bc6e144458c6e17cc2224f73881a10da302c0d50c093dc624684a49e13005c00f82b6951b3c2454683d307922a2a5e8c4d917a1296e52783d314b53dbe1e583d1134d3db6273851a80bb120c00c805d05623d727b5c1db09c607d25afc4f316be18da4ddc4df09c613844dd4f6186860d14495493b9ec224ea7b4c40b091611f27b3c34309493d9623489309ec712344664f6187a60f2449c4f5f87a60f244c94f5d860e0c927adc1cd04ad3d1e7a388e69eb30a240104ab787a62ada7abc28106013d5626f82209ea712346844f51891a11a44664e0188d213e225ac357096a3802636cc6d0a353d3e5d0851c9d8b124422e84a4875b118428e862f1b8a0eb42724e1389063b1255cce130a392a3655c83cd15193d360528b4e9c0338041be4f4b934e0f344ca4f499bbe058a7a3c3cd11a53d16246847b095a146a7a1c15b08c616c626f85b09e773cec1ea83d30f353d06231846914f1375626f84e3137916c628e8dd50c6212cc2d84dd19ba213e279fcf3f07a60f2454e4f3f95be0f345514f3d87aa0f243d84f3b95460f6c3dd4f3982b61f8279bc0a9024a16ca79ac4ed082a13524a7c94f15c20f3c3de494f87920f543d9493b92760f344a74f2f899e13147974ae395c61ce41e7894e95c70f241ea8736953f2b8c1e483d3153d26a64d783c913512b8e55383cd15c53cce7998a23079a28e2799c3c907a62882798c77307921dd2797c17b08a93cb601d82b88c37118430d8ef89e57291c794c3d50ef92ff6097868883df2ff40f74f2792b23c961ea873c954b076c737479d954a1e741e987bc954b0f6c1ea8aa49e4701f409d4edd848a370c76e862f07e237146fb4f219e3e288c1ed87749e3f0f4c1ea876e9e3b0f6c3894f1b9e362a9c1ed87be9e370f4c1ea879e9e333c6449d83db0e713c661e983d50e653c5e1af8abb807a00e41be4a8f95760f345474f1595820f3454a4f1393360f244ce4f119e220f241e787a29e232ae41ea87a08a83150427a4f0f975230826fccef91bf21392786c15b0fad3c2e1ec83cb07a21eb228cc3cb07ae2a7a272c49509ca146259ac1db0c562cd2784c3cb07ae0f4454b46b981561ae2783c4b9097a113a782c3d10e993c0e05486e697a313bc5e84f0182b632366468dc29dff119c611445b89c2116a77ec15b1df7076c0f44ef98816125423d47919df23bec3c883d30f453bee1ea83db15193be61eb83d107b21e5277bc03500c93bd60e581ac8b6709142d94ef3850e105a22dc45b09e932360ed8c8c9de31034777c4eb09a925ce27c86311c0a0ef40f581db12e53bb607a87889dd7374427b4e81804202fc7404ee988c611945424ee7855e2cb2772c5c71dc7137c2f64ee184722d9a76fc2411d2d3b761228e969db7379421d4ed9814a0ef276bc0f116413b5600e801901893b4e0ed81ec9da302b40f54ecf89ce091428d4ecd89d611526f9cdf30c7d3b26121851d1be218fa5dacbb507793b1e143828108653b161538c0e9d87124422e853e9cdf323427c45b38b6615d230dc4df1cde186a760c6191d7f188c2524c7189ca31c2568c49115a13af605780ad0d1537466e8863086d30da426a4eb9892a14fa75bc0d706d2028a75ac5d704b53ac600c816896cf135c5b34eaf964237cc7474ad389162b4a321c64309ed3ab6246846311993aae246853e9d4b16e40f54def9bde370a74bcb251b853a561588e9382c210e25d6c49117593a4605680af0d09334622a846e986b137c271891096f7139c5bd4c2b88b630d25e1c07b17852e6e03d8b9a95070cf45414bc185b233425ddc4db18552ec619c8e96975f09146fb459b80de166a32bc04b177601345d881bf175e070c5e084c90982195a743c30306020d7c740c28106f939fe22182fc9cfb012c0268b208caf110c22a86569cf7072c1384e71814a07ba737c4af09e939b600d801502d139ae0a2817e9cd313442294b9f89562e7c27c4e5f80f20bf22b1c1910ac539760a081769ca30f2c1ec83d70f252bee2328e50950f119422f846915f52a0e16b8da894ff29fc541848b150d29fe248848d14fd) (q (ReplayFast.packedGroup 6 0x6ac0c887d89c2b3854021509185ae0fe467a410182120402847c04d1cb142365a38b451d3e00fc6718023028a00ac010828319dd422e675820519b942260149084a10f128467a508580f6010a841c339059142060ff8cea9d530134754507f893e33e283ec08105ae39fa83dc3131ead41e61898ceea0ef394c16450758346182a368c86f04862082361c6bb0da21b6235dc6bb0d8526fe4ba89bea0e7370c4dc5071873208aa35cc6b90dd92cce5958ebd1665155e26c8556a0df00f415e4ebd806e136426d8ebca07f036c1154ebd850240fa5bbc4d704562dda35ec68f0d3602bc33b46bb8d761af235ccebd0d721cfa094c90f115a056c4d74127824e04a2836c243048a25ba835c3d107aa1c3a093d06b025e049c384506b9072049438941298d3e1a540948676a0d3027c0804fc3848a3f0a833c9a513ee090451b4f0d8fe23c3441d5065825e175a831c2d7059e334a777c35d1ddd37c66e18df11b7937662438dd88baf07742eb4da988ae0b646d4506189b212146124e699ca62e12263c4c71cd104360868134a0bf120c2194e23855a388c5a14ea598423c3c30984b11d4927be4f7876107a21d724f7c3d507b227ba82ec01d06d6416e08083c6a0b328b41ea87709753119c5d449f98f520f443de47a587aa0f443d249ed93da0f3c1e5875c93db1d7c1ec89ec86470c8c4fc83d50ebd0c8e1e783c90ec10afe193832305160bbc15f4f319e620f541e78a389d2712141598e92a0af01940d941df8822057c5a140a783be029c0f55009848640247e85055852a3082829cb3d20a232222cdcb990b35414616b8c7495cf01ec573504f80f601e461b40cd810a0332826c18705913ce679c887aa09712cc0f4504989b2135c237504789b2135c23a5045862e0d42821c1870089410671285dea07f0c6415e503d863a2c5a125c07b04952c962718b24a077118c52e50398f5202b439e503789b2135c442503583ba40ce0c182369deb09046de825703023bd27f7c1cb1fdd40c626d8dd8a05f02946044fc981920f1a4afc1c508a9189e00b8626923b121421a44fb9f920082131c4fb04c52286450891d0306257a816c079092d17fe12a85fe96270514589502b89b640a62808514a04f00d40334ba997523bfa812c24703c208c2811c483087539fe19c8e7ea04301bc0214885910a222422c888ea03f2224401815b0fd12216231845d11092c6e58d80bea03b0f34393501b8476047a099c0e1026540660818528a02f09fc19882c4a02b0094020501385de0f027dfc0151f7d08ce0f08232850b33a4671828519cd3efe00e82b89b97007c00e8fbe8017002c0088dca8c13182452486d9024e1dfa304c6090f7e049437a4609825e04a4345460185d21822143c4cf078e0a1c18043e587ca03e4715860091ef124422e8be884930cb447b4143845a050c1248b8c9fdf101c2f485f51fde107a808ce7904653b06760847a9793139c5e48df6970b0cc45c2500f810e03e217fc31700ca006417f5009a0121752806c0790085402e0ee8f548c73090444641318c76176c31c85f702620fdc040825aa01317144464e77815e15d2099c077026639dc020500781e23a226d6c2d31b59037606f80dd1959401626884c3042d400e0ee84b6a00338140ee84b5096d3fbe7c88155030206b2788c4851c4610e2785c0dd019d27fe03089fe9d7714942004e9b9e163c4274ac4871d292d0e2418b42978712147f746038886180c71a424b85ba3a6a007c0e117860b5c6f08ebb001e00041254eb59d6a0ef27ffc0af07790ade01d82b6964b2c9427a4ffd815208822ebc5d71fa13fee0ea81b498db090c6364ff981ae085a7e4cfc51f91131626284c7014531e620782a5086528ae63c8a2107ae28aa7fbc43b086a103c15b4ff59c561532226c44d09a93fce11d81228d77090c35d4a5b94b60f441eb8a509fe313b4229436386be0d8c0834fef8822057c21a40ff8246047c0498b96816703fc05981209fdb07940834a4d9f9e00824dfc9bf14993d3e2778f4e9fd70f4c3fa4b5583062d520ccc1830331325e1f48b2698f30f2c1e68a1e98e731cc6528c79192d17462e8847c8a630f9c298857c9fd307747ef4fe787ae1fd27f2c19104ad3f8e152836106f93f867f089f9079a27927f0c3c907a6278a7e0c1910c7d0da627583689ef33f047bc4fdb8a023f6a7efc2430465354e1f3816d1aa616627eec81f07ae2082464c8c707a223224b1c3d3143d102e48f896112c62294205818309011816109860504553f6e7e28c289a6703fc6994c2986ca30a27ecc183046114c60e08531032605c27ebc09901b12c6e00d8b1a96d72dac08f4fd5850200827e9c305081e0a0421c4d538382354a1dcc5c50c560ee411949bf942a09044df4fd1848609627e7c36d01fe3f3618083c68a8f137c2a38dfe9f9700a45cd4df3830637ca4c0c4ed1f8a13524bac9751301025e04b87f09f87090c4b34a3f804e0102404cfc3147e2022660c2d505c233027e4c4ef06d13f160f18fc48c1700dc3054fc783fa13527e2c1e500413f0e12282471035372626f8dc89c07137c70149cd8456126a4c0c9cd048e26027e0c3d107a62a52368c2410da13efe0f382829f7b00ec0624979938a091c4bc4975848a090c4ba40979d1e206a04ac095012e1352144c367051137ce74782431be5) (ReplayFast.packedGroup 6 0xc9a165c525047609ba163c1c901e50b061af84df06fa0a2c787428583b63ff213fc56f03d109ce2428438840f4094744818904e603e20f9c28b05de27fa0d5c18320490656744824701e22cec321419393f20f641ea8ac68317136c28a417989a2130c109416780fa396207ec6bb0d86091412386c481b3044c2ff4075847609c2002c32d00ea0c341dd80f90b02237428f855d05ea001402a409d813a36140ca8d64813b065c0c98d6081372a0453b4099806e3f52000c00119e1002e01582dd210900060008331066e33cc06c8cf68003027467a80990002339484b800b0316110404d8cfa81b3027467a8c9501b20b34169909120f20d3a06cc09d19ea02640008ce5192a425c73f8cfb0136070c2208ce71c9e165471785ef0a960b1c002900c813b02640008ce5192a41f467d809d009a0cac64a82d70132425c5d140018132071c67d90870132000416681c719f6425c64a849f19f20b9c6788cef0672028613c802b1cc100060e38cfb013241fc6788001014241ec67940a1837e339c0e38cfb08f200040e28ced0132425c0e580a1050a095467040a1828a2e42000cc9519de0b4c05081bf19ce02640e580011cd6424c6714001992a000467040a1838e33ec19c81bf0132425c64a843d02f20284679820719de00ac13c82d3161d028667d8ce70396325423c884f05a633bc5c88ce3035606443f3409999d2036404c8cf919e2059c04d8cfb01420bac1a881f306120ce464a81b719ce03f418a831b19e633bc23c82d305ee388416241f384fe09e4679820719dd05fe1a8855f06a90286050809919f2059c6788c9503e633cc1038cef05a633c404c8cf902ce07cc679820719de09e404d817f19f5081e173909a83e7325484e81f282ff0ce4301814102fd07ce027809902ce026c67d8cf10672075c0db818f19ce0f8423c81410aed05fe0db8ce682cf33c467a832b192a0b5c85180d9036e339c83b908e81fb2d1c5a2826719d503660dc8ce5087a33c4221849d19f502660508099088233c2069c0291c29026604c80a18372339204cc1bd19f6325404c8cf106720b6417e400d86560b3c308400181fa072c05081f119d2425c006908119da09546758205040e07ec66e908d0002194a050c0e12115027e07580d906fe0e147e3409b813606f46748cf919d6425c17584fd06aa11cc1fc843d19ee33c484c800a8137071c6724099992a425c67481bd037206dc67d8ce519ce10fc72785950bde33c416c8bb0801b0074678809b19be003419b833119ee33cc1df8306801b02640068ce48133325404c843d037233a484b81bf19ce013472c8e530136337c050809f19e22d1c5a282c909d60b640694099837233a484b809919ba06fc673804d02cd034e26a844719f100360068ce919e20b0467d84430132337404181b70376339c67681f302fe034a160c00d037a33a2006c00d1929062e221800a801b425c678800b088633ec006804d013b070c673400d81323374041800d1c31002e179800b0595026e04e809b19d102760c581bd19f5026e84b818b19f60274672809919ba33c4041801d0392070c6768ce703e608bc04d8c63070d062e04e8ce5013233746788443067211346749097058207cc0c58cec889b33c404e8ce50886026466e81b7212a339a160c44d19e1027604e909701fb06e4674409d81fa0b0400d809d070d0b066788339038e33ea07ec1c5087a33b41608cf9089203f2226c339070f026466e804b010638da07eccf119f60ce40258083003a06e46749097037e313c2b48ce71c5617bc11780fd07560c1c7248cf2858303c404c8457038e13147cf844f099e028a0c5c1bb038233a467390971d5105fe7078e5c82cf020c00d8e37013b07c40bf409b8af63a0c312409999e2113467d81c719ca15c40e18ce7028200540de8ce902e6110467c809919be0724676822f212e026c025809d0106006c5a38b450b22062c07e857f11ba167c24b85fb066e063c67b8167070e19020c5c44d19f6071c67281bd19d2070c6738571028205cc64a90970132337c02583ab03161534627833106560b046798cf5201a376c850418b8756113467d81bd039202640e18cdf19da339c1178015038e33942c88571028205cc2208cf9192a007400d8e630a7617ec0c5818f02ce0c1c20c842f19e633bc13f82f105a600ac14c4571889a33ec04c8cdf039233b40e18ce7045e06f467490970096020c00e858d1d0638ac6318e58889b15c42c6844d19d206e467281b719ce050471a8cf08ae3026466f844d19d206ec67681b719ce08bc0dc8ce50282020c00e8e631c56062c07e847917251136678857119ca425c64a8ceb0132337c04d809d00360814226817e8ae3425c1c18cf70676026466f804b0ae1318e07e833117270eac1838cf28ae339647298cf10886318a226cb45168e112c67d8339087a012c27584d5088e3acc67c444b88961132080c1e31e5e3cd2000c0e1010600045c981010ae101162ca8e2f0bde152c16280050089428e03d8c94a14300ac677509f859e0b0a84ec07719c1426e1898350a1330cdc678509780f2325274fc0791d3d16466738ce319d206ac0c887d482ef0f54383400d81c23382004c07b1d95001e0f980071cb238dc741800d02ed001e00380090b2142560dc81bb19ca33b40a081f30b3b05dc707859ca127))) (q (q (ReplayFast.packedGroup 6 0x8e411e87cf07220e3407d8ce90c120bbc1ea8a0714921bd453a81dd01523ff41de84ad0b6a16dc2dc8e050bea151431d85d515ea120407284f904b208bc16c8d3e81f7182417783650f7e1cfc3b5877f0f1e0f4c3cf87cd01f602941be8b4f05161f0c2338d2081f70ef475a80cb0b6a16dc25685f50bee11ec25083f6814703241cd8239047a03ec0518f2a82631da439e85fb0ea5028e09885070a2208f41cd8a0506ca0f0c1ef8bbf0756331c1c8879d17be028c4ac87bd0de602a43b640a384860bbc1ea873d0d121f2c0ee85fb1f1637e43a980a50f8e0abc59d8e811f8a028a098c39b047a064a07dc239047a03ec3bc813101f608e411e82f9092b0f543ab42f9826203ec1b280c9177e08e411e82f9014a0df4663828107aa3c7c157836507860f7c28886430e863f147ed84950146104a17cc13101f608e411e900b07aa1cc2098c0fb09be08e411e8775139224940ee8ffd0daa0e443bc40fb86ca03241e183df047208f407d813119ba192467e84af128e0e347b2851c826303ec11e860307aa1cba07dc36501920f0c1ef839b047208f41d582f907aa0f44308875d0ca21d9c6ff8e030262126424b839111ba19ec07d812f045634f217cc36501920f0c1ef8cdf06ca03241e183df047a280c4f7838d1ea22752064c23d01e2344c1ef80c917fa0be426f839b047208f433f83d507b20f6c39c8633139228b40ee83911ffa1b5239cc23919ba3b8c324463389be0d9431989ef13ca0e341be8b4f13aa0a2c52084671e1e280a33fc67f0e721d843ba8633992618cc7f4467f89be0d941e9875b0ede1de41c8838d06fa2d3c33f828b0eee119c787877a8eb70f443ad872f0e6a32141c886788eb70f4c26f83650c2227bc3ad8391071a0df45a7867f05161d8c2338f0f0ecd0be65fe85110a0e0d9411e8d1320d2135420183bf019208e478d82f90f7e0f443d5838d06fa2d3c3c7828b0f86119c68642f99e360d941d583d507b2256c5648391071a0df45a786090dea29d41458aed015230ac2338ea51a1e0be46884bfd847a0e6c5fe87cf8f9e0f5457b4bfd847a03c41cd823903260e445028f2b1e4e090c44690090b8e37b41de811517fa1ef26a7c7cf07b22b62502ca0507aa1da2697c3d31105348e43783d1110533c639e8cf10e7d344e1b2823d141a0e22520ca011482339c5764d0587221bca31cc3d51a0a138c27b86310b8a344c3b586390efd344e1ea8e891dba1d5a682c7410eaa339c3a14d01848208ca678c3d50e5e180c39847bb88c63ed2373c24304821d521cdc23d04720e3c1cd839513de1b9c67e83d90ef20f443df87bb1d2233c41de85b50b5e17d46e28e791fd203c45df82ef1e8933f61ec83d10e711b9e37387a38e6a0f544a346e78dce1c3c1ea8f028dcf1de437387ab0f46419434046e787aa1b9c3b68ac899e333c43bc4cfb9a2603746914cf987aa1cfa67bc3d50efd33d667a87ab07aa2b2267ac3d907a21efa679c86b07b21c6238bc3d90e2d33c612189ee99df1c0c676c3d90fed33ae39f8ce987aa256a3c6c3d9122d1de682c83d907a21dd23b6c1250bad19fe3c7876d0f1a19fc2de875884ef01cc13b44958efe1dec24a8778964f0d9411e8b27141a2d2a673cee51fd1339638a83d910cd2b0e3db83d91585190e27382470c8613dc1ef8631164e17148034ce38ed60f644fb4baf975e1d74056867a975f02bc05486c88bf709040f085fb175d125624a8e028cff19fc3b6812f0f0d33860858fd099bf090c3214cdd92362494649895a998f0e0c5068b26992b08cc1188ea71c1e393a647c2471bed321609785bc98c70b548314c2989b63bba5efc2fb20b92f56026902c97930cc46474bb985c242225d8c32b213d14c67148530974701bc80a4ba1804a40825c9c10b201d2e4626084c908a612725b5c2391ff52d1e2838b6a968b14046144b3b83c63cd2086c0391bf901c6038810c8ce300dc14083190571097e12f8670961f32146cc4b09817a02dc20945bd9fa216f46ff44ab83960cf42554b07883211ba581c40d18ae071c2274ac782f6054a543cba109e92a060528f9294ef10345a14a1d81fe06d24fccc2b0516116c31890010c5d27d624684911605212e583848b16111cee6a78d2f01c2331a192c48305f60a8c19246c5891a3afc610456f86f615ba295c04d0a551b0e01d837b1bd6031210bc37b1f79085610a81c5042d1aee6a28d2701c232c2329cd6b045e35ba323c3df1c8d19060f0862a87e337ec1f8873a8c4b056c3068e052096107a301c2431bfe190c31d83f10c05184612185ff0c85180e2ed8fd08bf72f24323864b1c0a17142ed85fb077917fe1ef83f1164e03c480445fb9fa2185c7ef459197be37fa2c6c0f1206916062328463151115de4fa83d1140915c605e837b1eb1003e195800e8abf02a4056877088470774211455d8aba157c42d456f80763b5415d455f97721574147884a8abb39345dc451f891a3e4227ec241048e2872262c11f00660472226c1831ed1111e23e8bd504610196019806481372a1c04d444188c614fa21fcb29086d0abe157837c87c310342358f7a870f04940548eb4870b08f408e437f89be21e218ac281060d0c361eb8a9a85fb007400c80be85ef0bd43d080a912890bd605580ad0e6d027604e8d0519fa0644680426d8a16144c13642f38696) (ReplayFast.packedGroup 6 0x13d428e84e3131d13f64c283cb130d0fc61f8897707e213f44e043f187e209047e1898e84b30964180476d829e06323b4c40509c227e23b2c12f1dbd1d861458baa8ebb1d141ea89888eb71d641ea89d48eaf1d5c1ed83d514a11d5e3c383d30f011cd639a87f28ea7041c80d44ab8956326a3a1c5750e8302945ba473d851612d459a47399b960ae239ac15b0fb11cc60f5893107a624aa397cdd310011b2e11e86ca8dd7275c53d8a1713161bac49946f59fae0472369c6d313b91bce1ec83d70f01049609280a918fd1bb612b818103963062375c24109c6077470385fd0a82029407881cd070a232a373c4871dc11b961e588468dab0f643c446d388c6275a365c48700c206ca364c5431fde129a363c9d10796274a35cca611f5a29ea35bc1cd0fb11ace1698d7e8d6309e414b468b88c63eba344c525047609d2342c0ad019504ce01481328d070b4c6ab468189163df233fc3e9183d19f61208fe51b790c8e0ed83228cf708f403084870369111620284448cf3122c252465180763e02327c64f19b236b46d8464f9506318c66b464389060ab4713448f891e0cfc252430b8616129231cc411028a10d2319cf390ff5185e7a08ee915fd03ee07d8afb10a118460e2816c8c130b3c1b645ff862200bc1678279001a410414c45fb9b820df21b6c27906d913ee7a784fa86db0ce472a436b8a0213541b6836b00410bce24382f28bef1fa40e6883e8baf0b1c0b6447d89ea18c430c8a87032211f22dec03502d116de1e98f1c8b6703b41bd80c2831305040c4455f97263fd401f43f987f20d322a2c0431742009c000447b85ae397a185c30b08f513766e18dc71d9d12be3f083d10fb912667cb8804892f0f6c1eb8782892b1f841e987da807f009c03b80e3007d12064fa884a8737152400e8c5e84b30bf474340c9847a028e05180c904b2253c06480a3047a0e6a11ac18104690e6e1c78e9a8647138c70342f79ce60ef212cc39b05ee09641de85b90c763804051823d09020c8c1ea838d07921e12240c0c9014608f474d838d0f0e0f3c5324461896231aa1f8cfc313bd0e6e11e80a301922b8a17bc0c9014608f457180c9014608e411e82f71e610dfe2358de88647028c064832285ef032417b839101460c8e11e8e9a85ef0964051823d05ee0c8c1bf8c8507921ed21c3c3d30f310dfe11e832305ee028c1e4868286470f5417bc0c9014608f417b86ef079e1a1217cc3cd0f290bde11e80c901521c4a17ac75901521b1a12cc0a3047a0324191413182621cfa112c3d90e9d064e38d83d910d904ae1e587b281f7118c72b40c9872e032207ac06f1d390326051823d072a0e2c06480fb01ea043c0c9812b0d060f2c34041938f660f2c3d4412b93da137c27b86311c0a0ef46738cdf075e0bda07ac0fb01920e541c580a3047a03d409586b307961ac2095c1250256064c1e58918832704941e785bd12a104ae4a585bd122d03d607a81250152175c4f640f5825603940578baf19ce03d4372412b87b21bac80586c881f70e2c05180fb07b20f3c56040fb8716028c11e80fb021f1cdc1e5873481f70e5411e838b01461eac1e587b30d061d7c1bf82f5019503261c58395014608f411c80fb01920e2c08740fb847208f409580c98ee60f2c3b840a3847a08e41cd80a30716032407d81930efe1df43ab87310cfa07742af8f5483270e2c087812b87b21b4c49189c5146a02a4805410f87b228da07dc3970145032605183970716325c07883ed047a0eac06480fb0256043c0c986b919ce2eba087c0ab0152043c4a6412b844a04ac5d780ad19ce1eaa07dc0c901460e5c11e8c97141a03c41f683ab01f6089412c812b8e7e1cbc327824319be16f46e4833b025601b212cc23d0146325c07883970192283407d83e904b21dac06584e3164e1d5212ccf5519ce076c3a084ef183d0896345867919ce19ea07dc38b192e03c407d819307b21bb467386c883270f6435840fb871603ec087813187b22532087c1250b7a1e3207dc12507160fa41b283d901f616f42d98b4b12d503ee4fd82ef13ee032c1c383bd095a16d42dc8ad70bea18ec23d849f09f1032611e839b01460e2c1cb8c97141a0fa411c83651a9e2d2c06440e581ca40e405580a9129503260618251044a25d468d80c901cb1bac34480af0d6d032668d8a0d1a5a037c65e40a3847208f41cd80a309d613bc06480fb0262039408783d50c061d043b2824507e211841c68758821f03940988239047a0e6c05184ef019203ec24a864307aa1d0a072c131047208f41cd80a309de032407d84eb01ca043c52189c911ee25f2072c131047208f41cd80a309de032407d84eb01c9043e3898fbb20da043c4b78f3707221b2a087c193077a175c2d7810f2021064e08a8111201104c611c823d0736028c27780c901f613ac26e813112b61efc5038a4915e226d47dd8241071a29d42308e07022a2c92098c239047a33dc11c823d07560e6c05184dd09de032407d813107aa1b9c3b5413199f233dc1ea876b0eaa077406586391d2e185c5e240fb8f9e03ec4ac87bd148e26cc79b8d0481f73c9479483ab07aa04c42ff876881930e6c11c823d019233d407d83d503260f443ae86110ee103ee1ea8cf081cb255c48d88f7121d032611e886507b21c4a051c23d014633d4051836501920f0c1ef8bbf0736)) (q (ReplayFast.packedGroup 6 0x24864908e130efd248623187a49233123457e4917830e405a3bac4cf0eea2ca243ec87d191a3c6248ace0d140d241e46c83d311e9237650383d313d5233e4cc83d71349229e453899507ae267245ac9b107a22682453c3d307a2264243ec87d07aa0f6c4ca479f914e1eac1eb879e914f0f641ed8a948f731ee44ce83d50e9116de2db885907aa1c3243ec74707a61d323d2c7a515851ef642e83db0e311dee3de906b10c916362c6877a8a8f0ab42a34869879a0f4c56e47718ee206b2426c4f103e91636234820d08ae13c40fa84eb1605062e243818a8197032c27b80a50c6204742e2858c909736a45e08ccf05b63352405ccc119860b646cc47af87b60f3c4c947978f5e0f343cb47cf879e2a623e5c0371fe51f1e40c8c8d10091efe3fb8c8d101d1ef61ec83d10e251eee1b28e408f730f6478247b5830637c23d1c4e303b630123ccc92507a624823c7c45706f602dc21f437589b210b41ba478b87ae0f3446d4787847a30023c1c2a320bd1de60df87828dcb00d401c81228d2f33f43d14669816e02f421f4643854a19a231cc2ad20bd151e22b84830c86408c05b854688ff13645a2841114990f160c19035078a11fa2c0c5251bad08363bc838b04190fc61ef901286d71174434420d841a1dec1c98778841b1de41c9878b092e1e3c1068513090612141f8902701fd08363bc878f09e2083411585250f16125c2068457086600f41b58f0902c618e411c84fb8a0230021b5c78b092e115c2068433007a13b426c82a31f8a18e42c0836a841b125c2068457041a417c3c3420d8f1e1a5c3c5849b092e103427684d908ae13ec76a828318ae0834639463988d21b94422458189da18e227dc03d1f8a115c24d89810b0205ec27d478f872e1de23c5c49708ae3dcc6f48505081a13643c583e1053e3f142a0c54109f51e2e3c5849687e311a41f8469788d21a5a3c6c78d10aa0f6c387478d87b20f5c386478b89061e1e2348785908a0f5c421478188ba1ffa3bcc7790ef60e343c046a388ba1a8a3c1c1b903591e063bc877f88ba1df643e83d110d11dee234884c8ef3125c22b84ed160518a627883a884bb09743144669881a0acc33446398c72315a3b0c7610a8f115c63c84d90866133c26484c30a8d14c6298816c8eeb02dc1be477381ae08621c3c3870f720f6c550438787aa0e1a1bac37509a91dc677b81b08edf3f145dd475b89a21d6a3b0c457087610d43aec2b316511d6e26182148b2337fc31d85db0c62171412185911f822da23a2ced914151bce0a781ac8dd70d7c7e446e187a21b561eb88588da7136c280835f09a914c624485308d7f0f4c4ad466989b637044c04647819206ca30bc1ad0b7a06c22fec3d710c116062678ff08a8f04341be449788c613c407d8393092e21ea2a0c17b1fe113f61e883a110cd125e27880fb07a20e34433444193120f444c2436786ce39021f8c6f3092e293a1c2c391044d0bd62468f66846708fc03a4221847a26b20fac1f510a1081e1238dc51cf237dc1ef823301e2391a0fac0fb040e088417a838507e2078422082471bf60f7c3b786310b8a08cc0788e471c0a07840fa83cf022207ac497444189c61e3c49b8e0707aa02a453a839f0dc10fc617a898f120e1d145da875d01520e7c35f438594fa262c49982470bfa37ec07886470ee10bd64b3891509c6076c703875b073e0bd2103c0fb044204241c2881d07e2202c42981f5848e0784271876f1bf618c431783df0b8a37142dd90251d1207dc0fa80f10116050410343f1847629f44c58933048e17f45408bb4870b088408483f10dd61dbc318862f0b8a37142dd844109fa138c0f08233046207dc0fa80f1011605041c28dfb07be081e7238dfb0466138c5b183af125e3d0c103438589c624dc7038faf014a0e1446744fd8ede18c42e2898f120e3d0c5da888d114e0294078838488831dbc31785bb1b8a0fc43348967122a277c4e0844109c639bc7b58bad164a15042498f2280eb149403a43c382aa1d82110c22113ba2634544824709ce29841e18a6b0efa172c3bc43c387962982110c6d30786088453189850f0640ec49682470bfa04445da422187861b4c3ba86d50ef613f43dd845d044113f61e18772880b149413a43c38da604241e18a6314ba261481d892d048e14742fe8e6f1e862ed45f48dfb0c620ebc0ab8087091a171410343c38da6185c40584fd08c60f0a110c24703c2137c27b82210a8e18c431780ad0b8a16ec64a8f6a8787160412384df0a3a37ec318862f07be17142dd8e89204a03c41e183570c82101420388011e021d667338f6a89fb185c23184fc8c2f1b4c2c0898b048e1d646e4848d0c2d1d664c58933048e2ed42fe86eb014a03c411d811c8b0329f44c78581126e138c0f08e071f5e02941eb88cf16ea295a369c9d713a2259c48a89df0da6139c0ed85b107b2381c45a83d70eb202945ba89ce8efb192c5b18a848ef33a2407883d1192e29ca3b9c7730ef2137c28e862f1b8a1df44c2824716c6297a3bec77b048e14743178dc509be2d8c1ec878a8ef70f643a2477994c61dd61ec878e8ee727441ec87588d8f123436444fd89fa1b1c3ba82470ee6298a3bac4e309e618c42e282330eea298c52c8777875e2dea3bac4e309e618bc6e2877307962d8c5344773879629b23b8ceed14cd16062c08a7c8edf) (ReplayFast.packedGroup 6 0x18c4702880117e21c62367c6cf0db20dac27184f30c76176c31885c51c0a0224400867d9df61f9c33e882a8d9f022440086d906d6138c27986311c0a13c411480890aea029411e86ce8db320f4044c36b011220644048eaa8cf320441e8880e811319e4044836b09c613cc318867707aa1a7c4cd868e8cf302241b586f506d6022433c838b0db11bd627184f30c6238144cc8cee8db3138c27986311c0a049c76f870717e2264a33cc08906d6138c27986311c0a1c2207ec40d18510226044867901f91a1e1748cb91b122b9c6c3467989ba1aa207ec08906d61b6407e8eaa811319e426e808906d6138c27986311c0a21bc76888048cf30dac33c89291d56091c489467981120dac27184f30c6238147688a3712f23aaa27ec7fb07a21fda120c83907a220d2044c38b04821d94271836b09e6022412084dd0c6217147028efb0aea05540528e230cf213c4114823d0dea31ca120c38b01120dac27184f30c6238143f888390aea3bec1e980a502aa388c4194089811213f412087b50d0d13f6120836b0112138c27986311c0a2454677408986d6138c279862f1b8a022445f84fc918f0bac23a48bf848202243dac36b09c613cc3188e0510ce3b443fe473d929a09f61eb894284830e2c120408984fa09041b584e309e618c42e28e0507161ed427184f30c6218643068c2117b617147028089123509f6120873d071609f239ec36b0482138c27986310c1a30841458bdb02aa101c30c88bf0812138c27986310c1a234c1ce88c6848313c41b5822904821cf23d7c38d08e91cf60938d4d08ea11bc17582e9087a32946a58d471a92002c0c3800c848313c411488ef133a21341d4824109e20dac23a83a90f5e0d343bf8d9d0e7a0d144c8499d91de0dac27184f30c621714702838d0dc21ed63da87af89c613cc31886191c0a1d0c3d787fc91df0dac477427d84fa28ba477c4e309e618c430688bf0c3220ec3d788ee933738141c589990cee39dc34d499997e23b44387499387aa1fea384c6950fe22fc438447b58f6a264c76887dd1c1a20824c9c7d11c1a1fba3dac6930f6a1a32495ce231686249e05e80b716511d963f7868f0eca1fea48dcfe70fed24561ad869b17e21c3a483c4e309e618c43068bdb184218642e28e0501133bf41ad808891df231c1c688d3906a0f5c41948c79066307441848bf90763c345ed44ab895619ea094c3d10251092612484a4913f2a441e98ac48d9f0dac27184f30c62171436746d7868a234a355c91511e919e64838e0d11b914de0488f868a67231c518844d13890ece1a2867887630f44511435b9b8618bc27181db128d09f61b584e309e618c470286d71da2249a120c36b09c613cc31d85db0c62171413e838b109a09043568e0d0d9909061b58241125622fa120c7b5048237d4477427d86d6138c27986310b8a1cf4355838b04fa227c706891a84fb0dac27184f30c76176c0978edf04b6073444d408980622c7c203857502ae2cd413e80890a6e14cc2cf835b07620ecc1ac8d011719264626e8aec931f0b4c662498795220f3455e49859216267c7d788aa8f5f3e6c2038f0f0f2b055414584088e8f1ebc3a383cd0e951e4e3ca8792801f01dc0074977803a3f3a3c1c40f0f050d861b08fa892eb06d40db81b28ae30ddc2b8428589c60a124b9c2e120a11abe03c8ea28d571aac70686ae88131b2c7db89fe851b0a34204841c8d9f04740788fd71a0231cc3674967868236fa39ec4f90c62381430684070e7a30824acc36b12e62002360c6c101521d3a4abc3cf12711bae00c805f00763d72180c3010dd5254601d82bc86f314743638636856f13541418379056d251e2038f0f06e212da3ddc5010f7524c657a83d115ad24be56783d115d90c5618a816c8e931d241ec83cb0e951d264cd83cf0e9124b64cf83d1135d24ae27184f30c6e150c3da8dbf068a280240ac1cd16d11f3e1218eaa8f7f3dbc78947678ece0f644f947518ea20f644d0471f91560f6438f458d9fe6024c80d44978a0a135404a8dcc88bb268448588ab206a25aa1b5c45d06d6083440a820d06d61efc2c68497073a384c40783d710191efe22e836b041a2054106836b1256125c2c68e13114d0dae2c6838d06d513f637b86d71efe1be21b5c36b08c616343e784fd0f7d1f3e2c683a50f7f0dac23184f110ce2dc43d186a089fb13f443d478187a221ea374c24716c51a1e37483d90d0d137624684dc86d724ac1b5477f9fd61fea1b5c58d0efe384c1b586e18dc221941e988548eff115c2c6836b0f021dfc154892c8e2f2b5c4fb8a371c1a23921b5c58d071a0daa351c7f5079a1fe21b5c58d074a16341b58e13081a1c5c271820d08ae13c411387cf09ee18ec2ed86a302aa24740eb87bf0fee1f747c2869b125e37bc0718cb88f7f0f5c34c87a30fe91a8e6468fe70f7d0dae2c686a3071a0daa351c7810f460e94351450d8a1614340d6492d9bde3234052815506fa133c21b47cf9c2608ec34487cf1bd20f845bf81232036024c06247cf81fe1b943d3c1a300cd1c5e38b87a7073a16323cbc79707b61f3a38bc92d06d6117438b492d8b1a24b4709878c925f1f746d58834925b118c672492b871a16323d3c58d071a1e9a490c0a516ad1e9e2c689210f211e561e487948f3724ac3d383d70f3524ae1ec83db1521248e38a83db10b5))))) (q (q (q (ReplayFast.packedGroup 6 0xbf617e830091570fbc252459b94ea0d0455340f58b3603d236bc4a51efa1b5a44fc8d914522ac43408ab48dff270c45b8b4d1ef914ce27c862f1b8a18dc2a186310c321bfc2994869901e21bc3ee8821035621aa21bc473086d218e292902886eb0dd45ab415389aa054c6e0418991f639940c442a385461b6242bcddf1175212e0f090328f4f00d43d347278e4e3e6241cc9a107ae265a031cb5100c51dd66a18d2501c232ba393c3c907a6215a1f8c3f1079e0f6443146e3839a1f5224fc49f03311ae66cd898f1b2d189e7438fbf20b50a3e14786b88507189c14184168db71b8c36d430d951e0f2c186472589223df2299c53314651bfe3648f7d1172237c78a88e4868f129419e83468df71bec1ec83cf11b50ec61d88a1e8df71c941e5872687cb0f44500408b81160f92341cca71aa20b74341401986f6006215dc6fb091a1bfa06ec77501ba326200cc01905751ea636483d11eee20e449846c98f521234568445988b21b223d4cad315ad0a3e425828f159904ae0958abf079e1ea2149d06712f2090c122896a851f0a3c1498aaa90970a441498a92868736ec1a1483d879e0f5454b483989222bba419c48b1231205e70b83eb0711202e705836689a7134c1c448099e761e7430d8f1a8f7311d43dc472d9b661cb466d47c9893a1f223b5c76b13051f2653f8d9e8e9b11d43a647bf80ea09ee1f381c904f51ee607d85788f4b356c16b8d588eeb33ec07180e11a150da61b4877505a60b746d243699b46332416b8da086cf0da41b380208d9f13ac36747959aaa334c0708d348e7729fc39d434394aa0d0c53940dd81ba328a36ec3db0e151b6e36d83430db91dd666582cf19991b8e1a283410dc51dae1a189888e871d0c6584737993a1cdc6508c9e8e9b0b6c0fa47439ae60b5c6bb46b3869a193a15dc03b0575030635987428033007400c80c08e8732dc65982cf19691ace35982dd05ae35f2359c6b31b01000601380250001193e425864e8e6f0b741698d368e5b0b5c6db42df8b56169416785a685b70b7c39682e105b632fa396ccc505ba365a391c80b0e4513fe58784ff1b26330a391ccc51b3a0b5c6cd471186820d144ca412b87b204aa384c48b0f9113fe27f82cf197d1b3e0e4895e85bf367466182df1b29199613a8663837609ba2fdc1cd0fb51396594876e89bb0acc05e8b5689570ab43ba406380c6388a249c86915360f2455041df87a60f341ed87ac80c70ab42418fe31eba00d42fd81df00c5117638483db12ad110622083db2039110639183cf11a1043e08783d9079e25121f8c71107961c3a1a3c60d0c3230847c18fb2867f0d7c3678281078d0be61e782f8854f2e3c2098980843f19ec0db86ca82b33be41f884e482533fa467083bc81631374058881681131374058808902b226f41f681090cca25fc06d836b0a3a18dc31d85430bb6087c4588f7d1b7e36ac2498128843f02c410f8b75014a256210fc15901621374044899707ae0e7c4d0415989ba02c40448391116904a603f861e816302241cb80b0817322ac1e888ac81671d341e789a6816304a439b84dd06d613e43188e05017202c405983d10e8502ce4858e8f12d502c626e8737025202e43dc836b011202cc3df83ab021213e431885c51c0a036c05883d1102102c6455890b12d611740ac83bd010e02c2059c7bf0f72036c11e8061064a087c0b0815f0166008210fc7b9021213e431d85db0c6e150c33d84ab03960a9c5cf8441067e0d1c1a2897d0cc6187c12d40b986d6137427c86311c0a022415680b9016a055410f890f0e9a37441e780a516ae269a10fc3d507921cb43a580bb9242374205ace23168602d405d8b2881730ab405c8e2316ae055410f83c90e87243c747896e843f2434747896c82531d0c26e808906d60e444968985080e04a47d340b1843e02c23a1c73709ba02241b5839109f218c430c860d0f7224b42038fa70f2a308239bc4dd01120e4445347179ebe3d2a33eca9d130d137626e87171002138c1b584f50c62381431d85db0b8a19f441e46ab913e0f5c355471789ba20040ed871709c602241b58e0707221c64057886a8e2f1374271836b09ea18c470287170e86200238bc089072e137438b808907221aac548471781120e4426e83d307ae2b12355c3d115451a5e71182ad03be05842fd44dd89ba0e5c04444dd81120e4426e880909c60dac27a862f1b8a18c42e286971efe0f44355469789c60dac27a862f1b8a18c42e28f7f0e2d137634b808909ba0e4424380c909c620241b584f50c76176c3178dc50c6217143d28f7f07b21cfc39b876a8f4b138c27a862f1b8a3dfc437469790121374044869707221e941cb80c90a02300427885268f4b138c1b584f50c6238143a1862f1b8a1e947bf894c8f4b3dfc7d846978f4a20241b58089072e1a5a3d2c4dd01120dac27184f50c6238143a1883307220e5c41c47378e6e2a9234bc3910d2e241c3d2483992920f444aa483389ea18c430c860d0ec92026044839701120e4412042f385160bca3b2c4071e1e1e545ed44dd81120e5c04483910eca13747bc476581120e443b283d107ae288a3b2c96314591cde0aa8ef48e6713c423947098e660f3439b46f5891a303236cc4831bca408a2b5c2471d55087e10f856a8d9f0d7c7e640898112205c04486a50d9e02241b584e309e6) (q (ReplayFast.packedGroup 6 0x1b82036c06d071a080c370415981ae0852036c20300da016c2788527050e016c101836b02b23f842028f3304862a7a0acc36b00da080c044805b056e25dc26e8b2906be140427c862f1b8a18dc2a186310c3238145dd806903b2078c5ab80a50ae207ac1778799081605641374287890a08f42398286856f13c4101805b06d601b429382b7047a13ec54642b78a6613e431b87a907ae296c2a186d707610aa64008c091425056615481590dea28643e789d8855320045da89cb13b6259c460420387160e4c036805b06d613c410184851db6121411e8deb072e3ef41548122840714cc1eb83cb040628ac28c8a9d0f9e278a101c3d709f218bc6e286370a8618c430c8365113e1bfc15b81591e2a289a036c78d071a080c02d836b067e13c427c862f1b8a18dc2a187571e423cec78d8809070e0ecc638848f03a20eb4337806c867f080c1b584f90c6e150c3ab8f1b0dea3cea186c83d0f250ade46a89e7127e1644512426f913a1c9449f4101853e13647e28497182d016e02d838d0201082e267892706f9040602d83930dc1027e226889480d30acc15284e480b7016c0ea84f100d20adc02d8089013e04045de8067017a3872080c23b2036048c05b8106813f137408082a51db62dfc080835f054a25dc26e8b29051210dc2768edb0a1614040db823b09b2027c80d83bf04de082c1c4410189ba3f1423f409f92ee1374594835f0a021364133901b067e10dc276818d1302027c08083bf051103be10d80ee85eb314c24442b780b60adc20681b9037a3b3215bc05b03960dac15b86ab0c363de215bc05b09e201a423983510476149475d828707d202745bf8015020e1312135c8d3100101a602d81cb06d613c4404838b00b6072c1b5879b0c361e7a02dc08900b61034180823b00d212140a981ac832b070403a415389da06fc0e1845480d3016c20684f100d2054c76d86cf04d9054e044805b04120652034c3010112016c0ca84f109b2082476d85050a1601a411d84ed081a136413881f903fe054a104c2b3054a13b420684d91f8a1b4c6288d530c8601a40c6415382a62f441b184c4832b0c0411d84f104123b6c2858275060213c4044805b04123b6c17a85050476103426c868900ea06540fc8bd11b9e3e245a281068413016c1808089081a1364186823b04d609d42818bbd047613b409182b70412072422a430d86021364044805b09da0c346f5823b0d1201d40ca8f8903f23ef42a48123006e1c8213ec2fd16ad080e1c5878c831b078c563410189a60d9a034c18d0386040202dc08909e201a413e823b040612140d681b500b623441528fc5037e11cc48e84c311de07043b944059e7e2a7c75c8492840709f4278808900d2080c11d8473080a0acc19f8435165225dc79f893b153e3f842cd84df01950cfe28282a5056610ac3b7420384761494344807503f2080c0ff81c108e60a1c19f8405886e133c334837c867f141426c82b30856054a13ec27d0b6d0a1e26c84350992145213ec38b00d103567e9816c80d313c40448287067e01a42398629047603547ba827c867f01a4044830d89e20bd610d83a8855311cc76d80371fed0a1e034879084fb1d6c21a4069811201a434480750406080433f8075047e1464761830c813b16343a9406989e209f41548287086e130c26c8505090a133c3b6847300d20dac04e8440850f13c413e843709860a1c506867e855309f4399843a84fb022426c8deb0f1a08ec3448075032a3e240fc82031f7a15243e58720832b086c20240ef81aa03ba0a8c52504761992044c301032a022413e84f102a222a438b836b02a213c41808195011208ec13e88a9090a0bd446882a9067e20e427c80f10c6217145908181035a072c5cf87110ed522a624284d907223094453c227093509f61b58151060209f417a8089047620e427c86311c0a17141de80a5023a03c445383d3132e40d445448a7936240d4456483992d20f4c4b742f592120f4c487427d871606560a88195114d09ce4588e7b116506560a88301011208ec292836b119e39ec41c415184fa1c9c0ca830112ee022413e88ef04e6237c74982a500420aa448e835f06d608f427d848509e211cc11e815107a62174430856b103d065613e872711be09f41b584e309ea18c4702819516ae02942ba877e832b138c27a86370a8618c42e2835f067e03c40ca88f11056237440f82f5104923c67448b21112a060c3f548df84fa1b8240ac865079621c2300c3d3103d0bc63f887d10fde2054402427d8602138c1b584d909e618bc2dd827d090a237c0448fd3184a13240b68273123a08fc0e48c5b05e23dac24d81850b32165c1308601009e0cd41f3843d1e45237e46f827d871609f2434c8011cf6201213ec36b09c613cc180808904761494318827d0b8a38142ba80a5023a03c47ee8e890bfa21a213ec80111a639ec13e41958fde065440248d184e6249c788459b91a23d1a0a8c4e309d605440d681cb0b362a9c4f2856b1545166e5cf8a870b360d042468a7091a30f4c1e488d091df1214594805b16d5237e1808501090a1364612808891b723841e888f0917f0aa445b42f1890a200411d836b09b214942c088631fa622fc0b684f5047e18bc0c28dc505e22d8c4a148d39cf6253245fce7b12a50c06180878c91770f6c38248b788d63dca180c38b0b6d) (ReplayFast.packedGroup 6 0x31f20f9c6c503e63b0217bc80102b61f9a124c2490d190aa60f28ff884eb30fc18242738a16144c13a426f817a19441be426b95ee0f4456c41df83be0c32134cab715ed09260ad868e842723d41e888e484233e544ad4209891a20020f5c1c1037e084a0e7c48d068d065670285c50809044604780b081ff15bc091409f9122027c417408f88c601642788419081603fc26d808f090e06541ce8110832b102c02c808f09f218c43068b75014a06541458c211c0a20041de882a832b016407f840b011e326c0a8c38d06a904463dc8580811f13c404780ff00b20e7c1138150811f03fc04784f9051618c43068c21100218941c388c1049222c2047c05901fe082470e8b09014a0e3420c884d021213e431886370b8a18642a186cf032a044419f82a903d6138c19184070756229448f8345091e060c320884b173e0d6404781cf0a5d065631884df04220652104c26b051609a4104426b81fe0e3420c884d09e211b41aa864e84230164205823b091a09ca104cddd184209bc1d688fe83d7044419f83230792254a0cac8010c4a0bdc460410d803e043207fc059081606540308487047613c420c80ff16ea01840c78253021207aa07fc0ff12e907ae0f5847505d20bac64d41eb81b603b46a68d07042200946624195832a09ac0f5823f1d560cfc1e8820883d7065402c826b081608ec20c84f904e612340f542738c621834610828b0c6e150c30c8fb3094a129c177833d03960c84285827084130824472426b90020ec41c3419580b2102c13581d5032a3062135c0590a4a08ec129826b09f218c470285c50c4a0ecc747840504e6091c7cb426b80b2149411d84f1083230d4400826b0cca2ea41ad8226876723041d988c4881702240aa8e6f0815007e00f8eb0881702240aa872e880b0ef4540888c8493147431785bb0c62171426f824704921da43ac863e867f0cfc4ad41a7834e03fa1f0c5c31c760472088c11112210ec640085b111b50d6e1d2884c80b3016405841318716043a02cc46300b20d6c09884e3080904c61ad813100b20ec41f084071e1e0a2c27a86311c0a12d431581db080b26d41ea875487c30d6c02c8cea86b70e2c098c05910de0ec409883e106b60f6440743e180b21c721d8c05919e620043e689bd03b637547fe83910df904c602c8130870f3ebc48241119f5e22ca02cc51d00b20e1c11c86370602121c36340598e3201641ea887e80b3200438c838704720c04243851d0c62381429283d9079e0ec42ba811100b2062c43543b18ea240ac4d54387870e094c28e862f1b8a18c426f83d9079e0eb41d884071e1e0a2c1d986e90e3e400444c43b38a3a18c43068bdb080e18dc2a186191136123430d8fa502ae158425243b1918223b4458820711c10eb628e86310c1a16c4400840717b60e2626f848d08f90e1e28e86310c1a10643808bdb10023ebc39440b381660f541e4874a86ff18c431d8e050b8a176c094406580ca25d2124c4f51e1e101c124436592aa1bc43db8bf1135d0cfe7d788f4831b10540c642f987920be219dc0b70ae10bf605e878e85830cac23d426f9842377458241a583b60774403408986d602240d28d2f10c106961c581a4849318c4317828b2001069619d808984de02240c7825300b6069417e82c107a60922160c51d0c62381419f8859104a0ef41e6887f014a0b0443842fd8a3a18bc6e286370a8621ec1e98aa9042b12344558f52834b0bf428e86310b8a381413780890472016c2788525042a069473d882a834b149411c83bd014a3fcc08e80f1111a08fc03a81a520620e743dc42158a4a022411c818f04a608541b283d704910d9673d886a842b1494044823900b608541eb8152867f1b5443242fd8b6e02240c7825300b60cfc3c682fd0f2e0d94124436797b627a217ec35f073a0bf4313827c8493147431b854310ba195430d8ead091a09221b2c51d0c6e150c318861909be1ef41b1c407056e3c3a19fc39f0f1909be13789430d7e09bc4a183d707162532137c05b09e22dc413788010fea1474318860d1842186420386370617150c15bc48d061509be02d8b6f0112016c49e833f0472149473d8800842b39ec55441539cf62b2a044c08902a60854137820d1f5e1faa137c21512861afc10a808902a60e2c39e820d1f5e0ada10ac1530112083410a826f0b621f6c1c5820d0b620f4c3f0426f8efe0e2c10ac08900b60834137415380b6054c02d838b04290cfe1e9895481130dac044420388c61f8a044c08900b6054c10181ea867717f4437408b8676022a15bc8d907ae2392044c05b071609bc43787eb1116218440c8805052a0224143cbf3190d09be10a826f0b62246a137c7db07ae1f7210ac85b07ae219a104cfaf1299080e24a85b10efd07ae3f5888b1f5e20120a9c87b07a6216a044c7eb11163bf4402406d847640a202dc06d081a016c2428089019213b40a981ad037a05f422a4101847a13ea02dc101041201b408088bf06d613e43188e0500b602240f584f10456075c101420987161c9a101c40d06ba13b4369820903b20e2c1be834d014a13fc39841eb8722040603681eb06fe0f8445b80890a2611ac276840d1fe205ec080878c83d7016c27881eb0456080c1a884ff0f09080e1b5805b040608540f58628842b3d5c4fd42038a3228ac33e861b039a1e2c2fd41eb872e))) (q (q (ReplayFast.packedGroup 6 0x349a046cb89170e1452035c40700c20afc19e81f2800b07143bd80b900d6042469182410486073412b85d50bb2174c2d085c50c32150c6e2819d030612345aa8f4503d6066c5c584a9011a0012035c6e100d605d4065820d017213f47d7819880d7032c04f840d0ef60c3426c823b0172063c03588e90dca3f6a035c30d013e1034709848309b2032c0ba8439054601aa065c17506d60c3405c8181019603cc10d83c5033d032e05c817509c613d431885c5038a06ac0654181842205d41b5818112622fa445a4211833a12340cf81c5019705d4108877b047602e427180ca813f05d404f81c50efa23dc691409f8cf205d410680b9031e07143be84e109ea18c431b862f0c32150c6e2809f089a0fbc43f421d830607aa0bac17509f9086e48783d1121505d60ba83210ef60c3428084d90476148c2b986e082eb05d40cc41eb891a08c422385cb095a08ba0ccc78110cd05d63bd823b061a14040ba8b67064105d619080b902b607140ee819d030605d411f863c82eb02e40c1830d02b606640e5826d02ea3abc2da80f10bea3e8c1ac41c5904a0f44410419983ba02e40ad827f0331067643583d110fd06064f983d1140505d605c815b043a3a3c77e80f392d60f444b740b9861a1dec05c86e1095e0c940c080f3097212f40ea8c1902ea06fc0ce8cd10f522214648419d897a3b32079c77b01e602e428086e1095e018424381c5033a134426181eb03aa30620cec77b017212bc370848700c203cc28081c5033a0c940c084ef03aa30640df8ecd19a21ea41d641c58436099c22040f381721dec37084af064a0604079892f011e09aa079c181017203cc047845909ce0cfc2bb8247038a03c474485cb045f192c5b141c58ef61b8425780b9047626b2079c0b90ef61b84257832503022bac496836b09be13cc31885c501e60f944f840f3847603cc7444181895e1b8405c8427061902e605c86e0829704840c08ed68173052c1908235029602e411b81c504ee0714120877b0cf6072c1174235829622040a580b9046a27245168237038a24945228d2106e6302211ac825029608d405c427782aa133a11ac77b038a08d413b895a846b08f428e82430c6218ec2e285db135a08d412b42378ef60c940e28aeb046e28041498954846b072c078823518310a4e3bd82778e82302211bc3d10ef60c9457581c516ea27c40528c09129108be5cf821387ea19620e2c36b064106ce1de85af1cf2077411e86cb030208dc079c0f1135902e60a581b301e623241098243038a02e4249848d11b507160f880b08367238c1e888f2829712bc3bd830d0dc2087c1928e6d003e052c010823d0dc9052e3bd86e1064a087c00f81b309ae005c0a58fdb0cf106ce3bd86e1043e1dec192823d003e39b40d986e5004106ce3bd81b302aa20940a38c190396090431a87fa83670f44410824107a207c4149877b088a1fda0cfc9a507a226d20cec1bd02eb070c60c40f391720f4445e406b85623f6a017c70f0fee02a434d402d89920c94242802d0f062474219802f0b7e0c741f385ab094615e2017c501060e14c2016c309031e01ac016819d085e06840e185a70b4a0f9c2be83b5067200bc13b402d80d6141c26684c90982132c1848485031e0b142cc80f3036a15f4244802d0626070c2d58e45076903ce2808c53063a067c0b685ab07ce1284163406b89923a542838501064a121407981b300d60bd42b240f38a0e13242608325090a03cc0d881bd076a169c0dc901902e206ec2d1845507c6110c1178a0e81e70c940c7833501e60714194901902e20f8c2d581750b4e168c117832b1f390ca60e383b4838b16fc28b40f3885e16fc0818657039203cc0e28329186630e45e38c2f17ee110c03f860886530ca407943358b7e392c0b6817107ce165c0c281c900fa0ed40e28479066a11ec2d143258876018411e8b75135a024c0af8325020d10ee11e8061087511165ba80a5077a16bc7028e790baa1bb431f43ad910a367a17bc0770c3d0b1626c84390a0a13520d3c2f718461cd2022ce6d0dca01141d68168808b069c0b2401189c2111422d40038672110c0228e350022000c82182c485ab13742a482d905aa32aa2a4cd5705c232a229fc6e502c507860ee81e10fd90a8e27882a300b514ce0aa8f4d1ba114be5a1863902aa115c7dc424583b609147c5452b82aa022228cc1830ba20ef227dc20d0b6113961b5861a88ff11fc41d41298bb616e42e5812882c324dc74789de82bf05840af80208003000402044dd8f4a32b2269c04f06623962167c31105330b3c2ad85e31ca609e40068299087a2c1a267ce6f0e5d11664d183d113650ff62458458835314945984035806a2ecc81381a907f9131633b83d90d35125e1569022892b35cc19b8d788927083429f447f839a1f8a23ec68d039a1a5223dc1410a55110611e8a1c887712144ba415989de3f140ac8020886f12140b082b31db510d6242841102be10e2213c5010dcd0aa627782a8882b079475b43ef9d8a0fbc63840b5816a016a205c35f08150f1628e86310c3217147b1848d07be0f12205c50109b63c5c7a443b38eba082a1d8c42704150eb67458f88815f1f0c057895c813f027c3f5438789222c02057c0af159d0d6e0eb80fb08ea35921a3c88107aa1c6a19fcad507a22bca190c88107a221b2186c8150792) (ReplayFast.packedGroup 6 0xc940c0418390a204d41b5861b109d0606007841910a6214407d81f50a3a18c431b85430fe613ec3ec8487039e213a0bace8f2006055420180f881df083428e400f830603bc0078a7a81df29f426f8181131608340c18a5d02ea285c49989d7176a1a1405280ef0dbd060e1c58a6f14fa06044c5838f14f6137c10684f50c5e371431b8543042a29e20c0c18314de07c4426818083070fb400281f1109a0e3c53d4175830605d44eb418383ea03a41ca81f482eb29e40ba8a7d091a01240c0c39514f505d6537893314fa275c0ee824307aa1e241e98a53088a232c10e8a7882cf091c10e414b841a13e209ac6b7106104be1d180048237122c4814115967a044e63a82d318cd01be0378b950a89042e07280590d6903e65a1805a81ef0e3c00740e9871e0012067c0391635032e26c8ef081731fb43e9815b1025028624c888a812303a4048409f84921a8204cd01f1acd01ae246848700d501c631c82ad041501562468ab8806700cc0498119017d014611e806102961b2a024c243092501060eb816500820144024804b00e23ebc02a81cd0fe101c602580490082014473787d08097012402080511e1a012c0e680710c6613e43188393071618340d387dc80e30fb4786804b039a0124028803f08ea0f443ee8391045609240978d4c809701040288b9f1e1a075c02582130c65012e1c9839708ea08ac6c6404988fe010402881d709f218ec2ed80711e1a096c024846f1b1a08ac11180ed01d6036c0f8804a809311fc020805109f218ec2ed80711e1a096c0eb843d009208ac6c6847505d20bac1668d871b12362c65c80310bfe09e4006832b1a06179c343853b01c6038414d8d171a520dbc29b404988fe01440eb80491b1a01f61cc84748093036c23f804100a213e431d85db00e23c3412d81d7044607c4024847501da03ac025cd191a5632ec29c80771c7e161c5cf811507ea04d2024c2cd01b613e431d85db04b618dc2a186310b422e7c25383f5065e01f4024807f009501f603f865f0097012c2b4407188fe05940eb80559ac641c41ad405186d60102025c61f0bc20f6c1a440418bee059480f81d706b6358c11583a503ae05942fb901f1ac608ac1ad83a1000900fe1c68004806b144c285866304e500961c683930009003e1ca80048003351400780351aee0fcc03f80011aea0ccc02780251a2a028430f81090216350401a8d7700fe00046ba800f0666013c0128d15014228346328d26806b00d46b98c13000235d40258e6909a500d60128d15006a349c7858de10aa200fc658403580a2350401a83ab11f100d66b980011aea01046588077059a00d40078333009e028417b8c4f07da14f45e483090699014665880251a2a00046ba800f0776157a020ccb1000235d40128d150142009c03b80410a9638940cc4035804a34540848113207a33fa007c00f0e8635e401a861c801f003c6bc404b80ee32c2007cd73000235d4012800f1a2900d66b980011aea009468a82cd001f0e0c5c2804b1a4d0006007800119fd003e01a8317001d012e6f18f0a806b012c007cd77001e35c405080510a9600d2028c00f1ae238945d88d7280030144658806f1962003c6b880251a2a02846b98c130002152c7128e1105861254067809e801f003c02a8cfe801f0c6401b828101422e040078b5b072241140c0400f9ae600dc18c8b17177a0a040128d1501420b3417282e9071a32c46bb82bd004e01ec5e180410132152c712800f0172349c1c18d3280ab01546bb83130097012c6a24055996201c46b9800f1a4e0e0c6bc8d45004a345408983f300a9003e0078d4480e30cf43a1404b9962012c6b980251a2a01dc038854b0aa238942c4807d0212044c67f82ff207a0efc6b88c13030501f61a980a107da04d2038c077004a345401380a100820b341a8404b804a34540508d41010e042c658802700ee012c2c385850a9e38ac02080f900fa304a025ccb100ee009468a80271a82042c050813507da0d3c16680410a9e009468a857b01ee012c6b681b70376194a025c0711af635cc025833902cd01c605081bd039235b40388d6e80fb0eac6ed407180fa164a012c0cb004a0e5c0ba4035849632c2012c0251ae23514065810907da0284658802b00ee04d42c3854f18260102012c02519fe351408d80330212032c0388cb107da02845fc8bfb00ee04d42c385890a9e00d46af8e9f1ada06bc1ff40358c160c745fc8bfb20ea068401a8d6d1ad612545ea40719a8a042406583ed014235dc03f81350b0e153c65887431d410096065819b1ae200946a08093072e085a02ac06f014219145d140259a8a32c4012806f033635c4065810907da028403885870b0a153c71f855917460154166830901421b0c0748ea71a4d066e0cd806f1961066e065828b02120fb40508cb11a8a04d42c3854f18262e8a0c1c4950585032e065800483031b6c6bb40cb830635dc0cd81831aee0dec6b880cb06de0284658802b0302092a0cdc37b061e35c20c1c183071a0d320cccb851ae503d60cb80f483070c241b7837b1ae232c46a28c1300ee00ac0508041030335cc2a6853b0d6105d61c580c2817335cc5c28c531ae902860508d448123024410b40a1996202e424a8d7301c6345435d809100ee036c10b8d7118260282079cb9900ad032e16e8cb081730e0c35d409f8706)) (q (ReplayFast.packedGroup 6 0x74282848717760df40f58403051608ac07d8d9d068613e4318860d0e461074007401d871e00941c58e1f01920194003803b071e0d7426d8069036a00dc0608503171e0ae433d801c8183273428a4069819200ec26d80690ce2030424485148183019401d803700be001c1c5835d09b6140c5c782b9063a01840934069836e191a032c03b071e11c4012838b0076001c27780c906ba136c03284871c3a0d840348bbb0316105c0a7814d0c8e06b4365831d024e099c132817880d300ec1c7809b0af10196012803b071e001c277835d09b6026c2bc8bbb05060df2012c025090e141401d800706ba136c0328b8f1e5a0e2c1a6805f0c9e04d2032c03b004a0e3c243846d026a0e2c2b786b2804b001c0328bbb004a032426d851500d2401427780070192039a034c0c90ef1019601d838f0f7100961bd802501ae03240328cc70dd602fa012c05f0716035c01d838f000e0d7426d80bd070601a401280c1054e27fc04d834d0c9e127453f822e8183126c29a816c804b00ec00384ef09b6030403084bb04ea0b7c2cc85a5004a15e2060c0c911f2047a034c0bd01ae00ec00384ef06ba136c28086d30f760f047238ef31876053c323405f80760e3c23a403b80760e341c880c1090a017c06b806901a1017e0648485000e00ec1c880c100be13bc60080e78ef2098c10c40d1871e3b6a060c00700762eec216835d01a203041be40d1885a082a060c05f071a0e3c115800700762eec216838b08520d74065848509de032426d80e71c66097410c849d037e05fc3b8864f14fe396c0d5405f871a001c01d8bbb0822103c1c7843702b100ee24d8391007605b4244827a807700ec1c6802d0a0212141c7830508e63b1a01dc38b005a140421e8303093607c40b6820103fe163c2d1803b1c3614a40e0859d028205c201dc49b02da06142e783e70402163c027850103e2162c0428e751c6e0ccc1f585c0800f0e3c068803b09a2121421c838d086611cc21e839108ae055402f838b03b20d741be80a5000e03041a1810303da16d42a18f7115660f4c57941039f561fea060c4f90c6238140f687fb10023d8402a4007869a076413484f90c6218dc702854302c207b427f86830ff6200434781fd03f607e4096848f0e6e0304003836881a30e3c1c6805f00760e2c0f284cd09de0d7426d839106fa0434068808902f9034602f80d106ba00ec1be81e509b61334277810d072204241c5810303fa08ac704825307f211d407d83430c9e356c6b48cd9026634e2068c39100760e2c13e81de80bf0e4401d81e503c6134402f8e1d004202fc144822105f63fb201dc1e503c6133401d8fd5004201a4150829d071608c41c7801f01120d3423a8103068603ec0fe81fb03f233646da8da71b62356c69c8d8300ee013c19880e101a108c61c7803b03c6079401084cd00d20e2c14e8391054205f61158103869a11d4391817d020500ee064805f007600dc091830080bf03241ae848700be0abc01c897482fb05f4263418188ea0b6a081c09b08da1f2206ec08906860d3466c8d1f0336038c6ad401d871e0e441c5822b0936007418040258836003a00ec0c90a4e062a00dc3eb03ca035c27782190372009400e8415037e040c0f28bbb071e035c277801b0816060415680fb01b908be3968134830302243ce401b802a032400d82ad030210ac82b401b80363efc243861684370f5438a401d8b66006c00e801502b1085e155829f1f8a1364235840d0a81084e1678056842305142de41f3850e3bf20f5c31b0699075e1de8824838b0d7c5ab8671078d037606e819a824f04d409382d4835f2f3c40041ab87520dbc6d781ab1b6e0c246d982791762179c29d8cdb00560a5a0d5cdaf07520dbc0cd834d19b636cc01583090d62177c71282c3066e36e41c18d3b01c235720cfc2471ed902ae1f68004805f00bc05580ad0e05066e354819b071e06720cdc6a50d1e1a6c1eb869903361a84262819d09ae0014290869303ba0f2c34e85011bb2027c0f485af1cf216d42f4868d17b637cc0d584570d2a13a4348419d83361a8435386a909be37fc318860d0c32067434d84c507ae1a64352836b099e1d9404f419d8d4e1aa46ff86370a8618c4306868f03361a841c6813508ce39bc04f86a5183a1a6424381ce8337066c1c5869b033a0f5c34c419d8d4a0674353819b0d5238f42728dc9098a072c11f832500ea11f20cec395033700141c786a7000a1a7c0ce815503360f4c34c419b8d4e0014347819f0c6238140cd41a782aa0294711805a833f13dc27c84e3041a1a420cec05b092e29dc1c68472833739c4156838d1c3d066623184a483071efc34441818a020dd209ac18101d204d20c0c395026b060442186dd0fe606640aa81811086213c428836b030639bc1eb83cd001e211442380bb12ee214c15284e502be04d20ccc1811086213c428836b030602c402d800f10a6101c26f80ef1e1e18c431b86190615060e3f98851030202240aa881d06d63ee442941818302060c0cc8239064a00b438581a907aa21220ccc8510fb20dac3f988511f5e003c0cc8849000a0f2415688470db2055405d419983061fcc4288faf001e214c26c8483103a14943f98bb51f7202940aa8e23108a0f641e5870b00da211a0c1c85106d61fcc42888530a3a20c40c1870b06fe20720c1c8530306) (ReplayFast.packedGroup 6 0x2340018ba501d602d4041854d201902d603b84d90a22143c0a281bf010b185c0b2408380ee30f403c8c7509b2144426b84db182239fc64881c3184e185429681f101063f5c7c4810a80a701dc61e807909b2136c58980ed016a030c6088b97031e042480680830a9a14b42ac8c2700a606845b0400380ee30f403c80df147e152c708800303e20332001cc75026e000c7358c108007037c03b8c3d00f228fc2a58e11010a000c4fe8c910392316209bc4bd09723c1c0e38452822b0bac064411381920bac59e40c9826a411c06440e181c2310c007c03d00ee136428884db0a1e059400f8ae9057a0c7400740e189b2135c07088c71895038626b84d901f6136c0ac834b06d62224436829510bd02e605c811281a300ac0148be48193045405cc0b91c5a2cba05cc2d105b22caa048c5110a12143c59e8bd701c6038404680911749027e229888480fb28542468a1080ef01dc0b080b880ef05e412980b9087a05ac224807d013e05f403b8bcd17b2411c16682e905d62f2c5e9807b01cd01de06d84d709b601dc07180e116ca2e745d380c30672042406480d11ca6160c1648137059a183a0bec0b9087a136426b8b1516822cbc23a82cd05d20bac5958b3700fe039a04fc16b09b2135c23a809f041e05e410280b902d631142248c4d188207c4129843d059a420c2f58e99049a0e0c624407d82d6136426b807d033505ae05c84bd037a38e204fc09f09b2135c1cb839906aa05aa04fc17d013e05e20bec1d502f105ee1cb800482f306ec0bc84d70446310405889be82f312e425f84d7037606e4302416b826a411c07d905282c312f425c81bd08a902e626c84d708de135c26c88850172135c24e84811921056626d8004817306dc26d836b093a324436481cb09b2309c05c815910022be45828f4309be2d7c47f833d07ae0f6455787c50d960f0c64d415989b220cc26d86c906d604440a586310c1a41540b0815906d611dc088814b0c62183420f815518420a2c30c840912021a2c450416189ca2ac20acc3d90e1102e624584d9070e04441b588011f5e07c461381b90312304204fc4d709b2059426d822717c6407c05c809f011e1ed20a8c1cd18d9053e7b087fa829b2a940d383228283090c20240c1805a1494080878700ea1e9c060407380e6065c0e9409982ca026209dc1a3011104ce4b88bf10ec504b63ff8e8f1051049e2468abc823f0ffc27f404d815a0132016c02d20c104660e6861b1001043610b8c0e820720b4413803b0fa903be11d8581023a3a2c29f404d809a187a073c04d06d9037602688ea8013013400440d7809a3b2a06ac04d0275004e026801281a301342ee40c9809a3962060c485005a035205ec8370fbd017602d805d095603e205ac16b172d026e0308ff280d3127c28c405f814a0142019cc1b07f600cc723404f898213242bc8b9106d6114424083b4809b017c027804d09c6137c333404d80be013427b406582aa02d2027c05f0296013631880650c3201340278b390cb9019631885c5100239f4335405f80be0e5432d405f81d2013c02686750cc219cc3368e7d0bf2172201dc03b031e04441068499099d00ee088820d09f603bc31b862f0a8637143fd8215100100de2788040804b075c3fd401d871a0e2c1a6401b8036032400e811c8043188424684ad1d8100761bd838d072200741c7800709b60094128802102fe121401b402586f60e2c1c68391071e001c0128021090e12141a6803783ea089c0c04021803a006c1bd838b01920e341ae826f016e0e3c00384db006e0d340108413185200ec0f38267086a1d32010c38d07160dec00d8037069a03241c8835d04de02dc1c7800708e6008459481f5044e0b6a010c00706f60e3c1c6802103ea0e341c5837b006e0d341c784730c9d008600e80b7071e0d74064801b04de0e3400384db086a10cc01081e71f4211ca01dc00701920d7426d84eb1852079c0a486f2806f0d5464d402586f60e2c1c68391014a0e3c0038229016226fc6c78cbd004a0b4c6c840258336286c5448a73131a091449a401d8722001c1ae838b0a02130440b401b871e006c08c80b7017a0e34003835d09b6007401284eb0826126c61481e70292053c10f8647090a07d439c803b0301009601d801d0722001c7eb838d004a00da01dc38b02a100961c6802508e6007416d4037893a1cec0cd402586f6006a00ec391000e089a00dc391000e3f5c1c78391000e089c639819a801f3a140da4007871a136c1ae84ef000e00ec007801b071e007404d84710af1007600f88568037006c26d84ef001e0d746ef803b157605a200dc00f071e00ec00d8501099213bc24d801d03fe0c5200ec47508a5006e26484ef06ba0df424d8b130c5a114a007c391071a0d74012837d001e017c0328025071600ec1c7800706ba136c00e801b01121ee45dd844b01f60d0c01b834d040a367201bce0b07f2347c66c8d391b6e037c15d401b80ca00740bd805f001e03240038025071600ec1c7835d09b6121c15783610042035c034803703fe19c4030816d0036202a034c487000e032426d849b1692062c12f81c10a190076032805f001e00ec1c78007004a0e2c277835d09b60074157806909360aa47214069890e13bc3dc825d0ee6390a01bc1b50f72099a00ec0fb01b9003e02f803b071e001c012838b06ba)))) (q (q (ReplayFast.packedGroup 6 0xfc200fc00d02621fea00bc02d0601003e004800707e1003600480f70016083443c83ed007e04d41a280551e79002e095838b129d002607b8877001a002c004800f08ba1d1c008c36b0299003e34b802d014a0dac571832301650026002802d0011003643c84df001a003c087874903b617b432489ed02ce067c09383d90f61003e37d800d80160e2c1b5800d029a2b8a006c74b07aa269a005c05910e500267288a8b07b61e82001c45f08d2223a000c00f000601dc26c84d7002210f40058001164630545fa904f1c9e38bc2a58009059a2bec23a8c3c801301dc26c84db12f6010c0238be10046009c06d8e6d018a2dca000c4d70016004421e800f000601dc26c85110a1e00240b28e6d031e185c00b81390052413c0008c0b02e63a0c71785a90a96074c129802b059a2bec23a8c88800301dc827850f0a2213640b28617002e063c736843d09b600c40008253001a010c023802701b603145b682c116f900362a985ad03a50006018813509ae143c03b851109b2059430b8139002e06c400f8e6d087a00ac2a58e2f02e6000481f800c8063136426b82cd08ea25ca015c4db0086011c01380db018a2dda014c00b0a1e01dc28884d90012059430b81390362135c008843d001e000c59b8b1d094605cc59e859508ea17bc166804a801b0b3421e802917fe092c2a58e25001a300a014c4d909b63af48378c03180e01842e680c70bde2db42aa8a3e801700a46f38003028e2ba401e8039004613640b2818f0022003c26b802b00162cdc5858b2b0946015c1888b3d05322cba005c50f064e136426d800b16ba31845c1855d059a045c037400b887a002c5ff82c118b9002e21e800b0a9615347128559001a015c5ac402b80ee30dc5918b53185a03cc005402980ee00245f08b230052000c61b8011087a2e6c618400989ae003c008843d000601dc26c85110a1e00ac0188b37163a128c62a8b3d0b2a11d400485ef059a06d4025cb2f202e003459940318022135c007802b087a000c03b84d90a22143c82780311816128c608847500120b340da8c0312f6152c71285cd001a301c75e8bfe8063004426b802b005210f426c8c551c5e152c8068afb00f500ae21e800f00062c645ee804b17d50026008843d09b2135c23a82cd0062003c001807700122c8c5f0802b17e9002622b843d0942002458c8bdd00970b045f340098102136426b901f0142233419680d5163a00a40044031801e000c03b8b3718162fac015d04f01a63152008c00309ae1364442846f191201dc61e84a1093a3242007c00300ee136428884d70a1e05bc007846f110a06fc61e8c89005600c45f681ad203e1f943f184a1002100c603b84d90a22143c0a28084805713640c7816500ee30f45f68191184d003e025800f000601e4007807b0056012c0018073006101ee00184d909ae0b3423a905280e713640b2843d00e611246448c751f962fb2039c4d709b201041298165087a01cc2508bef00522e6c63b407398de2fac014900d0a96154c71285ad202e01cc63d8ebd16b900c626b84d900560594025800f087a000c03d844908ea00c4166808d18dd01ee82982ed026900c6018843d09b212f425c84d7089e11d416684a118ee027c634402b8096003c001802b00f32cf42248b4109422cda015c04b001e000c0158c6f18ea11242508c768057012c007843d000601dc288850f005611246449053026a0bb403c81b517da3af4014900d00f63202015c04b087a000c26c84bd0972135c2278475059a020c046809118d200ac04fc00d0bde155480640918942012a046c077209e322c0738c60810701dc288850f00f206d475e808317d631ec01489172019020e2508bef190600a4806807b830e1732025c0770006003c61e8c31186e012c5f08077164600a40018c3718620b5c09a807b087a0ba46168b0d0019012e03b84d909ae01e42ab821102ca30b40118b53031e084a007c077001e2c8c0018c3705c204d422b843d18620bb4170807700f22f845dc832b2099003e22b843d0006003c2518c6f05b204d4176804b00f300f42ab404b80ee413c26c851109ae143c5f58029162231ec75e8b5d036a065c101901e801f000c2518b368007003c0e3800308ae136425e84b909ae113c442400f8006115c26c84bd0972135c04f4003800601dc007804b059a0b94175803118ce2cf461e8c75201a152c71282c306720724648404b826a000c26c84d7009611d45f680b900ee30f426c84db056a0c74048830901ea2d82025c4d909ae11d459e400f801e2cf41759046801f003c03b84bd0972020c02582cd05d6114c61e807912f6154c2d6808d17ad012e0419047189601dc61e8c5909b2144428484d704e22f5c025822b04aa063c06d86ae8107000c26c84d7118e2fb2007d049167a000c5f68c59001e00c40418bd6811b01dc61e8c590ac606fc613408380ee30f403c8c750172010c06b8553067216b464885630386309a018c0d1165600c458c400f89b2135c00782e708d9003e0018bed18b231d459e802900ee30f426c85110a12136c2878bd7001e0cc46408ebd05020c4c5b0895101b20232007cb3d00ee30f403c809101b9000e007800280a70e9400240038006115c25e84b900a602d42294053a06e000e06482cd01c201dc28885090a1e044c08a8c3d18ce31d4015827900a6) (q (ReplayFast.packedGroup 6 0x1024051400d801a023c0a5862f1b8a18c430c860d041a07c4129803b010a101c5ed849909be1234756851f16c63ecc1ef814305de12dc1ab83b70105021601d87e681070f04004403b80760034047820d029618c4312860d035e0034047820d029618c43128209093100ee01d800d011e052c10686310c4a201201dc00d011e052c3178dc50c6e150c68483df03320cf40068ebb007502067f48c9301e20f7c1d78e47001101ee30d8ead1ee2147c0e8832d176d01d60848243176a3b244468c9316d2021c718857f0b3e1f3c09e404586be2d5c1b082af05163f1403d841c807b0e3400f4033806641841cb852502020274060849b04c2060a019c39300360e5401e8397047614940228089056a066c07d8475051e1e546cb83e103aa01d200cc38d073e0064019407b88061b4a02cc48700b100be01786bc80bf3a3c1de815500bd01e630c860d080e0adc6104001800203ba022c001008901b6000806c80ef0004431407380021602037c0010ed901a60008b4480c7000404a405d8002390a02cc0011849015e0008dde80ab000428a405180021352025c1031006222444987e9008f101c1de85b50ada07740ad80691f1d010e00083ff023e10bc39140378d7204d2018c391019d00ae1c580310056008c0aa887c80630e440158023003e13c409a82ad06d6018c2f28377044e126c06584730d7100b6000816308e60524720402b872200ac1b580b1005a200440284f90c6e150c30d8f711d56072c119814e805b00ac09a801f00460dac0aa84f11ba202941c5834d1c3a10bc11387228057000400f84830046055427880b100560e7c453858080570ab4105854700561fec4128aa50a5e26d2015c2ad09f218dc31783c90a86371400480bb100208543e34023803e016c011802b01f20ec424b402b803e008c0028001016208ec02d84830b02218c26584c10992133400482c5168e0f2c629816d0bae0724364861108a9008e00f805b004629dc39984968047008c01583d90e0900ae0118cf306d60f6438e856b0e0d008e679880f10de138c2f6848d0c92067c410401f816200b40188037008e023c00f89b90df21e8c567401f811e012c3188e05005608ec00f86ad06d61bdc01186cc803f023c02586311c0a00ac00f800907960014047823b0a4a0dac0a9401f811e012c3188e050056042431785bb1b8a17141d5800507da010c4cf81db003e27c2021c4df015a010a015c6b5005615d411240478716023c02389a9011e011c004804b0c620f242e28aed104a1ddc7444047811e00b402586311c0a011c1de8def12e1011e047804b008e18c2025cdff20e5011e0168031011e029401b838b1c0a1714023823b06d613e431b862f0a86012c47e8a0b160240d407881c50241012e6e2836b011e012c41282151411012e1b5808f040e22bc1e289b6808f012c023862f1bfd011e02386c1040e012a023c1330335010e1b5808f1bde381c77588af136e12cc1c44037872205ea018c037011e00c401681350086012c6ff80470c6238141b2404b93721f0c14286f8808f023c6ff86370a860f5423483451ee21f0201bc031006e010e1c88031000900de278801b075100c6018836b006e00f4292823900860294091813b00ea08fc6fd83df06a21002021c03106d600dc28e86311c0a00f4016808f176a25c42958ed2807b00042928239090e026c6ec80610442218c3758e8b02d225d201bc03106d600b404781351372138c27a86311c0a00dc5568745013500de04789b909c60dac27a863104720d045af81cb00ea08fc0ca8a0a806300b4047836b006226e43e181db09c6381c05480af073e1be2018c001005a00c411c8301090e218c1e7800880630dac047874f0f82076c28e86310c5e371418080010b8a137c11c848710c61d8c0048be9191e091c8128477077100b604787fc805725242ba899e8007000c09a402788be04d2004c0f7005a002443b8027005602c2004c87310ee21e426f8027006202c40a586370a8618c430c836b001200dc1b18938806f00c4400400990ee21e426f8027006200b4058814b0c621864306836b00121d94400403190ea009c43b88790062271c1b5861b03a221cc016887706d621e401380b1029618bc6e286370a863dc47a9832d031e18c430c8e6f02ae2edc28f403190ee21e426f8027001200b411e80b1029618dc2a186310c321714702836b1d1e0ef40a08155014a28ec51e805106c62882016c027017a21dc43c84e510e900ae43b814b0c623814004832500b605543fc8e8f1045009e43b8027011e21e401587df09f61fe2015c877004e21e400488750053023c0a586310c1a08345ed806b0a55009e439882310ee21e41b580090476009c2928e7b10e9009e43b887906d600240138fb902aa01740024027900221dc43c836b0a3a18bc6e286370a86085443840238a3a18c42e28bb5150240d200fc4e7048e323c744851b011607da007c7410365002600483f0801b106401b400987160022005c36b205e388a004c0091e6200341ea800b001a0f543af860310f100363fd8009104a28e43d68879001a269c121837f024a052c377812f15c1003643c81290c963dfc56f400b81d21eca004c00901ee002c0a588790c6218bc26f8e05001a003c00f80230f5a239c27d83db15b62a5c00282ad096a05d441240238716) (ReplayFast.packedGroup 6 0x2c4d9404980162bda022c00b1185010e0058964807b002c416402f8016217a015c00b114500a600587e8804b002c4014023801620fa00fc00b10d900660058892802f34cc0044013871a11cc31c401195ca0022006cb1b06f9002e00583ed000a0044006888b002e003400888270026002c2788dff0c62381474783bd02aa029400c820d0722001c1ae84ef033a1f8c642883b01120d847738fc507920024369888708060e2200cc0110079005e0058011001a086a008c0130016006400f80110056052c3188e0502ee3a3c0aa8016803f0e34008401980160fb4002838d0032016c0aa8013001600ac0a586311c0a3a3c3004019802613c4241838d055a151c03885331bc9004e00584f10022004c00c801f064a120c1c682ad00e200ac76d847309da0f242058008803f3fac00540198e060f540054013801a1ff2008c0ab0017004c0058011029618c47028019003e1fec3898025104a02a474780650335007e1c58019801600440a586311c0a006400f8ced0022052c3188e050016007c1de83d91041007e02987028033002c0028397005d004e0058011001a1ff443d8715104e052c3188e05001a3ffc1c58866801700440a586310b8a381400684f100161ff4009883b008208f44458141104d004e006800b003e0044106823b0a4a222c73d88868017007c008814b0c623814106800b0476149400c80130012140403681a9011205542188e8f01763f72009c525047608341e580131cf60e2c4374013871621aa005c00b064a016c0aa80230016007c192805b002213c40098485167e0fa4572815f1a623b1a009c32500b6121411e850109e204341cb81350456010a005c011029618c4702820d0016016c0aa8013081a008c03481d903d21fc440281190fa1004e005805b02aa00440a586311c0a04b40098096804700440a586311c0a00241e686a31d1e207a005c011029618ec2ed82f10022052c3188e0500160554747882b103620bc37184e4801700440a58029021218ec2ed86370a8618c4702820d004621044178dbf1b563df47ad83bd00160cbc03f804d0da1008e00f84df0046206c00588350d0a0e5c34a40238022052c31d85db0c5e371431885c51c0a083401181cd09ca20aa014c14b0c76176c3178dc50c621714702820d0fae1fac3ea802380ea3a3a00fc00d10f600443fd814b0c6238144128e8f02aa001400bc00b00b5004605880170022007c3fd87e11022209444181a5048e17cc2e38fd910fd007e11d84f10a4a19941138019034a0e94011401986d621a2008c017008a00443f688050fa21fbc0f081671001004600c81a5004600441c6801e804704d4011846902aa07a455285b90ace206200fce13074a26ec1b5802f1c0d006600684f10051005e05884f10032011400b801f009201641d2838d0186089c0178b78803302c400680330031012600689228053007c01487fc8023012445d80110f1901263fa870d101a00441ec8854808b003400cc7fb003221ea014c813073a0e9443387a30339006640880110009004e0a5862f1b8a18dc2a1820d00263c542488f7d0fa9004e0a586370a8608343f586811129003604181110032052c318860d002608340148045009210741b8800d083e0f5c31786370a8618640c789eb09be12dc09f89e900f6270a024c3d70026101c4f4404580320f5c0098089002608340a586310c1a00a40aa836680530064009802907ae2174106814b0c62137c3178dc50c32251c5b1822d0a3d00a6009801900520f5c55a4029802608340a586310c1a00647028c2120aa0dcc1de89428033004c0068019152a2784548848d00920c040148834807700cc002401980263f740a586311c0a171400c800d000a00cc41a803b047a0504437403b829618c431b8543041a253403c880080330c04009c111001a001c00980450222052c318800d041a183401d81351dfe18dc2a18487039e27da009c0450222052c3188619080e003400c820d1cde05543068c210516102401d81351dfe055c0ae828d010a14041d585c51c0a0c241de80a516ae001402c883500260ef405380871fd21eaa009c00507da004c1ee837f10dd011600c8111029618c42e28e05001a017c6798111029618c4702801901160ef4052800d041a18342e2805f010a14043178dc50ed2011427687c5160a0f540408aef00b2292a045c00d0222052c3188e050b8a006402f80070ecd017e02f882a810b0064088814b0c62381404285c5001a017c04183f0810b003408880070222052c318800907961864306820d001a27cc4fb84df0eca27b2041c00d000e0442029c3bd0e0d00ee1c680530222052c3188619041a003401d80190b8a381402f860d0106137c3b2882a81070064088814b0c621714702800d0076017c0cd838d0c32183410689f7015a11843b28a12807700ec1c68111029618c47028019077a338c088814b0c62381400c83bd0222052c31b85430c6208340068487039e1d9a01dc38d005d006601d8111029618c430681af02aa1864400800d080e0834610828b0812121c00c87fb06f233e200cc03b0222052c318860d035e055430c8801001a101c1068c210516102431b84870c1a150c20c81cf07fa1cfc4b083d9079e13b44a68009008a0064815403b822208340a586310c1a2004610828b035e055430c800d080e))) (q (q (ReplayFast.packedGroup 5 0x2dc0388227093600b2001c38f00120e3401080b706f6004c3b083b30a0a00340014013871e0e341c58079069a0d7401080b7002a002401c80131b3a311c0164021801200c400ac38f072200241c6800706ba006c2f282270936032c0408473004e0dec01b400980120e3c1c6838b12560d3403c837b0056004e1c7800707090036003835d09d603f4031808880130e3c03d4007871e0e4400a800707160ab402d83d3005d001e009838b006600541ae800709060df405f809304b20be40044007802a0d740038033002600341c68eda80270e2c003801506ba0df401984ef0042058c32680570026013a010c38b000e0e3400a801906ba0df405b84ef1db61b6417e8505069a01e4017806f087e10942398051031a0cec177802b03fa38241ef83d300420122019c01506ba0acc596807a8057365466180771b3100561c7801507160294003804a802f01fc0b280fb08ea1dd200ac38f0716001c00584ef06ba0e341c8837d0116066c14580150056014c0358033008a108c01a85f10c0e188c04183d3094a04140368ee706c23f140288403083a184c1e485b9077a038c1fb83df002e021402e8080806b1834610801880670f540324015804a002c1c6808b02b61894311800b071a022c1ae837d0516108c1c5882500d601f42524011844e021a000c00100220e9c03d4011871600041ca80748003029401a80330a4a08ec08e8ff30802182c1c98395208a0004039831f00ce00540084001806614143dc80011db500d6052823b023a01541ca80330476149402f8035072e093c113405f9d1a0e6c2eb8171030a11e400c4055872a149411d8271014a04740dc82cb072e0e0c113838100be08640f28068802301a40084035806a0152046c02701f61034040408385c604d203bc2d3026901ae1a2813480d30eac0834009878e002202fc3e90011010e1b78076807f01ec0358135007e01ec00c80430122002c1c5805f07ae0234034406b8032010c048800b08ca020c035806881230244034809507ae017a04ac38b0ff602441e9806881230c9403d407780f600141e5823b00ed023e0a8824309620872009c07b000a016c1d883c907a6002401783251686004c275840a80ef01dc004408d96e201aa041c4650682010c14886c5003101ee041838b00f5022e2328134809b07cc026408980ae079a036c06902b601b2005c00b1111012e005804a80fb002c03e408780160262042c00b0235020e00581928103002c447407f8016407a03dc00b068d01e6005834280eb002c072406d8016235a034c00b12810196005872a80bf002c4a5405b8016220202cc00b112d014e00588f2809b) (ReplayFast.packedGroup 3 0xd74006828b06fa029400981ee802f01ac029401580d61fea008c39f08ea0042006c06b0019004e203801880130e3c03d80130012000c1c68391002a005c18e823b01fd005e001838f0722066c00d838d000e387470b8016802b0e3c001801b0081004e00e800987220e3c003822700123672006c7fb009a014a004c38f0f5e000e1c8838f000e089c1c780030722066c1c6838b169e01e41a68d1d1986038c6a54003871e0e441c6800700060ab4004800d044e00da006c00300120ab41c6905f071e0232004c391001200342f2838f071a001c1ae82270936032c239400d80060e3c1c8800900720e34003835d0036)) (q (ReplayFast.packedGroup 2 0x2400f8029007a001c02180470906002a000c00900020012004c07b000e00f400c8009007e0c9403081dd001600140068155001d00367c6842105e6022a004c019007a008c02c8029091a023a003c01f07ae00ba001c38f00060e3407d838f000e006c03d4007871e0e3400480070006004400b80150016) (ReplayFast.packedGroup 0 0xf70006009403d800100760022000c0010032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24589 : (runProg 6 (evenMask 217) (s24589,get4 s24589 0) p24589).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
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
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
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
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h15 h20 h28 h30 h46 h56 h64 h68 h80 h84 h87 h90 h93 h99 h107 h108 h117 h120 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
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
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s24589 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1373,(R Z5566 u93 93),Z1373,Z1373⟩,⟨(R (R Z2504 u80 80) u110 110),Z6420,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3752⟩,⟨⟨(R u7 Z344 7),(R (R Z5176 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u65 Z1692 65),Z5700,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6666,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4741⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R Z5306 u127 127),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R Z5859 u117 117) u127 127),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6980,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4904 u20 20) u84 84)⟩,⟨⟨Z1023,Z5441,Z1023,Z1023⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6148,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3449,(R Z7613 u99 99),Z3449,Z3449⟩,Z4991⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z5105 u20 20) u84 84) u93 93),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1439,Z5600,Z1439,Z1439⟩,⟨(R (R Z2585 u54 54) u58 58),Z6472,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3826⟩,⟨⟨(R u65 Z431 65),(R Z5203 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1743,Z5733,Z1743,Z1743⟩,⟨(R u56 Z2888 56),(R Z6759 u68 68),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R (R Z4762 u20 20) u84 84)⟩,⟨⟨(R Z703 u110 110),(R Z5341 u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1971 u110 110),(R Z5984 u68 68),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 Z3302 126),(R (R Z7192 u28 28) u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R Z4923 u93 93)⟩,⟨⟨Z1108,(R Z5469 u117 117),Z1108,Z1108⟩,⟨(R u108 Z2283 108),Z6212,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3528,(R Z7769 u99 99),Z3528,Z3528⟩,Z5013⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R (R Z5126 u20 20) u84 84) u127 127),(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1554,Z5632,Z1554,Z1554⟩,⟨Z2623,(R Z6534 u28 28),Z2623,Z2623⟩,Z3875⟩,⟨⟨Z488,(R (R Z5231 u93 93) u117 117),Z488,Z488⟩,⟨Z1771,(R Z5767 u127 127),Z1771,Z1771⟩,⟨(R u121 Z2954 121),(R (R (R Z6841 u28 28) u68 68) u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4807⟩,⟨⟨(R u1 Z823 1),(R Z5371 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u56 Z2042 56),(R Z6026 u68 68),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3333,(R Z7322 u28 28),Z3333,Z3333⟩,(R Z4952 u93 93)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),(R Z5509 u93 93),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R Z2342 u110 110),Z6292,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3579,(R Z5043 u117 117)⟩⟩,⟨⟨⟨Z293,(R (R (R Z5147 u20 20) u84 84) u127 127),Z293,Z293⟩,⟨Z1637,Z5670,Z1637,Z1637⟩,⟨Z2674,Z6610,Z2674,Z2674⟩,(R Z4307 u90 90)⟩,⟨⟨Z551,(R Z5273 u117 117),Z551,Z551⟩,⟨Z1837,Z5821,Z1837,Z1837⟩,⟨(R u57 Z3020 57),(R Z6886 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4848 u127 127)⟩,⟨⟨Z909,(R (R Z5411 u90 90) u127 127),Z909,Z909⟩,⟨(R u121 Z2117 121),Z6094,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3384,Z7510,Z3384,Z3384⟩,(R Z4972 u93 93)⟩,⟨⟨(R u57 Z1248 57),(R Z5532 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2404,Z6358,Z2404,Z2404⟩,Z3633,(R (R Z5066 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5089 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1378,(R (R Z5573 u93 93) u117 117),Z1378,Z1378⟩,⟨(R u57 Z2515 57),Z6428,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3762⟩,⟨⟨(R u1 Z396 1),(R (R Z5181 u20 20) u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1706 u99 99),(R Z5707 u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2825,Z6682,Z2825,Z2825⟩,Z4749⟩,⟨⟨Z652,(R Z5316 u90 90),Z652,Z652⟩,⟨Z1924,(R (R Z5871 u117 117) u127 127),Z1924,Z1924⟩,⟨(R u126 Z3200 126),(R Z7043 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R (R Z4908 u20 20) u84 84)⟩,⟨⟨(R Z1046 u23 23),Z5447,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z6164,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3472,(R (R Z7690 u28 28) u99 99),Z3472,Z3472⟩,Z4996⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1445 u84 84),(R Z5607 u127 127),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2590,Z6492,Z2590,Z2590⟩,Z3833⟩,⟨⟨Z452,Z5211,Z452,Z452⟩,⟨Z1752,(R Z5739 u117 117),Z1752,Z1752⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R (R Z6786 u68 68) u80 80) u99 99),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,(R (R (R Z4767 u20 20) u84 84) u127 127)⟩,⟨⟨Z774,(R (R Z5351 u90 90) u127 127),Z774,Z774⟩,⟨(R u7 Z1981 7),(R Z5996 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3317,(R Z7238 u28 28),Z3317,Z3317⟩,(R Z4933 u117 117)⟩,⟨⟨Z1121,Z5482,Z1121,Z1121⟩,⟨(R u108 Z2294 108),Z6232,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3547,(R Z7798 u99 99),Z3547,Z3547⟩,Z5019⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5131 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1574 u15 15) u23 23),(R Z5637 u127 127),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨Z2646,(R Z6558 u28 28),Z2646,Z2646⟩,Z3883⟩,⟨⟨(R Z492 u90 90),Z5240,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R (R Z1790 u3 3) u43 43),(R Z5773 u127 127),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨(R u121 Z2958 121),(R Z6848 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4816 u93 93)⟩,⟨⟨(R u65 Z845 65),(R Z5376 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2052,Z6036,Z2052,Z2052⟩,⟨Z3341,(R (R (R Z7446 u28 28) u80 80) u99 99),Z3341,Z3341⟩,Z4956⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),(R Z5514 u93 93),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6316 u80 80),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3594,(R Z5050 u127 127)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5152 u20 20) u84 84),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1650,(R Z5683 u117 117),Z1650,Z1650⟩,⟨(R u56 Z2683 56),Z6626,(R u56 Z2683 56),(R u56 Z2683 56)⟩,(R Z4375 u93 93)⟩,⟨⟨(R u108 Z576 108),Z5286,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u108 Z1858 108),(R (R Z5834 u117 117) u127 127),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u121 Z3048 121),Z6890,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4862⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5420 u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6108,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3390,Z7559,Z3390,Z3390⟩,(R Z4977 u93 93)⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5538 u93 93) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2428 107),(R Z6376 u99 99),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3645,(R (R Z5071 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5095 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1386,(R (R Z5582 u93 93) u117 117),Z1386,Z1386⟩,⟨(R u121 Z2542 121),Z6442,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3780⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1724,(R Z5713 u117 117),Z1724,Z1724⟩,⟨(R u56 Z2830 56),Z6710,(R u56 Z2830 56),(R u56 Z2830 56)⟩,(R (R Z4753 u20 20) u84 84)⟩,⟨⟨(R u46 Z659 46),(R (R Z5326 u90 90) u127 127),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1937,(R Z5964 u68 68),Z1937,Z1937⟩,⟨(R u126 Z3206 126),(R Z7076 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R Z4913 u20 20) u84 84)⟩,⟨⟨Z1077,Z5454,Z1077,Z1077⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6180,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3503,(R (R Z7734 u28 28) u99 99),Z3503,Z3503⟩,Z5002⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5115 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5612,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2605,(R Z6506 u99 99),Z2605,Z2605⟩,Z3859⟩,⟨⟨Z462,(R Z5218 u117 117),Z462,Z462⟩,⟨Z1757,(R Z5746 u127 127),Z1757,Z1757⟩,⟨(R u57 Z2941 57),(R (R Z6808 u28 28) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4789 u90 90)⟩,⟨⟨Z778,(R Z5356 u90 90),Z778,Z778⟩,⟨(R u7 Z1990 7),(R (R Z6004 u68 68) u99 99),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3322,(R Z7265 u99 99),Z3322,Z3322⟩,(R Z4939 u90 90)⟩,⟨⟨Z1126,(R Z5490 u117 117),Z1126,Z1126⟩,⟨(R u46 Z2300 46),Z6248,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3564,(R Z7825 u99 99),Z3564,Z3564⟩,(R Z5032 u117 117)⟩⟩,⟨⟨⟨Z247,(R (R Z5136 u20 20) u84 84),Z247,Z247⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5656,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2661,(R Z6576 u99 99),Z2661,Z2661⟩,(R Z4067 u93 93)⟩,⟨⟨(R (R (R Z518 u3 3) u15 15) u43 43),Z5260,(R (R (R Z518 u3 3) u15 15) u43 43),(R (R (R Z518 u3 3) u15 15) u43 43)⟩,⟨Z1821,(R Z5779 u117 117),Z1821,Z1821⟩,⟨(R u121 Z2962 121),(R Z6858 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4825 u93 93) u127 127)⟩,⟨⟨(R u65 Z856 65),(R Z5395 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6056,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z3355,(R (R Z7461 u80 80) u99 99),Z3355,Z3355⟩,(R Z4962 u117 117)⟩,⟨⟨(R u56 Z1202 56),(R Z5522 u93 93),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6328 u80 80),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3613,(R (R (R Z5057 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5165 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1656 u80 80),(R Z5689 u117 117),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2716 u84 84),(R Z6636 u99 99),(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R Z4707 u127 127)⟩,⟨⟨Z599,(R Z5294 u117 117),Z599,Z599⟩,⟨Z1879,(R Z5846 u127 127),Z1879,Z1879⟩,⟨Z3071,(R Z6894 u99 99),Z3071,Z3071⟩,Z4883⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5425 u93 93),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R u46 Z2141 46),Z6124,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3427,(R Z7589 u28 28),Z3427,Z3427⟩,Z4981⟩,⟨⟨Z1341,(R Z5545 u93 93),Z1341,Z1341⟩,⟨(R u46 Z2458 46),Z6400,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3653,(R (R (R Z5075 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5101 u20 20) u84 84) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1393,Z5593,Z1393,Z1393⟩,⟨Z2560,(R Z6456 u28 28),Z2560,Z2560⟩,Z3803⟩,⟨⟨(R u65 Z424 65),(R Z5193 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1735,Z5726,Z1735,Z1735⟩,⟨Z2839,(R Z6746 u68 68),Z2839,Z2839⟩,(R (R Z4757 u20 20) u84 84)⟩,⟨⟨Z683,(R (R Z5332 u90 90) u93 93),Z683,Z683⟩,⟨Z1957,(R Z5974 u68 68),Z1957,Z1957⟩,⟨(R (R Z3232 u61 61) u64 64),Z7126,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R (R (R Z4917 u20 20) u84 84) u117 117)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5463 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z6196 u28 28),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3519,(R (R Z7749 u28 28) u99 99),Z3519,Z3519⟩,Z5007⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5120 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u126 Z1541 126),Z5625,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2611,Z6516,Z2611,Z2611⟩,Z3863⟩,⟨⟨Z479,(R Z5225 u93 93),Z479,Z479⟩,⟨Z1761,Z5761,Z1761,Z1761⟩,⟨(R u121 Z2949 121),(R (R Z6829 u28 28) u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4798 u90 90) u127 127)⟩,⟨⟨Z811,(R Z5365 u90 90),Z811,Z811⟩,⟨(R u7 Z1996 7),(R Z6012 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3326,Z7285,Z3326,Z3326⟩,(R Z4945 u90 90)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R Z5498 u127 127),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2308,Z6264,Z2308,Z2308⟩,⟨Z3570,Z7852,Z3570,Z3570⟩,Z5037⟩⟩,⟨⟨⟨Z271,(R (R Z5141 u20 20) u84 84),Z271,Z271⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5664,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2667 56),Z6594,(R u56 Z2667 56),(R u56 Z2667 56)⟩,(R (R (R Z4175 u20 20) u84 84) u117 117)⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z5267 u127 127),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1828,(R Z5788 u127 127),Z1828,Z1828⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6876 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4837 u127 127)⟩,⟨⟨Z881,(R Z5401 u90 90),Z881,Z881⟩,⟨(R u57 Z2089 57),(R Z6074 u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3373,(R (R Z7472 u80 80) u99 99),Z3373,Z3373⟩,(R Z4967 u93 93)⟩,⟨⟨Z1235,(R Z5527 u93 93),Z1235,Z1235⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z6346 u80 80),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3617,(R (R Z5061 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R (R Z5171 u20 20) u84 84) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u1 Z1663 1),(R Z5694 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2735,(R Z6652 u99 99),Z2735,Z2735⟩,(R Z4735 u90 90)⟩,⟨⟨(R Z621 u15 15),(R Z5299 u117 117),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1897,(R Z5853 u117 117),Z1897,Z1897⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6899,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4893 u127 127)⟩,⟨⟨(R u87 Z956 87),Z5433,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z2171,(R Z6132 u28 28),Z2171,Z2171⟩,⟨Z3443,(R Z7594 u28 28),Z3443,Z3443⟩,Z4986⟩,⟨⟨Z1368,(R Z5559 u93 93),Z1368,Z1368⟩,⟨(R u108 Z2485 108),(R Z6410 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3696,(R (R (R Z5080 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1374,(R (R Z5568 u93 93) u117 117),Z1374,Z1374⟩,⟨Z2507,(R Z6422 u99 99),Z2507,Z2507⟩,Z3754⟩,⟨⟨Z387,(R (R (R Z5177 u20 20) u84 84) u127 127),Z387,Z387⟩,⟨(R u65 Z1694 65),(R Z5701 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2815 126),Z6670,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4743⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R Z5308 u117 117),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z5864 u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u126 Z3195 126),(R Z6982 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R (R Z4905 u20 20) u84 84) u90 90)⟩,⟨⟨Z1032,Z5443,Z1032,Z1032⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6150,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3469,Z7625,Z3469,Z3469⟩,Z4992⟩⟩,⟨⟨⟨Z35,(R (R (R Z5107 u20 20) u84 84) u93 93),Z35,Z35⟩,⟨(R (R Z1442 u84 84) u90 90),Z5601,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6476,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3827⟩,⟨⟨Z436,(R Z5206 u90 90),Z436,Z436⟩,⟨Z1744,(R Z5734 u117 117),Z1744,Z1744⟩,⟨(R u56 Z2897 56),(R Z6762 u68 68),(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R (R Z4763 u20 20) u84 84)⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z5342 u90 90),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R Z1974 u110 110),(R Z5986 u68 68),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z3303 126),(R Z7200 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4926⟩,⟨⟨Z1114,Z5471,Z1114,Z1114⟩,⟨(R u108 Z2284 108),Z6216,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3531,Z7771,Z3531,Z3531⟩,Z5014⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z5127 u20 20) u84 84),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨Z1557,Z5633,Z1557,Z1557⟩,⟨Z2632,(R Z6538 u28 28),Z2632,Z2632⟩,Z3880⟩,⟨⟨(R Z489 u90 90),(R Z5233 u93 93),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R (R Z1787 u3 3) u43 43),Z5768,(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨(R u121 Z2955 121),(R (R Z6843 u28 28) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4812 u127 127)⟩,⟨⟨(R u1 Z828 1),(R (R Z5372 u90 90) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u56 Z2044 56),(R Z6028 u68 68),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3335,(R Z7409 u80 80),Z3335,Z3335⟩,Z4953⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),(R Z5510 u93 93),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R Z2344 u110 110),(R Z6300 u80 80),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3589,(R Z5046 u127 127)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5149 u20 20) u84 84),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1639,(R Z5671 u127 127),Z1639,Z1639⟩,⟨(R u56 Z2677 56),Z6612,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z4343⟩,⟨⟨Z557,Z5275,Z557,Z557⟩,⟨(R Z1844 u44 44),(R Z5822 u127 127),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u57 Z3022 57),Z6887,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4852⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5414 u90 90) u117 117) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2119 121),Z6100,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3385,(R Z7512 u28 28),Z3385,Z3385⟩,(R Z4973 u93 93)⟩,⟨⟨(R u121 Z1276 121),(R Z5534 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2415,(R Z6362 u28 28),Z2415,Z2415⟩,Z3635,(R (R Z5067 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5090 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1379,(R (R Z5576 u93 93) u127 127),Z1379,Z1379⟩,⟨(R u57 Z2518 57),Z6430,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3763⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1712,Z5709,Z1712,Z1712⟩,⟨(R u56 Z2826 56),Z6686,(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R Z4750 u127 127)⟩,⟨⟨Z653,(R Z5317 u90 90),Z653,Z653⟩,⟨Z1925,(R Z5954 u68 68),Z1925,Z1925⟩,⟨(R u126 Z3201 126),Z7051,(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R Z4909 u20 20) u84 84)⟩,⟨⟨(R Z1049 u23 23),Z5448,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6168,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3498,(R Z7692 u28 28),Z3498,Z3498⟩,(R Z4998 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5609,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2592,Z6500,Z2592,Z2592⟩,Z3835⟩,⟨⟨Z453,Z5212,Z453,Z453⟩,⟨Z1754,Z5741,Z1754,Z1754⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R Z6788 u68 68) u80 80),(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩,(R Z4768 u90 90)⟩,⟨⟨Z775,(R Z5352 u90 90),Z775,Z775⟩,⟨(R u7 Z1984 7),(R Z5998 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3318,Z7246,Z3318,Z3318⟩,Z4935⟩,⟨⟨Z1123,(R Z5484 u117 117),Z1123,Z1123⟩,⟨Z2295,(R Z6236 u80 80),Z2295,Z2295⟩,⟨Z3548,(R Z7801 u99 99),Z3548,Z3548⟩,(R Z5020 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5132 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1577 u15 15) u23 23),(R Z5643 u117 117),(R (R Z1577 u15 15) u23 23),(R (R Z1577 u15 15) u23 23)⟩,⟨Z2652,(R Z6562 u28 28),Z2652,Z2652⟩,Z3886⟩,⟨⟨Z493,Z5252,Z493,Z493⟩,⟨(R (R Z1791 u3 3) u43 43),(R Z5775 u117 117),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨(R u121 Z2959 121),(R (R Z6849 u68 68) u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4819 u93 93)⟩,⟨⟨(R u65 Z847 65),(R Z5380 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2067,Z6040,Z2067,Z2067⟩,⟨Z3351,(R (R Z7448 u28 28) u80 80),Z3351,Z3351⟩,Z4958⟩,⟨⟨Z1182,(R (R Z5517 u93 93) u117 117),Z1182,Z1182⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6318 u80 80),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3596,(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R (R Z5153 u20 20) u84 84) u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1653 u80 80),Z5685,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2695,Z6628,Z2695,Z2695⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u108 Z582 108),Z5287,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u108 Z1861 108),Z5841,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6891 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,Z4866⟩,⟨⟨(R Z915 u90 90),(R Z5421 u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u121 Z2126 121),(R Z6112 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3412,(R Z7568 u28 28),Z3412,Z3412⟩,(R (R Z4978 u93 93) u127 127)⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5541 u93 93) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6382,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3647,(R (R (R Z5072 u20 20) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z5096 u20 20) u84 84),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1389,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1389,Z1389⟩,⟨(R u121 Z2547 121),Z6448,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3783⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1726,Z5715,Z1726,Z1726⟩,⟨(R u56 Z2833 56),Z6712,(R u56 Z2833 56),(R u56 Z2833 56)⟩,(R (R (R Z4754 u20 20) u84 84) u93 93)⟩,⟨⟨Z663,(R (R Z5327 u90 90) u93 93),Z663,Z663⟩,⟨Z1951,(R Z5968 u68 68),Z1951,Z1951⟩,⟨(R u126 Z3208 126),(R Z7080 u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R (R Z4914 u20 20) u84 84)⟩,⟨⟨Z1079,Z5456,Z1079,Z1079⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6184,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3505,(R (R Z7741 u28 28) u99 99),Z3505,Z3505⟩,Z5004⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5116 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5613 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2607,(R Z6508 u99 99),Z2607,Z2607⟩,Z3860⟩,⟨⟨Z467,(R Z5221 u127 127),Z467,Z467⟩,⟨Z1758,(R Z5748 u117 117),Z1758,Z1758⟩,⟨(R u57 Z2946 57),(R Z6810 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4791 u90 90)⟩,⟨⟨(R Z779 u15 15),(R Z5357 u90 90),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨(R u7 Z1992 7),(R Z6006 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3323,Z7267,Z3323,Z3323⟩,(R Z4941 u90 90)⟩,⟨⟨Z1127,Z5492,Z1127,Z1127⟩,⟨(R u46 Z2302 46),Z6252,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3566,(R Z7832 u99 99),Z3566,Z3566⟩,Z5034⟩⟩,⟨⟨⟨Z268,(R (R (R Z5137 u20 20) u84 84) u127 127),Z268,Z268⟩,⟨Z1606,Z5657,Z1606,Z1606⟩,⟨(R Z2663 u99 99),Z6580,(R Z2663 u99 99),(R Z2663 u99 99)⟩,(R (R Z4123 u20 20) u84 84)⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u43 43),Z5261,(R (R (R Z519 u3 3) u15 15) u43 43),(R (R (R Z519 u3 3) u15 15) u43 43)⟩,⟨Z1822,(R Z5782 u127 127),Z1822,Z1822⟩,⟨(R u121 Z2963 121),(R Z6861 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4828⟩,⟨⟨Z859,(R (R Z5396 u90 90) u127 127),Z859,Z859⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6058,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z3357,(R Z7463 u80 80),Z3357,Z3357⟩,Z4964⟩,⟨⟨(R (R Z1203 u20 20) u23 23),(R Z5524 u93 93),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6330 u80 80),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3614,(R (R Z5058 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5166 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1657 u80 80),Z5691,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6644 u99 99),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z4715 u117 117)⟩,⟨⟨Z605,Z5296,Z605,Z605⟩,⟨Z1885,(R Z5848 u117 117),Z1885,Z1885⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6895,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,Z4887⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R (R Z5427 u93 93) u117 117),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R u46 Z2154 46),Z6126,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3428,(R (R Z7590 u28 28) u99 99),Z3428,Z3428⟩,Z4983⟩,⟨⟨Z1358,(R (R Z5547 u93 93) u117 117),Z1358,Z1358⟩,⟨Z2463,Z6404,Z2463,Z2463⟩,Z3663,(R (R (R Z5076 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5102 u20 20) u84 84) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1426,Z5596,Z1426,Z1426⟩,⟨Z2576,Z6460,Z2576,Z2576⟩,Z3805⟩,⟨⟨(R u65 Z427 65),(R (R Z5194 u90 90) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1736,Z5727,Z1736,Z1736⟩,⟨Z2842,(R (R Z6754 u28 28) u68 68),Z2842,Z2842⟩,(R (R Z4758 u20 20) u84 84)⟩,⟨⟨Z695,(R (R Z5333 u90 90) u93 93),Z695,Z695⟩,⟨Z1962,(R Z5976 u68 68),Z1962,Z1962⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7128 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R (R Z4919 u20 20) u84 84)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z5465,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6200,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3521,(R (R Z7752 u28 28) u99 99),Z3521,Z3521⟩,(R Z5008 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5121 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u126 Z1542 126),Z5626,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2612,Z6524,Z2612,Z2612⟩,Z3864⟩,⟨⟨Z481,(R Z5227 u93 93),Z481,Z481⟩,⟨Z1762,Z5763,Z1762,Z1762⟩,⟨(R u121 Z2950 121),(R Z6837 u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4799 u93 93)⟩,⟨⟨(R u1 Z814 1),(R Z5366 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1997 7),(R Z6020 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3327,Z7292,Z3327,Z3327⟩,(R Z4946 u90 90)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R Z5502 u127 127),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2310,(R Z6268 u99 99),Z2310,Z2310⟩,Z3572,(R Z5038 u117 117)⟩⟩,⟨⟨⟨Z290,(R (R Z5142 u20 20) u84 84),Z290,Z290⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5665,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2668,Z6600,Z2668,Z2668⟩,(R (R Z4183 u20 20) u84 84)⟩,⟨⟨Z546,Z5269,Z546,Z546⟩,⟨Z1830,Z5817,Z1830,Z1830⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6883 u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4838⟩,⟨⟨Z882,(R (R Z5402 u90 90) u127 127),Z882,Z882⟩,⟨(R Z2105 u43 43),(R Z6076 u99 99),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3375,(R Z7481 u80 80),Z3375,Z3375⟩,(R Z4968 u93 93)⟩,⟨⟨(R u57 Z1239 57),(R (R Z5528 u93 93) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6348 u80 80),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3619,(R (R Z5062 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z5172 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u1 Z1666 1),Z5696,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6654,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4737 u93 93)⟩,⟨⟨(R Z623 u15 15),Z5301,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1902,Z5855,Z1902,Z1902⟩,⟨(R u108 Z3116 108),Z6900,(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R Z4899 u117 117)⟩,⟨⟨Z958,Z5435,Z958,Z958⟩,⟨(R u108 Z2177 108),Z6136,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3445,(R Z7596 u28 28),Z3445,Z3445⟩,(R Z4987 u117 117)⟩,⟨⟨Z1369,(R Z5561 u93 93),Z1369,Z1369⟩,⟨(R u108 Z2486 108),(R Z6412 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3703,(R (R (R Z5081 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1375,(R Z5570 u93 93),Z1375,Z1375⟩,⟨(R u57 Z2509 57),(R Z6424 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3756⟩,⟨⟨(R u1 Z389 1),(R (R Z5178 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1695 65),(R Z5703 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2816 126),Z6672,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4744⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R Z5309 u117 117) u127 127),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z5865 u117 117) u127 127),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u126 Z3197 126),Z6990,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4906 u20 20) u84 84)⟩,⟨⟨Z1041,Z5444,Z1041,Z1041⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6152,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3470,Z7641,Z3470,Z3470⟩,Z4994⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1443 u90 90),Z5603,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2587,Z6484,Z2587,Z2587⟩,Z3829⟩,⟨⟨Z440,(R (R Z5207 u90 90) u127 127),Z440,Z440⟩,⟨Z1746,Z5736,Z1746,Z1746⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R (R Z6783 u28 28) u68 68) u80 80),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩,(R (R (R Z4764 u20 20) u84 84) u117 117)⟩,⟨⟨Z770,(R Z5345 u90 90),Z770,Z770⟩,⟨(R Z1975 u110 110),(R Z5988 u68 68),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3306 126),Z7213,(R u126 Z3306 126),(R u126 Z3306 126)⟩,Z4927⟩,⟨⟨Z1118,(R Z5472 u127 127),Z1118,Z1118⟩,⟨(R u108 Z2286 108),Z6226,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3545,(R Z7777 u99 99),Z3545,Z3545⟩,Z5015⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R (R Z5128 u20 20) u84 84),(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨Z1560,(R Z5634 u117 117),Z1560,Z1560⟩,⟨Z2635,(R (R Z6542 u28 28) u99 99),Z2635,Z2635⟩,Z3881⟩,⟨⟨(R Z490 u90 90),(R (R Z5234 u93 93) u127 127),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1788 u3 3),(R Z5770 u117 117),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u121 Z2956 121),(R (R Z6846 u28 28) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4813 u93 93)⟩,⟨⟨(R u65 Z840 65),(R Z5374 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u56 Z2047 56),Z6030,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3337,(R (R Z7413 u28 28) u80 80),Z3337,Z3337⟩,Z4954⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R Z5511 u93 93),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R Z2345 u110 110),(R Z6304 u80 80),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3591,(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5150 u20 20) u84 84),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1641,Z5680,Z1641,Z1641⟩,⟨(R u56 Z2678 56),Z6620,(R u56 Z2678 56),(R u56 Z2678 56)⟩,(R Z4355 u117 117)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5276 u127 127),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u108 Z1855 108),(R Z5828 u117 117),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u57 Z3029 57),Z6888,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4860⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5417 u90 90) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6102,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3386,Z7520,Z3386,Z3386⟩,(R Z4974 u93 93)⟩,⟨⟨(R u121 Z1277 121),(R Z5535 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2423 u15 15) u43 43),Z6370,(R (R Z2423 u15 15) u43 43),(R (R Z2423 u15 15) u43 43)⟩,Z3642,(R (R Z5068 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5091 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1381,(R (R Z5577 u93 93) u117 117),Z1381,Z1381⟩,⟨(R u121 Z2535 121),Z6432,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3776⟩,⟨⟨(R u1 Z404 1),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1715,Z5710,Z1715,Z1715⟩,⟨(R u56 Z2827 56),Z6688,(R u56 Z2827 56),(R u56 Z2827 56)⟩,(R (R Z4751 u20 20) u84 84)⟩,⟨⟨Z654,(R Z5319 u90 90),Z654,Z654⟩,⟨Z1928,(R Z5956 u68 68),Z1928,Z1928⟩,⟨(R u126 Z3203 126),(R (R Z7072 u28 28) u80 80),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R Z4910 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5452,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6172,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3500,(R Z7695 u28 28),Z3500,Z3500⟩,Z5000⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1458,Z5610,Z1458,Z1458⟩,⟨Z2596,Z6502,Z2596,Z2596⟩,Z3854⟩,⟨⟨Z456,Z5215,Z456,Z456⟩,⟨Z1755,(R Z5742 u127 127),Z1755,Z1755⟩,⟨(R u57 Z2939 57),(R (R Z6791 u68 68) u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4778⟩,⟨⟨Z776,(R Z5353 u90 90),Z776,Z776⟩,⟨(R u7 Z1986 7),(R Z6000 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3319,(R Z7248 u28 28),Z3319,Z3319⟩,(R Z4937 u90 90)⟩,⟨⟨Z1124,(R Z5487 u127 127),Z1124,Z1124⟩,⟨(R u46 Z2297 46),Z6240,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3550,Z7810,Z3550,Z3550⟩,Z5029⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5133 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1578 u15 15) u23 23),(R Z5652 u127 127),(R (R Z1578 u15 15) u23 23),(R (R Z1578 u15 15) u23 23)⟩,⟨Z2657,(R Z6566 u28 28),Z2657,Z2657⟩,(R (R Z3979 u20 20) u84 84)⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z5253,(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1818,Z5777,Z1818,Z1818⟩,⟨(R u121 Z2960 121),(R Z6851 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4820 u93 93)⟩,⟨⟨(R u65 Z853 65),(R (R Z5381 u90 90) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6044 u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3352,(R (R Z7451 u28 28) u80 80),Z3352,Z3352⟩,Z4959⟩,⟨⟨(R u56 Z1197 56),(R Z5519 u93 93),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z6322 u80 80) u99 99),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3609,(R (R Z5053 u117 117) u127 127)⟩⟩,⟨⟨⟨(R (R (R u7 (R Z317 u3 3) 7) u15 15) u23 23),(R (R Z5155 u20 20) u84 84),(R (R (R u7 (R Z317 u3 3) 7) u15 15) u23 23),(R (R (R u7 (R Z317 u3 3) 7) u15 15) u23 23)⟩,⟨Z1654,(R Z5686 u127 127),Z1654,Z1654⟩,⟨(R Z2713 u120 120),(R Z6632 u99 99),(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R Z4415 u93 93)⟩,⟨⟨(R u108 Z588 108),(R Z5288 u117 117),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R Z1867 u68 68) u99 99),(R Z5842 u127 127),(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨(R u121 Z3059 121),Z6892,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4867 u127 127)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5423 u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2128 121),Z6118,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3422,(R Z7578 u28 28),Z3422,Z3422⟩,Z4979⟩,⟨⟨(R (R Z1312 u28 28) u58 58),(R Z5543 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2454,Z6394,Z2454,Z2454⟩,Z3649,(R (R (R Z5073 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5097 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1390,(R (R Z5586 u93 93) u127 127),Z1390,Z1390⟩,⟨(R u121 Z2548 121),Z6450,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3789⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1729,(R Z5716 u127 127),Z1729,Z1729⟩,⟨Z2836,(R Z6713 u68 68),Z2836,Z2836⟩,(R (R Z4755 u20 20) u84 84)⟩,⟨⟨(R u46 Z665 46),(R (R Z5328 u90 90) u93 93),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1953,(R (R Z5970 u68 68) u80 80),Z1953,Z1953⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7097 u28 28),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,(R (R Z4915 u20 20) u84 84)⟩,⟨⟨Z1082,Z5457,Z1082,Z1082⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6188,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3506,(R Z7743 u28 28),Z3506,Z3506⟩,Z5005⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5117 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5615,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2608,Z6512,Z2608,Z2608⟩,Z3861⟩,⟨⟨Z470,(R Z5223 u93 93),Z470,Z470⟩,⟨Z1759,(R (R Z5749 u117 117) u127 127),Z1759,Z1759⟩,⟨(R u57 Z2947 57),(R (R Z6811 u68 68) u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4793 u90 90)⟩,⟨⟨(R Z780 u15 15),(R Z5361 u90 90),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u7 Z1993 7),(R Z6008 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3324,Z7270,Z3324,Z3324⟩,(R Z4942 u90 90)⟩,⟨⟨Z1128,(R Z5493 u127 127),Z1128,Z1128⟩,⟨(R u46 Z2304 46),(R Z6256 u28 28),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3568,Z7835,Z3568,Z3568⟩,(R Z5035 u127 127)⟩⟩,⟨⟨⟨Z269,(R (R Z5138 u20 20) u84 84),Z269,Z269⟩,⟨Z1614,Z5661,Z1614,Z1614⟩,⟨(R Z2665 u99 99),Z6584,(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R (R Z4147 u20 20) u84 84)⟩,⟨⟨(R u107 Z529 107),Z5263,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1824,(R Z5784 u117 117),Z1824,Z1824⟩,⟨(R u121 Z2964 121),(R (R Z6864 u68 68) u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4831⟩,⟨⟨Z864,(R Z5397 u90 90),Z864,Z864⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6060,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z3359,(R Z7466 u80 80),Z3359,Z3359⟩,(R Z4965 u127 127)⟩,⟨⟨(R u87 Z1210 87),(R Z5525 u93 93),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6332 u80 80),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3615,(R (R (R Z5059 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R (R Z5168 u20 20) u84 84) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1658 u80 80),(R Z5692 u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6646 u99 99),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z4731 u127 127)⟩,⟨⟨Z609,(R Z5297 u127 127),Z609,Z609⟩,⟨Z1893,(R (R Z5849 u117 117) u127 127),Z1893,Z1893⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6896,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4888 u127 127)⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z5429 u93 93),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R u108 Z2164 108),Z6128,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3437,(R Z7591 u28 28),Z3437,Z3437⟩,Z4984⟩,⟨⟨(R Z1363 u28 28),(R Z5549 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2469 46),Z6406,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3670,(R (R (R Z5077 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1427,(R Z5597 u127 127),Z1427,Z1427⟩,⟨(R (R Z2581 u54 54) u58 58),Z6464,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3806⟩,⟨⟨(R u65 Z428 65),(R Z5197 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1740,(R Z5728 u117 117),Z1740,Z1740⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R Z6756 u68 68),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,(R (R Z4760 u20 20) u84 84)⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R Z5335 u90 90) u93 93),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1963,(R Z5978 u68 68),Z1963,Z1963⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7132 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R (R (R Z4920 u20 20) u84 84) u127 127)⟩,⟨⟨Z1103,Z5466,Z1103,Z1103⟩,⟨(R u108 Z2279 108),(R Z6206 u99 99),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3522,(R Z7761 u28 28),Z3522,Z3522⟩,Z5010⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u126 Z1546 126),(R Z5628 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2613,Z6526,Z2613,Z2613⟩,Z3866⟩,⟨⟨Z484,(R Z5228 u93 93),Z484,Z484⟩,⟨Z1763,(R Z5764 u117 117),Z1763,Z1763⟩,⟨(R u121 Z2951 121),(R (R Z6839 u28 28) u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4800⟩,⟨⟨(R u1 Z817 1),(R Z5367 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2030,(R Z6022 u68 68),Z2030,Z2030⟩,⟨Z3328,(R (R Z7297 u28 28) u80 80),Z3328,Z3328⟩,(R Z4950 u90 90)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5505 u117 117) u127 127),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R Z2321 u61 61),Z6272,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3574,Z5040⟩⟩,⟨⟨⟨Z291,(R (R (R Z5144 u20 20) u84 84) u117 117),Z291,Z291⟩,⟨Z1633,Z5666,Z1633,Z1633⟩,⟨(R u56 Z2671 56),(R Z6602 u99 99),(R u56 Z2671 56),(R u56 Z2671 56)⟩,(R (R (R Z4187 u20 20) u84 84) u127 127)⟩,⟨⟨Z547,Z5271,Z547,Z547⟩,⟨Z1831,Z5818,Z1831,Z1831⟩,⟨Z3018,Z6884,Z3018,Z3018⟩,Z4842⟩,⟨⟨Z884,(R (R Z5407 u90 90) u127 127),Z884,Z884⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6082,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3376,(R Z7488 u80 80),Z3376,Z3376⟩,(R Z4969 u93 93)⟩,⟨⟨(R u57 Z1242 57),(R Z5530 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2370 46),Z6350,(R u46 Z2370 46),(R u46 Z2370 46)⟩,Z3620,(R (R Z5063 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z5173 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u1 Z1668 1),(R Z5697 u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6656,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4738⟩,⟨⟨(R Z625 u15 15),(R Z5302 u127 127),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R (R Z1918 u103 103) u117 117),(R Z5856 u127 127),(R (R Z1918 u103 103) u117 117),(R (R Z1918 u103 103) u117 117)⟩,⟨(R u108 Z3117 108),Z6957,(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R (R Z4900 u117 117) u127 127)⟩,⟨⟨(R u87 Z961 87),Z5436,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R Z2187 u110 110),(R Z6142 u99 99),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3446,(R Z7605 u99 99),Z3446,Z3446⟩,Z4989⟩,⟨⟨Z1370,(R (R Z5562 u93 93) u117 117),Z1370,Z1370⟩,⟨Z2488,Z6416,Z2488,Z2488⟩,Z3741,(R (R (R Z5082 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1376,(R (R Z5571 u93 93) u127 127),Z1376,Z1376⟩,⟨(R u57 Z2512 57),Z6426,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3759⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1704 65),(R (R Z5704 u117 117) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2818 126),Z6680,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4745⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R Z5315 u90 90),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5868 u127 127),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u126 Z3199 126),(R Z6999 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R (R Z4907 u20 20) u84 84) u93 93)⟩,⟨⟨(R Z1044 u23 23),Z5446,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u107 Z2234 107),Z6162,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3471,(R Z7689 u28 28),Z3471,Z3471⟩,Z4995⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5604 u117 117),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2589,Z6486,Z2589,Z2589⟩,Z3830⟩,⟨⟨Z446,Z5210,Z446,Z446⟩,⟨Z1750,(R Z5737 u127 127),Z1750,Z1750⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R Z6785 u68 68) u80 80),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩,(R (R Z4766 u20 20) u84 84)⟩,⟨⟨Z771,(R Z5346 u90 90),Z771,Z771⟩,⟨(R Z1976 u110 110),(R (R Z5992 u28 28) u68 68),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7217 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,Z4929⟩,⟨⟨Z1119,Z5481,Z1119,Z1119⟩,⟨(R u108 Z2287 108),Z6230,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3546,Z7789,Z3546,Z3546⟩,(R Z5017 u117 117)⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),(R (R Z5130 u20 20) u84 84),(R (R Z166 u3 3) u20 20),(R (R Z166 u3 3) u20 20)⟩,⟨Z1566,Z5636,Z1566,Z1566⟩,⟨Z2643,(R Z6552 u28 28),Z2643,Z2643⟩,Z3882⟩,⟨⟨(R Z491 u90 90),Z5237,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1789 u3 3) u43 43),Z5772,(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨(R u121 Z2957 121),(R (R Z6847 u28 28) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4814 u93 93)⟩,⟨⟨(R u65 Z843 65),(R Z5375 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u56 Z2049 56),Z6032,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3339,(R (R Z7445 u28 28) u80 80),Z3339,Z3339⟩,Z4955⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),(R Z5513 u93 93),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R Z2346 u110 110),(R Z6308 u80 80),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3593,Z5049⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5151 u20 20) u84 84),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1643,Z5681,Z1643,Z1643⟩,⟨Z2680,Z6622,Z2680,Z2680⟩,(R Z4367 u127 127)⟩,⟨⟨Z575,Z5285,Z575,Z575⟩,⟨Z1856,(R Z5831 u127 127),Z1856,Z1856⟩,⟨(R u57 Z3031 57),Z6889,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4861⟩,⟨⟨(R Z913 u84 84),(R Z5419 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6104,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3388,(R Z7529 u28 28),Z3388,Z3388⟩,(R (R Z4975 u93 93) u117 117)⟩,⟨⟨(R (R Z1282 u90 90) u93 93),(R Z5537 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2427 u15 15) u43 43),(R Z6374 u99 99),(R (R Z2427 u15 15) u43 43),(R (R Z2427 u15 15) u43 43)⟩,Z3644,(R (R (R Z5069 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5092 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1384,(R (R Z5580 u93 93) u127 127),Z1384,Z1384⟩,⟨(R u121 Z2541 121),Z6440,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3778⟩,⟨⟨(R u1 Z405 1),(R (R Z5185 u20 20) u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1723,Z5712,Z1723,Z1723⟩,⟨(R u56 Z2828 56),Z6708,(R u56 Z2828 56),(R u56 Z2828 56)⟩,(R (R (R Z4752 u20 20) u84 84) u90 90)⟩,⟨⟨(R u46 Z656 46),(R Z5320 u90 90),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u46 Z1935 46),(R Z5960 u68 68),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u126 Z3204 126),(R (R Z7075 u80 80) u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R Z4911 u20 20) u84 84)⟩,⟨⟨Z1076,(R Z5453 u127 127),Z1076,Z1076⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6176 u80 80),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3501,(R Z7733 u28 28),Z3501,Z3501⟩,(R Z5001 u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z5114 u20 20) u84 84) u93 93) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1461,Z5611,Z1461,Z1461⟩,⟨Z2602,Z6504,Z2602,Z2602⟩,Z3858⟩,⟨⟨Z459,Z5216,Z459,Z459⟩,⟨Z1756,(R Z5743 u117 117),Z1756,Z1756⟩,⟨(R u57 Z2940 57),(R Z6804 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4785 u90 90) u93 93)⟩,⟨⟨Z777,(R Z5355 u90 90),Z777,Z777⟩,⟨(R u7 Z1987 7),(R (R Z6002 u68 68) u99 99),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3320,(R Z7256 u28 28),Z3320,Z3320⟩,(R (R Z4938 u90 90) u93 93)⟩,⟨⟨Z1125,Z5488,Z1125,Z1125⟩,⟨(R u46 Z2299 46),Z6244,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3563,Z7817,Z3563,Z3563⟩,Z5030⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u87 Z1584 87),Z5653,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R Z2660 u99 99),(R Z6568 u28 28),(R Z2660 u99 99),(R Z2660 u99 99)⟩,(R Z4059 u90 90)⟩,⟨⟨(R (R (R Z515 u3 3) u15 15) u43 43),(R Z5257 u127 127),(R (R (R Z515 u3 3) u15 15) u43 43),(R (R (R Z515 u3 3) u15 15) u43 43)⟩,⟨Z1819,(R Z5778 u127 127),Z1819,Z1819⟩,⟨(R u121 Z2961 121),(R (R Z6856 u68 68) u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4822 u93 93) u117 117)⟩,⟨⟨(R u65 Z854 65),(R Z5390 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6052,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z3353,(R (R Z7452 u28 28) u80 80),Z3353,Z3353⟩,Z4960⟩,⟨⟨(R u56 Z1198 56),(R Z5521 u93 93),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z6324 u80 80) u99 99),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3610,(R Z5056 u127 127)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R (R Z5156 u20 20) u84 84) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1655 u80 80),Z5687,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6634 u99 99),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z4527⟩,⟨⟨(R (R Z593 u68 68) u80 80),Z5292,(R (R Z593 u68 68) u80 80),(R (R Z593 u68 68) u80 80)⟩,⟨Z1871,(R Z5843 u117 117),Z1871,Z1871⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6893,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,Z4876⟩,⟨⟨Z917,(R Z5424 u93 93),Z917,Z917⟩,⟨Z2136,Z6120,Z2136,Z2136⟩,⟨Z3425,(R Z7588 u28 28),Z3425,Z3425⟩,Z4980⟩,⟨⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5544 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2456 46),Z6398,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3651,(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1391,Z5592,Z1391,Z1391⟩,⟨(R Z2556 u117 117),Z6452,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3801⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1734,Z5725,Z1734,Z1734⟩,⟨Z2837,(R (R Z6738 u28 28) u68 68),Z2837,Z2837⟩,(R (R Z4756 u20 20) u84 84)⟩,⟨⟨(R u46 Z670 46),(R (R Z5330 u90 90) u93 93),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1954,(R (R Z5972 u68 68) u80 80),Z1954,Z1954⟩,⟨Z3231,(R Z7118 u28 28),Z3231,Z3231⟩,(R (R Z4916 u20 20) u84 84)⟩,⟨⟨Z1088,(R Z5460 u117 117),Z1088,Z1088⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6192,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3517,(R Z7746 u28 28),Z3517,Z3517⟩,Z5006⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5119 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5616 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2610,Z6514,Z2610,Z2610⟩,Z3862⟩,⟨⟨Z473,(R Z5224 u93 93),Z473,Z473⟩,⟨Z1760,(R Z5752 u127 127),Z1760,Z1760⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6813 u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4797 u90 90)⟩,⟨⟨(R Z782 u15 15),(R (R Z5362 u90 90) u127 127),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R u7 Z1995 7),(R Z6010 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3325,(R Z7273 u99 99),Z3325,Z3325⟩,(R Z4944 u90 90)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R Z5495 u117 117),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2306,Z6260,Z2306,Z2306⟩,⟨Z3569,Z7848,Z3569,Z3569⟩,Z5036⟩⟩,⟨⟨⟨Z270,(R (R Z5140 u20 20) u84 84),Z270,Z270⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5662 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2666,Z6592,Z2666,Z2666⟩,(R (R Z4171 u20 20) u84 84)⟩,⟨⟨(R u107 Z535 107),Z5266,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1825,(R (R Z5785 u117 117) u127 127),Z1825,Z1825⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6867 u68 68) u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4832⟩,⟨⟨Z873,(R Z5398 u90 90),Z873,Z873⟩,⟨Z2083,Z6068,Z2083,Z2083⟩,⟨Z3372,(R (R Z7469 u80 80) u99 99),Z3372,Z3372⟩,(R Z4966 u93 93)⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5526 u93 93),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6342 u80 80),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3616,(R (R Z5060 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z5170 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1659,Z5693,Z1659,Z1659⟩,⟨Z2732,(R Z6650 u99 99),Z2732,Z2732⟩,(R (R Z4733 u20 20) u84 84)⟩,⟨⟨(R Z620 u15 15),Z5298,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1894,(R Z5852 u127 127),Z1894,Z1894⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6898,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4890 u117 117)⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z5431,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u108 Z2166 108),(R Z6130 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3441,(R Z7592 u28 28),Z3441,Z3441⟩,Z4985⟩,⟨⟨(R Z1364 u28 28),(R (R Z5550 u93 93) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6408,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3689,(R (R (R Z5078 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z5104 u20 20) u84 84) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1430,Z5598,Z1430,Z1430⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6468 u99 99),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3823⟩,⟨⟨(R u65 Z430 65),(R Z5201 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1741,(R Z5731 u127 127),Z1741,Z1741⟩,⟨(R u56 Z2885 56),(R (R Z6757 u68 68) u99 99),(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R (R Z4761 u20 20) u84 84)⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R (R Z5339 u90 90) u93 93) u127 127),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1966,(R Z5980 u68 68),Z1966,Z1966⟩,⟨(R (R Z3235 u61 61) u64 64),Z7165,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,Z4922⟩,⟨⟨Z1105,Z5467,Z1105,Z1105⟩,⟨(R u108 Z2281 108),(R Z6208 u99 99),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3524,(R Z7768 u28 28),Z3524,Z3524⟩,(R Z5011 u127 127)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R (R Z5125 u20 20) u84 84),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨Z1553,(R Z5631 u127 127),Z1553,Z1553⟩,⟨Z2620,Z6532,Z2620,Z2620⟩,Z3868⟩,⟨⟨(R Z487 u90 90),(R Z5229 u93 93),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1764,Z5766,Z1764,Z1764⟩,⟨(R u121 Z2953 121),(R (R Z6840 u28 28) u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4801⟩,⟨⟨(R u1 Z819 1),(R Z5368 u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u56 Z2036 56),(R Z6024 u68 68),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3331,(R (R Z7300 u80 80) u99 99),Z3331,Z3331⟩,(R (R Z4951 u90 90) u127 127)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R Z5508 u127 127),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2336,Z6284,Z2336,Z2336⟩,Z3575,(R Z5041 u127 127)⟩⟩,⟨⟨⟨Z292,(R (R Z5146 u20 20) u84 84),Z292,Z292⟩,⟨Z1634,(R Z5668 u117 117),Z1634,Z1634⟩,⟨(R u56 Z2672 56),(R Z6604 u99 99),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z4231⟩,⟨⟨Z548,Z5272,Z548,Z548⟩,⟨Z1834,(R Z5819 u117 117),Z1834,Z1834⟩,⟨(R u57 Z3019 57),Z6885,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4843⟩,⟨⟨Z897,(R (R Z5408 u90 90) u117 117),Z897,Z897⟩,⟨(R u121 Z2115 121),Z6092,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3382,(R Z7491 u28 28),Z3382,Z3382⟩,(R Z4971 u93 93)⟩,⟨⟨(R u57 Z1245 57),(R (R Z5531 u93 93) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2401,Z6352,Z2401,Z2401⟩,Z3632,(R (R Z5065 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u1 Z1672 1),(R Z5698 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6664,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4739⟩,⟨⟨Z632,(R Z5303 u117 117),Z632,Z632⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5858 u117 117),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z3119,(R Z6961 u28 28),Z3119,Z3119⟩,(R Z4903 u127 127)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5439 u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6144 u99 99),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3447,Z7607,Z3447,Z3447⟩,(R Z4990 u127 127)⟩,⟨⟨Z1372,(R (R Z5565 u93 93) u127 127),Z1372,Z1372⟩,⟨(R u108 Z2497 108),Z6418,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3749,(R (R (R Z5083 u20 20) u84 84) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24589 ok24589)
