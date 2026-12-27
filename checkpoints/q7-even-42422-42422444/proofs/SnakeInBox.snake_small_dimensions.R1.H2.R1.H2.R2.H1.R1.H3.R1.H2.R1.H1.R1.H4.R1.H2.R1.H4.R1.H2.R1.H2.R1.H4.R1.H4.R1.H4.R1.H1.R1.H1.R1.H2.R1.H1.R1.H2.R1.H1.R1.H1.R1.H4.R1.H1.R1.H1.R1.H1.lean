import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s13807 : Store4 := (node (node (node (node (node (lf 155653) (lf 4362592311) (lf 991351) (lf 8265096220299510841420)) (node (lf 14026940553) (lf 5436416009) (lf 3227927) (lf 1130525562998865952)) (node (lf 1318945) (lf 6510272597) (lf 3383707) (lf 1318945)) (node (lf 1062946280693907596) (lf 125909316706469) (lf 125354795368476) (lf 1062946280693907596))) (node (node (lf 1409392645) (lf 141300197695665) (lf 1117028512710705334) (lf 1130507969201946632)) (node (lf 10537312389) (lf 130305886871749) (lf 3391803) (lf 1130517867088445482)) (node (lf 2617548835) (lf 1810525) (lf 1490998) (lf 2617548835)) (node (lf 12819226791) (lf 7047274597) (lf 8412634117704157593628) (lf 12819226791))) (node (node (lf 109960827576452) (lf 55530505183301) (lf 2105565) (lf 1130485979774369812)) (node (lf 10604470418) (lf 1712209) (lf 3375461) (lf 138004682899536)) (node (lf 15369281669) (lf 14832738461) (lf 136350985551916) (lf 15369281669)) (node (lf 1343636) (lf 24294211658) (lf 126456051843126) (lf 1343636))) (node (node (lf 11678236816) (lf 8412634141899923931268) (lf 3383707) (lf 1130493676758532122)) (node (lf 2080595991) (lf 14295916691) (lf 3252619) (lf 2080595991)) (node (lf 11544125602) (lf 9445746397716005126304) (lf 117661971955796) (lf 11544125602)) (node (lf 4228358187) (lf 974947) (lf 136353804124246) (lf 4228358187)))) (node (node (node (lf 1204357) (lf 105565935550622) (lf 974951) (lf 9150611998930776129622)) (node (lf 1543675923) (lf 14027399305) (lf 3244321) (lf 1130507971080994852)) (node (lf 87046201075363972919820304) (lf 8120967255) (lf 3506559) (lf 87046201075363972919820304)) (node (lf 3288719399) (lf 1062977070778040516) (lf 7084324429206577840156) (lf 3288719399))) (node (node (lf 13221568645) (lf 1153027619828400288) (lf 140754200477928) (lf 1130531058946473992)) (node (lf 1237015) (lf 114912724033677) (lf 3375425) (lf 1130517867491098672)) (node (lf 15235063971) (lf 761885) (lf 1736788) (lf 15235063971)) (node (lf 4362477613) (lf 8121032805) (lf 8412724189696705167388) (lf 4362477613))) (node (node (lf 9887797112474236461060) (lf 117111747289283) (lf 25636552798) (lf 138004682407956)) (node (lf 88521223397525) (lf 6510223433) (lf 3424615) (lf 8560226073697495678984)) (node (lf 1324114368627269666) (lf 6510338135) (lf 116560447045686) (lf 1324114368627269666)) (node (lf 105015777091751) (lf 15906676909) (lf 125357748158536) (lf 105015777091751))) (node (node (lf 3288473613) (lf 14430052547) (lf 3293449) (lf 1130507970409906202)) (node (lf 6375858207) (lf 102762974726246480931749908) (lf 3449251) (lf 6375858207)) (node (lf 33538393350187) (lf 827491) (lf 136353669906516) (lf 33538393350187)) (node (lf 1414164371881738266) (lf 811059) (lf 8412724198492798189612) (lf 1414164371881738266)))) (node (node (node (lf 1597587) (lf 35738356162593) (lf 7986798647) (lf 1130484879457419272)) (node (lf 14161191059) (lf 647243) (lf 3227943) (lf 138001058676774)) (node (lf 123708011454621) (lf 8120868937) (lf 109961632350236) (lf 123708011454621)) (node (lf 4228243495) (lf 1062977070777794724) (lf 7527091322972686172188) (lf 4228243495))) (node (node (lf 11074183301) (lf 13624713411) (lf 140754200363192) (lf 1130491476795719692)) (node (lf 10256777044239291965458) (lf 8707854109071898132676) (lf 3391829) (lf 1130511271360757822)) (node (lf 1017906985415508131) (lf 6241820749) (lf 1884262) (lf 1017906985415508131)) (node (lf 864788446912544912) (lf 136904835916005) (lf 109962706092076) (lf 864788446912544912))) (node (node (lf 918820095555379332) (lf 125907840344261) (lf 17249018049) (lf 1130496975025029142)) (node (lf 990879889489084564) (lf 123159329734856) (lf 3457387) (lf 1071961175656742944)) (node (lf 100067236438178) (lf 15034212510) (lf 136351656640566) (lf 100067236438178)) (node (lf 1107989974287310998) (lf 16040902830) (lf 123158993305676) (lf 1107989974287310998))) (node (node (lf 3288604689) (lf 126458200129730) (lf 3260685) (lf 1130531060154433562)) (node (lf 14966595743) (lf 117112082825364) (lf 3375485) (lf 14966595743)) (node (lf 33538393350181) (lf 15369789603) (lf 126458870415456) (lf 33538393350181)) (node (lf 499741) (lf 2023635) (lf 9150485880549023481910) (lf 499741)))) (node (node (node (lf 872488965) (lf 106115691389105) (lf 16712130743) (lf 1130494775062216712)) (node (lf 945840594210685075) (lf 44535388921925) (lf 3244337) (lf 138004682555430)) (node (lf 1008911880453079196) (lf 6375956507) (lf 123155772080156) (lf 1008911880453079196)) (node (lf 16040468655) (lf 15504007335) (lf 7822320292945868685340) (lf 16040468655))) (node (node (lf 145136608681988) (lf 1728707) (lf 2105595) (lf 1130507969470382092)) (node (lf 1946378259) (lf 8707854107422429315212) (lf 3473755) (lf 138004682752062)) (node (lf 125905692565667) (lf 15101305037) (lf 116559775957036) (lf 125905692565667)) (node (lf 12416491669) (lf 136355080093924) (lf 136350985551916) (lf 12416491669))) (node (node (lf 1216014783430770704) (lf 125908377247941) (lf 3227907) (lf 1130517865746268182)) (node (lf 1302559) (lf 5839167571) (lf 3441009) (lf 1044939579503476798)) (node (lf 1400875) (lf 123710025113761) (lf 123158724870216) (lf 1400875)) (node (lf 16711622839) (lf 24696914000) (lf 123159530176596) (lf 16711622839))) (node (node (lf 11879456909) (lf 5436416069) (lf 3244303) (lf 1130500274231050272)) (node (lf 12819095703) (lf 14967038163) (lf 3473789) (lf 12819095703)) (node (lf 97318390243469) (lf 13134604255219359170628) (lf 109961632350236) (lf 97318390243469)) (node (lf 1564735) (lf 137455464104146) (lf 9150548930943806783542) (lf 1564735))))) (node (node (node (node (lf 286725) (lf 4228309039) (lf 8121147495) (lf 8412670172889455689804)) (node (lf 11879587985) (lf 7047028745) (lf 3277079) (lf 138004682506272)) (node (lf 53330676293661) (lf 5839167561) (lf 3408255) (lf 53330676293661)) (node (lf 1062944631225090188) (lf 130307766132933) (lf 126454307012636) (lf 1062944631225090188))) (node (node (lf 9463472261) (lf 1153027620231119024) (lf 2039929) (lf 1130514566271811592)) (node (lf 14295474325) (lf 112713566560397) (lf 3473723) (lf 1130525563669954602)) (node (lf 2886000675) (lf 794717) (lf 1572928) (lf 2886000675)) (node (lf 16040452263) (lf 66527500755045) (lf 9150503880653881835548) (lf 16040452263))) (node (node (lf 13422895236) (lf 55531042054213) (lf 1941725) (lf 1130491477332590612)) (node (lf 1286173) (lf 5436465225) (lf 3391845) (lf 138004683014238)) (node (lf 1026915284114751620) (lf 1826911) (lf 105565330604086) (lf 1026915284114751620)) (node (lf 1499191) (lf 24294211626) (lf 136351656640566) (lf 1499191))) (node (node (lf 1187857) (lf 8412670170696942895236) (lf 3178761) (lf 1130494776270176282)) (node (lf 4228112411) (lf 14430134467) (lf 3375481) (lf 4228112411)) (node (lf 11678343330) (lf 1153045214564843680) (lf 123159530176596) (lf 11678343330)) (node (lf 4228276267) (lf 974931) (lf 126459138850916) (lf 4228276267)))) (node (node (node (lf 1335429) (lf 105565935485086) (lf 974935) (lf 9150621006130030886998)) (node (lf 1812127763) (lf 1044949476249731208) (lf 3277089) (lf 138004682539044)) (node (lf 10625756967207516225552) (lf 8120885321) (lf 1277980) (lf 10625756967207516225552)) (node (lf 4228259887) (lf 1062977070778040484) (lf 8486276978811053899804) (lf 4228259887))) (node (node (lf 10000375941) (lf 1597507) (lf 1153058410315186360) (lf 138004682309640)) (node (lf 1252030385236402194) (lf 121510062301325) (lf 3408193) (lf 1130525564072607792)) (node (lf 11476983971) (lf 6510321749) (lf 1753174) (lf 11476983971)) (node (lf 11215908654132681342992) (lf 7047258185) (lf 9150611967044938924060) (lf 11215908654132681342992))) (node (node (lf 95118293082253) (lf 125907840311491) (lf 25636552766) (lf 1130488178931875862)) (node (lf 88521223397517) (lf 123709085556937) (lf 3359083) (lf 8560027917512914272268)) (node (lf 1324114369164140578) (lf 778327) (lf 117659958689846) (lf 1324114369164140578)) (node (lf 105015777091735) (lf 15906480301) (lf 126457259802696) (lf 105015777091735))) (node (node (lf 2214731785) (lf 15503909065) (lf 3178765) (lf 1130514567479771162)) (node (lf 10805829787) (lf 117112149942421) (lf 3473785) (lf 10805829787)) (node (lf 26941055131661) (lf 843875) (lf 123159664394326) (lf 26941055131661)) (node (lf 1414163271698956314) (lf 13651122103079349665842) (lf 9150620983040286703660) (lf 1414163271698956314)))) (node (node (node (lf 1597603) (lf 1441187619047702576) (lf 7986667575) (lf 1130485978969063432)) (node (lf 10403111059) (lf 13691871426) (lf 3260711) (lf 1130507971215212582)) (node (lf 123708011454609) (lf 8120967241) (lf 112160655638556) (lf 123708011454609)) (node (lf 11879702699) (lf 1892455) (lf 9150404801462079504412) (lf 11879702699))) (node (node (lf 13221666949) (lf 14161584323) (lf 958525) (lf 1130494775330652172)) (node (lf 118209782145171) (lf 8117504253868195217548) (lf 3490133) (lf 1130514569895690302)) (node (lf 1351717) (lf 6241820701) (lf 2031736) (lf 1351717)) (node (lf 97318457409680) (lf 128108608659657) (lf 112161729380396) (lf 97318457409680))) (node (node (lf 918828891648401540) (lf 125908377215173) (lf 17248821441) (lf 1130500273559961622)) (node (lf 990879889489084556) (lf 1008921229187940496) (lf 3285391) (lf 8560054952304818077732)) (node (lf 126455515504802) (lf 14967029918) (lf 112163608428616) (lf 126455515504802)) (node (lf 1107986675685179542) (lf 1958062) (lf 125358016593996) (lf 1107986675685179542))) (node (node (lf 5436219409) (lf 15436792008) (lf 3293453) (lf 138004682457114)) (node (lf 10671579287) (lf 990909030104334484) (lf 3391869) (lf 10671579287)) (node (lf 26941055082509) (lf 15504007363) (lf 136354475212896) (lf 26941055082509)) (node (lf 4362575917) (lf 2056419) (lf 8412634131997808754742) (lf 4362575917)))) (node (node (node (lf 1409359877) (lf 106115691389089) (lf 16577781975) (lf 1130496974085505032)) (node (lf 1220629) (lf 44535388921869) (lf 3260721) (lf 1130500274902138922)) (node (lf 1008911880453079184) (lf 1558297154291384394) (lf 125354795368476) (lf 1008911880453079184)) (node (lf 11745452199) (lf 16040911015) (lf 8412616103305648078876) (lf 11745452199))) (node (node (lf 1188989885118226436) (lf 1859779) (lf 2056429) (lf 1130517865075179532)) (node (lf 237595) (lf 8707854109071898083468) (lf 3490139) (lf 138004682801220)) (node (lf 15369281699) (lf 15101304989) (lf 117659287601196) (lf 15369281699)) (node (lf 1507492) (lf 136355080093896) (lf 105565330604086) (lf 1507492))) (node (node (lf 1302673) (lf 125907840311429) (lf 3252619) (lf 1130525562327777302)) (node (lf 2214846491) (lf 712787) (lf 3457393) (lf 1044942878038360132)) (node (lf 3154485291) (lf 1153045214564942032) (lf 125357748158536) (lf 3154485291)) (node (lf 136902151184567) (lf 24696913968) (lf 125358553464916) (lf 136902151184567))) (node (node (lf 14026940557) (lf 7047028805) (lf 3260687) (lf 138001058627616)) (node (lf 14966579351) (lf 16577716439) (lf 3506557) (lf 14966579351)) (node (lf 130303739076749) (lf 13134604255219359170596) (lf 112160655638556) (lf 130303739076749)) (node (lf 4362592311) (lf 991349) (lf 9150611981338590085174) (lf 4362592311))))) (node (node (node (node (lf 286739) (lf 516151) (lf 8121147479) (lf 8412724216084984234060)) (node (lf 14027202705) (lf 14027399365) (lf 3293463) (lf 1130494776941264932)) (node (lf 10625612834976808796176) (lf 8120885333) (lf 3441023) (lf 10625612834976808796176)) (node (lf 1062946280693858444) (lf 128108474179749) (lf 136349911810076) (lf 1062946280693858444))) (node (node (lf 10000343173) (lf 1153027620231119008) (lf 1693419988264583272) (lf 1130517864806744072)) (node (lf 14295408773) (lf 121510062301381) (lf 3506491) (lf 138004682588202)) (node (lf 11208532131) (lf 761941) (lf 1638472) (lf 11208532131)) (node (lf 16040583343) (lf 8121032807) (lf 8412670146501176623132) (lf 16040583343))) (node (node (lf 1155085) (lf 55531042086981) (lf 140754267504860) (lf 1130494775867523092)) (node (lf 18143888236565) (lf 5436448841) (lf 3424613) (lf 7674728314962298044424)) (node (lf 1368103) (lf 6510338135) (lf 109963377180726) (lf 1368103)) (node (lf 34638307581975) (lf 199018181902378) (lf 112163608428616) (lf 34638307581975))) (node (node (lf 1140957193) (lf 8412670172895966150788) (lf 3211529) (lf 1130496975293464602)) (node (lf 4228112407) (lf 14430134419) (lf 3408249) (lf 4228112407)) (node (lf 1417261) (lf 1153045214430625952) (lf 125358553464916) (lf 1417261)) (node (lf 4228210715) (lf 974899) (lf 136354743648356) (lf 4228210715)))) (node (node (node (lf 1597573) (lf 105015575691422) (lf 974903) (lf 137997837049864)) (node (lf 10134659219) (lf 1663051) (lf 3178789) (lf 1130496976098770982)) (node (lf 123705863954589) (lf 6510256201) (lf 100066027552796) (lf 123705863954589)) (node (lf 3154468903) (lf 1044961022799544484) (lf 9150359765465805717532) (lf 3154468903))) (node (node (lf 11074117765) (lf 5033730115) (lf 140754200477880) (lf 1130485979237498892)) (node (lf 1252047977422446610) (lf 130306155323533) (lf 3522881) (lf 138004682637360)) (node (lf 15235080355) (lf 6510321741) (lf 1835104) (lf 15235080355)) (node (lf 106114751783085) (lf 66527500738633) (lf 9150620974244193681436) (lf 106114751783085))) (node (node (lf 112711552966797) (lf 125908377182403) (lf 210014640521278) (lf 1130491477466808342)) (node (lf 86322065875085) (lf 123709085556881) (lf 3391851) (lf 8560054939110678544396)) (node (lf 1324114369164197927) (lf 123710025162911) (lf 123157516910646) (lf 1324114369164197927)) (node (lf 105015642742935) (lf 130307430383788) (lf 136352864600136) (lf 105015642742935))) (node (node (lf 3288473609) (lf 14362935490) (lf 3195149) (lf 1130517866014703642)) (node (lf 10805829783) (lf 120960574963908) (lf 3187075) (lf 10805829783)) (node (lf 33538124898341) (lf 15504023779) (lf 125358687682646) (lf 33538124898341)) (node (lf 532541) (lf 2056439) (lf 7379562420672666271798) (lf 532541)))) (node (node (node (lf 106663500726404) (lf 1441187619047702560) (lf 16712130791) (lf 1130488177992351752)) (node (lf 14161207443) (lf 1663170) (lf 3309863) (lf 1130514568285077542)) (node (lf 864779649745649808) (lf 6376104011) (lf 116558702215196) (lf 864779649745649808)) (node (lf 11879702695) (lf 13208400238713586335782) (lf 7527136358968959959068) (lf 11879702695))) (node (node (lf 13221798021) (lf 15235326147) (lf 761917) (lf 1130496974353940492)) (node (lf 100066162565266) (lf 8707800064226900869260) (lf 3359067) (lf 1130517868430622782)) (node (lf 1315075282931302404) (lf 6241755165) (lf 100067101294636) (lf 1315075282931302404)) (node (lf 105564995960976) (lf 136904835915977) (lf 116559775957036) (lf 105564995960976))) (node (node (lf 253969) (lf 117111478853765) (lf 3162371) (lf 1130507970141470742)) (node (lf 990878240020267148) (lf 114912656949392) (lf 3375473) (lf 8560081973902582349860)) (node (lf 126456052433063) (lf 1843297) (lf 116561655005256) (lf 126456052433063)) (node (lf 1107989974220062870) (lf 16040902830) (lf 126457528238156) (lf 1107989974220062870))) (node (node (lf 9731940489) (lf 15436792002) (lf 3162383) (lf 1130493677161185312)) (node (lf 12819095707) (lf 120960574849172) (lf 3416479) (lf 12819095707)) (node (lf 97318390292621) (lf 15504007331) (lf 94568469331996) (lf 97318390292621)) (node (lf 4362575901) (lf 2056403) (lf 8412670160794827784246) (lf 4362575901)))) (node (node (node (lf 2483101701) (lf 106115691323553) (lf 16577781943) (lf 1130500272620437512)) (node (lf 10537312403) (lf 114912724082829) (lf 3359031) (lf 1130507971483648042)) (node (lf 1008911880453062800) (lf 1558297154291384346) (lf 136349911810076) (lf 1008911880453062800)) (node (lf 12819226795) (lf 9076870068535266394278) (lf 7822338307344378200092) (lf 12819226795))) (node (node (lf 145140366835721) (lf 1613893) (lf 2056413) (lf 1130525561656688652)) (node (lf 10604478619) (lf 5436465227) (lf 3318163) (lf 138004682850378)) (node (lf 11611185285) (lf 14832804045) (lf 123156845821996) (lf 11611185285)) (node (lf 1507476) (lf 136355080077512) (lf 109963377180726) (lf 1507476))) (node (node (lf 1433745) (lf 8412670172896167502018) (lf 3318163) (lf 138004682424342)) (node (lf 2214846487) (lf 14430150867) (lf 3482023) (lf 8560226106682844512324)) (node (lf 368683) (lf 1013431976714698912) (lf 136352864600136) (lf 368683)) (node (lf 16711688377) (lf 202317119488048) (lf 126458065109076) (lf 16711688377))) (node (node (lf 10805715081) (lf 4899512329) (lf 3293455) (lf 1130507970812559392)) (node (lf 14966841503) (lf 14967038103) (lf 3539325) (lf 14966841503)) (node (lf 792728653582860428) (lf 13134604255219358924836) (lf 116558702215196) (lf 792728653582860428)) (node (lf 4362592303) (lf 958565) (lf 9150620988537844842550) (lf 4362592303))))) (node (node (node (node (lf 1161964990027153412) (lf 105565935550638) (lf 8121147447) (lf 9150621000632472748108)) (node (lf 1204243) (lf 15638012101) (lf 3178785) (lf 1130500274499485732)) (node (lf 10625756950164884652048) (lf 6510272585) (lf 3473791) (lf 10625756950164884652048)) (node (lf 3288719403) (lf 130307497435301) (lf 6715389547731715719196) (lf 3288719403))) (node (node (lf 11074084997) (lf 1153027620231053472) (lf 141303956185273) (lf 1130525561388253192)) (node (lf 954848892909928580) (lf 130306155323589) (lf 3522875) (lf 1130507971886301232)) (node (lf 11476967587) (lf 761933) (lf 1671244) (lf 11476967587)) (node (lf 1450033) (lf 7047274569) (lf 9150548916650155622428) (lf 1450033))) (node (node (lf 9887652997286160605188) (lf 117111478853827) (lf 7986733119) (lf 1130507970007253012)) (node (lf 18143888236557) (lf 6510223437) (lf 3457381) (lf 8560172030501967134728)) (node (lf 1324087980348203042) (lf 794719) (lf 112162400469046) (lf 1324087980348203042)) (node (lf 11437512784544503578662) (lf 15906676941) (lf 116561655005256) (lf 11437512784544503578662))) (node (node (lf 2214731789) (lf 8412670172896167501956) (lf 3227913) (lf 1130500273828397082)) (node (lf 6375596055) (lf 6241820741) (lf 3424633) (lf 6375596055)) (node (lf 26941055131685) (lf 6913040483) (lf 126458065109076) (lf 26941055131685)) (node (lf 1414164371881738282) (lf 811091) (lf 136354877866086) (lf 1414164371881738282)))) (node (node (node (lf 1335443) (lf 1581121) (lf 7986798679) (lf 1130480481410842632)) (node (lf 10403094675) (lf 630859) (lf 3162407) (lf 1130500274633703462)) (node (lf 123705863938193) (lf 8120967253) (lf 105563585773596) (lf 123705863938193)) (node (lf 4228243499) (lf 1062975421309026468) (lf 7379517370382741323804) (lf 4228243499))) (node (node (lf 13221601413) (lf 1614019) (lf 136905708339384) (lf 1130488178260787212)) (node (lf 1252047979033116695) (lf 130305886822541) (lf 3547567) (lf 16846274744)) (node (lf 15235113123) (lf 6510321693) (lf 1867876) (lf 15235113123)) (node (lf 106114751766673) (lf 8121032777) (lf 105564659515436) (lf 106114751766673))) (node (node (lf 774704907479523460) (lf 117111747322053) (lf 17249018081) (lf 1130494776001740822)) (node (lf 88521223348365) (lf 123709085524113) (lf 3441003) (lf 8560081960708442816524)) (node (lf 127005875298467) (lf 15034212566) (lf 125356540198966) (lf 127005875298467)) (node (lf 1107989974287311014) (lf 1958118) (lf 116561923440716) (lf 1107989974287311014))) (node (node (lf 5435957257) (lf 15436677314) (lf 3244301) (lf 1130525562596212762)) (node (lf 12819112095) (lf 120960574963860) (lf 3219847) (lf 12819112095)) (node (lf 24741897609229) (lf 15369789635) (lf 136353804124246) (lf 24741897609229)) (node (lf 499757) (lf 2023651) (lf 8412616117599299239990) (lf 499757)))) (node (node (node (lf 1089541) (lf 1441187618913386528) (lf 16712130775) (lf 1130491476527284232)) (node (lf 14161240211) (lf 1679437) (lf 3178801) (lf 1130525563401519142)) (node (lf 1008894837821505680) (lf 6376022091) (lf 117658213859356) (lf 1008894837821505680)) (node (lf 12819243183) (lf 16040927463) (lf 7527172387765978988572) (lf 12819243183))) (node (node (lf 1122313) (lf 1663171) (lf 208914994659388) (lf 1130500272888872972)) (node (lf 117658348609682) (lf 8707854109071898132620) (lf 3391835) (lf 1130525565012131902)) (node (lf 11611185315) (lf 15101305045) (lf 109962706092076) (lf 11611185315)) (node (lf 450611) (lf 136904835899593) (lf 125355869110316) (lf 450611))) (node (node (lf 385055) (lf 125907571875973) (lf 3187075) (lf 1130514567211335702)) (node (lf 990879889489035404) (lf 123159329702032) (lf 3408241) (lf 8560081977201117233194)) (node (lf 1035927981531652258) (lf 6510223393) (lf 117661166649416) (lf 1035927981531652258)) (node (lf 12953526455) (lf 7047094321) (lf 136353133035596) (lf 12953526455))) (node (node (lf 10805715085) (lf 1646665) (lf 3211535) (lf 1130496975696117792)) (node (lf 14966579355) (lf 1761367) (lf 3441021) (lf 14966579355)) (node (lf 95119232770189) (lf 1035953273856082082) (lf 100066027552796) (lf 95119232770189)) (node (lf 4094009373) (lf 1859795) (lf 8486466144289054965814) (lf 4094009373)))) (node (node (node (lf 4630585349) (lf 106115288670369) (lf 16577650871) (lf 138001058430984)) (node (lf 14295408787) (lf 121509793849541) (lf 3359035) (lf 1130514568553513002)) (node (lf 1335331) (lf 1558296054108602394) (lf 1409068) (lf 1335331)) (node (lf 16040452267) (lf 1908841) (lf 7896125283639350624284) (lf 16040452267))) (node (node (lf 9664798852) (lf 46734412161093) (lf 2105581) (lf 138004682342412)) (node (lf 10470252690) (lf 6375989323) (lf 3514795) (lf 1130525566220091472)) (node (lf 15369347237) (lf 14832803997) (lf 125355869110316) (lf 15369347237)) (node (lf 12349374612) (lf 6644391979) (lf 125356540198966) (lf 12349374612))) (node (node (lf 1433759) (lf 7822338331541218279556) (lf 3482023) (lf 1130491477735243802)) (node (lf 4228128799) (lf 14295916739) (lf 3359091) (lf 4228128799)) (node (lf 11678351531) (lf 1153045214564941984) (lf 123158993305676) (lf 11678351531)) (node (lf 136352328261814) (lf 958547) (lf 126458199326806) (lf 136352328261814))) (node (node (lf 11879456905) (lf 7047094345) (lf 3162391) (lf 936836691275677728)) (node (lf 8191210140627843104918) (lf 1108007568553951382) (lf 3359103) (lf 8191210140627843104918)) (node (lf 1062946280693907620) (lf 128108474425509) (lf 123155772080156) (lf 1062946280693907620)) (node (lf 532543) (lf 958549) (lf 8412670170690432434248) (lf 532543))))))
set_option maxRecDepth 524288 in
private def p13807 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13ca3b4c00900461d9e06b80be839b016c0e6476587a619ca3b1c3d30cb912de2008424895313d425b449f8e9a127c28084a889cf13a427347618cd21c9432a44b189ea12c23afc1630d391d7608882268eb7123c3acc393079d1d5e11b86b28eab05840af800f00be03023a9c3a30dd91c9607987248e9f006400d86390c8e033604780cd017d1d360db820503d1054603b81508e97069402a43d187360f423a3c18703121a323a2c2bf0e4d1cf604782c28e3b016c38e41a5834a0f4a39dc2370d3d1ce600c80488e6f01b4034860e8e6b13842334731846e188a395c075007d1c9e11b86948e4301640c080b08e3f01cc02c46ff8a02127a377c07100da185a360c01b0071137e1f680ef0e9a074c10643eb87d610dc37784de889b113427fc4370dde13fa260c6e309811afe14e86be8d770dec1f5873709811abe016804e892f047c0b1448f8246052222dc19d02c5115e0658678853b0bf41a94285846e19aa10ec039000202aa0e6c025007d072e0c08058835f138424041818902138423c4151819e1c7208ac01d00d602e601c805780b21c84231405588761cf405c80550342015c0bf812b02c5015e02a80570d5d019e107810480af08640e4820680ab02e4345869902421cf40b2843b00ce015402b80d90e4e1a0c10e86ad02fe0674106820b0386083c37f40678d3206bc08a86ad032e0604030873d00ce05d4352818d01fa1b0c38d805908f2116c2488729038605420c0c067022a1ab410e8683035e01ac39841518e6a081a08ac0b90d161a64090873d02ca10ec0d3817f033a054408a80710d061d343574151833a06bc38d806101fa1b0a08ac18900b21c8c23c820f08b6081c24881c3028d02e6033873d02ca05dc0bc86a50d5a061c05c80d901fa03bc36186830e3601c402c847908b612440a886990e461ca410781c3040d02e6033873d02f21ab40bb86a5030e059421c8181018602f433980b90342083410581c9039a083c114865d0e8e0384315806d041102e60c080c3035e1abc05c86830436045205cc0670e7a05e435687470c5601b40bb86a50d32048c0c080c3017a19cc01681af00a2061c0b287270396081c10781ab0e3e125c360845705520a7422a86bb0d7a007c11680b9000d082638f87230d821c6c395415183420494104815083030a140e180670e7a05e435687470c5601b40c0868302ee1a940c381af0e72082c08a81a1019e1a6432487290036123c22b846300711ce60c0873a8197032c05e428583021a0c39c8206830306043a3862a8303019c39e81770d4a06040d08699024605e435681870396081c10782848397019c39e81790d5a05dc3528123030e070c3a281ca8e8f019c01681af007d1bfe0d586ff028d060608080670e7a05e435681770d4a00b40d78439041608a43a3803f0c55019e31f873d030208743418067032e1d3c35287530eaa03f407c80f50d86197433980c701161c6c393874b00b2063434c8151038602ac23f8457090e0d1c08347558e7a06040cb87548ea71cf40c081970ea61d5639a820a8ea7003c161867300261d4a3a7c73d0302065c0b1800f00260b0c339874f04161d4e07e82950d860c6435e474f8e7a1cd40c0c43b030206140ce8750835f1cf421d805b00ba082c0d7874f030206143a8c12702c51d3e39e805b00ba082c0d786ad041e1c5c0b2843900f601dc360868304521c9c0e4869903121c7a10ec0ef032e0874105474b81161d2a3a6c0ef0436082a3a3c0710e4e061c3a380fd01f203d4361865d0ce61c6c04580590e9711d423c845708b6121c24081070e930d140564747830e083410581c9041e1a640918284858703d4060428580e21c9c08284870912115c22d8475091e119c02c8149007a00e41c982c3003e1b0414286ba8e8b051c247845708c601b43938745000200e23a2c0ab028e1d0e241874189a6124a39fc0ab007211fc27684628e7b147c396815d0d491cee341873984361aba39bc50109bd1cd610c86ae8e670c6438c47318c561cbe011803e88fb13d4266445d892a016422e847c8e5b06740af472b86b21b0a393c0d901b6037439347298246051a0e5c1cb0cb91c9e32e86730e4b024c06047238356016424b872189da11d238fc0730356125c22b847500b20af438c471d8056013a38dc2bf0e3308dc35e47158e2a1a2a38bc05b00ba083238ac12502a11c4e0d084db824a054a22fc45f09b51c4621e83f504a60bb2372c4010dc908260e486ae8397072c35742078412017c103412d825a0fe2387c3b5085112a6254821488c3138c23084ff08021132386c41903b210b20edc41908a2076c216470b82520052384c2dd067e028c177449d8a021272252c4bb097e129225ac50109690dde007801106ed0ac619e83c704b20ac2383c44f0851135622483d909fe140426a47058712110c17647038012004412f4237846e0a52380c44f08611bfe24784ed092d1bf61fe837d0df710dc26284e909ed04a609483f88df30fbc1fb82fe8def105421746f580fa00fa08ec08d014d046608e805b02310a1614286f3845e09ba1acc0f106b20d42109c437042613cc27a84aa8de3050409d80148ddf140427846ed87f610941bd86eb89ca130e27a84c28dd30f2c373c33908891b96212844b09c61b8e28084fe8dc30b7c17080148dbf06dc0fd81ed03cd) (ReplayFast.packedGroup 6 0x124c23440038006017c1e980548007000c035800101b2001c00b8067003e19a4353808b0ef606bc23f80c3018e13b4066863908c600ec357801d0d11007e00b80d9000e01ac24b4017800e0004001806b00be198c349808b003e06bc00b8632800f0004001806b00be001c3318693003e18cc01e801781860314322871d0072005c3228691087606e40bf404580be0f4a01cc16502ea05dc3478685031600740d580390e6a126201ec01f0c660004331800300d6036402f81050916080c0f284d30d1a126c0af817502ca06ac347401f8002198c001806b01b2017c063810509160794269868d08e2057c0b28019008d005e02f817503ca1a32003c101000201ac06c843d08720714334815b0116005c06180d3015e0414113848909c211642338481015a0bdc00f803b000e09dc115826c803f016c02f801d02f21a2200bc1c502b601ac05480d900b6033408386b50296005c00c801d003e18e434486b1009e01443578165054606c43598189057a1c8a001c06b0152036402d820f0006070c1038045038a02bc066815b020e1ad40a580170032007400f86390d121ac402886af054606c43598189057a015c01e414b800219a40458101015203fc03580d9087a10e401d846309da11fc05682f706ca0d3a083c0cd000219a40458101015203fc03580d9029600ec23184ed08aa11fc00380ad04560bdc14a834f0d660d54083414b80b6005c00c801f0c72052c3584107800219a403580d90076118c23384ed09c211542448007020e08b40ab86b082b7017c08f81230ebd033613b82810d6a033413e86b0819b0004334808b00d6036402d80cd015a11fc276846b090e055c083835505a60a5c15487390c71055e02d80c5018e191c31c802b02970aa402840cd85ee0452057c0010386081c0e28669011601ac06c80c3019a041c24484e108ce120405780ad04ee0bdc13e86b1022b08bc13640cd887a040400080d30386081c0e28669011602a407f80d906aa0d3c17b80ad08fe13b423180af04ee0d5402d83570d6a09f416982a90d6102be035803c808b083c00181c3040e08043494003841e01ac00080d9008a000c331877b08fe120c27684d308c611ec0578059019a1a1400e8038819b01ac02d8039002e006431986af009e1a3c0bb8746815f1d1434b80fd0d2608443bf868e8007000406c805b00be019c00181b50ccd000e06c8067000601ac3bd847f09da118c3b68637003200e2033c06b03120012022c045087a040400080d300070364033877b08fe13b4231848309a6124c03580d900be001401c8189031a000c00e8687029605d41c983d50d49019e035800101b2017c0028189031a199c0ba8664808b000403580d90cc61dec24184d308f61c9c06c83190d2e03f434981fd006f0a4402c40018e7e017c0d9815700021dbc02f83d30d49000603381150ea203d406c803700021d3c055818f039500de03381150ea203d406c805f006e02fc00780870156120c269847b00b2063c0a9839b0d7100de0758037008a19d407a8045030e030c0d981150ea203ac06c805908ea11e406684ed09c211bc243848102d602bc0ad8678830f063c0c386a6808b030c0d980f501b2017c0228067019a01640c7864387a61ae2066c1150ea203ac06c847508f213b42708487090202ac0578089019a056e1a48106819b18c4066864280cf03ac02f806b0f090116061876f01d603d406c843d0872011403280d708de05940ad816f00b211d427684870ef2019c0dc822488df019408a875101ea0364023877d08de11b413b84e109de120423b80af00b20bdc0c786b9073609ca0d9c0f70e8504560d980f7022a1a5c3a1c05f07a21b0a08ac1150e7f06cc38ac05f07a61a621a2c019003618cc0668644822b017c08a815787a61c6a08ac1c3022a055c1cd81c300be1c520abc05f02ae0f54092868a822b1dbc07580f501b2017c1e886b90d061a940c7811483671d440758037068a06cc33ac06b0dde19e20d9c67501b206cc24bc191000911a602f8729028e125c33b4005843a12f424a8147000a000c39f43458cea03dc06c805f036606443a18345043a12f424a8729028e125c351421d88d2121410e47438366064433a80eb01b2017c03580650c6203340ba86430cee0224394874301550d160d981910cea036402f834509a611ec249814d072601641ea871a868b19d41a280eb00be1e120d9c67501ea03ac07b80d90e9e19f435b806b0072118c23384ed09c211fc24481b2868b122c24180d9036702ac0578087068a02fc061810682f305e40d9478587a61a0a33ac6750ea11db602d805f03691d4602f876c8ceb03ac07a805f038a1d3c33e806b0072118c23284ed09de11d4236867503120634353869d0eaa05d40b181650c72003c02380c3017d19d607a80eb0cfa01ac07b86b701b208dc35982bf00b106c635381c50ca5019e06c805b00be10ec0c1867500ce06c2343c6870ea21a6a3c1c6730f030794352417582ea057a3bfc699033306641e9477d80ca011c01d873508dd1dee04580aa896f0fec25b4779887a06540d8805b00f202f4060808f01ad1dde21d81850eeb060c3b9c19302c5128627a84a0835f01ac06e8105015606bc2444771804a1bd2239c4bd08e51abe03c81790d5d1dbe095819b02c51db639287628ed7109421b84e509ea)) (q (ReplayFast.packedGroup 6 0xd4c14e814905ee195424a808b097a12140564041804e010201cc045087a10e401c40038cfa036c35b82bf00061a9c038818900b211e427084910d3a1a9c0c4875a807700ec0338783000218ac011c07d0092008c01f406980d205cc39140238016008c3bb816080cf00ec35e806700be006401d878102be1a0c0b280ff01c61ab4108807105221c8a033c03b0d7a006401d86ad00d6019c0378001000a185a037c69900e208440718001087a10e4315835106a60bdc1b2807509121384240814d011601ba03ac35500ea008c08480c301560142033c0ff06a20d54341821100e2038c03380c70c7d01ae01d83190d8500ee00180450076079434f403d874e135201dc03d007607941ac80a88077006407f803b06a20d5403581e5010d02ae1658040810f0004002861a80d70794071869b0c6a19dc06380690422019e08480b9091500f600c801b007a00ec033806a80db0af438f406b83ca03fc34d86350d4201a415e80cc80cf008c37a4049804e1bd201ec43d087200e401dc1e5015100e61b28350803700040f2861a803300ec00d80190326058c03f8038807700640c983d28073002c01f4019833219cc00c81e500a900de22381e103c605da00dc0010c5500660cc86a4800b008c39540018e9600143ab8005000205d43494001807600143b08669000203040478647017a030c01c806b0e9e1b0423284ef08da006407380dd0d6e19f407d80cb0c720a6c024401980720014353803b0ec219a400080c1011e191c03586c108c613b423f84750312021c02c80ad057e0bdc1a986b6800b08dc002815b0e4a047c0028719000a00643b7815b00020304047803900d600f401b847509da118c3608648803300140ad8725023e00e4002801902b601ac39280af000a006401c815b05220004060808700d61c9402c847909c212040554005826a00e401d8001000a1c9405e80c10186023c1e9819f00ce039407480df00ca194c32086510c9a006c06583590c5a055c0b582810ef9019e01c80050e4a000403580c1010e03fc036835305ee019c3278695015a120c05cc4d308f600da033c067079d02c60ff85ae80cf0004036835305ee00e4002872500d603041e9819f010e03fc1c98107091e048c24a8067097a1214148865700df0714058406d8072001403580ff00da0d1434b8745017101b601c80050e4a01ac1e9819f01fe041c1e7806f02460e4c033848f057e125432d84bd038a0872002c0ff00760004333866300da05e41a982fd0c96039400241798076000c33281230cce01b4032866f002e001a0bbc317062a0faa057c69500df001432b406b800201ac0368457015d007e0c3801f0d3500e60cc80550332000401c819500de056a01cc199003200040ad8725018201bc04381930cba1a9434c80e5038a02ac01c848280df10f4037415b807619ca055c65d01561a6208fc0e50cb902ae0e280aa80df02f4060808f00c201e404180d680cb0394074865b0e4a19ba031c29d0ca9015e1fd86e48077000402b80650076018c035806d00de03ec0ad819700c100ee08f8177034200ea0bbc11f00ca04d435c411f80ca01540d2806503321a9c11b80030e8e1acc148811e82eb04d402a411f80ae00041a982f700ca0a7432a808b01c201640c080ac81f71ad41ac867c80cb015c08f806b00da0194037815b03ca03ea0adc67906b21aa207dc15b06b219dc07d863082b718ec07d86a0823f079408f41578d7e19620a6c29d0cb9052e26684f5028f140c224411f846e015c08f86bd05221a943b7869903f200640718001053a19741a9808b038a0bdc390411f823e04d60d183d2823f0004071819901fe0a74001868d020f1944002c1c5000903fe0c581910d1d03361a982f701c60a74001868d0ca2022c0e2872080af015c06640fb832605d206cc08500c1015602a86b8815f01b40328636800f1d640034057815e069402b40af83ca000c05740678726001a001c19f07a50006001805f00020f44033400180061dbc00080ef01e2015c0f280ae819b1ccc36140018006017c00080fd019a0f440f286b8819b1dbc1e886a48003000406680ff00aa000c02f83d0819b000c3b780af01f2079402bc0570d6d02be39d80a986321a8a033c0010ce500f60c786a480770f4402a401f830e062c34e400380be0f4c001401d8cca048c0034017857e0a12001c00301f2005c00cc69903221ae200bc019000603e400b80d900be1ae4361871b00b211d4276848d003e1a940b1815f023e049c0b2868b003a04d200fc00103ca19ca00cc00301da01ac341400788ba0522001c003000d005e00180fb000f017c3b1400380061c5401d803d000e005c0e28019011607140c8805f03ca007c0a681470726047c1ea81630d49007e06c8495097a12141a580b080330064355400780061c5400f80070075005e00b803c800f06440e2806d008a00f400080d900be001c104878302ca057a01ec00100be1d9201dc03b0079007e00180a90002017c0ff8067003e19a426f865e80cf03c407e867c803f017c054800303fe007c01d8057846e0c64359403d80be190a01dc0030152017c26f8784800f036400340398e821ca200fc6b709be1a0200cc19100be079405d86a302c6057c0ba811f02ca18f40a380650032011c2398494802f07140c880d901e2001e3bd848309a6) (q (ReplayFast.packedGroup 6 0x115e19f82f488ab0c24189855688931564185856a888f0dc4098411b81a2035403b811a80fb0a3c03e4437876210ba219c36d04dd10960cc84b687db0e941ec437d878e0df21bac41d06ea0fe2027c02b00f2013a1f5c41b07f10f861f0832d065e16821f1c3350afd0f8630283350b51068e0d1821487af105c1fc43d5869211221e9c36708061d4a1e8c10301010efe1b486fb01150e4e02e83928737102c1a5844c83d712940f54397881a0804225439382c6004c14a4357874a0d841ab850486fb0944108437b86ce0e840d8437988fa0d8e26b83d886c3102422442e585ca0fe21aec251071d0d66039850708950d5e27384b686ab01a427284b6869f0da41a2417782ee022a1a2c4010dd90c660c981b4844b0eac1124317861a0c042ab431586121582116c3a3045902fe04282d4816b0e840c54093812602d205ec0bf002202f414a80f500050bde227805885d3110c21f835a829704440a542d3832a055215fc0fd06a10af628a85110622147215cc33705dd0aa6194851485370eac14d42a3874a172a14ec5c905370ebc2f24291848a090c2e2428986ea005204bc097018108b62018367045a02b210bc1a903e6085a142c15d0dbd09de23084b684cf0db41c5425d877a0eec1b6838e84830cf408f423b87020fe20a6c2dd067a053211cc13f037508d61fb8130846708c41494105820a052a116c4e5098602a2115c41f07f10096012804284530b7c1304225848608561b480a882970cec1b0407d868e01f41f383e302960f0203ec34700fa0852108c36d0421056e1c58389006a056a0bcc36902f20f0210ec09f0381085619183470635084e11181a707b508461d98388841f0b141ec420b85960d92104c09b015d080e1a082b683fb01b403f874c83cb0cdc08f41e387f6081437241cd86d2022a0e5c44301a50716032845f07b1070e03984a28363019403880a8820f041c1e1419b83de06c2095c19b0256054a0d9c5db0b9e09042e341b182ba019c37f81e6825f04bc1fc41af8812112a0d5c3a90156068e37580ac833f0b8c17d823b07f106760f981a9042506661ed819788be13aa030c19d00c106461b9818f883a0fe203ec07d0a1212e403983c107c211220c6c341009a035a066c229019a0d920c5c3670115062621983670d75061e19b80fa83030cdc176417b85da0fdc1c44179815205de04384ce82eb0974006826682cb00bc151815b8462097a0abc13f0381053612c82f28293107c0e8413584a6049616e82f08247094c17a412188a60d6a08fc2dd05dd043e12c838e821b114c08882248217094c382410986e20dbc00a410780de019a082c10f021a018207fc0a3038103ee229844481e700bc02840e98676035a073c3cb057103961b1844106b902d607980b481c708ec11c83f8816302c412f40e185ba0bb206fc2210889037604281b481b70cf422240d9832e06d2066c19701fa0362065c05d00b6082a064c22f04bd031e0098260818708bc13a40b9845e0982029c07b0552014a040c06d01020852058c23504660fe2016c02d02f60abc02940af87fe0ba2056c3fb084902ae1fe837c81530ff41bc408b87fa0dea044c4e90991021e27484c480d313d40344081895e12b203fc4af094d01f625f84ba80eb12fc259407389ba1342038c4dd098d01be28084ca80db13f421b406b89f610da034c4f3086d019e278843680cb13e421b406389ee10da02cc41708590006000873080ab000430d40478002185a020c0010c2100ee0008614806f00043104023800218a2010c4530dcd007e1e5817e803b105c2144019802209ba00bc0390006065c10c820b00b606d2001c0170006000400c80eb0182002437a86230c4203ac05e80c90186032c39280010c3a184c39b860f0c22062c0728021003a011c23684ef08ee01b402c8625057e0d64313401d800205940b587550c35006600180010076000c0008023002e00743b7801f0006006439280010c3a1bbc309861701ca084401b86110112010407b8627057e016423a847909da138424384810e92042a020c0010e4a184c05e80c3020a122424584e109a6120423d80ad00b20bdc15f83530c4d00de000861b0c1a023c06080f7077e00dc313401d8006000400e803b80321882011c0190c450076001872507da075421c8017044e008c00cc03b003a10f401f872b00b6006201dc08f039a0302011c7250002186430e86130c2e071410885ba802f000c00b80eb0182002401140398002187a011c083007e001200ec025087a1da200cc0d70179005e001800500fe10f401f872f001200943b340058002066431540038006001409a8672800b000c0028174800f04940a1400580061dbc3c08135000700640018007000a19cc3338359003a19b2002c0070006006433480ff000a199c00086150876012401186610cca05fc0b380b0800b19a403286670cde005c0008615041e01243308069000a18ba003c0030cd6006433480ff0cce197c33986690cc60a4403880df000d00761eb83cf072e19c2003c3d3079e067c1c9801c8007006401d86b30006015408086930d4e0004310803901e203ec00380490d11001e00380e100c5001e0908073057a0624003403986321ada001c03b00321acc02a86a70cfa1a4c0c480010c42000c01c808105120104344812101b60f4c1e7805f0726) (ReplayFast.packedGroup 6 0x35c06a402f867e0bbc17a82e105be0984068802f01ad03d605180ff08ae0ae401a822881a311bc130409381260342077c05f01ea03bc2dd8105055a072a2e4c00b038116ee08d810487b70f2c026818280e3117c03883da8b5f0ea42f84179851e05e20a5c2c10686052a264c1ef0aa103ae1dd838a81af03ac06b431981421322041c0830631167e04680b6812b025405b40b5874202d22cec3c700410c6e1a1847085330a6418d458d814e07021f8c70707e20ae20c2c04d079606122c4c41508590f0619483c08ae30d9c1d080a888df00cc237437b87fa0dea2b5c1ef03e216320bdc3b704a610a421f844102f50a7626282eb06b50a6e14d83a905390a6e14d85cc8ad30cdc17a45578dc20bca1e1c59d0b460c142cf4199840207d40404167815a139423e819902ce0f0a1f1c32d07c515461fd876a836706cc36d42d78a921544182854a810b021416b449f88921572087c33d07ee043a245c3fd091507ee0fd849e87bb0b1c1ee431d863a03b2256c2dd0301040608084ac87a30cbc1e844f5871e0a1c1c543d588160f52238c45309e9033e052847080ef033c03b44e985ba13a225cc237034a000a185c30b097114de1b7843286b700c438542a5889e0d6a145c3ef07e614da086c2a501bd030e061828a819b114c19d80cd021911e619480bb08f106660cc80ac86ab0fec1aa44f5867613d22aac1f700c512f60fa806286c70ff41ff85fe842b0d8c10a430b88ee0c2c25e44778aaa0c142ab4317862e11da096c1d103a60684096456783ba06ea279c36709e5158e01980b88ac30b541b2429184a2138211fc1ef03da16220d9c2910366174a007c0e304d9002e005800f014d06ce0d98291047e1722148c29103650dd60ae845c83870f0c0e181e6832306441ba4539821204fc283407780ee014601580508a6f038c1384009801e00240a14027804e010a279c245015111b61b683b308d91306260808a829306ec0a4813d0166005224cc4f30acd05ae0b586cf0d96059c3664315862a12642b14315861e0c5228ec05f02a514561b780e3045e10ec1c7451185ba0cf2284c09d02ad141e1e4838e8a0b0fbc1f8810a88c708f414680e682e705740db820503de079a055c1c1047a02aa0b7c13d014a07020b5c16b0dae05bc36a416b82e605ac369412d825a054a025c04b01ad118623184608a0300c4053429f853e037a27fc32b065e15f227ec52d0a46040c28543eb85ba0faa27dc25301c1048e19b812285770f1c1c442b785760adc11e828d02f113e60c1807900a113de0fb832f00d113d6088835e89e70c3c2b844f1883a0752038c1a700e1031e00580c689df0f2409f826689db0f241c5433d867a096417644e983ca0cdc01982ec89c30f1c1c844df867e0bca26ac3a10812135226bc3ff066601a2106c20d0bca0e842f34197832e0f72106c3a9074a178a0f4c20d00ba0b5208dc05b05a903b60db81e881a3046c07680d08983075c01881bc885f113c00e4213882e10ba0d7c4bb0a81062e1d281e2816b062c05a84c303f2135c10940b5835e130405a44a583ae06f21e0c1f100d1022e0eb81ba80e30da4038807309be022a14ac295044e069c212437986f20f0218ec4a50639065e0cb80ac89bf1234099815902fd0846129821081cf0134073420b8672082a0a5c4530295043e1e3810e82730f2409c42b5846e000a159c2b508860aca26ec3fd00d1134e193806289a300cc38180a6815704cc05541ad830a060c0d68162899f0dbc126838881d30444074413986e204e41c540eb81d60302263c24d05be0bca172c41b05c912063a580028587064c0af40298052010a14ac1f900ad049e09381608463034c06b8295011e1cf401980030462005214ac013001e0b0c14a800281f3074c0e780f9016d08ae11584c7090113360d0815288ab08140ff85ba889311542244095812a0fe2265c38b06de0dc40e084c9813a0052029c02f00a503c6078811a898f107c1724475827e061218bc31708e902c601980b0898b02441fc40f181e20342073c34101cd0e6e193839a85cf10041fe81a305ce0d5225cc4b90ad112fe29c83110a6d12f61888560897714e4182853a89731574181856e878b056414683c4896b08bc13844978146125a1e6c45307990d8e26183628967114c257c11106760d921e6c3cd088911e623c8066895b0d0c1af44a7882a113c387420b889e082a251c20109fe06ba24dc3a100dd0efe16f826c86e7106c1fc828986e60a221bac37500290736009814282db0c24295416985c60dcc1f5406f87fa05a40348067077e135c03783db02ce12320b4c16909ae130c23e81cd02da123224cc3050ad5125e0ef81bc892b077c0dd4493810e02d223bc4770bb1124622881dd00b1123e05181bc82ef04cc0dd416986d20f6c0b4817102ee12321acc359091b0da41e1448b8df60852244c1d90375121e0718274890b0ff41df42ff86a20bfa23ac4750aa9120e1a1827688ef11dc2ac448185c61bc223fc41708f70764217446388c60c3c18985c688c7118c2ec4479896a0c7223bc3030ad511d6183856088e70284238c141038110c622881dd086111be01780d488db095c1c6414780d2051a235c1a9084911a61b6838c88cf0c9419183270c0111961b6818e88c70c442ac44618ae61574186856888bb0dac1e144598146)))) (q (q (ReplayFast.packedGroup 6 0x19c185446d83820dc41b78318889b045422c830a867f0cfc1a08174866b17142d885cd0af20cd40fb835481f7077407d44458aa60b1c2ac43bf866a03b2138c2c9058a157a08ac11504e211141df8180888b11141c144498a5a01f603e85268707127c224844c84c711442c442598a66078c29041cd80660152009c0330026098a0a1c03102520fe41ad836f028500460e68262801b004400680a6822f114c1b280bf023607a4113405d80ba017c08b42238e96088a07dc1d7066e114c1de8259070603ec119800304361c5c2b0446986961822226c573060e15ba222c1dd08a210b420a827284e30c5c229830b0ace07742168415037a00c4053801104e104760dd81bd006204721ccc39903a502be12983b3063e08442348443037202ba054c2450151101e19383290b29100e19483270b2102be09d85568153130c25880a907ce02ba173c05d02c50ae61e3825d09c1068e02284070572068c2a7854908460b9c192835485cf150c0f982390a69068e20382b90a92150c02281a30a1a07d417341a3880e0ae42a48543008a10041b481a3015a0b9c376823d048a13940f981330a8e11f407385348573101c2a18045080614340fa8401057110f619b84fa880f101c0228523015a138c3718396880b0ca426985128807108c24b43f58a320c2428b43eb827e094c0ab43e386da0faa1e2c027004a0702041c18501060f6a1bbc377014d05be1e484730995055e10e816f0a7104e61e484cf0272055a1e1c3b70a0908c621e823081630dbc05840e787b60f1407343a583da07c4287439d896e01c42754247848e0602179c2dd03ca13a404f837285730ca42a842558aa21014203854a848f095412382f30dc20ae21b1c04506a90cf62be81f70b69023e088833b01d2023c06943338b5207dc2f4410b8a3607dc29f40458636042c0224315890614a2178c2530246060418a809f05be1bc2022c3a5008a11bc082c26b0a61035612780d48097028c07f84df02820412016c33f0146125c07f82b90ad2114c08880e907ea014c222804b0059042e0228253062a04ec0a086e1073e094c178810b06de0bca195c2db069611e218fc14108d90c3e2a6830f0a910bd6194832707850b862c083350ba50a4e0f880d08473077c11c426784ce0a4a0c1c40303050a4e22685a484eb07bc0f8858a8027004c008800d02861632136c3e30ba20cbc2bd426786660cc42d041eb837606f4004850083930c941ce414f829e13fc2ec4045808a06920c7c583066a17520c1c405080e17da022c02908460e7c1d7804509de00ba082c13b0dc10116022818f075e00a4211802f00cf0cfc05184c701fe0bbc17086f0808b0e7c0c783af0052108c0178045020a0ebc0e4818307f6019c37f83af02e616c20e4c5b103ee15e20c1c3af030501161b68044832b1d2c113418f831e0ebc2e3418f862214920c1c0290b79014e257805301d1053e199832b0afd04ae0db81ea819f07c40f785748163092c15d4079830605fc03c8050812b04ac0ca4055898a029a022c259057500a618d80950052015402281a504a6060416f8274808b0c6c04a802900aa0db41cf80b10876033c1b1814f008902c618d839f0422133c1364055866e0c6c1cf841f09f60b740d2833d03020db40c7823300060c7c0e482f480530a4c014831b087601541cf836d016208ac25c402980520156135846e80530c6c1cf826706da13bc014805504560ebc23b4055824e01541d7815d0b6101161b6841d008911be29483050a550e762e783350af90a8e1e48474812b02540d2831b073e11bc12985050e220a8c1ce848688df0e9424c439d826a1c4404f8470862b0e7c151c38d03820dbc2374293874a14c2079c05d01e506560a9819502fd06961d782a2812b0c6c1498095042210ec1cf836d04d610740d28045808a0e720d2c29306360254129839f06da0e34108843b029e05041b14095852609ac18a4045883a01140d2809509e10a4e224831b06da108c1cf846107d610ec1c484cf04b20a4c24040b186da10741c5846908760f1c05881c089731074007415785e6055a241c30f0a5900a60138029072111c6378836f045511be1b882f286ef0ddc26242bd857a15b20cfc19f04dd08fe0f8823e88af004c0068142889b0cd430143638dc2063a179c0a505e50c7e17780250072063a18dc3a90a5d0bd625c839c85e7027c00a42bd860a1592157c5550b6d07f604681d283570b8c1b94105865204120cbc4010676044422981ab04c2069c0cb82c106c906ae0fc827682030204080844c81db07dc26e40d786720d92017c5cd0536078c01740d181760ca40fe402f805e06ac2f785af01ae0d52017c0ed01460cfc15e82ef08ae00bc08f80d107ea0abc07d849e857b125c07641ab835615140f8859b0752078a130c4530eb906ae0768545080e028c2ad80ff08ae04cc0d540ed85ea09841b18545040a0bcc03386ff01da02ec15e42f584c207c415e426185360982066c111019a11c2130c55d04c208142a2426184c2120c238846084ef0c6c13b42f3864a0ca42cc426184c2081c14d83bd03be1b62130c1ff040a17b20f5c15d03d506c61fe81b083d70a3c16d80bb03d60c7a114c0350dc106ae11e81aa827b0b741b94105864e165a06bc3290b1d035617981c105c20b7c09e81370029034619f82ef05c2) (q (ReplayFast.packedGroup 6 0x4c12a808480ab00ec0e0842100f600fe052849502120014129838f087610fc1fc803f0dc208d40af82c30e5a017201dc055007614cc1068401017100ee24a845300aa0704052833700760cdc1dc820d00460f3202ac05500f701ec0424055892a001406d81c1014a0bc412980210212111c1c7814502aa017c1a982e90582033c07180bd018201541b58395011213641ec40e387f610042a880ad09ce101206dc0db0b92058206dc495000a056417880cf010a10042a880ad09ca11f422e818e80f30f2400580db0ee601e206dc00b0546036c173805081bf0f1c1b681cd071d036e0bf817d079200ac1bb403b80760092063c3c7018e0e2a06bc09f0a81023e0478532819b0b1c29340c983ea0f42063c35d077503161f583bb0271030619483270b4502fe08181fa817b02f42fc840f0bf902f620884130c1502e617a80b1819e154204fc53d061214ea047c16d0a5900fe16981550342017201dc771007600fa02ac56b00a902162b585b90b0a0ca42c285e10b8604ac2eb405d80ba089a03dc2f50306011426481ae80c3124c03140558b5a182c2fe8607025617aa029c2710889013e0ff8406808f17d419885f280830ea415e403b859e0d92010c0a5004100e617183d6805f13e40bf40218dc2091a00dc44f0859006619282a88027042c24d827480231c5c1134005878a001400880cd00260044029802f08c1004e0028011091d001600880190026114c00282228033004c229801100a60bdc01080190dd204fc1de829b057200e200cc01b004200c4009801100a600ec2ce825b00320e1c0c384d0803312b400c80a6807707ac1798194807305d40d94013802200e400940358b560a4c2fd401380a6004c20f80e304de014c0088013011612942608035083e015408e8398806b107c07182dd013e0d6a009c01100a6004c017c45100b1008600881ba80271184009801b802206f2009c0110376004c09f80fc802700440dd809f014a014c16e813d02860eec1f7826f045e1c1422b4011822e004402980130036008401a845302220d041b2835f009e0d3401740358026004400d802108a60984063845302220d041b282ad005f023c06081ca803700440ee80530e121182009c01103ba014c384801309661182009c05300220b44088833b08a60d7c17c82d500f603a404780a106e6067a008c01b04320ad400d81dd008200bc01d806100220ac4089401180360104017803b0442087c0ee80d7008e00bc0208053002606e401a82410021004e00d821f04420104017803b01ae014c009805303ba03ec020406185420a7a009c03300260874124403b854e0432017c041007600bc0588433057500be020801b0442077401786e9008f0f2c06d8460805f010400d80470d5e00ba023c0470381013e15682ab01bd011e00d804f008200be0178237056500be00d81dd03ae014c14d8085095a00bc29983110552092a020c053008e010403081410276048437940618082011c02981c109a20f8c0d540418076010413c8524808f014c03081b9008e05d401a80b880c307042b18047807607740eb81a5008302fc00d403b83ba014c0a881c102d60774029803b0b9203ac0b5805303ba006c110803b09a2087c12e8443017e0d94230403b87c60eea00dc1dd00c206e407280c9017a00ec0208023008e086c01b81e9027e006a023c045017a00ec02380c50b090326064806103720774029811503ba0a6c0eb8258822b0534089c59d08c103ee120846081cb03ec092821b0569032603081b900a611240f280e50436046c09380c908760fcc0ad800281930184093813f0276050408d844900a6039408981b903ca077409082d5022a032413cc279050609ec13f86c483d30a6c011412780c206e4029844903ca05d408d81dd03ae049c0d2c29b04f200ba093c44901ca044c16a411b80c2039410d816b027e03ec05e803b006e006e093801a81f701840b5813b028203ec02940e580c2069402984490282049409d81210236067c072411b8892114c11381d7023607a207dc12101f506960ee844908a6089c14d81f90349096e09d812186da04820d5c24d04dd065622b826e824b10e40ca40b9817204920a8c16b028204ec1bf8150834b015c299416b83ba0ef20a8c3bb02430b940d58014822b17340d2833481f707741dd4061822a018407d859d022f08dc24040fb8382014c08a806101f614dc1c6838b09a210ec12682f304dd03ee0e0811500a6075c03080fb03ba0eec1b6841b09a20e3c21d844307f2045c08982d505f2048207dc05301f612b2030c1c1022a07741de829b0046114c13e86e90042014c14085c900c205440b0816a80c30ce414d83bd08a6089c1af8365069a0b34156806102d705ac12d428180a6087427484ad049304f4124826e84fb07740eb82ed05dd09e6140827d04f21b22140c6c705021b72177c02f0a660c4429442ed822a014c15cc4e9017212b212dc4bf0a81092e25f822983de0d5208ac1dd08920454087846081d70f1c15c824b04b6005429b82e501d506361768443071d04560ee81d701fb00bc077c533062614b2063c0fd01dd014e08a805303ba03340de80a3062d014e08a84710452031c226811503720e0c0888453031a014a114c11501fe0c2a063c44d022a11bc19f8175018e028c07f822905dd11c6066838288df) (ReplayFast.packedGroup 6 0x129c041400183b2129c2178000803b012c07f848f070a07640dc8001023e110400e4015802a1c340ec8025076210e400f81ba801f0edc007400b86820f2c005403182ba0162012c1d900f6010200ac41908f5003e007847f003a114422a400f84d600741e78451042610bc0ec8207001e13f408c86d0801f0074007842f002a0944224401584260764220843f08a210bc03883890372024c37c400f801e050400e843f0426105c21c826905f2003c11d8389004a0bf421781b905fe03dc0428014801f0bf4135801d087e105c228842f0722013412b800f06a20afc02f815303aa00c2007c287003a10e421f82fb011a01dc2658381001d01de0468287042606e407f808d050e00742288439045e099418c804704260be417d81b9025e0f6c244807708aa147c0ce8522811b0a1c00e845108820bec17c82fd01e203dc17f404d86e213d2005c369009a0adc160800a81170774131405986d210d41ac83e50385001e20c81d900b2001a044c04d079204fc15183db08da0e3c0c98251000a03740da8393040502161fb8098810710bc16580c280af011402b407b882a10da02ec41500b901ce09f801680cb01141a24039808a109201bc30d0a5100c61d280310176142a013c3fd09161214032823d026601cc073402585f60be4094400f898a00e43784003860214aa000c005001e081c013820700060a340128000804f07040138455006d003e00281df04e6105400740798066040203bc3fd07fe176a038c43f084e0e42018c5210a46142c05f852c803f06f4018813b003e08aa02ec3b10855016e28f81a90a45010620c81bd008204ec0dd401f87ee0fcc1b7841f003e005202ac1ab0959006e20c801a80a30e9c107404f851612d41c44007800e06f402081370375011e19183250bb1002e10a846306f10026204840b0bbd001e003800b037e002407c871309b6074402f80b6800f06ec0de80a1013a001c07c400b8016010602084cd03fa03e2020c1d1039e14742cf403f8a4e0914294403b87fa103c1a4814680670ca4285400d883e06ec09b81bd001a04740a4871303a500b61a080a301a900460228011005a12dc27583cb00e100b625b84e5005a0ff41e0402d896e1394250802d02e615da016c1e30b0d0046022801102660d3a008c02d00220e92016c02d006600a41aa83290af500ce193802d005f00a41aa402d8022068a015c13f02dd00861e1817a8027019c07a4011808a008400880ff032e12dc27284e30dc611f4200846706aa12340f0844a8023008425b84e508fa13ac045801300e21094246843f034e05640e0817d00a201dc0084021802e14ba009c08b008a00840098005005603fc135802d07f612dc272802f006613dc1fa40338ba20efc2bf402f800a09ac04f402d8802005c1fd80ad09ca14fc01684f70b0100b61f0833306a900ae009802108ce00141aa81ef0055004e2118013000a0084016802b032e12dc27281c901da142a016c0170b6e005c0168229008e081413b402d802e099c0858354805709ac25d4021802e108c1068021002e00ac07f826d096e0d54275845f0a3e07dc2c0857f0af6160c1e9817107b900ae0108423002700b40094021802e108c1068315002e12dc275845f004200bc019802b048a08b4298402b80561752019c02b0bb900be2f1802b86ae052c1f64021896e139c272801707f607240e0835501360cf401080a90af615542d94021855e160200fc0b30259005e010801702de11b4283801f050e001200fc021002e11b4283816f01fe108c0d18473003e00ac1d9841d0a2a097a015c4230042005c2368507007605ba00fc47308da141c2848341009a061406383db010608c40698193036a064402d8096802f008400b850706e20704211836d07de0fcc0ab801f011601e42ce830f0316126200fc3c9012a070411c8079003e075404680a700561dd415140178042005c00283eb0b920f2412b8251005e06b40798162802f108c01081c100660f2400b83f307de0db40848371018a02340d1809500f2075400fc0cb08b6036400f4017884600840e084ed007e0ecc00b810f05d6068c119848108c9005e0e0802504721724268841d01be1ddc0b2800308b6005c00f403f804213b4211803b850e0eea010c021011600d6022851f08d6148a010c035004203fc21180450346001413581e305ad00d60228401015a139423e803a80430084045823f006a011400c83548077147c1ba8530806b0084045810f008a08fc200808b096e0d5427186e3009e112a010c423008a004c08781a3000a0df406383f30b3a033c0a783548027004c01081a3019e00d41aa803b074600141fd826b0b0603442e0403b87f616fc0688580806b001419081c905c2038411e826b045a063a010c013034600ec00282dd04a6087409a826b095a06341f7803e802714cc01d821d0a6600840e08013014e1254002831f0392033c020835480430154010856b018200d42d585930b4e168c1fe8205073500d601a83fd01a20cac2fc4035806a17ec23483df040a02ec18e40218026070402a8495014a0a24002807b019e100402e840305c206dc1d480ad09ca138c250849d03ce071c0ac814502620084136407b819e0174102840280bb100418d855080ab004c24a8005015e06ea01dc401008a0724058401380aa00ec136820d01ae))) (q (ReplayFast.packedGroup 5 0x1628580010a5e0ff40088525000a148c00a83ad096e139c01984bc802b00442858533002e005400d852d065e149400480010a5e0ff41d582c90389005600a8532802f076400ac52100220014291850b0012000429783fd04021034064852d066e113c03c401180660054008853303ba076429080010a5e148c285800907fa128c0cc8531094e13f2008c03300120004297802f0021005601980010a5e0054007c533002200a40074015802e05dc00a40178012000429782130e021bdc295852d007614c200ac009000214bc1fe83b500c214c2007c03308021544004c0010a5e002429480150a66011425b84e50986003c22c80a3015500560048529002e142c24781dd0029005e00b8527000214bc00e81f50a56148c04580410a61005e00b80090a52093c22c800f83e2142a004c0010a5e0024022853303da148c04583a10a61002600b80010a5e0024299800f0a4e0c1429584b709ca130c2798104801f003c0f7851e801f002429983cb00020e742974009802a0004297849103b6022c0ee852b0a4214c400482d9036e05dc0c44001801e000400bc005002b07b4291400f80020054007853300e6147c0fb81f30a16148c0888453008a0a52007c3b7000210c429181f503e6142c015851e8003007c007852b000214cc00a83050a52048c129818101220b7c3788016803f00042998073000a00d2000c0210a4e005400f800f00020ec41394001802a007c227802300020172011c3c7009d007e1db820b0522012400f4021802a113c007852b004214a41ff83030662149403483b70a061c0421484190a420e5c0124021802a102c0108525058a0d2c01e8531082a0ec4383400f802a003c21e80230a6610bc1d8805480470054256824d0a22149c274843d008614940f28017075e0e141c084b7004613ac14e845f08360144298400f801e14a401c852706620d8c2994039801e14cc022801506aa00e402b8019034e07e4044826100b5003e29483ff001e0c94294400f802a10bc1d88531001e149402682c1058a149c19c82a5068610240a3404d802a10bc1cf81c4803b07d400e40378a3e07bc0ae819b07d2041a00ac52d002a14a4001852d009a003c2928015006d00762488522802b013401085250a5a0c1c29585110a4e0cb402982d1002a007424885210a16148c27e811903ea080433f8080809b14b4026808f01de149427d8443042214c41a380590a060d8202cc04d0a5a14cc1fd807300ce142c27b851e809b0c54299404b808214ac1d0829706ce012c29680cd051e0de2025c4ad047a05e2020c32705b60d2c26a83610a06130c25482990ae100960ee8522803f) (q (ReplayFast.packedGroup 4 0x148c1b4802700da147c03f8284801f001c00580010a5e00240998484801b0044003c007064614b2005c0010a5e0ea429983a10a62022c29183ab0a4a0e7c003852d000a000c00483fd001600b402380690a060f541cb852b08fe1482005c0010a5e0ea429983a10a62022c29183fd0a3e07fc0188036800f0004297800700160e8400a84150a61002e00380170a460014000852f0006002c0ff851f006201ba003c0010a5e0da400280030a660ea4200800b00ca059c28f4005800600042978527000a01f42968327000e028c02583f100260ed429840078012000429783fd00c6021c294803f044a0dec29284a70a610016000852f00120ff429983a9096e139c2694003800a14a400780070a5a00342488002801b001c27e8523000214bc00280190a160ff400681990a410036003852d000214bc2858009000a14a426b84ab09fa0464291800f00320ff40ec83010102085c33d852b03f2147c0068169037604dc0a44007801e001c00b8522801f0004007852e802f114c000852f03ba022c2988567026602d2003c0010a5e001400c852900120044299844f000e10542538525048600541fe806b00ea1bf40d8813307ce08240e04007800a00640088533000214bc00483fd0a62001c2518520802b0e7c3834011800214bc00483a906a9) (ReplayFast.packedGroup 1 0x1a14cc007856700060034299800f09121484003800b000a0004297800907fa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13807 : (runProg 5 (evenMask 217) (s13807,get4 s13807 0) p13807).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  intro h12 h20 h28 h44 h63 h64 h76 h84 h89 h90 h93 h94 h99 h103 h108 h109 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z3977 u12 12) u20 20) u76 76) u84 84)
  have u67 := (R (R (R (R Z3978 u12 12) u20 20) u76 76) u84 84)
  have u5 := (R (R (R (R Z3979 u12 12) u20 20) u76 76) u84 84)
  have u69 := (R (R (R (R Z3980 u12 12) u20 20) u76 76) u84 84)
  have u29 := (R (R (R (R (R Z4754 u12 12) u20 20) u76 76) u84 84) u93 93)
  have u45 := (R (R (R (R (R Z4760 u12 12) u20 20) u76 76) u84 84) u109 109)
  have u53 := (R (R (R (R (R Z4764 u12 12) u20 20) u76 76) u84 84) u117 117)
  have u56 := (R (R (R (R (R Z4765 u12 12) u20 20) u76 76) u84 84) u120 120)
  have u54 := (R u62 (R u56 (R u53 Z2774 53) 56) 62)
  have u55 := (R u63 (R u56 (R u53 Z2827 53) 56) 63)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s13807 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z1560 63),(R u63 (R u57 Z3019 57) 63),Z5710⟩,⟨(R u71 Z367 71),(R u44 Z1836 44),Z3425,Z6340⟩,⟨Z758,(R u44 Z2243 44),Z3881,Z758⟩,⟨(R Z1126 u94 94),Z2596,(R (R Z4915 u20 20) u84 84),(R Z1126 u94 94)⟩⟩,⟨⟨(R u1 Z40 1),Z1650,(R Z3069 u127 127),Z5996⟩,⟨(R u90 Z483 90),Z1956,Z3591,Z6476⟩,⟨(R u1 Z814 1),Z2348,(R (R (R (R Z4753 u12 12) u20 20) u76 76) u84 84),(R u1 Z814 1)⟩,⟨(R u71 Z1172 71),(R u56 Z2667 56),Z5006,(R u71 Z1172 71)⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),Z1724,(R u126 Z3202 126),Z6104⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z2030,Z3775,(R Z6688 u55 55)⟩,⟨(R u90 Z910 90),(R u126 Z2394 126),(R (R Z4782 u12 12) u76 76),(R u90 Z910 90)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R (R u53 Z2740 53) u54 54) u55 55) u61 61),(R (R Z5097 u20 20) u84 84),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1761,Z3341,Z6240⟩,⟨(R u7 Z716 7),(R u121 Z2119 121),Z3854,(R u7 Z716 7)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z2504,(R (R Z4859 u12 12) u76 76),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u29 Z1449 29),(R u57 Z2939 57),(R (R Z5163 u20 20) u84 84),(R u29 Z1449 29)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z1602 u93 93) u127 127),(R u63 (R u57 Z3029 57) 63),Z5805⟩,⟨(R u1 Z389 1),(R u99 Z1851 99),Z3471,Z6368⟩,⟨Z782,(R u44 Z2248 44),Z3885,Z782⟩,⟨(R u7 Z1135 7),(R Z2607 u122 122),Z4924,(R u7 Z1135 7)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1658 u94 94),(R (R Z3118 u108 108) u122 122),Z6024⟩,⟨Z493,Z1963,Z3614,Z6516⟩,⟨(R u65 Z847 65),(R u62 (R u45 Z2358 45) 62),(R (R (R (R Z4758 u12 12) u20 20) u76 76) u84 84),(R u65 Z847 65)⟩,⟨(R u56 Z1197 56),(R u56 Z2677 56),Z5036,(R u56 Z1197 56)⟩⟩,⟨⟨(R Z269 u5 5),Z1743,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R Z6168 u55 55)⟩,⟨Z679,(R u56 Z2047 56),Z3787,Z6876⟩,⟨(R (R Z940 u3 3) u20 20),(R u63 Z2407 63),(R (R Z4803 u12 12) u76 76),(R (R Z940 u3 3) u20 20)⟩,⟨Z1372,(R u126 Z2816 126),(R (R Z5132 u20 20) u84 84),Z1372⟩⟩,⟨⟨(R u7 Z337 7),(R u99 Z1793 99),Z3357,Z6260⟩,⟨(R u7 Z725 7),Z2161,Z3861,(R u7 Z725 7)⟩,⟨Z1078,(R u57 (R u53 Z2512 53) 57),(R (R Z4866 u12 12) u76 76),Z1078⟩,⟨(R (R u29 Z1470 29) u61 61),(R u57 Z2946 57),Z5292,(R (R u29 Z1470 29) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1614,(R u57 Z3033 57),Z5960⟩,⟨(R u65 Z422 65),(R u53 (R u45 Z1885 45) 53),Z3501,(R Z6412 u28 28)⟩,⟨Z800,(R u44 Z2256 44),(R (R Z4739 u12 12) u76 76),Z800⟩,⟨(R u7 Z1146 7),(R Z2612 u122 122),Z4955,(R u7 Z1146 7)⟩⟩,⟨⟨(R u65 Z69 65),(R u65 Z1692 65),(R (R Z3123 u108 108) u122 122),Z6044⟩,⟨(R Z519 u3 3),Z1971,Z3708,Z6572⟩,⟨(R Z859 u89 89),(R u62 Z2365 62),(R (R (R (R Z4763 u12 12) u20 20) u76 76) u84 84),(R Z859 u89 89)⟩,⟨(R Z1229 u84 84),Z2694,(R (R Z5061 u20 20) u84 84),(R Z1229 u84 84)⟩⟩,⟨⟨(R Z295 u69 69),Z1750,(R u126 Z3303 126),Z6188⟩,⟨(R Z701 u94 94),(R (R Z2077 u103 103) u120 120),Z3806,(R Z7460 u55 55)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R Z4811 u12 12) u76 76),(R (R Z964 u67 67) u84 84)⟩,⟨(R Z1390 u89 89),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z5141 u20 20) u84 84),(R Z1390 u89 89)⟩⟩,⟨⟨(R u7 Z342 7),(R u99 (R Z1815 u67 67) 99),Z3376,Z6288⟩,⟨(R u71 Z740 71),(R (R Z2186 u108 108) u122 122),Z3873,(R u71 Z740 71)⟩,⟨Z1087,(R u121 Z2542 121),(R (R Z4884 u12 12) u76 76),Z1087⟩,⟨(R u62 (R u29 Z1510 29) 62),(R u121 Z2956 121),Z5452,(R u62 (R u29 Z1510 29) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1637,(R u121 Z3048 121),Z5980⟩,⟨(R Z436 u89 89),Z1925,Z3547,(R Z6448 u55 55)⟩,⟨(R Z807 u76 76),(R u45 Z2310 45),(R (R Z4744 u12 12) u76 76),(R Z807 u76 76)⟩,⟨(R u71 Z1165 71),(R u99 Z2655 99),Z4992,(R u71 Z1165 71)⟩⟩,⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R u99 (R u65 Z1700 65) 99),(R u126 Z3195 126),Z6068⟩,⟨(R u29 Z605 29),Z1975,Z3738,(R Z6600 u55 55)⟩,⟨Z897,(R u126 Z2388 126),(R (R Z4774 u12 12) u76 76),Z897⟩,⟨(R u90 Z1328 90),(R (R Z2714 u84 84) u120 120),(R (R Z5071 u20 20) u84 84),(R u90 Z1328 90)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1755,Z3321,Z6216⟩,⟨Z705,(R u57 Z2086 57),Z3828,(R Z7739 u28 28)⟩,⟨Z1023,Z2489,(R (R Z4842 u12 12) u76 76),Z1023⟩,⟨(R u90 Z1424 90),(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64),(R (R Z5150 u20 20) u84 84),(R u90 Z1424 90)⟩⟩,⟨⟨(R u71 Z363 71),(R u44 Z1829 44),Z3385,Z6308⟩,⟨(R u71 Z748 71),(R u99 Z2226 99),Z3877,(R u71 Z748 71)⟩,⟨Z1114,(R Z2581 u54 54),(R (R Z4909 u20 20) u84 84),Z1114⟩,⟨Z1553,(R (R u121 (R Z2964 u89 89) 121) u122 122),Z5479,Z1553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u29 Z1564 29),(R u57 Z3020 57),Z5711⟩,⟨(R u71 Z368 71),(R u44 Z1838 44),Z3427,(R Z6348 u55 55)⟩,⟨Z774,(R u44 Z2244 44),Z3882,Z774⟩,⟨(R Z1127 u94 94),Z2598,(R (R Z4916 u20 20) u84 84),(R Z1127 u94 94)⟩⟩,⟨⟨(R u65 Z62 65),(R Z1654 u94 94),Z3071,Z6008⟩,⟨(R u90 Z485 90),Z1957,Z3594,Z6484⟩,⟨(R u1 Z823 1),(R u62 (R u45 Z2351 45) 62),(R (R (R (R Z4755 u12 12) u20 20) u76 76) u84 84),(R u1 Z823 1)⟩,⟨(R u71 Z1174 71),Z2668,Z5010,(R u71 Z1174 71)⟩⟩,⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z1726,(R u126 Z3207 126),Z6112⟩,⟨Z652,(R u56 Z2036 56),Z3776,(R Z6708 u55 55)⟩,⟨(R Z913 u84 84),Z2401,(R (R Z4800 u12 12) u76 76),(R Z913 u84 84)⟩,⟨Z1341,(R (R (R (R u53 Z2741 53) u54 54) u55 55) u61 61),(R (R Z5100 u20 20) u84 84),Z1341⟩⟩,⟨⟨Z334,Z1762,Z3351,Z6244⟩,⟨(R u7 Z719 7),(R u121 Z2123 121),Z3858,(R u7 Z719 7)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R Z2505 u108 108),(R (R Z4861 u12 12) u76 76),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨(R u29 Z1458 29),(R u57 Z2940 57),(R (R Z5178 u20 20) u84 84),(R u29 Z1458 29)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1603 u93 93) u127 127),(R u63 (R u57 Z3030 57) 63),Z5809⟩,⟨(R u1 Z398 1),(R Z1870 u108 108),Z3472,(R Z6400 u55 55)⟩,⟨(R Z783 u12 12),(R u44 Z2250 44),(R (R (R (R Z4733 u12 12) u20 20) u76 76) u84 84),(R Z783 u12 12)⟩,⟨(R u7 Z1137 7),(R Z2608 u122 122),Z4932,(R u7 Z1137 7)⟩⟩,⟨⟨(R u65 Z66 65),Z1659,(R Z3119 u122 122),(R Z6028 u55 55)⟩,⟨(R (R Z514 u3 3) u12 12),Z1965,Z3615,Z6524⟩,⟨(R u65 Z849 65),(R u62 Z2360 62),(R (R (R (R Z4759 u12 12) u20 20) u76 76) u84 84),(R u65 Z849 65)⟩,⟨(R Z1203 u20 20),(R u56 Z2678 56),Z5045,(R Z1203 u20 20)⟩⟩,⟨⟨Z287,Z1744,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),Z6172⟩,⟨Z680,Z2067,Z3801,Z6957⟩,⟨(R (R Z941 u3 3) u20 20),(R u63 (R u45 Z2413 45) 63),(R (R Z4804 u12 12) u76 76),(R (R Z941 u3 3) u20 20)⟩,⟨Z1373,(R u126 Z2818 126),(R (R Z5133 u20 20) u84 84),Z1373⟩⟩,⟨⟨(R u7 Z339 7),(R u99 Z1799 99),Z3372,Z6272⟩,⟨(R u71 Z733 71),Z2171,Z3862,(R u71 Z733 71)⟩,⟨Z1079,(R u57 (R u53 Z2518 53) 57),(R (R Z4869 u12 12) u76 76),Z1079⟩,⟨(R (R u29 Z1472 29) u61 61),(R (R u57 Z2948 57) u61 61),Z5305,(R (R u29 Z1472 29) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1628 u28 28) u64 64),(R u57 Z3034 57),Z5964⟩,⟨(R u65 Z424 65),(R (R (R Z1919 u69 69) u103 103) u109 109),Z3503,Z6416⟩,⟨Z804,(R u44 Z2259 44),(R (R Z4740 u12 12) u76 76),Z804⟩,⟨(R u71 Z1158 71),Z2613,Z4964,(R u71 Z1158 71)⟩⟩,⟨⟨(R u65 Z70 65),(R u65 Z1694 65),(R u62 Z3190 62),Z6052⟩,⟨Z535,Z1972,Z3713,Z6580⟩,⟨Z864,(R u62 Z2367 62),(R (R (R (R Z4766 u12 12) u20 20) u76 76) u84 84),Z864⟩,⟨(R (R Z1231 u84 84) u120 120),Z2695,(R (R Z5062 u20 20) u84 84),(R (R Z1231 u84 84) u120 120)⟩⟩,⟨⟨(R Z296 u69 69),Z1752,(R u126 Z3306 126),Z6192⟩,⟨(R Z702 u94 94),(R Z2078 u103 103),Z3823,Z7510⟩,⟨(R (R Z966 u67 67) u84 84),(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R Z4838 u12 12) u76 76),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1391 u89 89),(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),(R (R Z5142 u20 20) u84 84),(R Z1391 u89 89)⟩⟩,⟨⟨(R u7 Z344 7),(R (R u99 (R Z1816 u67 67) 99) u103 103),Z3378,(R Z6292 u55 55)⟩,⟨(R u71 Z742 71),(R Z2187 u122 122),Z3874,(R u71 Z742 71)⟩,⟨Z1088,(R u121 Z2547 121),(R (R Z4887 u12 12) u76 76),Z1088⟩,⟨(R u62 Z1515 62),(R u121 Z2958 121),Z5458,(R u62 Z1515 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1638,(R u121 Z3058 121),Z5984⟩,⟨Z440,Z1928,Z3548,Z6452⟩,⟨(R Z809 u76 76),(R (R u45 Z2316 45) u61 61),(R (R Z4745 u12 12) u76 76),(R Z809 u76 76)⟩,⟨(R u71 Z1167 71),(R u99 Z2658 99),Z4996,(R u71 Z1167 71)⟩⟩,⟨⟨(R (R Z163 u3 3) u12 12),(R u99 (R u65 Z1701 65) 99),(R u126 Z3197 126),Z6084⟩,⟨(R u45 (R u29 Z609 29) 45),Z1976,Z3739,(R Z6628 u55 55)⟩,⟨(R u90 Z899 90),(R u126 Z2390 126),(R (R Z4775 u12 12) u76 76),(R u90 Z899 90)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R Z2717 u84 84) u120 120),(R (R Z5089 u20 20) u84 84),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z320 71),Z1757,Z3322,Z6224⟩,⟨(R u7 Z707 7),(R u57 (R u45 Z2095 45) 57),Z3829,(R Z7746 u28 28)⟩,⟨(R u53 Z1027 53),(R Z2501 u108 108),(R (R Z4843 u12 12) u76 76),(R u53 Z1027 53)⟩,⟨Z1427,(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),(R (R Z5151 u20 20) u84 84),Z1427⟩⟩,⟨⟨(R u71 Z364 71),(R u44 Z1832 44),Z3386,(R Z6312 u28 28)⟩,⟨(R u71 Z749 71),(R u99 Z2232 99),Z3878,(R u71 Z749 71)⟩,⟨Z1121,(R Z2582 u54 54),(R (R Z4910 u20 20) u84 84),Z1121⟩,⟨(R u29 Z1554 29),(R u62 (R u57 Z2966 57) 62),Z5497,(R u29 Z1554 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u63 (R u29 Z1566 29) 63),(R u57 Z3021 57),Z5732⟩,⟨(R u71 Z370 71),(R u99 Z1845 99),Z3428,Z6352⟩,⟨(R Z779 u12 12),(R u44 Z2245 44),Z3883,(R Z779 u12 12)⟩,⟨(R Z1128 u94 94),Z2602,(R (R Z4919 u20 20) u84 84),(R Z1128 u94 94)⟩⟩,⟨⟨(R u65 Z63 65),(R Z1655 u94 94),(R (R Z3093 u28 28) u64 64),Z6012⟩,⟨(R u90 Z486 90),Z1961,Z3595,(R Z6492 u55 55)⟩,⟨(R u65 Z840 65),(R u62 (R u45 Z2354 45) 62),(R (R (R (R Z4756 u12 12) u20 20) u76 76) u84 84),(R u65 Z840 65)⟩,⟨(R u71 Z1175 71),(R u56 Z2671 56),Z5015,(R u71 Z1175 71)⟩⟩,⟨⟨Z247,Z1729,(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6120⟩,⟨Z653,(R u56 Z2042 56),Z3778,Z6858⟩,⟨Z917,(R u45 Z2402 45),(R (R Z4801 u12 12) u76 76),Z917⟩,⟨Z1358,(R (R (R u53 Z2744 53) u54 54) u61 61),(R (R Z5127 u20 20) u84 84),Z1358⟩⟩,⟨⟨(R u7 Z335 7),Z1763,Z3352,Z6248⟩,⟨(R u7 Z722 7),(R u121 Z2125 121),Z3859,(R u7 Z722 7)⟩,⟨Z1076,(R Z2506 u108 108),(R (R Z4862 u12 12) u76 76),Z1076⟩,⟨(R u29 Z1461 29),(R u57 Z2941 57),(R (R Z5181 u20 20) u84 84),(R u29 Z1461 29)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1605 u93 93) u127 127),(R u63 (R u57 Z3031 57) 63),Z5874⟩,⟨(R u65 Z415 65),Z1871,Z3488,Z6404⟩,⟨Z788,(R u44 Z2253 44),(R (R Z4736 u12 12) u76 76),Z788⟩,⟨(R u7 Z1141 7),(R Z2610 u122 122),Z4935,(R u7 Z1141 7)⟩⟩,⟨⟨(R u65 Z67 65),(R u1 Z1666 1),(R (R Z3120 u108 108) u122 122),Z6036⟩,⟨(R (R Z515 u3 3) u12 12),Z1966,Z3619,(R Z6532 u55 55)⟩,⟨(R u65 Z853 65),(R u62 Z2362 62),(R (R (R (R Z4761 u12 12) u20 20) u76 76) u84 84),(R u65 Z853 65)⟩,⟨Z1210,Z2680,Z5049,Z1210⟩⟩,⟨⟨Z293,Z1746,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6176⟩,⟨Z683,Z2071,Z3803,Z6980⟩,⟨(R (R Z942 u3 3) u20 20),Z2434,(R (R Z4806 u12 12) u76 76),(R (R Z942 u3 3) u20 20)⟩,⟨Z1384,(R (R Z2821 u117 117) u120 120),(R (R Z5136 u20 20) u84 84),Z1384⟩⟩,⟨⟨(R u7 Z340 7),(R (R u99 (R Z1813 u67 67) 99) u103 103),Z3373,Z6276⟩,⟨(R u71 Z736 71),(R (R Z2183 u108 108) u122 122),Z3866,(R u71 Z736 71)⟩,⟨Z1081,(R u121 Z2535 121),(R (R Z4870 u12 12) u76 76),Z1081⟩,⟨(R u62 (R u29 Z1504 29) 62),(R u121 Z2954 121),Z5431,(R u62 (R u29 Z1504 29) 62)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z1629 u28 28) u64 64),(R u121 Z3046 121),Z5968⟩,⟨(R u65 Z428 65),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),Z3505,Z6428⟩,⟨(R Z805 u76 76),(R u45 Z2297 45),(R (R Z4741 u12 12) u76 76),(R Z805 u76 76)⟩,⟨(R u71 Z1161 71),(R Z2635 u55 55),Z4980,(R u71 Z1161 71)⟩⟩,⟨⟨(R u65 Z71 65),(R u65 Z1695 65),(R u62 Z3193 62),Z6056⟩,⟨(R (R Z540 u67 67) u76 76),Z1973,Z3733,Z6584⟩,⟨(R (R Z885 u20 20) u26 26),(R u62 Z2368 62),(R (R Z4769 u12 12) u76 76),(R (R Z885 u20 20) u26 26)⟩,⟨(R (R Z1233 u84 84) u120 120),Z2700,(R (R Z5063 u20 20) u84 84),(R (R Z1233 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),Z1753,Z3317,Z6200⟩,⟨(R Z703 u94 94),(R (R Z2079 u103 103) u120 120),Z3826,Z7520⟩,⟨(R (R Z968 u67 67) u84 84),Z2454,(R (R Z4839 u12 12) u76 76),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z1393 u89 89),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R Z5143 u20 20) u84 84),(R Z1393 u89 89)⟩⟩,⟨⟨(R u71 Z361 71),(R (R u99 (R Z1817 u67 67) 99) u103 103),Z3382,Z6296⟩,⟨(R u71 Z745 71),(R (R Z2188 u108 108) u122 122),Z3875,(R u71 Z745 71)⟩,⟨Z1105,(R u121 Z2548 121),(R (R Z4904 u20 20) u84 84),Z1105⟩,⟨(R u62 Z1516 62),(R u121 Z2959 121),Z5467,(R u62 Z1516 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1640,(R u121 Z3059 121),Z5988⟩,⟨(R u90 Z472 90),Z1954,Z3572,Z6460⟩,⟨(R Z810 u76 76),(R (R u45 Z2318 45) u61 61),(R (R Z4749 u12 12) u76 76),(R Z810 u76 76)⟩,⟨(R u71 Z1169 71),Z2661,Z5002,(R u71 Z1169 71)⟩⟩,⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),Z1712,(R u126 Z3198 126),Z6092⟩,⟨(R (R (R Z649 u69 69) u93 93) u109 109),(R u7 Z1981 7),Z3756,(R Z6672 u55 55)⟩,⟨(R u90 Z907 90),(R u126 Z2391 126),(R (R Z4777 u12 12) u76 76),(R u90 Z907 90)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R Z2718 u84 84) u120 120),(R (R Z5090 u20 20) u84 84),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z321 71),Z1759,Z3326,(R Z6232 u55 55)⟩,⟨(R u7 Z710 7),(R u121 Z2112 121),Z3830,Z7810⟩,⟨(R u53 (R u29 Z1032 29) 53),(R Z2502 u108 108),(R (R Z4847 u12 12) u76 76),(R u53 (R u29 Z1032 29) 53)⟩,⟨(R u90 Z1433 90),(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R Z5152 u20 20) u84 84),(R u90 Z1433 90)⟩⟩,⟨⟨(R u71 Z365 71),(R u44 Z1833 44),Z3388,Z6316⟩,⟨(R u71 Z751 71),(R u99 Z2233 99),Z3879,(R u71 Z751 71)⟩,⟨(R Z1123 u94 94),(R Z2586 u54 54),(R (R Z4911 u20 20) u84 84),(R Z1123 u94 94)⟩,⟨(R u29 Z1555 29),(R u62 (R u57 Z2970 57) 62),Z5501,(R u29 Z1555 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z1601 u93 93) u127 127),(R u57 Z3022 57),Z5745⟩,⟨Z387,(R u99 Z1847 99),Z3469,Z6360⟩,⟨(R Z780 u12 12),(R u44 Z2247 44),Z3884,(R Z780 u12 12)⟩,⟨(R u7 Z1132 7),Z2605,Z4922,(R u7 Z1132 7)⟩⟩,⟨⟨(R u65 Z64 65),(R Z1656 u94 94),Z3115,Z6020⟩,⟨(R Z488 u76 76),Z1962,Z3596,Z6500⟩,⟨(R u65 Z843 65),(R u62 (R u45 Z2356 45) 62),(R (R (R (R Z4757 u12 12) u20 20) u76 76) u84 84),(R u65 Z843 65)⟩,⟨Z1182,(R u56 Z2672 56),Z5027,Z1182⟩⟩,⟨⟨(R Z268 u5 5),Z1740,(R u63 Z3230 63),Z6136⟩,⟨Z654,(R u56 Z2044 56),Z3780,Z6861⟩,⟨(R (R Z938 u3 3) u20 20),(R u63 (R u45 Z2404 45) 63),(R (R Z4802 u12 12) u76 76),(R (R Z938 u3 3) u20 20)⟩,⟨(R Z1363 u28 28),(R u126 Z2815 126),(R (R Z5128 u20 20) u84 84),(R Z1363 u28 28)⟩⟩,⟨⟨(R u7 Z336 7),Z1764,Z3353,Z6252⟩,⟨(R u7 Z723 7),(R u44 Z2147 44),Z3860,(R u7 Z723 7)⟩,⟨Z1077,(R u57 Z2509 57),(R (R Z4863 u12 12) u76 76),Z1077⟩,⟨(R (R u29 Z1469 29) u61 61),(R u57 Z2945 57),(R (R Z5185 u20 20) u84 84),(R (R u29 Z1469 29) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1606,(R u57 Z3032 57),Z5956⟩,⟨(R u65 Z418 65),(R u53 (R u45 Z1879 45) 53),Z3498,Z6408⟩,⟨Z799,(R u44 Z2254 44),(R (R Z4738 u12 12) u76 76),Z799⟩,⟨(R u7 Z1143 7),(R Z2611 u122 122),Z4954,(R u7 Z1143 7)⟩⟩,⟨⟨(R u65 Z68 65),(R u99 (R u65 Z1689 65) 99),(R (R Z3121 u108 108) u122 122),Z6040⟩,⟨(R (R Z518 u3 3) u12 12),Z1969,Z3620,(R (R Z6568 u28 28) u55 55)⟩,⟨(R u65 Z856 65),(R u62 Z2364 62),(R (R (R (R Z4762 u12 12) u20 20) u76 76) u84 84),(R u65 Z856 65)⟩,⟨Z1222,(R u56 Z2683 56),(R (R Z5060 u20 20) u84 84),Z1222⟩⟩,⟨⟨(R Z294 u69 69),Z1749,(R u126 Z3302 126),Z6184⟩,⟨Z689,Z2074,Z3805,Z6990⟩,⟨Z958,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R Z4807 u12 12) u76 76),Z958⟩,⟨(R Z1389 u89 89),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R Z5138 u20 20) u84 84),(R Z1389 u89 89)⟩⟩,⟨⟨(R u7 Z341 7),(R (R u99 (R Z1814 u67 67) 99) u103 103),Z3375,Z6284⟩,⟨(R u71 Z739 71),(R (R Z2185 u108 108) u122 122),Z3868,(R u71 Z739 71)⟩,⟨Z1082,(R u121 Z2541 121),(R (R Z4874 u12 12) u76 76),Z1082⟩,⟨(R u62 (R u29 Z1509 29) 62),(R u121 Z2955 121),Z5448,(R u62 (R u29 Z1509 29) 62)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1632 u28 28) u64 64),(R u121 Z3047 121),Z5972⟩,⟨(R u65 Z431 65),Z1924,Z3545,Z6440⟩,⟨(R Z806 u76 76),(R u45 Z2306 45),(R (R Z4742 u12 12) u76 76),(R Z806 u76 76)⟩,⟨(R u71 Z1163 71),(R u99 Z2645 99),Z4991,(R u71 Z1163 71)⟩⟩,⟨⟨Z141,(R u99 (R u65 Z1698 65) 99),(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),Z6060⟩,⟨(R (R Z541 u67 67) u76 76),Z1974,Z3735,Z6592⟩,⟨(R u90 Z895 90),(R u126 Z2386 126),(R (R Z4772 u12 12) u76 76),(R u90 Z895 90)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z2706,(R (R Z5067 u20 20) u84 84),(R u57 (R u29 Z1248 29) 57)⟩⟩,⟨⟨(R u7 Z314 7),Z1754,Z3318,Z6212⟩,⟨(R Z704 u94 94),(R (R Z2081 u103 103) u120 120),Z3827,Z7641⟩,⟨(R Z969 u67 67),(R u44 Z2472 44),(R (R Z4840 u12 12) u76 76),(R Z969 u67 67)⟩,⟨(R u90 Z1421 90),(R u56 Z2897 56),(R (R Z5146 u20 20) u84 84),(R u90 Z1421 90)⟩⟩,⟨⟨(R u71 Z362 71),Z1818,Z3384,Z6304⟩,⟨(R u71 Z746 71),Z2189,Z3876,(R u71 Z746 71)⟩,⟨Z1108,(R Z2556 u117 117),(R (R Z4906 u20 20) u84 84),Z1108⟩,⟨(R u62 Z1520 62),(R u121 Z2961 121),Z5476,(R u62 Z1520 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1649,(R u121 Z3060 121),(R Z5992 u28 28)⟩,⟨(R u90 Z476 90),Z1955,Z3589,Z6472⟩,⟨Z811,(R (R u45 Z2320 45) u61 61),(R (R (R (R Z4751 u12 12) u20 20) u76 76) u84 84),Z811⟩,⟨(R u71 Z1171 71),Z2666,Z5003,(R u71 Z1171 71)⟩⟩,⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z1723,(R u126 Z3201 126),(R Z6100 u55 55)⟩,⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R u7 Z1992 7),Z3763,Z6680⟩,⟨(R u90 Z908 90),(R u126 Z2393 126),(R (R Z4778 u12 12) u76 76),(R u90 Z908 90)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R u53 Z2738 53),(R (R Z5096 u20 20) u84 84),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩⟩,⟨⟨(R u71 Z330 71),Z1760,Z3335,Z6236⟩,⟨(R u7 Z713 7),(R u121 Z2117 121),Z3833,(R u7 Z713 7)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R Z2503 u108 108),(R (R Z4852 u12 12) u76 76),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨(R (R Z1445 u76 76) u84 84),(R u57 Z2936 57),(R (R Z5160 u20 20) u84 84),(R (R Z1445 u76 76) u84 84)⟩⟩,⟨⟨(R u71 Z366 71),(R u44 Z1835 44),Z3422,Z6329⟩,⟨Z754,(R Z2238 u108 108),Z3880,Z754⟩,⟨(R Z1124 u94 94),Z2590,(R (R Z4914 u20 20) u84 84),(R Z1124 u94 94)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R u62 (R u57 Z2971 57) 62),Z5666,(R u63 (R u29 Z1557 29) 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13807 ok13807)
