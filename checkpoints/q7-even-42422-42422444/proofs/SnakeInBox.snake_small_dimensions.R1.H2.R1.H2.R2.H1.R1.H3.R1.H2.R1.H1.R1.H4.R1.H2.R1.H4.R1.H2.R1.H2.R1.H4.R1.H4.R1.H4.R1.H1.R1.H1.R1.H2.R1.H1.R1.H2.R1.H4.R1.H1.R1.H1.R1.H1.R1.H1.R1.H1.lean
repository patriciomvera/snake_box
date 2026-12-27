import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s33550 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15033491467) (lf 747682203089240090) (lf 90117)) (node (lf 26940786647049) (lf 136353669906516) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062962225558880396) (lf 1116992771199811638) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811059) (lf 1130500274902138922) (lf 811059) (lf 811059))) (node (node (lf 1155211) (lf 126450682626059) (lf 122058542137380) (lf 1155211)) (node (lf 11215841098488869093392) (lf 7527136358968959959068) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 47834326425623) (lf 1008923977160769600) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249018081) (lf 7453151213295266594824) (lf 17249018081) (lf 17249018081))) (node (node (lf 1812127763) (lf 1117004867103031372) (lf 107764488126532) (lf 1812127763)) (node (lf 4362575917) (lf 105559156588584) (lf 4362575917) (lf 4362575917)) (node (lf 123710025162959) (lf 1117009263874228308) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260711) (lf 999903580008464392) (lf 3260711) (lf 3260711))) (node (node (lf 121506572230797) (lf 116559775957036) (lf 121506572230797) (lf 121506572230797)) (node (lf 56629748359235) (lf 7896125292435443646508) (lf 56629748359235) (lf 56629748359235)) (node (lf 1925227) (lf 1130488178797658132) (lf 1925227) (lf 1925227)) (node (lf 3178841) (lf 693635708891643924) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597575) (lf 13690830859) (lf 101165405175834) (lf 1597575)) (node (lf 783720904639398026) (lf 128658162139236) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714443) (lf 109957203165242) (lf 16040714443) (lf 16040714443)) (node (lf 958549) (lf 16845832262) (lf 958549) (lf 958549))) (node (node (lf 112710479093893) (lf 954863185889493046) (lf 828759099599880230) (lf 112710479093893)) (node (lf 3959840787) (lf 918820091930968092) (lf 3959840787) (lf 3959840787)) (node (lf 66526426882133) (lf 1008918480139419720) (lf 66526426882133) (lf 66526426882133)) (node (lf 3547567) (lf 828747002958528520) (lf 3547567) (lf 3547567))) (node (node (lf 10182981046450943836164) (lf 125353654517850) (lf 1071975471321563224) (lf 10182981046450943836164)) (node (lf 1153027620231119024) (lf 1026937269984591912) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1859683) (lf 126458870415450) (lf 1859683) (lf 1859683)) (node (lf 3211569) (lf 8781623031379431981064) (lf 3211569) (lf 3211569))) (node (node (lf 14966579355) (lf 125356540198966) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852101) (lf 123156845772844) (lf 48933703852101) (lf 48933703852101)) (node (lf 9224444023324234498218) (lf 137998776270870) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3424613) (lf 81369229459476) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630683653) (lf 16643981323) (lf 96761721258016) (lf 4630683653)) (node (lf 90673421238059478307602444) (lf 1116978477548240924) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14430134467) (lf 117653784674362) (lf 14430134467) (lf 14430134467)) (node (lf 16577650871) (lf 138002265882694) (lf 16577650871) (lf 16577650871))) (node (node (lf 1302673) (lf 126453166161978) (lf 882796791798988838) (lf 1302673)) (node (lf 1396180759362289686) (lf 1026906483659063324) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1117012018962530504) (lf 8634112164368642523208) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3293455) (lf 74771488604168) (lf 3293455) (lf 3293455))) (node (node (lf 118209782210711) (lf 100066027552796) (lf 8781623067663315697738) (lf 118209782210711)) (node (lf 15235375299) (lf 7527091331768779194412) (lf 15235375299) (lf 15235375299)) (node (lf 59930162274341) (lf 1130484879457419272) (lf 59930162274341) (lf 59930162274341)) (node (lf 3375425) (lf 693631313126834188) (lf 3375425) (lf 3375425))) (node (node (lf 6644097059) (lf 112163071557696) (lf 6644097059) (lf 6644097059)) (node (lf 99739700883462732043010058) (lf 954863182198292534) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941677) (lf 1130534358689366042) (lf 1941677) (lf 1941677)) (node (lf 3482023) (lf 972858889278636052) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 123155771523083) (lf 101166210138148) (lf 1122313)) (node (lf 11879702699) (lf 7527091322972686172188) (lf 11879702699) (lf 11879702699)) (node (lf 121510330785941) (lf 1053968763756265530) (lf 121510330785941) (lf 121510330785941)) (node (lf 892989) (lf 6124949611188743929864) (lf 892989) (lf 892989))) (node (node (lf 3288473613) (lf 1117002667811340360) (lf 104465954111536) (lf 3288473613)) (node (lf 9076653869361651826838) (lf 963864884028997672) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820749) (lf 1053954470105006156) (lf 6241820749) (lf 6241820749)) (node (lf 3391773) (lf 7231889363602151653384) (lf 3391773) (lf 3391773))) (node (node (lf 711654513434574986) (lf 12885426216) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125907840344261) (lf 1116987273641410604) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007335) (lf 1130534357481406472) (lf 15504007335) (lf 15504007335)) (node (lf 3195211) (lf 7969759128750899150860) (lf 3195211) (lf 3195211))) (node (node (lf 56628003282983) (lf 128656283091016) (lf 56628003282983) (lf 56628003282983)) (node (lf 51132458688581) (lf 8412616117599299239990) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911055) (lf 16845832228) (lf 16040911055) (lf 16040911055)) (node (lf 3391869) (lf 792716002487304214) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 286731) (lf 1105960) (lf 84667093221402) (lf 286731)) (node (lf 1400875) (lf 128657222615126) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 8486529194683838267446) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 138000118366250) (lf 2023651) (lf 2023651))) (node (node (lf 1155085) (lf 94567328596012) (lf 5369282596) (lf 1155085)) (node (lf 11879702701) (lf 8412580074508629049372) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215151174) (lf 1053947873035239488) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248821441) (lf 8781316786604770230280) (lf 17248821441) (lf 17248821441))) (node (node (lf 12013707411) (lf 123159530528852) (lf 12348686406) (lf 12013707411)) (node (lf 105565935550638) (lf 954873077803057192) (lf 105565935550638) (lf 105565935550638)) (node (lf 123160269340830) (lf 1117015867118256212) (lf 123160269340830) (lf 123160269340830)) (node (lf 3457321) (lf 7969876220142187741192) (lf 3457321) (lf 3457321))) (node (node (lf 120956816408716) (lf 125355869110316) (lf 120956816408716) (lf 120956816408716)) (node (lf 98530627489893313900199942) (lf 8486421102795223040044) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076604459) (lf 138001461182484) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391835) (lf 855768601528057876) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597587) (lf 14362435670) (lf 999903581216423962) (lf 1597587)) (node (lf 1053937981793255562) (lf 774704900767809564) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1513254010252525584) (lf 1053952271081603130) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 8121147479) (lf 138003608961118) (lf 8121147479) (lf 8121147479))) (node (node (lf 7526974222789667537028) (lf 123157517262902) (lf 882806693175001126) (lf 7526974222789667537028)) (node (lf 12282388643) (lf 8633995046589074866204) (lf 12282388643) (lf 12282388643)) (node (lf 1549304248486510664) (lf 954873078205808712) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3227913) (lf 792708304429383688) (lf 3227913) (lf 3227913))) (node (node (lf 14295408787) (lf 136348770959450) (lf 999906875724578884) (lf 14295408787)) (node (lf 1597507) (lf 125351037190184) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 1053967664244621402) (lf 15504023779) (lf 15504023779)) (node (lf 3326257) (lf 855765302456254476) (lf 3326257) (lf 3326257))) (node (node (lf 999903581552459926) (lf 12885426234) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12101460473106039078920) (lf 1026943871886327852) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7315742821) (lf 137999044345882) (lf 7315742821) (lf 7315742821)) (node (lf 3424615) (lf 7969741118750436147220) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221568645) (lf 774704900767711243) (lf 118760007204896) (lf 13221568645)) (node (lf 96768634470540) (lf 7379472334386467536924) (lf 96768634470540) (lf 96768634470540)) (node (lf 48933972369477) (lf 15033122874) (lf 48933972369477) (lf 48933972369477)) (node (lf 206716307161204) (lf 138002265931850) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1433739) (lf 105559156588555) (lf 999890383050162214) (lf 1433739)) (node (lf 101717107957911) (lf 1026943870812586012) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398278171) (lf 1008922878454431820) (lf 51133398278171) (lf 51133398278171)) (node (lf 3277077) (lf 6272640657369000624136) (lf 3277077) (lf 3277077))) (node (node (lf 7896026205551422750854) (lf 112160655638556) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 55530505183301) (lf 8412535047308448284716) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076771388835266596) (lf 137997836386312) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3547567) (lf 747674506507845644) (lf 3547567) (lf 3547567))) (node (node (lf 15235080355) (lf 15033958464) (lf 15235080355) (lf 15235080355)) (node (lf 129206509478091) (lf 1026920777309962294) (lf 129206509478091) (lf 129206509478091)) (node (lf 1957999) (lf 138000520839200) (lf 1957999) (lf 1957999)) (node (lf 3506547) (lf 972858889278717972) (lf 3506547) (lf 3506547)))) (node (node (node (lf 79791760605864921497911300) (lf 1053928084040663068) (lf 104465013489700) (lf 79791760605864921497911300)) (node (lf 11745452199) (lf 9150404801462079504412) (lf 11745452199) (lf 11745452199)) (node (lf 119311307415701) (lf 1008916280579260480) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056429) (lf 630578719320277000) (lf 2056429) (lf 2056429))) (node (node (lf 5435957257) (lf 112156226453515) (lf 7969876242132420296752) (lf 5435957257)) (node (lf 16711688377) (lf 1116987273641295912) (lf 16711688377) (lf 16711688377)) (node (lf 15101305045) (lf 1053965471798083660) (lf 15101305045) (lf 15101305045)) (node (lf 3211553) (lf 792708305905909768) (lf 3211553) (lf 3211553))) (node (node (lf 1286173) (lf 14362001448) (lf 1286173) (lf 1286173)) (node (lf 125907571875973) (lf 7896071249239915102252) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526567) (lf 137998104789004) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490125) (lf 7969786150348663422988) (lf 3490125) (lf 3490125))) (node (node (lf 88859811120682653817520134) (lf 13690945612) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132458639373) (lf 918834385582129206) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958065) (lf 16844980260) (lf 1958065) (lf 1958065)) (node (lf 3506557) (lf 104463671623702) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543863340) (lf 6272640667264605274138) (lf 77978150488493595035746308)) (node (lf 58827831894059) (lf 15435874394) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449747535) (lf 918839882200645690) (lf 7449747535) (lf 7449747535)) (node (lf 2056403) (lf 1130534359763107882) (lf 2056403) (lf 2056403))) (node (node (lf 80999653353768227677749252) (lf 94567328858156) (lf 118753162035236) (lf 80999653353768227677749252)) (node (lf 11879686289) (lf 7822320292945868685340) (lf 11879686289) (lf 11879686289)) (node (lf 1108007568621101266) (lf 1053965470992777280) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3227907) (lf 6493929528659879837704) (lf 3227907) (lf 3227907))) (node (node (lf 14161207443) (lf 117656804606038) (lf 107764890779716) (lf 14161207443)) (node (lf 105015575691422) (lf 112156226453544) (lf 105015575691422) (lf 105015575691422)) (node (lf 123710025212121) (lf 123159664345174) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260715) (lf 74772159971336) (lf 3260715) (lf 3260715))) (node (node (lf 2214846491) (lf 12214288438) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821735768159698950) (lf 1008922876306948140) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13355938164705535279146) (lf 1130494776001740822) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3539291) (lf 81366276636692) (lf 3539291) (lf 3539291)))) (node (node (node (lf 872488965) (lf 1835019) (lf 1071941381092065306) (lf 872488965)) (node (lf 24741897609229) (lf 900805692213231644) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 123158993141818) (lf 5839167571) (lf 5839167571)) (node (lf 974903) (lf 138002266832970) (lf 974903) (lf 974903))) (node (node (lf 253969) (lf 1053942377691824182) (lf 972878685722574886) (lf 253969)) (node (lf 12349489300) (lf 8412670146501176623132) (lf 12349489300) (lf 12349489300)) (node (lf 123709622509769) (lf 1008923977697640520) (lf 123709622509769) (lf 123709622509769)) (node (lf 3178765) (lf 909801896485847048) (lf 3178765) (lf 3178765))) (node (node (lf 14295408773) (lf 128657893974122) (lf 1071964470836330564) (lf 14295408773)) (node (lf 5570617411) (lf 125359358771240) (lf 5570617411) (lf 5570617411)) (node (lf 15772475619) (lf 1053967672163516516) (lf 15772475619) (lf 15772475619)) (node (lf 3473719) (lf 5682272791614206427148) (lf 3473719) (lf 3473719))) (node (node (lf 1297054836638056464) (lf 14362001466) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 14564270217) (lf 8486529189186280128556) (lf 14564270217) (lf 14564270217)) (node (lf 7315693613) (lf 1130500273828397082) (lf 7315693613) (lf 7315693613)) (node (lf 3391851) (lf 7969786154746709934100) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1105927) (lf 864776894657298443) (lf 5369282592) (lf 1105927)) (node (lf 129754184654988) (lf 1008900885000323100) (lf 129754184654988) (lf 129754184654988)) (node (lf 48933972254741) (lf 136347495645242) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249018073) (lf 138004682096720) (lf 17249018073) (lf 17249018073))) (node (node (lf 1695879) (lf 918844284206678088) (lf 8191327237512327004198) (lf 1695879)) (node (lf 101717107859607) (lf 8486529180390187106332) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287955625000986) (lf 9150539935839179931724) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3227927) (lf 747672309632122888) (lf 3227927) (lf 3227927))) (node (node (lf 50029725442067) (lf 15033663516) (lf 50029725442067) (lf 50029725442067)) (node (lf 97926681079912863791333380) (lf 918828887084318764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 138001058430984) (lf 15906676933) (lf 15906676933)) (node (lf 3162439) (lf 76971182915596) (lf 3162439) (lf 3162439))) (node (node (lf 24741763391493) (lf 136352327729216) (lf 24741763391493) (lf 24741763391493)) (node (lf 8634004080183119200394) (lf 7896071254737473241142) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960527) (lf 138002265882656) (lf 7449960527) (lf 7449960527)) (node (lf 3424633) (lf 693636810684973078) (lf 3424633) (lf 3424633)))) (node (node (node (lf 109960357789828) (lf 94560953106443) (lf 101166881308708) (lf 109960357789828)) (node (lf 16040452263) (lf 954848888547131420) (lf 16040452263) (lf 16040452263)) (node (lf 972894631594852500) (lf 1008918479602548800) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1941725) (lf 5682263782215928414216) (lf 1941725) (lf 1941725))) (node (node (lf 9731940489) (lf 123158993657932) (lf 8191327243009885143088) (lf 9731940489)) (node (lf 1414163272303001642) (lf 123157516566568) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 14832803997) (lf 9150611993433217990732) (lf 14832803997) (lf 14832803997)) (node (lf 3326241) (lf 882806691161735176) (lf 3326241) (lf 3326241))) (node (node (lf 15944730714125) (lf 15435874344) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182341) (lf 8486367059599694495788) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504023753) (lf 792710508083281932) (lf 15504023753) (lf 15504023753)) (node (lf 3342673) (lf 972881982512627724) (lf 3342673) (lf 3342673))) (node (node (lf 819750800901554310) (lf 128656551526476) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130305886871749) (lf 8634031089679745056822) (lf 130305886871749) (lf 130305886871749)) (node (lf 140753462198448) (lf 1130500274633703462) (lf 140753462198448) (lf 140753462198448)) (node (lf 3408255) (lf 82468741365782) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335429) (lf 13422878792) (lf 828755800259641370) (lf 1335429)) (node (lf 90068884532267569981440010) (lf 15436873830) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989319) (lf 123158187737146) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 138000521101360) (lf 1728691) (lf 1728691))) (node (node (lf 95118293082253) (lf 1035922481355735084) (lf 6494019617145101828134) (lf 95118293082253)) (node (lf 3959873587) (lf 8633977032190565351452) (lf 3959873587) (lf 3959873587)) (node (lf 1108007568621101206) (lf 9150639008433912496192) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3326211) (lf 675614716265152520) (lf 3326211) (lf 3326211))) (node (node (lf 1220629) (lf 1053959969877868630) (lf 118760007204934) (lf 1220629)) (node (lf 175926223011872) (lf 1053954470104891432) (lf 175926223011872) (lf 175926223011872)) (node (lf 1153045214564942040) (lf 1117015867252473942) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391789) (lf 972852292208951304) (lf 3391789) (lf 3391789))) (node (node (lf 6375596059) (lf 116560447045686) (lf 6375596059) (lf 6375596059)) (node (lf 40136939708425) (lf 963864884297777196) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411962027) (lf 138001461198870) (lf 131407411962027) (lf 131407411962027)) (node (lf 3342687) (lf 81368558338068) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1409392645) (lf 15436144742) (lf 5369004064) (lf 1409392645)) (node (lf 59926403915789) (lf 123155771621404) (lf 59926403915789) (lf 59926403915789)) (node (lf 102157552558725185994768402) (lf 116554273030202) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130775) (lf 138004682752110) (lf 16712130775) (lf 16712130775))) (node (node (lf 647215) (lf 15033524282) (lf 104464745365542) (lf 647215)) (node (lf 30239992635415) (lf 1008923974744850460) (lf 30239992635415) (lf 30239992635415)) (node (lf 136903762026697) (lf 1117002666804461640) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162383) (lf 765686706262540296) (lf 3162383) (lf 3162383))) (node (node (lf 10256777031044682629126) (lf 1053967666459263076) (lf 130849266335814) (lf 10256777031044682629126)) (node (lf 13624713411) (lf 1117021358502264872) (lf 13624713411) (lf 13624713411)) (node (lf 15772442787) (lf 16845881461) (lf 15772442787) (lf 15772442787)) (node (lf 3440955) (lf 6272586616372495335436) (lf 3440955) (lf 3440955))) (node (node (lf 2617548835) (lf 15435874362) (lf 2617548835) (lf 2617548835)) (node (lf 50032947060803) (lf 9150638997438796218412) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906726093) (lf 137999044624410) (lf 15906726093) (lf 15906726093)) (node (lf 3539307) (lf 882786895523250196) (lf 3539307) (lf 3539307)))) (node (node (node (lf 581639) (lf 963856087935844363) (lf 111056043720736) (lf 581639)) (node (lf 7449485359) (lf 9150359765465805717532) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726246480931749908) (lf 136354475212858) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1153058410315055288) (lf 5534653800828964536328) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 7600842271574581133446) (lf 109960223211592) (lf 972878685991010346) (lf 7600842271574581133446)) (node (lf 7010591510958326464662) (lf 9150638988642703196188) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 9150548943038434689100) (lf 1810525) (lf 1810525)) (node (lf 3162395) (lf 8191102041038283653128) (lf 3162395) (lf 3162395))) (node (node (lf 50031738707987) (lf 136349911810076) (lf 50031738707987) (lf 50031738707987)) (node (lf 117111747289283) (lf 123156845510700) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208400242012121219142) (lf 1130514566271811592) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3293511) (lf 972854491231846412) (lf 3293511) (lf 3293511))) (node (node (lf 10773348921001831055364) (lf 13422510152) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1679437) (lf 7527172402059630149686) (lf 1679437) (lf 1679437)) (node (lf 13503516619794991923246) (lf 137999849668644) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3539321) (lf 82468741087254) (lf 3539321) (lf 3539321)))) (node (node (node (lf 106507) (lf 117656804573224) (lf 12752191524) (lf 106507)) (node (lf 35737416605737) (lf 1035913683047759900) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232775721031) (lf 954868680159297600) (lf 52232775721031) (lf 52232775721031)) (node (lf 25636552814) (lf 6493920521460625080328) (lf 25636552814) (lf 25636552814))) (node (node (lf 1204243) (lf 1035940073541779532) (lf 111063426596938) (lf 1204243)) (node (lf 1414162721943142426) (lf 6040272936) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6376087639) (lf 9150548947436481200212) (lf 6376087639) (lf 6376087639)) (node (lf 3309861) (lf 882809989696618504) (lf 3309861) (lf 3309861))) (node (node (lf 85837127663781805736280076) (lf 11543199788) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8412670170696942895236) (lf 1008916279237083180) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876169) (lf 1130514566540247052) (lf 1876169) (lf 1876169)) (node (lf 3424597) (lf 972854491232206860) (lf 3424597) (lf 3424597))) (node (node (lf 8486322024707295297670) (lf 15034122324) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793800333) (lf 8634040096878999814198) (lf 121509793800333) (lf 121509793800333)) (node (lf 958515) (lf 1130514568285077542) (lf 958515) (lf 958515)) (node (lf 1105931) (lf 909809593470238742) (lf 1105931) (lf 1105931)))))) (node (node (node (node (node (lf 155653) (lf 10470088732) (lf 765696601867157530) (lf 155653)) (node (lf 1333091880732508196) (lf 14362034262) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1062970472097464460) (lf 1026943872557416502) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 679987) (lf 138001058709546) (lf 679987) (lf 679987))) (node (node (lf 1269899) (lf 128652189450280) (lf 107756837699620) (lf 1269899)) (node (lf 11215908654132681342992) (lf 7822284264148849655836) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 65427317907527) (lf 123158187950144) (lf 65427317907527) (lf 65427317907527)) (node (lf 17249018049) (lf 666607517010395144) (lf 17249018049) (lf 17249018049))) (node (node (lf 5570256915) (lf 963886877550231636) (lf 107764488208452) (lf 5570256915)) (node (lf 4362575901) (lf 123158187737128) (lf 4362575901) (lf 4362575901)) (node (lf 123710025162911) (lf 1026943874570682452) (lf 123710025162911) (lf 123710025162911)) (node (lf 3309863) (lf 882780298453483528) (lf 3309863) (lf 3309863))) (node (node (lf 121506572181645) (lf 117659287601196) (lf 121506572181645) (lf 121506572181645)) (node (lf 47834058006599) (lf 918828888023990316) (lf 47834058006599) (lf 47834058006599)) (node (lf 61030211084331) (lf 137998641659924) (lf 61030211084331) (lf 61030211084331)) (node (lf 3227993) (lf 6125012668180596998164) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1204363) (lf 14228185172) (lf 999900282681540634) (lf 1204363)) (node (lf 8633859947400709554314) (lf 136354743648356) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040845519) (lf 123158724673594) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 138002266783818) (lf 2023543) (lf 2023543))) (node (node (lf 112711552835717) (lf 100064886997046) (lf 792724798580326438) (lf 112711552835717)) (node (lf 1499315) (lf 1008918477186629660) (lf 1499315) (lf 1499315)) (node (lf 66526426882121) (lf 8486421118188385828936) (lf 66526426882121) (lf 66526426882121)) (node (lf 3383707) (lf 693629114103578632) (lf 3383707) (lf 3383707))) (node (node (lf 1243039678052057092) (lf 126453166162010) (lf 1071978769856446558) (lf 1243039678052057092)) (node (lf 140750441922744) (lf 1117009263874179112) (lf 140750441922744) (lf 140750441922744)) (node (lf 6913040483) (lf 128657893703770) (lf 6913040483) (lf 6913040483)) (node (lf 3244337) (lf 666609713080860684) (lf 3244337) (lf 3244337))) (node (node (lf 12819095703) (lf 126456051843126) (lf 12819095703) (lf 12819095703)) (node (lf 44535120437257) (lf 1026915279752085548) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 1130525562327777302) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457381) (lf 828753600833699860) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630814725) (lf 16644137080) (lf 96762392346656) (lf 4630814725)) (node (lf 97318390292621) (lf 6715389547731715719196) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134419) (lf 123159664312378) (lf 14430134419) (lf 14430134419)) (node (lf 1117028512710705334) (lf 16844980294) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1433745) (lf 900825483422728203) (lf 7969876236634862157862) (lf 1433745)) (node (lf 11437512780695877238806) (lf 1035913683048022044) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1117015867454570696) (lf 9150620998433449492552) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3326223) (lf 74772159692808) (lf 3326223) (lf 3326223))) (node (node (lf 819742003734659206) (lf 10469457948) (lf 999917870841004112) (lf 819742003734659206)) (node (lf 1017928978064244931) (lf 7822239236948668891180) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 13134604257418382426180) (lf 1130485978969063432) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3408193) (lf 7453178237092054122508) (lf 3408193) (lf 3408193))) (node (node (lf 3422904355) (lf 116561118134336) (lf 3422904355) (lf 3422904355)) (node (lf 99740291233317385855918090) (lf 963870381587251254) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906676941) (lf 16844619808) (lf 15906676941) (lf 15906676941)) (node (lf 3359091) (lf 1071938082557181972) (lf 3359091) (lf 3359091)))) (node (node (node (lf 40134926016521) (lf 123155772432412) (lf 91264163037220) (lf 40134926016521)) (node (lf 11879702695) (lf 7822239228152575868956) (lf 11879702695) (lf 11879702695)) (node (lf 117112149942421) (lf 7527172407557188288576) (lf 117112149942421) (lf 117112149942421)) (node (lf 761917) (lf 6272523563778688778248) (lf 761917) (lf 761917))) (node (node (lf 5435957261) (lf 954875280248963148) (lf 972878686393663536) (lf 5435957261)) (node (lf 9076653868811560468630) (lf 94564040146984) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820701) (lf 1117004865827717196) (lf 6241820701) (lf 6241820701)) (node (lf 3490077) (lf 8781415865796572561416) (lf 3490077) (lf 3490077))) (node (node (lf 86871888846986) (lf 13422362664) (lf 86871888846986) (lf 86871888846986)) (node (lf 112713432342661) (lf 7379562415175108132908) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577847527) (lf 1130484879725854732) (lf 16577847527) (lf 16577847527)) (node (lf 3244363) (lf 855780695619272716) (lf 3244363) (lf 3244363))) (node (node (lf 56628540153895) (lf 136352864600136) (lf 56628540153895) (lf 56628540153895)) (node (lf 51132458688525) (lf 8633977046484216512566) (lf 51132458688525) (lf 51132458688525)) (node (lf 1076488969238724782) (lf 16845881380) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3416479) (lf 792716003158392854) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286739) (lf 327691) (lf 972862187813208090) (lf 286739)) (node (lf 58827026571307) (lf 136353804124246) (lf 58827026571307) (lf 58827026571307)) (node (lf 5436465227) (lf 8634103147273783115830) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 1130514568553513002) (lf 2023635) (lf 2023635))) (node (node (lf 42334217707533) (lf 900814492534374444) (lf 118753161953316) (lf 42334217707533)) (node (lf 12953460911) (lf 8486367050803601473564) (lf 12953460911) (lf 12953460911)) (node (lf 122610110882003) (lf 1116998268757950528) (lf 122610110882003) (lf 122610110882003)) (node (lf 3162371) (lf 675614713043927048) (lf 3162371) (lf 3162371))) (node (node (lf 14161191059) (lf 1026937272333533268) (lf 118759604551750) (lf 14161191059)) (node (lf 105565935550622) (lf 1026930672914726952) (lf 105565935550622) (lf 105565935550622)) (node (lf 123160269275294) (lf 8486529211176512684116) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162411) (lf 8191237149027105013768) (lf 3162411) (lf 3162411))) (node (node (lf 990878240020267148) (lf 126455380754476) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217785703672605851654) (lf 8633995055385167888428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 58830516477995) (lf 1130488178931875862) (lf 58830516477995) (lf 58830516477995)) (node (lf 3440987) (lf 693635711173345300) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597603) (lf 1106010) (lf 882790194058133530) (lf 1597603)) (node (lf 1417261) (lf 819740897712603164) (lf 1417261) (lf 1417261)) (node (lf 1513254010252492816) (lf 1117002666804314170) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8121147447) (lf 138004682702958) (lf 8121147447) (lf 8121147447))) (node (node (lf 7527046280383705464964) (lf 1026920777309929483) (lf 101166210400294) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 9150503880653881835548) (lf 12282388627) (lf 12282388627)) (node (lf 123709622509781) (lf 1008922878185996360) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260681) (lf 101164196823048) (lf 3260681) (lf 3260681))) (node (node (lf 10537312389) (lf 125359358771207) (lf 1071964470836248644) (lf 10537312389)) (node (lf 4765294659) (lf 126450683035688) (lf 4765294659) (lf 4765294659)) (node (lf 15772459235) (lf 1117018059967332442) (lf 15772459235) (lf 15772459235)) (node (lf 3359031) (lf 666609715362562060) (lf 3359031) (lf 3359031))) (node (node (lf 35736342749213) (lf 13422362682) (lf 35736342749213) (lf 35736342749213)) (node (lf 14564270277) (lf 1035951071141085228) (lf 14564270277) (lf 14564270277)) (node (lf 7315742797) (lf 1130494776270176282) (lf 7315742797) (lf 7315742797)) (node (lf 3457383) (lf 828755799856988180) (lf 3457383) (lf 3457383)))) (node (node (node (lf 10000375941) (lf 774704907143184412) (lf 122058542137376) (lf 10000375941)) (node (lf 129754184655018) (lf 7527046286976412385308) (lf 129754184655018) (lf 129754184655018)) (node (lf 51132995625029) (lf 125351037190202) (lf 51132995625029) (lf 51132995625029)) (node (lf 1693419988264583256) (lf 1130525565817438282) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695883) (lf 1026926274868150283) (lf 1071947978161831974) (lf 1695883)) (node (lf 105015777091751) (lf 1035951070067343388) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909905947) (lf 8412670172889455689804) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293461) (lf 6494001586253917896712) (lf 3293461) (lf 3293461))) (node (node (lf 1269787) (lf 116558702215196) (lf 1269787) (lf 1269787)) (node (lf 55531042054213) (lf 8633895976193365557292) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134604257418382180388) (lf 1130494775062216712) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3178821) (lf 765688905285763084) (lf 3178821) (lf 3178821))) (node (node (lf 12013887651) (lf 125357211287616) (lf 12013887651) (lf 12013887651)) (node (lf 129206375243971) (lf 7379562420672666271798) (lf 129206375243971) (lf 129206375243971)) (node (lf 7449960551) (lf 16845832224) (lf 7449960551) (lf 7449960551)) (node (lf 3252619) (lf 999880487445594132) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205152083120300038) (lf 1116978478823964700) (lf 909820588183601188) (lf 9740205152083120300038)) (node (lf 12819226795) (lf 864776894657544220) (lf 12819226795) (lf 12819226795)) (node (lf 121510330671253) (lf 8633977051981774651456) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056413) (lf 630578719991365640) (lf 2056413) (lf 2056413))) (node (node (lf 3288604689) (lf 112159514902604) (lf 96762392526896) (lf 3288604689)) (node (lf 136352328261814) (lf 918834384642424872) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305037) (lf 1117015866581385292) (lf 15101305037) (lf 15101305037)) (node (lf 3244321) (lf 792708306576998408) (lf 3244321) (lf 3244321))) (node (node (lf 18143888236565) (lf 737320) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377247941) (lf 864785692495446060) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805726941351) (lf 137998104821772) (lf 135805726941351) (lf 135805726941351)) (node (lf 3178833) (lf 104465953816588) (lf 3178833) (lf 3178833))) (node (node (lf 88859811120685952419553286) (lf 15034056780) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 100344827939107644646129676) (lf 1008918478931460150) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17248936113) (lf 138003608223780) (lf 17248936113) (lf 17248936113)) (node (lf 3539325) (lf 972881983183716374) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1106053) (lf 1138746) (lf 828753601236353050) (lf 1106053)) (node (lf 58827831861283) (lf 15704342618) (lf 58827831861283) (lf 58827831861283)) (node (lf 5302214727) (lf 954868679756480570) (lf 5302214727) (lf 5302214727)) (node (lf 2056371) (lf 138001461411888) (lf 2056371) (lf 2056371))) (node (node (lf 81000833945388945089052676) (lf 123156845395975) (lf 122052099571748) (lf 81000833945388945089052676)) (node (lf 12953460881) (lf 900805693421453340) (lf 12953460881) (lf 12953460881)) (node (lf 999917878962176150) (lf 1117015865776078912) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3252619) (lf 828744803935240200) (lf 3252619) (lf 3252619))) (node (node (lf 12013756563) (lf 123159664713814) (lf 107764890861636) (lf 12013756563)) (node (lf 1581121) (lf 123158993141800) (lf 1581121) (lf 1581121)) (node (lf 141302345490649) (lf 1053959967663145046) (lf 141302345490649) (lf 141302345490649)) (node (lf 3309867) (lf 972852292208869384) (lf 3309867) (lf 3309867))) (node (node (lf 2214846487) (lf 105565330604086) (lf 2214846487) (lf 2214846487)) (node (lf 1646665) (lf 8412670155297269645356) (lf 1646665) (lf 1646665)) (node (lf 13355929156955920744490) (lf 1130496975025029142) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3178845) (lf 747678904554356756) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1409359877) (lf 1835147) (lf 8191327230915257237530) (lf 1409359877)) (node (lf 59926403964941) (lf 918820090991149084) (lf 59926403964941) (lf 59926403964941)) (node (lf 6107603027) (lf 1026932871938015290) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 16845881424) (lf 7986798679) (lf 7986798679))) (node (node (lf 385035) (lf 6040272907) (lf 999900283486847014) (lf 385035)) (node (lf 1458324) (lf 8486457122796149047324) (lf 1458324) (lf 1458324)) (node (lf 136904298930391) (lf 8412679177889687191624) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195149) (lf 972852292208558088) (lf 3195149) (lf 3195149))) (node (node (lf 954848892909928580) (lf 136354475335800) (lf 8191327254005001420868) (lf 954848892909928580)) (node (lf 6644359235) (lf 136354475212840) (lf 6644359235) (lf 6644359235)) (node (lf 15504007363) (lf 1117019166458445926) (lf 15504007363) (lf 15504007363)) (node (lf 3522871) (lf 675616915288408076) (lf 3522871) (lf 3522871))) (node (node (lf 10625612834976808796176) (lf 737338) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 118760746287240) (lf 8634103141776224976940) (lf 118760746287240) (lf 118760746287240)) (node (lf 7315497005) (lf 138001058578458) (lf 7315497005) (lf 7315497005)) (node (lf 3441003) (lf 101165002440724) (lf 3441003) (lf 3441003)))) (node (node (node (lf 73735) (lf 918820095219302428) (lf 118753161953312) (lf 73735)) (node (lf 1433647) (lf 8412490002516081475612) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632900) (lf 125359358771258) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17249018041) (lf 1130534362850115672) (lf 17249018041) (lf 17249018041))) (node (node (lf 1433759) (lf 918844280247222283) (lf 855780697632538666) (lf 1433759)) (node (lf 135802102669479) (lf 9150611967044938924060) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765570287955624935450) (lf 963882476483821644) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3277079) (lf 7453232278088559411208) (lf 3277079) (lf 3277079))) (node (node (lf 50031738724379) (lf 125354795368476) (lf 50031738724379) (lf 50031738724379)) (node (lf 112713432342723) (lf 954857684640153644) (lf 112713432342723) (lf 112713432342723)) (node (lf 129757741859012) (lf 138001461084168) (lf 129757741859012) (lf 129757741859012)) (node (lf 3211591) (lf 972854491231813644) (lf 3211591) (lf 3211591))) (node (node (lf 55528357437477) (lf 112163608428616) (lf 55528357437477) (lf 55528357437477)) (node (lf 1053955576194228362) (lf 864791190053584950) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 7449960495) (lf 16844980256) (lf 7449960495) (lf 7449960495)) (node (lf 3449251) (lf 693636811356061718) (lf 3449251) (lf 3449251)))) (node (node (node (lf 109960827576454) (lf 94567328481320) (lf 104465416192036) (lf 109960827576454)) (node (lf 16040583343) (lf 85767947239452) (lf 16040583343) (lf 16040583343)) (node (lf 990909030104334484) (lf 8412634137495366893632) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140754267504860) (lf 666607513789169672) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 11879456909) (lf 1026932874287022156) (lf 8781623053369664536624) (lf 11879456909)) (node (lf 1414163272303001626) (lf 109955995090984) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 14832738461) (lf 9150639015030982262860) (lf 14832738461) (lf 14832738461)) (node (lf 3195173) (lf 101164197134344) (lf 3195173) (lf 3195173))) (node (node (lf 18143888187405) (lf 15704342568) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412670172896167502018) (lf 8633941012189639344172) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2040039) (lf 1130500272888872972) (lf 2040039) (lf 2040039)) (node (lf 3342675) (lf 7969876222341210996748) (lf 3342675) (lf 3342675))) (node (node (lf 1035923583015338118) (lf 136353133035596) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 1008923976489680950) (lf 112713566560397) (lf 112713566560397)) (node (lf 974965) (lf 138001058676774) (lf 974965) (lf 974965)) (node (lf 3441023) (lf 972859988790263830) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1597573) (lf 13422362635) (lf 855777398023864346) (lf 1597573)) (node (lf 96218878664867) (lf 15705309290) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449731143) (lf 1026926274868150330) (lf 7449731143) (lf 7449731143)) (node (lf 1126035161941164210) (lf 1130525564072607792) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 112710479126669) (lf 1116987274916986924) (lf 828755801064947750) (lf 112710479126669)) (node (lf 3691405347) (lf 9150485866255372320796) (lf 3691405347) (lf 3691405347)) (node (lf 1108007568553951382) (lf 7822338331533634011208) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3350935) (lf 7969669054559328321544) (lf 3350935) (lf 3350935))) (node (node (lf 46731190509587) (lf 1117010364392734806) (lf 122058542137414) (lf 46731190509587)) (node (lf 1441187618913386528) (lf 1117004865827602472) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 140752589668572) (lf 9150611998930776129622) (lf 140752589668572) (lf 140752589668572)) (node (lf 3457325) (lf 999873890375827464) (lf 3457325) (lf 3457325))) (node (node (lf 6375596055) (lf 117659958689846) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852103) (lf 1008923975818592300) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411765419) (lf 1130511268676403222) (lf 131407411765419) (lf 131407411765419)) (node (lf 3514795) (lf 81369229426708) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 15435874315) (lf 101166210138144) (lf 2483134469)) (node (lf 90671650296583557193433100) (lf 1026906483658653724) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14430150867) (lf 123159530078266) (lf 14430150867) (lf 14430150867)) (node (lf 16712130743) (lf 107759991914564) (lf 16712130743) (lf 16712130743))) (node (node (lf 81605370723245044590002182) (lf 125351036928011) (lf 972881984257458214) (lf 81605370723245044590002182)) (node (lf 65424633159703) (lf 8412679153700431380508) (lf 65424633159703) (lf 65424633159703)) (node (lf 136904298930377) (lf 1026943873765376072) (lf 136904298930377) (lf 136904298930377)) (node (lf 3211535) (lf 792708304429416456) (lf 3211535) (lf 3211535))) (node (node (lf 10256777044239291965446) (lf 1053968765702455398) (lf 999917870841004102) (lf 10256777044239291965446)) (node (lf 14161584323) (lf 819749694074175532) (lf 14161584323) (lf 14161584323)) (node (lf 8634112179769926238370) (lf 138004682154094) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3506491) (lf 6493947545257412608012) (lf 3506491) (lf 3506491))) (node (node (lf 2885984291) (lf 15704342586) (lf 2885984291) (lf 2885984291)) (node (lf 58829040083011) (lf 864791188308705334) (lf 58829040083011) (lf 58829040083011)) (node (lf 15906726061) (lf 1130514567479771162) (lf 15906726061) (lf 15906726061)) (node (lf 3285391) (lf 882786896194338836) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122439) (lf 85767946993675) (lf 122052099571744) (lf 1122439)) (node (lf 3154468903) (lf 819740897981153308) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726248130400518164) (lf 1035953265466703930) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056427) (lf 5682227753418909384712) (lf 2056427) (lf 2056427))) (node (node (lf 1187857) (lf 123158725189704) (lf 909831589742592042) (lf 1187857)) (node (lf 9076653869361651925158) (lf 94561892663336) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869909) (lf 123158993256524) (lf 6241869909) (lf 6241869909)) (node (lf 3195163) (lf 8781397851398063046664) (lf 3195163) (lf 3195163))) (node (node (lf 85231410240267290920763402) (lf 11543085096) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907840311491) (lf 1026915279751823404) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208400242012121219110) (lf 137997836746760) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3342663) (lf 828753600296828940) (lf 3342663) (lf 3342663))) (node (node (lf 1368103) (lf 15034024008) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 7822320307239519846454) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943847) (lf 138000118136868) (lf 16040943847) (lf 16040943847)) (node (lf 3187075) (lf 828753600967917590) (lf 3187075) (lf 3187075)))) (node (node (node (lf 221195) (lf 9328869416) (lf 12348686372) (lf 221195)) (node (lf 26941055115281) (lf 1053928081825677340) (lf 26941055115281) (lf 26941055115281)) (node (lf 52232775720983) (lf 1008922877649125440) (lf 52232775720983) (lf 52232775720983)) (node (lf 25636552798) (lf 828743704423596040) (lf 25636552798) (lf 25636552798))) (node (node (lf 1543675923) (lf 1053954470104891403) (lf 12752191568) (lf 1543675923)) (node (lf 4362575931) (lf 15032860712) (lf 4362575931) (lf 4362575931)) (node (lf 6376087631) (lf 123159530127444) (lf 6376087631) (lf 6376087631)) (node (lf 3162407) (lf 104462732017672) (lf 3162407) (lf 3162407))) (node (node (lf 85837127663780156267462668) (lf 105564659515436) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8412670172895966150788) (lf 8633977040986658373676) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16711983305) (lf 137998105182220) (lf 16711983305) (lf 16711983305)) (node (lf 3490133) (lf 8191327223218675843084) (lf 3490133) (lf 3490133))) (node (node (lf 26940786663461) (lf 125358553464916) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886822541) (lf 9150548930943806783542) (lf 130305886822541) (lf 130305886822541)) (node (lf 974947) (lf 137999850012710) (lf 974947) (lf 974947)) (node (lf 85771235328007) (lf 972859988790345750) (lf 85771235328007) (lf 85771235328007)))))) (node (node (node (node (node (lf 286725) (lf 10470121500) (lf 101165404782618) (lf 286725)) (node (lf 1333091880732508168) (lf 15034138710) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 8707854107422429315212) (lf 1035951071812173878) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13651122103079349665842) (lf 138001461362730) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1400971) (lf 94561892663303) (lf 107757508788260) (lf 1400971)) (node (lf 11215908654132681310224) (lf 864776896402423836) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232641372183) (lf 1026926274868363328) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105569) (lf 7969660047360073564168) (lf 2105569) (lf 2105569))) (node (node (lf 10134659219) (lf 116554273030155) (lf 972885284000301124) (lf 10134659219)) (node (lf 4094009373) (lf 1026926274868150312) (lf 4094009373) (lf 4094009373)) (node (lf 123160269340878) (lf 1035951073825439828) (lf 123160269340878) (lf 123160269340878)) (node (lf 3326247) (lf 7453367386077380771848) (lf 3326247) (lf 3326247))) (node (node (lf 86321998758028) (lf 11543461932) (lf 86321998758028) (lf 86321998758028)) (node (lf 56630151028807) (lf 1008918478260371500) (lf 56630151028807) (lf 56630151028807)) (node (lf 59930564976683) (lf 1130494775867523092) (lf 59930564976683) (lf 59930564976683)) (node (lf 3277145) (lf 6272586620770541846548) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1335435) (lf 14227767307) (lf 104463940059162) (lf 1335435)) (node (lf 1053937981860438154) (lf 136354877866086) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12396576851988690042896) (lf 1026930672914726970) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 991351) (lf 16845832272) (lf 991351) (lf 991351))) (node (node (lf 112711552966797) (lf 123157516566535) (lf 7969786164642314584102) (lf 112711552966797)) (node (lf 1466531) (lf 8412634117704157593628) (lf 1466531) (lf 1466531)) (node (lf 66526426865737) (lf 8633995070778330677320) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178761) (lf 74769206870024) (lf 3178761) (lf 3178761))) (node (node (lf 10182981046450943836164) (lf 128649974726667) (lf 107757508804676) (lf 10182981046450943836164)) (node (lf 140750441922736) (lf 1117010363385823272) (lf 140750441922736) (lf 140750441922736)) (node (lf 7181475939) (lf 136354475212890) (lf 7181475939) (lf 7181475939)) (node (lf 3260721) (lf 6124985642184786214924) (lf 3260721) (lf 3260721))) (node (node (lf 14966579351) (lf 128655075131446) (lf 14966579351) (lf 14966579351)) (node (lf 48933166948361) (lf 1035922479141044268) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224435015574619766954) (lf 1130534358420930582) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3506533) (lf 747678906701889556) (lf 3506533) (lf 3506533)))) (node (node (node (lf 9463472261) (lf 85764591550475) (lf 12348604448) (lf 9463472261)) (node (lf 130303739125901) (lf 774704901707366428) (lf 130303739125901) (lf 130303739125901)) (node (lf 963886882651390098) (lf 1026938369496236090) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2039929) (lf 138003608223814) (lf 2039929) (lf 2039929))) (node (node (lf 1695889) (lf 954868679756480523) (lf 91264834388006) (lf 1695889)) (node (lf 1396180759362191382) (lf 1053928081825939484) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1117015867454554312) (lf 9150639012831959007304) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178773) (lf 972852292208590856) (lf 3178773) (lf 3178773))) (node (node (lf 963857191810515078) (lf 105563585773596) (lf 8781650096957661364312) (lf 963857191810515078)) (node (lf 1613893) (lf 819749696221659180) (lf 1613893) (lf 1613893)) (node (lf 13134604257418382426148) (lf 1130488177992351752) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3440961) (lf 7969687071156861091852) (lf 3440961) (lf 3440961))) (node (node (lf 11476983971) (lf 117660629778496) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 100061598400566) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676909) (lf 137999849668640) (lf 15906676909) (lf 15906676909)) (node (lf 3391859) (lf 909808493958610964) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9740061023700435124228) (lf 1026906483658555403) (lf 972868784883023908) (lf 9740061023700435124228)) (node (lf 12819243183) (lf 819740900128636956) (lf 12819243183) (lf 12819243183)) (node (lf 121510599237829) (lf 7822320312737077985344) (lf 121510599237829) (lf 121510599237829)) (node (lf 1711431637323710524) (lf 6493884492663606050824) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 2214731785) (lf 954875280517398604) (lf 972881984928546864) (lf 2214731785)) (node (lf 12953526455) (lf 1026915279751708712) (lf 12953526455) (lf 12953526455)) (node (lf 6241755165) (lf 1026943874033811532) (lf 6241755165) (lf 6241755165)) (node (lf 3522845) (lf 828759097586614280) (lf 3522845) (lf 3522845))) (node (node (lf 85772310036618) (lf 13690830888) (lf 85772310036618) (lf 85772310036618)) (node (lf 125908377215173) (lf 7527136367765052981292) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911015) (lf 1130485979237498892) (lf 16040911015) (lf 16040911015)) (node (lf 3293515) (lf 7231916387398939181068) (lf 3293515) (lf 3293515))) (node (node (lf 88858040197222780681601030) (lf 116561923440716) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928551710733) (lf 9150485880549023481910) (lf 59928551710733) (lf 59928551710733)) (node (lf 1958125) (lf 16844898340) (lf 1958125) (lf 1958125)) (node (lf 3441021) (lf 101165136658454) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 548883) (lf 1138728) (lf 765696601867190298) (lf 548883)) (node (lf 32438613270563) (lf 1835098) (lf 32438613270563) (lf 32438613270563)) (node (lf 5436465223) (lf 9150611981338590085174) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 138000118448170) (lf 2023603) (lf 2023603))) (node (node (lf 42334217674757) (lf 900814488306286603) (lf 122052099489828) (lf 42334217674757)) (node (lf 106114751766673) (lf 9150449837458353291292) (lf 106114751766673) (lf 106114751766673)) (node (lf 135804653084887) (lf 1026943873228505152) (lf 135804653084887) (lf 135804653084887)) (node (lf 3187075) (lf 675614713312362504) (lf 3187075) (lf 3187075))) (node (node (lf 10403111059) (lf 1053958868151468043) (lf 111063023091786) (lf 10403111059)) (node (lf 105565935485086) (lf 1117002666804314152) (lf 105565935485086) (lf 105565935485086)) (node (lf 1008928926440472734) (lf 9150621005030519259220) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195179) (lf 8781532959386884407304) (lf 3195179) (lf 3195179))) (node (node (lf 120956816359564) (lf 128654404042796) (lf 120956816359564) (lf 120956816359564)) (node (lf 98531217821732469624815622) (lf 9150503889449974857772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13355938164705535475786) (lf 137998775877654) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3473755) (lf 693635711844433940) (lf 3473755) (lf 3473755)))) (node (node (node (lf 7158066364012550996100) (lf 1138778) (lf 909811792090808346) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 85765799608348) (lf 26941055131685) (lf 26941055131685)) (node (lf 1513254010118275088) (lf 954875276826345530) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 974951) (lf 138001864179780) (lf 974951) (lf 974951))) (node (node (lf 7527046286980976582794) (lf 1026920779927552054) (lf 909828290939273254) (lf 7527046286980976582794)) (node (lf 12416606357) (lf 954848888949997596) (lf 12416606357) (lf 12416606357)) (node (lf 119311441764553) (lf 8412670170690432434248) (lf 119311441764553) (lf 119311441764553)) (node (lf 3293449) (lf 882780298318970888) (lf 3293449) (lf 3293449))) (node (node (lf 117108525670533) (lf 125359359090788) (lf 972885277557784644) (lf 117108525670533)) (node (lf 5570601027) (lf 128649974726696) (lf 5570601027) (lf 5570601027)) (node (lf 15369789635) (lf 1053968763756265562) (lf 15369789635) (lf 15369789635)) (node (lf 3408183) (lf 666609716033650700) (lf 3408183) (lf 3408183))) (node (node (lf 35736342732817) (lf 13690830906) (lf 35736342732817) (lf 35736342732817)) (node (lf 119310502109321) (lf 1053965469650599980) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742765) (lf 765696606900404250) (lf 7315742765) (lf 7315742765)) (node (lf 3539303) (lf 792714902975676436) (lf 3539303) (lf 3539303)))) (node (node (node (lf 13221601413) (lf 819740903416971292) (lf 107756837699616) (lf 13221601413)) (node (lf 1062946280693907596) (lf 7822194192156302082076) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 46734814781461) (lf 126450683035706) (lf 46734814781461) (lf 46734814781461)) (node (lf 206716307144792) (lf 1130534361910591562) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1302663) (lf 1035933476472012864) (lf 972868784883367974) (lf 1302663)) (node (lf 105015777091735) (lf 1053965468576858140) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 8486457149184428113996) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 828753600028393480) (lf 3162391) (lf 3162391))) (node (node (lf 50029859676187) (lf 117658213859356) (lf 50029859676187) (lf 50029859676187)) (node (lf 55531042086981) (lf 864785690750566444) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676963) (lf 1130496974085505032) (lf 15906676963) (lf 15906676963)) (node (lf 3195205) (lf 104463000141836) (lf 3195205) (lf 3195205))) (node (node (lf 15235113123) (lf 126456722931776) (lf 15235113123) (lf 15235113123)) (node (lf 1053955576194228418) (lf 7527136373262611120182) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 61030076833871) (lf 16845881376) (lf 61030076833871) (lf 61030076833871)) (node (lf 3375481) (lf 1071938082557263892) (lf 3375481) (lf 3375481)))) (node (node (node (lf 79174032212100) (lf 94560953106439) (lf 972870983906312228) (lf 79174032212100)) (node (lf 16040452267) (lf 900805692213379100) (lf 16040452267) (lf 16040452267)) (node (lf 990910679573217476) (lf 9150485886046581620800) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2105581) (lf 7969624018563054534664) (lf 2105581) (lf 2105581))) (node (node (lf 5436088337) (lf 123158993141767) (lf 972874282441424944) (lf 5436088337)) (node (lf 33539064422427) (lf 954863182198259752) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101304989) (lf 8486529206778466173004) (lf 15101304989) (lf 15101304989)) (node (lf 3277089) (lf 7969786148149640167432) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236557) (lf 1835048) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747289221) (lf 1008911881190506540) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365720846502) (lf 1130494775330652172) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211601) (lf 101164465569804) (lf 3211601) (lf 3211601))) (node (node (lf 88859811120685952352403462) (lf 125358016593996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939109294114897932) (lf 8412634131997808754742) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941681) (lf 138004682096676) (lf 1941681) (lf 1941681)) (node (lf 3359103) (lf 882787995034877974) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138821) (lf 12885426187) (lf 747682205236772890) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 16643981402) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 963875879145439290) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 138000521019440) (lf 1859795) (lf 1859795))) (node (node (lf 81000834017446539126980612) (lf 123156846141484) (lf 130849266335780) (lf 81000834017446539126980612)) (node (lf 864788446912544912) (lf 1008916278163341340) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9076798002144061571222) (lf 8486529200181396406336) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260675) (lf 7231799291609604079624) (lf 3260675) (lf 3260675))) (node (node (lf 14161240211) (lf 123159664312331) (lf 972885284402954308) (lf 14161240211)) (node (lf 35738221944865) (lf 1026932871938015272) (lf 35738221944865) (lf 35738221944865)) (node (lf 1153045214564942040) (lf 1117010363385856086) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326251) (lf 999873890375745544) (lf 3326251) (lf 3326251))) (node (node (lf 6375612447) (lf 109963377180726) (lf 6375612447) (lf 6375612447)) (node (lf 44535120453701) (lf 8634031084182186917932) (lf 44535120453701) (lf 44535120453701)) (node (lf 13355938164155175485482) (lf 1130500273559961622) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3277151) (lf 765693303332274196) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483101701) (lf 15301927012) (lf 93461307228192) (lf 2483101701)) (node (lf 26941055082509) (lf 954848888546983964) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933395) (lf 1035940071326974010) (lf 5704933395) (lf 5704933395)) (node (lf 7986798647) (lf 122058542325854) (lf 7986798647) (lf 7986798647))) (node (node (lf 385055) (lf 15032860679) (lf 1071957877524906022) (lf 385055)) (node (lf 1507476) (lf 8634031075386093895708) (lf 1507476) (lf 1507476)) (node (lf 123709622493385) (lf 123158724821064) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244301) (lf 999873890375434248) (lf 3244301) (lf 3244301))) (node (node (lf 1237015) (lf 136354475368568) (lf 1071967769371164742) (lf 1237015)) (node (lf 5570650179) (lf 1035953265466703912) (lf 5570650179) (lf 5570650179)) (node (lf 15504007331) (lf 1117021365481701482) (lf 15504007331) (lf 15504007331)) (node (lf 3359035) (lf 693631310845132812) (lf 3359035) (lf 3359035))) (node (node (lf 1297071879269629968) (lf 1835066) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 1663051) (lf 9150611975841031946284) (lf 1663051) (lf 1663051)) (node (lf 1941739) (lf 138001461231642) (lf 1941739) (lf 1941739)) (node (lf 3457387) (lf 101165002522644) (lf 3457387) (lf 3457387)))) (node (node (node (lf 188423) (lf 954848888546885643) (lf 122052099489824) (lf 188423)) (node (lf 3288719403) (lf 8486276978811053899804) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726248130400632852) (lf 126458870415418) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303956054201) (lf 1130534363252768862) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1695903) (lf 954873081225707592) (lf 7969786166841337839658) (lf 1695903)) (node (lf 135802102669463) (lf 8634112140179386712092) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765561280206010400794) (lf 1008923977966075980) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3293463) (lf 747672310303211528) (lf 3293463) (lf 3293463))) (node (node (lf 50029859659795) (lf 126454307012636) (lf 50029859659795) (lf 50029859659795)) (node (lf 117111478853827) (lf 963864884029112364) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892455) (lf 1130511267736879112) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 765688905285795852) (lf 3227975) (lf 3227975))) (node (node (lf 10773096719422698307588) (lf 116561655005256) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1053954476615417994) (lf 1008911881861595190) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449927759) (lf 138003608223776) (lf 7449927759) (lf 7449927759)) (node (lf 3473785) (lf 82468741054486) (lf 3473785) (lf 3473785)))) (node (node (node (lf 109960827576452) (lf 9328607272) (lf 96761721258020) (lf 109960827576452)) (node (lf 1450033) (lf 123155771768860) (lf 1450033) (lf 1450033)) (node (lf 990910679573102740) (lf 8486421113790339317824) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 7986864223) (lf 666607514057605128) (lf 7986864223) (lf 7986864223))) (node (node (lf 11879456905) (lf 1026932871938015243) (lf 107764891713604) (lf 11879456905)) (node (lf 1414163272302936090) (lf 112155286781992) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 1008927826794610844) (lf 1008923978502946900) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3227941) (lf 101164197216264) (lf 3227941) (lf 3227941))) (node (node (lf 33537319477269) (lf 16643981352) (lf 33537319477269) (lf 33537319477269)) (node (lf 7822338331541218279556) (lf 9150449846254446313516) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892553) (lf 138001461116940) (lf 1892553) (lf 1892553)) (node (lf 3375445) (lf 76971183226892) (lf 3375445) (lf 3375445))) (node (node (lf 1035927981061849222) (lf 117661971955796) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793849485) (lf 8412679167994082541622) (lf 121509793849485) (lf 121509793849485)) (node (lf 958563) (lf 138001461329958) (lf 958563) (lf 958563)) (node (lf 3473791) (lf 999881586957139990) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1204359) (lf 13422911560) (lf 792718201510559770) (lf 1204359)) (node (lf 129204227498147) (lf 16644833400) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449862223) (lf 918844280247222330) (lf 7449862223) (lf 7449862223)) (node (lf 991349) (lf 1130534360165761072) (lf 991349) (lf 991349))) (node (node (lf 112711552868493) (lf 100064886734902) (lf 855777398829170726) (lf 112711552868493)) (node (lf 3691405331) (lf 7822338307344378200092) (lf 3691405331) (lf 3691405331)) (node (lf 1777753) (lf 7896125307828606435400) (lf 1777753) (lf 1777753)) (node (lf 3449251) (lf 693629111553441800) (lf 3449251) (lf 3449251))) (node (node (lf 46731190509573) (lf 15033524314) (lf 118760007204944) (lf 46731190509573)) (node (lf 106115691389105) (lf 116554273030184) (lf 106115691389105) (lf 106115691389105)) (node (lf 140752589668568) (lf 9150639020528540401750) (lf 140752589668568) (lf 140752589668568)) (node (lf 3522861) (lf 1071931485487497224) (lf 3522861) (lf 3522861))) (node (node (lf 10671579287) (lf 12214550582) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453641) (lf 8412679162496524402732) (lf 44535120453641) (lf 44535120453641)) (node (lf 129207851638955) (lf 137998776188950) (lf 129207851638955) (lf 129207851638955)) (node (lf 3375461) (lf 972858889278324756) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630618117) (lf 16643981319) (lf 91264163037216) (lf 4630618117)) (node (lf 90673421238059478307651620) (lf 1035913683047612444) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14295916739) (lf 1026937269984591930) (lf 14295916739) (lf 14295916739)) (node (lf 16577781975) (lf 138001863278660) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187979) (lf 125353654517818) (lf 999903582021730342) (lf 1187979)) (node (lf 1396146124410372118) (lf 9150548916650155622428) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1008925627905638600) (lf 1053965471529648200) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3244303) (lf 101164196855816) (lf 3244303) (lf 3244303))) (node (node (lf 84023517546408279781031942) (lf 10469310492) (lf 1071975465952673862) (lf 84023517546408279781031942)) (node (lf 15235326147) (lf 7084369473998944649260) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 1130480481410842632) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 828747003226963980) (lf 3522875) (lf 3522875))) (node (node (lf 2886000675) (lf 16643981370) (lf 2886000675) (lf 2886000675)) (node (lf 58829979623499) (lf 900819985864540214) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941733) (lf 137999044706330) (lf 1941733) (lf 1941733)) (node (lf 3309935) (lf 909808493555925012) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1237127) (lf 85771235835932) (lf 999917870841004064) (lf 1237127)) (node (lf 7449468971) (lf 7084369465202851627036) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530437) (lf 1053967664244621370) (lf 119311307530437) (lf 119311307530437)) (node (lf 958573) (lf 630578716770140168) (lf 958573) (lf 958573))) (node (node (lf 1140957193) (lf 1026930675263766600) (lf 972881984525893674) (lf 1140957193)) (node (lf 9076653869361651925142) (lf 900814488306286632) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869901) (lf 1026932871938129996) (lf 6241869901) (lf 6241869901)) (node (lf 3277083) (lf 6494019600652427411464) (lf 3277083) (lf 3277083))) (node (node (lf 85232590831888008332066826) (lf 12214255656) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377182403) (lf 1035922479140782124) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400238163494748198) (lf 1130522262853320712) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457353) (lf 828755799320117260) (lf 3457353) (lf 3457353))) (node (node (lf 30239321546787) (lf 125357748158536) (lf 30239321546787) (lf 30239321546787)) (node (lf 51132727140427) (lf 900819987072614454) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040943823) (lf 96764875374628) (lf 16040943823) (lf 16040943823)) (node (lf 3219847) (lf 747680006213517334) (lf 3219847) (lf 3219847)))) (node (node (node (lf 352267) (lf 15033491496) (lf 118759604551716) (lf 352267)) (node (lf 35737416572945) (lf 1116978477548388380) (lf 35737416572945) (lf 35737416572945)) (node (lf 48934106488855) (lf 8634031095177303195712) (lf 48934106488855) (lf 48934106488855)) (node (lf 25636487262) (lf 7231790284410349322248) (lf 25636487262) (lf 25636487262))) (node (node (lf 1812111379) (lf 1053954472319729740) (lf 118760007991384) (lf 1812111379)) (node (lf 4094124077) (lf 128649974464552) (lf 4094124077) (lf 4094124077)) (node (lf 6376087583) (lf 1026937269984641108) (lf 6376087583) (lf 6376087583)) (node (lf 3211559) (lf 104462732099592) (lf 3211559) (lf 3211559))) (node (node (lf 86322065875085) (lf 109962706092076) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670172896167501956) (lf 9150485875051465343020) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2040009) (lf 1130525561656688652) (lf 2040009) (lf 2040009)) (node (lf 3359063) (lf 675621312663830548) (lf 3359063) (lf 3359063))) (node (node (lf 22542605918217) (lf 126458065109076) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062970472097464516) (lf 123157516861494) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 974899) (lf 1130525563401519142) (lf 974899) (lf 974899)) (node (lf 100064886702087) (lf 999881586957221910) (lf 100064886702087) (lf 100064886702087)))))) (node (node (node (node (node (lf 548869) (lf 327687) (lf 104463939665946) (lf 548869)) (node (lf 1333091880732491784) (lf 125358687682646) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1062970472097415308) (lf 1117015865104990262) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056439) (lf 1130511270018580522) (lf 2056439) (lf 2056439))) (node (node (lf 1663115) (lf 94561892663307) (lf 972885277557686308) (lf 1663115)) (node (lf 11215908654132547092496) (lf 1008911880116764700) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 65426780905495) (lf 1035933474257322048) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105537) (lf 8191020976244990836744) (lf 2105537) (lf 2105537))) (node (node (lf 10403094675) (lf 116557561413716) (lf 111063023042630) (lf 10403094675)) (node (lf 864796144030826654) (lf 918844280247222312) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926440472734) (lf 1053965472334954580) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3424553) (lf 882780299124572168) (lf 3424553) (lf 3424553))) (node (node (lf 120956816408724) (lf 15033794604) (lf 120956816408724) (lf 120956816408724)) (node (lf 56630687899719) (lf 8412634126500250615852) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076801099) (lf 1130496974890811412) (lf 61030076801099) (lf 61030076801099)) (node (lf 3359067) (lf 828747003763834900) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335443) (lf 14362402902) (lf 972881983452151834) (lf 1335443)) (node (lf 1053936882281627786) (lf 136355146301546) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12396576851988690042896) (lf 1035937872303685690) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147495) (lf 138003206307928) (lf 8121147495) (lf 8121147495))) (node (node (lf 6346382602072256233604) (lf 123157516566539) (lf 104465954029606) (lf 6346382602072256233604)) (node (lf 1466515) (lf 8486421093999130017820) (lf 1466515) (lf 1466515)) (node (lf 1549287205854937160) (lf 9150503904843137646664) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3211529) (lf 747672307484590088) (lf 3211529) (lf 3211529))) (node (node (lf 10537312403) (lf 128652189450330) (lf 972885277557702724) (lf 10537312403)) (node (lf 140750441873584) (lf 15033122856) (lf 140750441873584) (lf 140750441873584)) (node (lf 7181492323) (lf 1035953265466703962) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 6272559594774731063308) (lf 3309873) (lf 3309873))) (node (node (lf 14966841503) (lf 136351656640566) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852041) (lf 1053936877918961708) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941613) (lf 137999044313114) (lf 1941613) (lf 1941613)) (node (lf 3539301) (lf 747678907372978196) (lf 3539301) (lf 3539301)))) (node (node (node (lf 10000343173) (lf 85771235426332) (lf 12751257632) (lf 10000343173)) (node (lf 130304007577741) (lf 7084324429206577840156) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 1053959967663112250) (lf 1744981) (lf 1744981)) (node (lf 1693419988264583256) (lf 138004682096710) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1302667) (lf 963875879145439243) (lf 972868784883286054) (lf 1302667)) (node (lf 101717107957927) (lf 1116978477548650524) (lf 101717107957927) (lf 101717107957927)) (node (lf 52233044189211) (lf 954875277229064268) (lf 52233044189211) (lf 52233044189211)) (node (lf 3195157) (lf 1071931485487136776) (lf 3195157) (lf 3195157))) (node (node (lf 963870385950048390) (lf 109961632350236) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 46734412161093) (lf 1008906383632285740) (lf 46734412161093) (lf 46734412161093)) (node (lf 13134604253569890156580) (lf 137997836353544) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3522881) (lf 76968230125580) (lf 3522881) (lf 3522881))) (node (node (lf 12013854883) (lf 12885639232) (lf 12013854883) (lf 12013854883)) (node (lf 113813212455107) (lf 123157516599350) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906480301) (lf 138000118136864) (lf 15906480301) (lf 15906480301)) (node (lf 3424627) (lf 7969903248337021779988) (lf 3424627) (lf 3424627)))) (node (node (node (lf 9740205138888510980100) (lf 1026906486276390940) (lf 792726996127137828) (lf 9740205138888510980100)) (node (lf 16040468655) (lf 1008906382558543900) (lf 16040468655) (lf 16040468655)) (node (lf 121510599237781) (lf 900825484630753344) (lf 121510599237781) (lf 121510599237781)) (node (lf 2105595) (lf 7231754255613330292744) (lf 2105595) (lf 2105595))) (node (node (lf 3288473609) (lf 963882479503720524) (lf 882802289357127728) (lf 3288473609)) (node (lf 16711622839) (lf 1053936877918584872) (lf 16711622839) (lf 16711622839)) (node (lf 12839352759550854397980) (lf 1035951073288568908) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3178785) (lf 7231916385199915925512) (lf 3178785) (lf 3178785))) (node (node (lf 86871821664394) (lf 14227767336) (lf 86871821664394) (lf 86871821664394)) (node (lf 117111478853765) (lf 7822284272944942678060) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781927) (lf 1130488178260787212) (lf 16577781927) (lf 16577781927)) (node (lf 3457357) (lf 792710504929165324) (lf 3457357) (lf 3457357))) (node (node (lf 88859811084653856798556166) (lf 117661435084876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 7822338321638029361206) (lf 44535388872717) (lf 44535388872717)) (node (lf 2105583) (lf 138002265882660) (lf 2105583) (lf 2105583)) (node (lf 3473789) (lf 101165136740374) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 548899) (lf 11543085067) (lf 792718200034066458) (lf 548899)) (node (lf 58827831877675) (lf 15301640282) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376005711) (lf 900825483422728250) (lf 6376005711) (lf 6376005711)) (node (lf 2056419) (lf 1130525563669954602) (lf 2056419) (lf 2056419))) (node (node (lf 42334217805837) (lf 94564040146951) (lf 130849266253860) (lf 42334217805837)) (node (lf 12953460909) (lf 7527172387765978988572) (lf 12953460909) (lf 12953460909)) (node (lf 122610110881943) (lf 1035951072483262528) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195139) (lf 6124994647185017716744) (lf 3195139) (lf 3195139))) (node (node (lf 12013723795) (lf 1053958870366240852) (lf 118759604551760) (lf 12013723795)) (node (lf 864796144030826654) (lf 954875276826345512) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122609909481630) (lf 9150639019429028773972) (lf 122609909481630) (lf 122609909481630)) (node (lf 3244331) (lf 909801896486158344) (lf 3244331) (lf 3244331))) (node (node (lf 1302559) (lf 136350985551916) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768226848774) (lf 954857685043019820) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13355938164705535475754) (lf 137998775910422) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3490139) (lf 7969687075554907602964) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1089541) (lf 1835143) (lf 84667764621338) (lf 1089541)) (node (lf 26941055131661) (lf 864776894657396764) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 112156226453562) (lf 1728595) (lf 1728595)) (node (lf 974935) (lf 16845881414) (lf 974935) (lf 974935))) (node (node (lf 7527046286980775231620) (lf 1035927978913873974) (lf 101166210482214) (lf 7527046286980775231620)) (node (lf 1507506) (lf 1008922875233206300) (lf 1507506) (lf 1507506)) (node (lf 136903762043093) (lf 8486457146985404858440) (lf 136903762043093) (lf 136903762043093)) (node (lf 3326217) (lf 74771488571400) (lf 3326217) (lf 3326217))) (node (node (lf 14295474325) (lf 126458870415367) (lf 999906875724660804) (lf 14295474325)) (node (lf 5033746499) (lf 136347495645224) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 1035953273654001764) (lf 15369789603) (lf 15369789603)) (node (lf 3424567) (lf 7969660049559096819724) (lf 3424567) (lf 3424567))) (node (node (lf 10625612834976808796176) (lf 14227767354) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13490495625) (lf 1117015864433901612) (lf 13490495625) (lf 13490495625)) (node (lf 7315693645) (lf 1130496975293464602) (lf 7315693645) (lf 7315693645)) (node (lf 3359083) (lf 792714903646765076) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221666949) (lf 85765799510027) (lf 107757508788256) (lf 13221666949)) (node (lf 129753983303820) (lf 774704903854850076) (lf 129753983303820) (lf 129753983303820)) (node (lf 51133264076869) (lf 128649974726714) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130745) (lf 138003608223824) (lf 16712130745) (lf 16712130745))) (node (node (lf 1433735) (lf 1053947873035026443) (lf 999890383050244134) (lf 1433735)) (node (lf 135802505339063) (lf 1117015863360159772) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765570287955625001034) (lf 8634031101774372962380) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3211543) (lf 7231871349203642138632) (lf 3211543) (lf 3211543))) (node (node (lf 32437539397651) (lf 10469720092) (lf 32437539397651) (lf 32437539397651)) (node (lf 97926090784102505085681668) (lf 900814488306401324) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789637) (lf 1130500272620437512) (lf 15369789637) (lf 15369789637)) (node (lf 3227973) (lf 76970511826956) (lf 3227973) (lf 3227973))) (node (node (lf 1017911383730471075) (lf 128655746220096) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 927853687049044106) (lf 7822284278442500816950) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030076833839) (lf 16844898336) (lf 61030076833839) (lf 61030076833839)) (node (lf 3408249) (lf 8191327227616722354196) (lf 3408249) (lf 3408249)))) (node (node (node (lf 900799099506311300) (lf 94567060045864) (lf 1071950177184858148) (lf 900799099506311300)) (node (lf 12819226791) (lf 918820090991296540) (lf 12819226791) (lf 12819226791)) (node (lf 990910679573217428) (lf 918839883140268096) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2105565) (lf 5534689829625983565832) (lf 2105565) (lf 2105565))) (node (node (lf 5436219409) (lf 123158993141771) (lf 972874282441506864) (lf 5436219409)) (node (lf 32439015923739) (lf 100061598367784) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832804045) (lf 8634103159368411021388) (lf 14832804045) (lf 14832804045)) (node (lf 3293473) (lf 104465953783816) (lf 3293473) (lf 3293473))) (node (node (lf 51129505521691) (lf 15301640232) (lf 51129505521691) (lf 51129505521691)) (node (lf 125907840311429) (lf 8412580083304722071596) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892581) (lf 1130496974353940492) (lf 1892581) (lf 1892581)) (node (lf 3244369) (lf 101164465651724) (lf 3244369) (lf 3244369))) (node (node (lf 127005875298467) (lf 126457528238156) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793849541) (lf 8412670160794827784246) (lf 121509793849541) (lf 121509793849541)) (node (lf 2105521) (lf 1130496976098770982) (lf 2105521) (lf 2105521)) (node (lf 3383707) (lf 882787995705966614) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 13422362631) (lf 6494019610548032061466) (lf 1204357)) (node (lf 90068884532267570048622602) (lf 15302656100) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731147) (lf 105559156588602) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 1130514568956166192) (lf 1859763) (lf 1859763))) (node (node (lf 81000834017453136398098436) (lf 1026915282369413164) (lf 999917870841004068) (lf 81000834017453136398098436)) (node (lf 1466419) (lf 8412616103305648078876) (lf 1466419) (lf 1466419)) (node (lf 1108004270019068054) (lf 8634103152771341254720) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3318163) (lf 675614715594063880) (lf 3318163) (lf 3318163))) (node (node (lf 7748434236364146507923) (lf 1053959967663112203) (lf 12751339590) (lf 7748434236364146507923)) (node (lf 175926223011888) (lf 1035940071326973992) (lf 175926223011888) (lf 175926223011888)) (node (lf 123709958095064) (lf 1026943874704900182) (lf 123709958095064) (lf 123709958095064)) (node (lf 3375405) (lf 1071931485487415304) (lf 3375405) (lf 3375405))) (node (node (lf 2080595991) (lf 112162400469046) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964805) (lf 9150539918246993887276) (lf 48933166964805) (lf 48933166964805)) (node (lf 130307900137643) (lf 138001058545686) (lf 130307900137643) (lf 130307900137643)) (node (lf 3318163) (lf 104463537012756) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 15301640203) (lf 4697915424) (lf 4630585349)) (node (lf 59926672416805) (lf 85767947091996) (lf 59926672416805) (lf 59926672416805)) (node (lf 6107619411) (lf 1053954470104891450) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 138003609010270) (lf 7986667575) (lf 7986667575))) (node (node (lf 647199) (lf 15032860683) (lf 882809991709884454) (lf 647199)) (node (lf 1499191) (lf 9150539909450900865052) (lf 1499191) (lf 1499191)) (node (lf 136904298930389) (lf 1026930672914874440) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326221) (lf 747672307484622856) (lf 3326221) (lf 3326221))) (node (node (lf 10256632915856606773254) (lf 1053967664244621323) (lf 118753162035270) (lf 10256632915856606773254)) (node (lf 6644392003) (lf 1117019159478976552) (lf 6644392003) (lf 6644392003)) (node (lf 15772442819) (lf 137998776573974) (lf 15772442819) (lf 15772442819)) (node (lf 3391803) (lf 6125012663782550487052) (lf 3391803) (lf 3391803))) (node (node (lf 1335331) (lf 15301640250) (lf 1335331) (lf 1335331)) (node (lf 58829174317131) (lf 9150620983040286703660) (lf 58829174317131) (lf 58829174317131)) (node (lf 15906726117) (lf 1130511268944838682) (lf 15906726117) (lf 15906726117)) (node (lf 3506539) (lf 999903580813770772) (lf 3506539) (lf 3506539)))) (node (node (node (lf 319495) (lf 954848892238331932) (lf 130849266253856) (lf 319495)) (node (lf 3288719399) (lf 8633850931400998748188) (lf 3288719399) (lf 3288719399)) (node (lf 102762974708232082422267924) (lf 128657893703738) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16711884985) (lf 5460866824533992112136) (lf 16711884985) (lf 16711884985))) (node (node (lf 1695919) (lf 954873077803057163) (lf 104465954062378) (lf 1695919)) (node (lf 105015642742935) (lf 9150620974244193681436) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765570287405265141786) (lf 8412679180088710447180) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326231) (lf 7969741112153366380552) (lf 3326231) (lf 3326231))) (node (node (lf 50031738740763) (lf 128653330300956) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907571876035) (lf 94564040261676) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029808136231) (lf 137997836664840) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260743) (lf 104463000174604) (lf 3260743) (lf 3260743))) (node (node (lf 88255274378863047984037892) (lf 117661166649416) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1053955576127045770) (lf 8412580088802280210486) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449927727) (lf 138004682096672) (lf 7449927727) (lf 7449927727)) (node (lf 3506553) (lf 765694402843934742) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1138699) (lf 112159514787880) (lf 972874282441244708) (lf 1138699)) (node (lf 35737416622121) (lf 1026906483658801180) (lf 35737416622121) (lf 35737416622121)) (node (lf 1761367) (lf 9150503900445091135552) (lf 1761367) (lf 1761367)) (node (lf 210014640652382) (lf 6124985639985762959368) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 96766755176584) (lf 1026932874555457612) (lf 12752191558) (lf 96766755176584)) (node (lf 11584825526706189451290) (lf 116553870164008) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1826911) (lf 8634040113371674230868) (lf 1826911) (lf 1826911)) (node (lf 3260709) (lf 972878683709308936) (lf 3260709) (lf 3260709))) (node (node (lf 51129505521677) (lf 100067101294636) (lf 51129505521677) (lf 51129505521677)) (node (lf 8412634141899923931268) (lf 7527172396562072010796) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2040037) (lf 137998105100300) (lf 2040037) (lf 2040037)) (node (lf 3391829) (lf 972854491232124940) (lf 3391829) (lf 3391829))) (node (node (lf 1035927981531652230) (lf 14227816532) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130305886871693) (lf 8486466144289054965814) (lf 130305886871693) (lf 130305886871693)) (node (lf 958547) (lf 137999849930790) (lf 958547) (lf 958547)) (node (lf 3539327) (lf 1071939182068809750) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1335431) (lf 13691314252) (lf 909828290133966874) (lf 1335431)) (node (lf 129204361715875) (lf 126459138850916) (lf 129204361715875) (lf 129204361715875)) (node (lf 14966972619) (lf 954873077803057210) (lf 14966972619) (lf 14966972619)) (node (lf 958565) (lf 16845881528) (lf 958565) (lf 958565))) (node (node (lf 95118293049477) (lf 918834388870463542) (lf 8781415882289246978086) (lf 95118293049477)) (node (lf 3959840803) (lf 7896125283639350624284) (lf 3959840803) (lf 3959840803)) (node (lf 48934106603593) (lf 918844281186779208) (lf 48934106603593) (lf 48934106603593)) (node (lf 3514795) (lf 6272586614173472079880) (lf 3514795) (lf 3514795))) (node (node (lf 1243008891726479364) (lf 125351037190155) (lf 122058542137424) (lf 1243008891726479364)) (node (lf 141300197695665) (lf 123159530078248) (lf 141300197695665) (lf 141300197695665)) (node (lf 140752589652184) (lf 125359358771290) (lf 140752589652184) (lf 140752589652184)) (node (lf 3178801) (lf 8191327221019652587528) (lf 3178801) (lf 3178801))) (node (node (lf 12819095707) (lf 15033876534) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964745) (lf 8634040091381441675308) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224444023324234498250) (lf 1130514567211335702) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3391845) (lf 81368558370836) (lf 3391845) (lf 3391845)))) (node (node (node (lf 2483200005) (lf 16644104312) (lf 91264834125856) (lf 2483200005)) (node (lf 90673421238059478307651596) (lf 1053928081825529884) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14295916691) (lf 1117009263874179130) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 1130525565414785092) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187975) (lf 126452897726522) (lf 882796791127900198) (lf 1187975)) (node (lf 1396180759362289702) (lf 123155772031004) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1117015867454570708) (lf 1117015866312949832) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260687) (lf 882780298319003656) (lf 3260687) (lf 3260687))) (node (node (lf 118209782145171) (lf 94568469331996) (lf 8191327257303536304202) (lf 118209782145171)) (node (lf 14161633475) (lf 7379517379178834346028) (lf 14161633475) (lf 14161633475)) (node (lf 59930162520133) (lf 666607519493423112) (lf 59930162520133) (lf 59930162520133)) (node (lf 3350935) (lf 855768600991186956) (lf 3350935) (lf 3350935))) (node (node (lf 3422871587) (lf 109964048269376) (lf 3422871587) (lf 3422871587)) (node (lf 58829979639883) (lf 918834384642457654) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941709) (lf 1130525562596212762) (lf 1941709) (lf 1941709)) (node (lf 3342703) (lf 81369229738004) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1368199) (lf 123155772399644) (lf 765703198936973348) (lf 1368199)) (node (lf 7449468967) (lf 7379517370382741323804) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530389) (lf 1117018059967332410) (lf 119311307530389) (lf 119311307530389)) (node (lf 893021) (lf 630578717038575624) (lf 893021) (lf 893021))) (node (node (lf 2214731789) (lf 1053952273028038728) (lf 8191327239711350259754) (lf 2214731789)) (node (lf 9076626847213796245654) (lf 918828887084204072) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241869853) (lf 1035940071327088716) (lf 6241869853) (lf 6241869853)) (node (lf 3293467) (lf 855777396815904776) (lf 3293467) (lf 3293467))) (node (node (lf 87421711769747) (lf 475176) (lf 87421711769747) (lf 87421711769747)) (node (lf 117111747322053) (lf 1053936877918699564) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911075) (lf 1130525561388253192) (lf 16040911075) (lf 16040911075)) (node (lf 3490121) (lf 855777397084340236) (lf 3490121) (lf 3490121))) (node (node (lf 30239724216359) (lf 126457259802696) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921869) (lf 1008916279908171830) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943791) (lf 138000520839204) (lf 16040943791) (lf 16040943791)) (node (lf 3375485) (lf 747680006884605974) (lf 3375485) (lf 3375485)))) (node (node (node (lf 614411) (lf 125353654517800) (lf 118760007204900) (lf 614411)) (node (lf 91880723694654925561987088) (lf 7379562406379015110684) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232641470535) (lf 963875879414054976) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105593) (lf 666607516339306504) (lf 2105593) (lf 2105593))) (node (node (lf 3422724115) (lf 1117004865827602439) (lf 122058542874718) (lf 3422724115)) (node (lf 4094124061) (lf 918839882200645672) (lf 4094124061) (lf 4094124061)) (node (lf 12913148743045081579550) (lf 1053958868151517268) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3227943) (lf 972881982244192264) (lf 3227943) (lf 3227943))) (node (node (lf 121506572230805) (lf 112161729380396) (lf 121506572230805) (lf 121506572230805)) (node (lf 47833655337027) (lf 7822338316140471222316) (lf 47833655337027) (lf 47833655337027)) (node (lf 136354878750920) (lf 1130534357749841932) (lf 136354878750920) (lf 136354878750920)) (node (lf 3408215) (lf 675621313334919188) (lf 3408215) (lf 3408215))) (node (node (lf 26940786663433) (lf 128657088397396) (lf 26940786663433) (lf 26940786663433)) (node (lf 990904631520952460) (lf 1026920777310224438) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 811091) (lf 1130534359494672422) (lf 811091) (lf 811091)) (node (lf 117656804573195) (lf 84664811520026) (lf 117656804573195) (lf 117656804573195)))))))
set_option maxRecDepth 524288 in
private def p33550 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ec8ecd1d90d4938ae242813c8dbb1eec36e4d7f8cce03045db430b8cd2196c1858d7f01020a341378e2b049607141144e2b851a2e6c71551e7862606ba5cdc31d05960c22146cded1afe0a346ff8b9b03fa48825cdd1e71735487e15b831324292e6e6f68dff0372015c6bf8081051a0c2c90f8e1d04ca090c708807d04b6488c5cd8311061a0adc18e81e50dfe1f2c90186bd01b2102405d4b9b861635fc1218e1104b601f402b81a71caa474c05d86bd0d261bfc35182b71735488e6bf8dd7051a0394910cd61008a45fa5cdcb9b0611487e6f68dff037235fc040830b045619a432d8275049609ac114802723f6370403d921f243a03ac6eb521f84d6196c6bf80810452007c146840923a603640d38e54a43b095c02b80bb23ba1af4189869306121bfc15b81e4a4370c4c15b8308a433065c09b521784de0b7a90ac27f23320792909c7db0df535fe6bf80c70616475c1328b9b061935fe1858d7f242319a412751e38fba1b6a6bfcd7f0616475c6eb80df23c6099403c822b0cb608a46f68027005600ec8fd8dc102da0244358868d0db2484418680d5034e068c1eb8e551b4a393408084cd02b948461858b9b23af19a4128428d861619a406080c3061a0a34128830b0182030c186828d1c3a0c4c8dd80c5017a08ac333865b013a03c41e98e511bae0c9c6b08e4d23c60b2c029807f1bfe095c0ff91d6a41f1f6c3a8520d881a01640cc920b81761ae4346876b084948263ee86ba86170c2c7155207861a03641898409035e02ec8ec86e682c7020c0b152058cce0c241888265064d480e309860700ba017c16f91d0a403030414a51ff81761ae434691fd8dce06c28fdc19f22a947e60828142a3df015c0ff813703ca1b4c8f5c7bb0e0147a609b806523131b343ed86a4861747ac8f482e5061621c4708830d01820a548c451eb861621c47088265231147a618588711c220c2418e91899c3a08b46f64b99823e1ba42acc7dd0d8d0c2e2ac8b991c560b94185831097331564185830c8ab315645cc430b861609bc1328dff1c3a07ec6f64b998c22181c0d381a31caa3694723849b090a2e625cdc31d1c5521c632d886f810a47a2436c087231119f634b87028ab319ac33386110c0e069c0d18e5509f2126c28d8b9a861718443038ae3061615640d38e5509f2126c57045598cb62b9c56d887323d6384410882130ab226242d4852510da21bc4388ae323ce47bc184830d056e030c13782651bfe38740f286ff0d261af433e80bb01c2039c6bf8d6123ef0114036467da3a60efc33e858d23eb1fc48f9c7e30f6147be71583130cb62b9c56d887323d63844108886d10e2479c18e8e1d23ae3942185c65b15ce2b6c43991eb1c220844109886d10de21c457191e70cd6199c0d191df1b82054c5148dd70312061c082830b23de0c9c8f8c2cd028547be0d1826501e60c4406c82b705ae10246ff8e5103ca03b48f6c70301761a5c360430b86160c228f5c65b23d309ac11251e7a3c6375a8f2c3ad1ca5478e0c78191032637046d291e18106477a351c1bd03c915662ac91d10d45477e0868166a3bb09fc8edc0bb0e3e47663ed86b8a3af03bc13f871f0d1a1ae405d840d1c8d475602580a6a3a7106472351d1819a033c18846a38ab246ec18486a31ac2256c715831d1c3a08046f646a38d4601b28ddc0c101860c42729c05b00e1156672985590cae38aa729c98f0ab2127434e4bb7864e0c32351c6690c1e01242a9469d8c4a19e48a986468ab31a8c32d869d0ab22ee234ec6670c0e46ea2acc6a30af2394c5be856f176e18b429386790fe61a743d48559073639428e7c66b0c220d9423651558106059a69dc62522a91a8e31286a286170b3471543098616034c18446a38cf21fb435187cd1a7619228e6c65b04e6178c06a830ca3970d7c399c4ef08d91a863508732a39312bc32c51c7838e072430d469f8d3e1f5a8e2c7cd0d461fb48e1c6250cf546a68d48734a3831f4434e8745062d46fe3198387091146f615182b08c7718ec8ddc2e70cb11d063a086a30fda46da8dcc43b095e46ca8dbc6310cf546d621d84f1236704bc23751b186320b048d7c7410e571fbc39551ad8b7e19ca3e3c7c70c091de63e98778a3571e3c3cd873a8f0f1fbc3c351a98fde1f323bac4890eea1df63f7877ca34f0a4c14580d8a34b179433951a384d608828d0c2690445467e31882bea33b005c01483749ee73dcc11a90e8a3370a048ccc6fb0fb61c7a8cbc0c1018a142a8cac75723271eec369519181960344016518f8c3e152c8c6c6650f421f4c3f2518b810e196c6af9189883e0f5a8c3c6570989461621180d8a307042c222518189d6100a8bfc05b00d945f60828132a2f713ac20351798b8e19ca8bbc05b075e01ba8bac75109331f6c3b544938932182c24951738cce19ac28f45099ab213346af45058a12035428251718cca0c5c3f087e30e8545be308916d89e619ca8b5c7ef0fbd45a61368224a2cf071411045918b560ef42c851658c3a19242a291638f9e1e7e3f1879ea2c3199438d87c10fcd457e308915d8b8e456e2758672a2b313741de84d4a2af1874312856d0b924556324867922a71f348a8c7ef0fd9453e30e862b0c95453621e843f0059452e14c914985f60bc2891d1232236155c85e5147838a09a40fc420383c6080a323c61d0c8d) (ReplayFast.packedGroup 6 0x3940b580670d8e047a96ec18f02c649e296dc0850fa14b660798294a5af4a1c0d752d5a50a1ad2969c101026d4b460cf826506194ae630e92b886370c0413c831aa5970bec18b52c78cd2196c128824f2567098411447d18cb64b1a325d1d10c960b943e852a58fe21cde3f18736976f014c0728193035e04dc91e86ea8fa301c48f091d10c26181c5db82dc8c9701c48f091d10c26181c32582dd05be067c137830c8c97474432d89bb139e0bec325831704ea0b9c513861d1a761724922464b8cb626ec03891e10cd6199c3a187450e8e1f8c3e987490e6e1f443fb82f30bf217f433d84f72566289c50d864b1b03127428c4071a3a24a949688db100e235140ff8db31b560b2c6da4071a5a24b2c6c086670cd2016c023806d018601c42f852d1a596360496892a780b64a9a968d2d11a891ade3b8873f0d6d4b468e892a51b6a36cc1658dab259f07f46d452cda5621d12965c1192593184c15952c7838a09a411452c584c607c2961c649258319943e787e30fc11c263e08708a3b302ec8ec8066a57f005c022818d02c94af606080cd24851a7e34f877aa5770c7418451d18cb647444dd52b98c4a192295ac613176d474695a92a50c260abc15992b9257647548e8831d1b5236c40fd92451b5609cc2b281f6a577184c15986070cb618449568db5026a041c8aa81a11c6e284c27c849b14114ae6175865b05d2273a95bc7f10f131f8c3c452b585f64ad414c82f30e7a1d243fb83130612387c956813505d646dc959c4f70c0e196c3088a1309f2286c9598a08a56b196c4d252b389661252958c7d30fa14abe36080baa55b36d4955d1e11b314aa68f08db28eef1f8c3bb52a781ea490a952c65b12e54a8e1eb8e30a54308a4702529f863a36ca93ec0830cb649f294ec19f062149f61138225004e034c8aa51e1833a4782926c0832499499e0418031006635d46c4924d820e05f40b2524185320bca363c6c70fba1a9a5dbd1d505612b866d785891b75057e0af92948a1314246a2415f95c209cc0af866704ea2eda570c15f10e209d430386670c22063c0cf81a3034e48ac193830909360adc9208e211c52493457184f915c1493620c827704fa365c6d98485248f040493f524196d62da427c8e289c57095412b8dee95cf108c285469380aa383c704924d033638aa0afc27502be4914139895b0d262b9c92082cb00e2352c1008dd880e3011c038524182be09d4922869304e6487493c88712456196c1848311062603540d385e30aca36446f7927d1bfa015412a92331b0b10646fb4ae784e619ac0c38d8500be0b2c8dd831103e2031c00c80a715ce24fa6c2c66b030e37146d58d8502d624fa90ec1a3059a0c42349c275248a09cc0cf8692a3ab041c8fd4d638182031c8ea4ae795ce48746b1816b1acd48760b9816d1b012b9e6c18da702e235a20afc15f252a09cc038801723f6256c0fd8ae680e3016c32d806d00e203142ba85e295cf25e44c286fb1b52054c49f415fa53a4a54438922902be005c8fd922b15cd47c602e81a323e1057e438815f23f648ac94a9229253a2b9e573928b077d466e32d92470bc52b9e6a681ff12b50efe139825700ae196c0de921d0812178c2aa919b24b1057e94a827324524a7412b81db00ae21c432d802300524a7c06080d50346069c2f183d70aaa057c0cf80a724564a2c920865b15c62b9c8ed83bf24cd057e309861102be049c08b529fa52a09cc349529da52a09cc0c78692a53737440c98d9e8d271a4c1885279a4f2362c0c88d8ca533063c6e38191032636bc8f08d92a52f015c35f8701017617540f6529584ea4912940c21501764824386469385ca0c32346c05704b202ec35e86930dfe1ae4346871f25014a4e042826b0cb60894114822b036e4872940d2810d454a4605d928fa46e1a8a946c7cb0dfd4a2e0fd81ff1a914a2611a822f1bb54a1e37592858f961aa293bc05703fe49da93ec0db01ce352c02d927ca50703c40365281856e0c241898284a4ff015405d9239027949f607380e11a9647dc6b647358fde1cd293dc0d5062149e60c981971b4d1c863868721050149de0198064a4eb37e42ab8e40a4e71f7435951dba3b60a02938c2b70d4549be6d5916b8aae36e2385c6050cca45ac3e142198d721c2c05d8157043149b633d926b8cca45ac3f65269a2a21e7291bd2370dfd499e6fc8d5924b2039c8cd522d8d721f6c3584759809a02aa37dc66b008a011c0c5469b8eb602ec34d86c28d2f1bec381868d0d2e1a943ac922ca4cb1a4c931c6bd0175498605d86b90d7a1a3434986a50eaa48b69168068a4bf1f2c3aa525d80ae01646fb525b836e08a292cc1bd03cd495e1978485072149560138228a4a7015c32d81e50d4606dc700925184d608a28efc0811b9206440c98db123be3652927c589065e13341e2524d81f204048fd8daea497040491a524980ca000c09b5247881248ca922c6690cce17c2390c7dd0e41490e023806ca48319ac0c48d6f1bb636bc6e38e0b1c1e08d40b684cd149d48fe91c80baa46b48d405d523d8f961b4291dc4851b2d48e636892378f961af291ac6bf232604da919c0bb0d820a0c393c6970e4d48c69178dbf0336362a917c1970332368a916c007071548ae03d807d1b5d48a607780e71ab5489e3ed86cca44b01548ff522380aa00d407280652443)) (q (ReplayFast.packedGroup 6 0x1c960f480010e4a360e0fe8dc28e4b034c0008dd5062607a406a80c70cd619a432d85cd0e4a095c12d8e131c0a08a4970802b1aea0f5c71984031c620f7c2668b108e4b376c03d818f01aa034c029865b1c6603a420780bb0d7a1f2c37f81e70aaa178c71c85571c5d1b5609784728d231f8c3e286048b9b04040f4800101a6014c335866906120adc2e68dd1099a1a4412b825b1b92371c9708d691ba6100c1ef8b108d23014c0c7925b0e061e5c36a92d28b9b063c06a80d3018e196c1eb8dcf00561214114813d1b8e1b4c12d91eb0d4507a66e280018b9a360c00081e90d220adc95d8df28d2317346c18001016636ac072818f00a64b4c36687db0dce06d20f4cd83034e173400080d501a6196c92285e31bfa04d433586070cce18442ba8dfb0a3637dc24d8485073a32c2000c1a701ca02cc0c780d5018e014c32d81e91bda474c37586ed0f961eec34886a90da21afc392800100ca07fc0ef81dd1b62386c03d81010176004420a832925cd0006072818f00a6000400181391bfe07fc0ef8e1b017612142078e429bff37fc70d84851c2937fe0728dfea3a703940c781b49bff095c1424ded83d20adc072818f257637846c286a90f961bac0da41e98166063c3808ded1b6236cc18e81e89bdb063c38080e500a64b4c36687db03d21a946c28ddf063a37826c2c05303fa00d40324d839b0a37d26b9d2850e45056e080807b1b06056a2e6c3130b9a0adc1848d731b0b36146ed8ded006a378a6f6c0b31b6a040403d80e501aa031c029865b00ce1a943ed868b00220ca41eb8e31065e38ba6edc0d3018e196c0db81bd25413616717839d1c65360e36d87dd0dd206c26b9c3130b9a0adc1848df48b9b0c4c07280b3031e0304069805303d236ac03d92d30d9a1b4c3ed87bb0d621a9435f85cd0176376401a8065040237c414a8dff0456479c6b646ad8062479a2e6cd851b0507a605985cd1b520394059818f01aa034c029865b03fa06e48f486ad04be1e5c6e0870303d117360c787011bb6039402992d30d9a1f6c35285cd1ae6377c01881fd00c91c0607281ff04ae47a22e6c053031e4b4c36987bb0e021b343ed86a50d62376c07280d501a6196c2e691d323d2019412f8005006a37b40f4c1e924af15542f151d381ca0304069805303fa0a54115925723a6097c2f48deca4af01ec06980c70cb606dc00282291ade479e0b68090a3a701ec0c7870101aa034c32d81ed0aaa178c94b8dec8b9b014c0c792d30da61eec38887010d7e01ec07280d50182034c32d81bd04b602ec0f68555052a178c115821525da17340d38e389bb703940c780c101a6014c8e9807b25a61b3436987db0f761a9435f87010e22479c0ff81fd1bbe4b8414a822b1bb606f412d85e9042a02ec0f685cd1bd9479e072818f01aa034c029865b23d2019412b825b04be001401a8ddf03d24b842aa85e31c21474e07280b3031e034c8e991e904ae096c6d892e11b5d474e05992ce9b0737f40d38df48167067c0598df5255606848f092db260e24548e98d82922b19ac30386670c2201f470484850936146c48a4d83a5b6067c702819f24ce4c1c97892ab033e063c06a80d3019a031c029865b1b060594013802901f20f5c09b86d30f761d5c0f98e310aaa495c7174d8380c2479c97e819f23ce4c2c0b4818f00a602ec35c8d830fb64bcc373822f03623722985c2551c25479e0b493072556052c32581a1033e47840c780530cd6181c333861123ce4be46c180bb0422146c24d8e2f261312146214d83a5e24aac0c780530d721af43ed87cb0dce1b4409b80fb036235a49268d82a3cf05a496d814b0c96063c029808901ba4bcc105823101761ae43ed86e723cd4bce06e930725e24aac0cf818f00a6024435a87cb0da24bcc09d53078342067c71b52f1a5e2068415b80b31bfa4b6c707814b0c96035406980cd018e196c0f8802b26020f5c72a85891c954bc6059819f1bea4bc48e9c41d2602474a978d2db2556067c98387550eae1f2c3dd86bd0da63814978825d260238e2983d307056e067c06a80d3019a031c32d81f100564a8a983d2db056e4aac0a5864b01a6033402993070b1207dc2aa92571c114c1e15b92ab01a6033402981f70aaa495c9808e46a60b0e641c553038aaa07ca980c0d501a6196c97fc5650bc54bf607292291b91496e06980c70cb61a8c0f29249a4b6371a8f4c0530d5a1e5c38181e5001600148f446ad80a61ab436a9248a5f710748e95237a46e07aa97cc0e501d2374a059c19f255602cc0fe8de2a557067c95552f781761ae43ed871f05094bd620c8d9c8167067c06980c700a6196c9338dcd01ca019435286a70fb61f7435c86cd0d664bc4059825704b6384c702927d25c208a41158d75004e02440b48164a5e3067c0d08e37031e014c9788d8901f604e4979c4851c5d4bc60cf8dcd01ca068471b818f00a649346ba807901764bbe20784191c85479e0c780c101a619a41278dc323ce0a52976c25b037a01f432d86bf0e0202ec0f685550b9a178c8e98e54a53b099494e5209802202ec904868ea5d70b3495d52e98fb61dac21552e787ae385a3a7c7cb0e9d4b9608291f0a5c71cfc3ad4dff84a64b846f7825d1bfd4b86040865b048608926ffc5e91bfd48b691680baa5bf1aec05d46c7881e126605d842b09321ae208fc03300a6) (ReplayFast.packedGroup 6 0x35fe02e8d971c5e09cc000830d243a13346c18087084203641498d7e9b2f13346cb865b1b06021c21083d307b2366c12982730e3e38ca6cdc6690cb613346c1808708420f4c33583d70672101c1ec805d000203642f180f3013615d454c8e33243a35fa54cc153073a1c7c1088a989b0738c41398d829b2f0174000866b0cd2196c6cb808708420f4c6b383d71c0a0ce4139921d080e03640798d7e9b2f382c718826b1b0748747114d67810a196c1368229005610841eb471f80f61b6e074839d24191b0e35e928500d1000697c800083532e6c701418fa5b6380a0adc6c30175053e6d184cd1b3d000600081a7029e38ba059c40b1ca100060ad8d67000202cc0d48b9b029e38820adc14f034638ba0a7c0b300024b6c915818f00a61c7c8f4814f1b8236bc930825d0175053e38f800125b6196c0a7815b189e1b6c0d38e051c724bbc2c48e308db7053c32d815b189e360c8f4871f0166000496d922b031e014c0d491d3061602ec2e586db189a4b9c2ba810118420e746d0415b829e360c0c78d971b36069c6e1815b1b31366e6c191e90e3e02cc00092db2456063c02981a90616366c05d825d1c0e04046c94d9b9b36365e6c191e90e3e05446d481a71c0e365a0a7c14f1b0647a438f80b300024b6c915818f00a6486c36d80bb249e474e303865b0c22126c0d492cf06151b6e6c18d670166000496d922b031e1aec3ee86db02ba04048e98d98a437053c6c191e90e3e02cc00092db2456063c0298159243602ec703924f834e4926702825d1c71381e00092db0166063c06a80c700a6196c0d4830b04ba364c7078485099a4a8c70586d307ae1eec19483390eae0e241cc8e06a437063c35c87db0dce366c0d88dc29b371af43e586d10d721f6c3738d831ace0004059818f00a606a45cd8dcb1b3606bc90d92d29b37360c8f4800101aa034c06680c70cb6368c2668d9f07ae492419c8d9a9b0747a438f80b300024b6c915818f00a604d40d18d831c0a38e412e80bb0d761f743b092ef249e38c2977c0b300024b6c91591e9031e014c38f8e391c0a097405d80d501a60334063865b25db0f5c92483391c59053e0a9814f25cf36a40d3871f1b520c2c0d1800125b6181c32d86110936365c967c25d1b26383c24285d31a25365e6d481a31ace00045cd91e901664b6c915818f00a602ec35e87cb0da2365c95184851c5136a60b491e90e3e02cc00092db2456063c0298e051c72373412e816b02da02ec6c48d750d76358c3ee8de304561a3c3868da8a4c347a438f80010166035406980cd018e196c93083d724920ce46db52ab88d21312951c05302714a8600c81f2a4c3000496d80b315c3192c5708dc0a4b716241e252498d7a1f2c3aa83290056014c1cc9303071547ae15b81f0a3d31c7c20d840d1ca1479e5cd8e28a3a72e6c6cb5199a50a1dba8b5c053090a04e48ca838e9bb7014c9304dcf890a49fa6d4c00125b63814059922b01aa031c029865b006a06ec0088215065216249514d839b0638da6c7c6b90175359e922871fa6020002356d30b1c0900066c781a3000237d2140d22b1b5e06f46ff40018d5a0354069865b0502178c2aa8d8f0346373c000818f00a64ab46e68ddb1c6e01ec07292ef1bfe07fc38f46ad8502363c0d186ad04ae1c7e2f48e128d5b363c0d18df48503363c0d18281078738e412f8df48503363c0d18e391b1e068c6e78e3725f2363c0d186ad0786359c6fa828103fe07f46ef4281883a063c029807b01761ae43ed871f0346034c063865b1c0a384c112822b0501359e6c781a3016636d21e1cd8f034602cc1e18db48d5b107497c80b3031e035406380530cb61ab43258dab1ace48ac57080bb07ae1af49378db906520ce43e58db70eaa4c126b3c0b3031e034c06380530cb608a497081b71ace36a403c81fd22d637fa356cd8f0346373420e92f9031e014c03d80bb07861ae43ed86b11b1e068c03d80d3018e196c702822525c208ac3568d7487874be41e14ded8aae4c121e1cd8f0cb6031c06a81a3083a063c029807b01761aec3ee86db0e1a1d841e183d307b21ae43ed876b1c6638bc33ac39d08490f0e03d841d031e196c6e68df51bb634e471884cd0b12313c10a83c3078a0bb417786752331363e00080b31b16373c6d180c701aa196c0698ded1b2608a401583d71b3e13346c88d8f03fa19ac333851b164d37fe8f681e69bdb00046e78da325ea36440f580b31b1601ec0c780d501a6014c32d825b1bfe36942f1855523a6079c38187970d8237b28e9c1ff0bd236526ffc0011b22096c6e78da325ea07ac0598d8b00f634dc0c780530cb637fc6cf84cd0b12313c33a82ed05de363407280bb0d761f7436d870d0ec208541e183c5233316cc0068335066e1c2c0b7815c9bff02cc6c5807b031e035406380530cb60f5c6ce83290672155c6cd839907161d543e586bd1bdb02ec0728d8c9b9f00040d38d83834a3662392c41b1c8507ae06980c70cb606dc0de82291b2507a62e681ea800300040f48dcc8b9b466414241e98002370c6ea872503d202cc6d38d830b9a373c12b825b1b92371c6ebc28f10e1373e0598da700f6063c06a80d3018e014c32d8dcb063a37240738dcf1bae178c2aa82850e461f2c37f81e724b249226e7cdc9083a4a4c3468dc68e4b00040598dc30e4a369a6e1c1a71b99))) (q (q (ReplayFast.packedGroup 6 0x14c6f28d77006a05620a8c07b00a602ec35d87dd0d1e1ae43ed86b10d4600d43608df91ada0cbc0a846c180a6155c0fe8dfe8d471aec3ee868f0d721f6c358807b00a6379c6b5832f006205460a88090842f155c0a68e0c82ab09c497f409b813605547228217117238dc6c185d39caa1b0412e841b00f6014c0de85d30aae36a46ff42178136055472a8e450836383c35182171c6d1a8e0aa8e0f01ce1a8c1308e1a9b5307fc70d48b981d2393a381c26125c11b066fe91e72489174e000826511720c3210bc07b0002014c32d80850fa209ac6fe82290622097c0db82b71bd607f40f287030f2e1b046c180ba82b3085c04883b902a305440084155a5f2026c922809b25f601ec0cc815902aa174c3ac825d00a602ec35e87cb0eaa1ae43ed876b04c636a46bdce330db72e6c71245d38ba61b6c07380e91c66099470c46db813605542e980870cb6035c1eb83390652094c97d819900f6014c05d86bd0f961d5436d826524891b6e04d875900a638bc6fa8ded1c59174e97c815901361d6412e815525f6066403d805301761ae435e87db0f961dac6bd8dc30dfe1d542e986da9b871d647178df70d1a38526bdc09b25f601ec0cc81590eb2097402980bb0d7a1f2c37f87550d721f6c3b581551af636a600085d31b3738bc6cbc30d063a38826bdc6db1c85311e0008a999bea2a64186471f856e0c4236dc25d0002014c6fd8e33037a155c18882b703d9174e029839d010e196c27c8389084a0ca41ec83d482b3196c04d92fb033201ec00086070c221d640ac92db1c1238141378311061a1a8c15b82d70626364c24d8dc7020212145db927f02a6174c623415981361d640aa808725f6066403d865b0e3e056406b825304d609841eb8e2f1bea384c19c855701ce07fc36d8e2c82b31c7c04d875902aa000435181590786096412f830d1be22a6618e8df282b3196c043822900560f541ec822504564bec0cc807b00a6199c33480bb0d721f6c358821702b24b842f84759861638e238fc09b25f6066403d80531c2237bc702825f0e3e1a8c93287588e3f026c7088def04be38240aa80870cb6035c1e983d90e3d1d66368800106220adc3498d93243a380a38fc71f1c191b4e07380e91c311a8e07380dd01d2383470c92e11af5085e018809482b335ec6b68d771ad60e742ab81fd1bb50556266809b25f6066403d8e4d02aa05647058e3104de099436986a282b30554266821682ab026c2668e4d02b2382c12e92fb033201ec029815501761b4e0728dd082ab026c2668e4d02b2382c12e81990002014c35e87cb0da21bfc7188311061a0adc0aa87591bf1056604d84cd1c9a4bec0cc807b02b2039c06e8e1725c235e2351cdf91c2e1a360ff868c842f09ac718415980a6196c04287d1045237e40db825f1bce07f493a8dfe82ab014c35181ff1c460c7470b409b8cb6056404d808708420f4c1eb8e4507b20ca419c8e3f0732393c54c840d01d2196c2f18555084e45d410b409b82b22a640ac8e4b1c9e102c0aa809b1c1e1b4c6c1c1911ba935f60ff85cc8da7196c2f1855502b2392c0008e3706221b4c722814d8816014c197814c842f014c0a6c39d0715026e32d81591c9e03a404d807b0002014c33480850fa208941148dfd0456007c06c8deb052207f470d825104ae476c04c814d145905560ac8e4b1c9e032c0628e45065e0e7471b81551c1e085c6cd922e8b9b1734351421780020c341ce81591c9603a404d807b00a6085c12a8e1b11730c7471442178816085a369c2b71c96102c074807b00a61d543ab87cb0f761af436980bb04b637f43acc2d725a6053a0aac00106220adc72780e900f6014c32d87d1045237f40db8deb03fa00d403486a50fb61a2c008815502a2365a10bc0bb0d721aec3ed87dd0ed61c3421383d9077a0f6c1ef82171c7e35f4115875882b30564139825301ae0324266865b1c5e38c471983d307b21c7a361c6c301751b6e1cc8dda82b3026c000866b0cce19a432d81590db6178c45c808707a60f5c010833901b2101c04e80f30a3615d47288c23073a0e6471e48b98cb61b6c2f1809b02b213340cc80010cd6199c7188d83061a053c0808d7f1886146c45c4d7f80020c4415b8e170aca09546fc81bd23dd310e8d3831d24051b6e04d84cd0cd6181c3338611084239046c1849b029e121428d8c4282b313340cc807b0002196c0ac85e30db6021c1e98d6707ae0f647068e051c12008418691a70e3e38042b28e2a8db7000432d8e311c92382c18680e9081e02143e882251bf20a3c70b81ff2525056603d814b0cd6032c20484211c62392470580e90fa237e46f381fd2526385c9708d791ba206240b68a2c8137054c0ac8d7f01361b6c54cc2731c6d1b6e6d180011c6e0c4418682b706262edc6ea409b80f6196c6d4808708420f4c1ec809b04a609cc71986db1c5d026e334865b1b52021c21083d30cd60f5c19c840700420f646b38d7f02b2055c00085e301b2155404e80f3013615d46e18e51153237a47198e071c3139467178de51c2a381e116815e9b8738247068d9308320e748b54da9899a35fc0ac81530002053c718827306220c3415b8313176e37426bfcd7f1c6e09cc6cdd21d1c51365e727807b0816365c707825b2521365e727840b076a01ec0a5866b0cd24a4c70d92e11afa100c0c483df1465) (ReplayFast.packedGroup 6 0x1ec02986070c2213dc360849b04ba02ec35e87cb0eaa48ec32d838e8ec7052410b8b9b084638a40a482170002098c18882d70846199c335851b15324b6c04d807b00a6196c3608763017631241088d228ec710840a482170002098c18882d71532014c35e87cb0da21d8c6cf81011b33121409c47638d7a1f2c3aa86bb0fba1d841ce8149042e0004131831105ae0c3406280cb00be026c03d8053065e05341c483c10aaa12141ec83df2542359414780aa8d831844303849b0cce19ac28d8d93090a34420a4ce2f0bd2085c04d807b0002014c1ce8d9d032e35b43ac8d99083e38c419786c10ec61f2c3aa81489b3b085c96d85e92492026c03d80530176367435d87dd0ec238dc3ac841f1c620cbc3604d9d873a17a410b809b00f6000402980bb0d7a1f2c3aa87591b3a05260a48e1e9b3b13dc303865b0c22126c6cc8485071f344c2e5838e8293098c02f82d1258a07dc0138555029211dc1c74d6d833238da392d2d31b45086635e87cb0eaa053471842178002085c10c8d6d0bd21c941854d6d881210346b68d7a9b2f16247014d838c3a34ea10cc219042e09940008d968ea70004132830d063a372a10cc21700020994186831d043206446e542198bd2085c185826500020c3418e82191be50e3633586670cb6146c69185cb1a410866000821704ca0c4415b830d063a01ec029825f0aae08640fe8de0843348dc05d42179c66360c6fa821900021d4c28785e908ee38bc1ce821707191d4e04d807b0846107c71787591c62155c197814d0d821d4c6cdc7dd0ec1360e20684110bd2391a1e9c08707a50e36029839d0719086610c8e2e9af7103c7224d6985220362360d25b078238141ef87031ae90e361c4838f06520cbc62392751c9908661ce840d00f6014c71b81990bd20f0c24c415180a61b0204dd2f901360864721409b82a20e343d8924502a2026c000850f04320e343d8875908224b6c23b807b04c635a418882b705ae2a646bbce091b3a0974923438d813600040a886670cd20e346b485f11adb142c287866b0c26181c3338265061a0c4428f831d091e0b7a6b4c2191c5d1d6e05d923902710e3610c85e9071a3854394c2571bed0e360a885e9043238bc0f4c00100a6196c139830d0622178c18982b70aaa38546fb81ff03d108660a88219071a1ec492246c180ce001c1c4438d843249146b4821902a2196c6bd875b08260e341cc86c1010e0f5c19c8e3c871b054410c8d690136000428784771ada35ec00080530cb6178c2aa8e331bf638646bb830d03fe0e3418987289af737ec12b8e188eb735a410c809b00020544287847700a6196c7198273061a178c18985551aee37ec70c839103fe1ca63ad82850e7e1ca26bbc329065e311c7244d6d84e638ca359c2710d6535a610c809b000205442878477248a0f361ce840d00a61acc139821707120ca41978c471c6108661e682191af52a660a5819124f2373438fc2d7062108661e682630002026c0a8850b11724b6c287847700f6014c206839d0d661d6410c8e311c160c4412e8dd1056e0b5c0c892471b3d08660298151013600042878477073a103410c46b3881a196c2f185550e3d0f360a8809b00f6014c2f4875908360f3454c86b30eaa1f2c35e80bb0322374a359c41b0002143c23b80530d660ca41978c4724ea1b041c74c478cb630d604383d69533097c6fd46b388360004287847700a60e442ab8dfa879b05442f487590836026c000850f08ee01ec029839d0d660f3454c8557186a097405d81911b892a6602981510136000428784770bd21d641ce8a98986b196c93a8557010e0f5c6f7802b25652a6620d871f842e0e3a1e6c41b0cb61ae435e87db0f961dac3aa842507120e3c1ec8329079a49d2359c39d02a217a43ac841b01360004287847700a608661978389042f4ba43a841518136199c33484230be2000406b8d9b0136108c33386690be2000406b81511c660c3418e8e2482a3026c21186670cd217c404d841f042e05447188b9b1c45054635982170136108c3ac815104ba0e7420480d701a201ec02985890e3e07cc0db92e904311c7e32d839d0aea30a2359c40900f6026c211875902a2097402981570d3702ec35c87db0ed60e7421542178136054420f80d70002085c34d8e31061a0c74711469b8136108c303860f0ada1d6406b80010cb6162463085571531085e04d84230eb2054412e841f0812035c03d800100a6055c05d86bd0f961d5437f8c47037a155c0a681ed0e3e38c20a8c09b0846199c33481510be106a612c825f1be105460a892db035238120a8c09b08461d6420f840901ae032c03d800100a6183c303856d0d6635b461a81510e0637bc12f821725321a6a0a8c151032235a261ac66b0cd202241ef8403186935b632d8e0b1c620894147830c986b196c61b85cb18691ace20480d700f600040ab81531aee1acc0a887031c0a0c3418e8e0282a3026c2118759083e10246b781511ad935de04d84230eb2107c2048e0b1bf2054612f81508d6700c41ef80930d661f743b6867482ab196c20881551c8d35ae1d184249173021c32d83d7067200841e9866904c60364079917a8f63196c0aa46c1873a3922351c7b10fc605663f8867682a3021403d80530176196c1308703044a08a411581b702a2390435d87dd0d1e1ae43ed86b100f6)) (q (ReplayFast.packedGroup 6 0x3e40b18169013647841df865b04e6178c186831106260adc10c81e9082635fc6cf44838cea026c0d7826b090601f403f8e0a890701ac32583bf013619d40d7826b04e61264185805301761ae43ed86a5090616243468df8835f020c000816701f2009c0b1816923c2026c029865b061a0c441148313056e086403e80bb0d721af43ed87cb0dce1b440d781371b1919d61df806b1b6236ec6d58675081636f233ac1ff00d636ec03f809b0002014c05d92930d7a0e3c6d787cb04e61bfc9388310877f026c03580010c26181c132830d06220c7495482de813701ac00080530cb60efc6da92ad010647840b386d3004e00a407c86a91c620f5c1ea8e2f01ae1024210841f07b2026c11492491c6e01f40cd867501751aa603592ad1b6a020c000816701f2007401383bf0da6192c03f86a91bea4b6c70286ad0b121d6413886c10d86066c71b86cd88461ec2361c0530d6602ea360c4131c5d1ace02986bd0f961b448f581368d5301ac95686a903263732354c3bf1c2601ac9568db5010600040b381071b121b4c93b86a50fb61b3435c825700fe03e402980bb0272102420a84770a1e38da33ac0530d721af43ed87cb0ed61b4433a8da11b32393a349c4210f611736035800100a610846b38c4700520ce48aa8db71b6236e46d5922b006e0e6407381ff00d21a943ed86b9017610346de40b3882e02ca10bc2171b49126670b8e010b123872241c0830002059c0838e011b0e49dc6f743bf80d6192c00080530cb617a46da92ad0eb2020c0b3926700520efc03e825d0b1238c41eb8e2f0812107c97c8e331c6e0e740cd91d8877f026c1308e04829b19ac0a6438f80d62b8210ccd93176e371a10bc5891b250556241847f0e150536041816302ce007408380d901e606320a4d20f0d49026e03580010cb636d4702808324aa059a035c06b01ce03a470c809b00d603943a940b99bea1d6430786070cb615b471785571a59026e03580e91c6501ae0aa814900d602e40a682170cb6102405b809b00f638643d88dfb03fe0efc57c820f1659085e10b8e188173052405c9244831f014c0ff818e842f383413582168173053405c806b000209cc188821904aa126415b807b1bf60b5c3d88da11c860e3c08081971b9d126605c821904aa00040a6828d84e60c4415b830d06260a1e0298d7c8433053413980b900d6085e0008311056e0c3418980530cb6383404287d110e208a46fd822b036e07fc12b921482ab0524922414d80d638ca05cc06b02923862035c14900d6102405c840d0822391c0aa81e9081a38ba035c1490cce19a42f8806b000205341398311042e0b2c71042178292385410b872903d1085e000827306220adc03d8053084637dc72281ff04ae066494980bb251e38220a6ce2f00d7052433386690be205341ce809b0cb6172403582730bc615d42b78573196e32e430f8d3a80d705343d8800100d635b42878477079901ae1ce814900f6014c10c930b01761ae43ed86a5042e37d40ff806a8433085c10c82571be908660a6807b00a6196c05d8e051ace09b492b8218842f0524709414d8292199c33485f1029a035c0008423042e35b438f922e842f1084211814d25b6035c1ce81490136000402986070cb6184410b8311056e0b5c24d828d050e095424c8d130422310224cce1b090a3652146ce0f1c16364c1978693090a1b5c9718388842f0e740a4807b00a6085c9858498842f053496d8e04829b05243338669029a17c20d4c3c303520a320a6c0d7029200040298423029a02d40cc8d6d1bfa386c186831103fe0c4c15b818f0b9a383a0c7c0d70196196c1148225036e08ac90a414d8846035c0a4807b0002014c0c78311056e085c6fe8e1b03fe095c05d928f0299085e0a4821704120a1c34dce2b04b637c2143c07b00a61a6a10bc0d70002063c18683130842032c1ce814900f6014c32d821704520894013822b029a1acc12b8dd9006a080403486a90f961c8c14346b381a2052400080531be2385c6ef832f006a07f403486a50fb61d441c48477090a05146ca414d8cb6035c0658001061a0c4c10b82250456108402980bb0d7a1f2c3aa86ff0d66466c8ee855503fe05346fc46b38002035c18882b7019637c46ef81fd24a5085e0298e011bde095c0ff92f6831f0e740a4807b00a637d47098de304ae07fc01a86c28293000410b8149031e390c0c78409082610647278e491172142a0c7c409081a102c6bd850b117239020a4c149042e1b6c0c745d38176366c35d438f8846393a0c7ce330293085c13180011532052410b826325b601ec000838f06220adc16b818f0d821ec418585d30a1e11dc6bb45d380f6014c70785d304ba48fa0c7c38f042e052403d8053073a063c36086b30616097424c46b397361acc71446c1871e063c10b800104c60c340a4809b0cd6199c32d84f70a363124621828f124e083c448438f871e38ba359c39d0002014c28784770d650e3e0a4821704c64b6c02f809b00f6014c32d85e9249202ec35d87dd0ec238143ac86c11c62021c9764149842e05245cd838f1c41174e0298724871f052410b800104c60c4416b830d06262a645cd92db013601ec029876306160e3c2e9841f031e097405d86b90d761f6c3ee86e70ec21b040da8dd08d830cbc92d418f842e2e6c0c745d38ba6383a1c7c39d0136) (q (ReplayFast.packedGroup 6 0x3d430992430561026e0b3806d856e00bc132807f063a4bac1869279018e033406081a7017601b40178265063a0c3406080cd013647dc0178265063a0c3406092110529026e15b814f005e099418e830d034e03049759279013601fc0008d4b1abe353420a825b037a0a541158215035e1c320a7c0bb005e099418e830d034e030406680c725d649e403f814f00db1c0c438818f0456006403680011a8a351c2848d491a7a040401d816d01be02440ae86b10fb61b620a7c02f04ca0c7418680c1029e0a5406691f72421053e0008218817700bc132831d061a069c06a80c125d649e404d827500fe196c6c88d8b1b1a34dc0f58da3029e105414a822b0176364c0aa825b1912085462782fb0e1e1c4c17783170f961e5c3a186ff0eca1f8c0f683c50f8a18b419a83370c0902ee01792eb04ca0c7418681a71b16053c69b8d8d04ea19ac38181891aca05b405d8a8514e62a8417d83e507c645c20aac07f0cb6364c10b825b0bc636842aa80ed23da07b205dc66b0cd2100a017c02f0002354c143815500b619ac0369283018202ea143c107257a455209bc0fb026d08666a685e90b123582108c02906f5063e32d92b282cf00046a84155808e020c33592be817706340b1409b80aa015c6c8402f9b6a38c401792db1c0a48ac10880bb0eb216246e680011aa6017c04d818e81771b046e681911c2603ac96d86ad1c5e016405d86bf0f761e5435d87dd0ec20cbc7028d390cce19ac71987b10846146c71b84cd02ce0f0462484ff0b0a162c1ee82ed05de0552108ce31005e4b6c70285e90eb216240008d5301ea373402f866b0cce19a432d8e33031e011403783b1075e147c1fe8e2d07b633a20d7c7dd0d7602c405d402f805e36d205cc08522d100be05c8e31248a387c6fa802f0519025e13685e2805f108c7098dcd01d6064433383251bea095c02b80011aa6016c03d865b1c6606bc35c87db0d620b5c06980c10bc608641088d75005e05b41ef8097050e4a2216bc66b0c26181c333850b0a1e147c259848f05c60baa146cdcd032201ec70980eb00ae095c71b841501761afc3dd87950d721f6c3c984cd0b92199c19280011aa6016c69c866b0cb638cc28d8167123a320c62484ff062a18bc33c87ed0fe21fbc3f187df0f8a0a34702826d04520a1c00c9282851b16142c582ef0cca18140b783dd0862139a143c0850cd2196c128822484330114108c57500dd082e35f80ba83d3011402d9282835f102c05d80ef01da37220c7ce331c6219ac334865b1aea100c0c483df02da2aa205cc0011aa602e4042865b04c208a407a801f003201b20a6d22d012902e670285e915c2181c000860f0cb615b46a98e311bea38bc3ac805b01ea155c2c4814d0171059e33586670cb6146c691414d98c2054c56a86fb00d903e60008d52816300046a380ed1ab501d6024807481370114941406b899a38a2000c001013606bc035826f061a0c4418982b705ae02c40b3927901f2107c0a641678162086403540b1813601ac000826f06220b2c95a809b00d60004137831105ae4b6c0d792310d9a0e3a035c09b0002196c0f4808700d6059c01483d701ae107c186831106260adc07c406b83d2021c1df81af016202d404d806b0002196c6d58db1041636bc135830d062208a418982b70056063c1eb420b877e01ac6d88dab03fe36e40d780b7016202d404d805304160c2c93792590d2e0e746de420b835e02c405a809b00020a320f4c09b0002196c105808302ce009c928820b23c2026c0f4821106150a063dd86c8842306bc035864b2532162494d41e9813647540008163077e06bc05880b50cd609cc186831106260adc94c818d23be03e4211850f03d211dc1e682871bf503e6041800102ce03e40b1816923c206bc1088bb703363752108cd8d032a368a105c3bf035e02c405a809b00d60004029865b1b5636c40ff820b010a21c4135822904560c3418881b7243d082e03581af016202d404d8001071e0a346d741af84164be40d7821104331a4c92242118136082c97c81af000209bc18882d7056e0c3418992db010e08440b181670d3605340b480f90842086412e830a8423000404d92f9093206be10580870002196c1df821102ce00a41eb80d7081210840d481ae8423082c1df809b00d6014c30786071b5636e46d881ff04ae1734185856d0836155c14088812525082e97c809b09060004137831105ae0b2c18692db0cce1a3419386a9010600040b380f902c605a404d8311056e0c34189806b0c960864108820b051e25e2354c09b00020c34035864b071e36bc12a8211041636c43548c43051e2222354cd8b0cd6181c3338611084636fc24d851b261236e2346c09b09060004137831105960c34333868d064e1a6e041800102ce03e4013816302d2026c137831105ae0adc186831325b6017c029814d04320314204807d240e02ec3598d8c8d1b026c2418001093309bc18882cb00d636ca241c09b0c26181c241849923c21b4c33ad2d1253a0c7416f449981ca01ac6d344838136000430986070cb6120c129830d06220c4c15b8499010647840b1816705be05a401380f9063a08a434d82188933026c0008253061a01ac6d58257253e36c2241c09b0002196c33a808302ce009c9288483013601ac32584990ba20c2a24cc483081219d4041800102ce) (ReplayFast.packedGroup 6 0x23ca46ec34d068e23726e9c61d229e0c0496042c5a56e134215ec2bd0bfa0b126e8c03107be024a1e0c4cd0781373e13282949b9b16e42734dcb84de07c26e4c11322a9371e32586a68eb701543ad4dc58a66370e31f861a9b7f154c2e185c5015d04ee0c9923f027536f625584b106e936de12380f3015536d68a78db3a2a619ea6d8c4f3014a06326d4ca710606304a6d3c5230a89369634186729b4713a43394da189d2344a6cfc4e908d9367614783269b330d7c23a4d97820e05826cac6070ce535d62d78d749b230bec17a4d8f8b6a19ca6c6c5c10ce50df6623867286e70dcc00d837c9b1719fc3394d89809a0fcc19c83749b0f185c2a94d7f8de61a626bec6810ce535ee3e792b89a6f16a469b4d778eee1e7c2a185ff08a535d61a683ea89af13e426b4d6d8b7a19ca6b5c5c90ced35a6320849a9acb190416e4d61887611c26afc65b1aa53576342851e9ab71a3c36c85929ab310ec23747178d861c5a6abc7cf0c9935561b585529aa71a143394d518a560f8a6a7c68906453536135830c9a971f3c3234d498d0e19ca6a3c12d08e53516297852d0059350e1448d6898c3136c6304d41a59a0c6269ec12f056534e696086469a6f01fc03e85250b25344e344867285f30a6417c4c6188661352004d2630012079a621c0810311310602680a8976f0f4c61a833922f50e2e1c5814900d12e6629883e295c313b40c6419d808a02a2086c19d021a058256ac5c70809147628e866f0a2d2a660898160922b03d445cc04922ed06be29c81ae910313c433947ef89d60ff23c5c7250f16133a3f6c31f0ce51fae15182ae8fd31a1c19147e780620e8c1f380670fcb4b5404947e3874e019c3f0c6af0d7a10aa3efc0ab09e616fc3ed47dd834a050a3edc5ef0ce51f4e2dc84828fa346bc18b47a38b6a1e8a3e5d22723f91f2600a917e8f8f099c14a47c589de19ca3e1c5c1049d1ea60d387a88f8304cc08482ae8f7f14c424147bd895a10ec8e547bb86560e223dac5dd01b11c162ec86c10e091ec60d8809324e61ba23d7c75f06f11eae27086648f5309cc8c247a38a56120a3d0c5b509051e6e94381b08f330f9c04947978cae0baa3cac1390f27464c33a478f8186030418647858e6a1a4a3c1c02b06ed1dee32b84c08ee72e640d84771845602aa3b4c2b724fd1d9e38680708ecb0cac1c547638b7219ca390c1bd04aa1c8410a476186260c1a3afc33d0676186a3aec065231216923aac04722fd0b860a2864105b50b6616c860d05c11d4e0cc9224829b01e40a6475180ae37fa3a6c25f252d1a5e02c86968e93064c911474781d235aa39fc40f08551cf627b8914823f03f408f4137832604da397c19325451c060c987008a130004284406980a601a2032c05300c9019e02980668a8f187c2a345498c3e15220f2c05703c9025603c8094842b01f410a415d80f605721c5c0590715024603c8090871301641c4439180b20e420f6c05703d9079e02b81e6827b015409e413980aa04e209dc05502750f0603f83c0812701e404944578c42115a22dc62108b51166310845888ab188422a46498c3a1922326c61d0c99114e31084528a97187c2a545438c3e150a2a2c61f0a891ca602e92428e4b1f4c3e3471d8fa61ea238dc7d30e5d1c1e3e987068e331f4c3d046958fc61a52389c7e30e311b863f186e08e1f1f2c3c146f58f961bd2386c7db1b1d17363ed85cc8e071d243a346ff8e921cf237dc7490e391b963a486e48df31e6c3c746f38f361dea376c79b0ed11b8e3cd875e8db71e6c37146d98f821ed2369c7c10f551b463e087668d9b1f043ae46c98f821e8a345c7ef0d151b0e3f787ae88731cfc21c46c18e7e1efa35fc73f0f311af639f87708d771e5c3de46b98f2e1be2359c7bb0f091ab63dd86ec8c971f7432546a98fba1d3234dc7dd0de519963f586648d331fa433246958fc21992349c7df0cc91a3e3f386648d1b1f9433246058f921812345c7c30c0910e63b9843880231a6400846758d2a0042325c68f002117363458010842f014c0c880e703fe00cc0b582168b4b040402a92188b47017c96245a189e246e22cfc6392391162e04291a08b0b02148d143cf810e0f3a057c081015d02ae04080aa83e3017c0f843d1810e0f421eac08707a9139e32d85a083f3017c0fc41f580be07d20f9c05f03e507de02f81f6845302141144221810a0882111c085044508960428224893302148b34227810a089a241c65b0b49050e02e814280e7016c03940a9810202a2053c081014d02b604080ac828f01740a3414580ba05121f2c65b0b450f8e32d859e80df016c0374161810605820b2c08302c901ae1da806a831f02140c743dd80be451a1ebc0011ac10f360008d5e878b00046ae43bf8002356a1d8c0011ab10e3e0008d56871b00046aa43378002353a19ac0011a990c560008d4a861700046a442ef8002351a16bc0011a850a360008d40850f000469e42198002351210bd2d700c907ae02e91f8835f14dc01641558f821c6a0a7c0e724ed02ee344915a8137171c12540718ed610a2036c5bb049901ae01786130c0e01ac8f0867480d700bc03683091bae01b4035802f04ca0c440d385e906160e3430786070ad901ae04d8071005e0994036806a813700bc03692bb0bd2365c185406b8622069c95d806a80db026c017806d2406))))) (q (q (q (ReplayFast.packedGroup 6 0x13c426c808b0ae60c82372c5ab1c390c8606480c7010e0c4487c893106422244483892305fa0ee63108dea86430ef4478423385ee19c404586830192031c043808507ca17a411942f78d0623dc339808b0192031c2f6823386220c82106c4770116032c06480c70a0e0c4487f84f9123905e630c82b0823b12cc6fe4077811623dc6fd88111c6208cc42688a905ee01dc451411b8c521e1203bc8a109c638043fe82fd0c3a020403b80850106054c33286930dca1e1c630870b113e023c1dc8f391e6205ec0bc820d023a046c3c981368e1713ac49c42f78d1213a445181530102021404190191e7a083c04788b10ec6227a119c8f70116204471882f70e16214c1198da1123908ce30e8081010a020c26f815305320bf480c8f3d04661cea429c8111c620bdc385829905fa18742d3882d09be054c39dc6650dfe0bca385c86310ba13a46d6862b05fa187449c885309ba4b0a17bc811011638c439d88570c3a1c2c17b886909ca24e44724869853237a217bc20f0b5a0a6417e80810046005404284e305ee3d740b881331f551c2e408808b1c621cec42b808101061c2c487886911ca023c79e8153120d1c2e408808b1c621cec42b808101061c2c49c88fd011e249c79e470b902238c439d885709c621a42da82990c560bf430e8087010a0f9424185c90a421c2c2d98e1290d3021c040887e90af21a442b487f8b72100a434c8f70d0e21a449c885290d30a6430e84e11b1e37a4434473b90221cec408808b1c6224242758671125a23f4493887e925b022c04380850906185c157470b9c222394385843311d5242626c8671053218ac17e861d010e02144318909123a10cc0a98e1912621e8c241892d0a4216c43854e1985320bf42d68e388c0b181470bc6f308a536b604380850b5a16c443487a310cd34e6279840290ff021c04080831e7a407c1ef90208117022c43f49398b7e38da456c6650dfe490243fc847102121ee04080850b8a093a43bc4b508d9211e0408085051e3862045c08b1025210e040808309e204bc0c547c98102020c7174785894234e22c3c4e9095635621ddc6bb255d0ede7c8816d1e45022e0408085010638c404583bb0b0e0edc4238e171c4a13bc43d887702a6023c79c473b8532136430e8de8876f0edc064802503e202f400a808520be1e1483381ff0e763ae23c2c085063a41a21dbc0c9004a07c40428785076e3b241009099063a42721dbc08503fa0edc18e8ede8f0b02f43e4473b8af201ba2c3c3bb011638c4064802503e202f400a808501061cec2c3887f10ce210c8bf892102a61e122c3c5871019210e04280831c3640322c3c5b1010a021c33883e50cde0bf404181d3201a41ac83789270b0e15143d386fb047a1fee13a85f08e770ba442186db8c3a172469d43bb811619c417488431c62021c042820f07760c7436d85e907c91b6e26c82fd0c3a21a44938df70232389427788fd0b66023c33286e502f50eee045866f0192031c71043b783fa07ec76e408d846208b47b1408b9bf638c447b8dad0e76220c49c80c9004a07c4043808100ee021434386730b7e16f449386db115a419c70d906b1eaa417c81a8fd704ae21343fd884710a60edc1dd808b011a064c08081dd241136b639d8939010a0c7c18e86730b7a1b6c83488ad83a6203236dc0c9004a07c445688670db6385a49cc883041e249a441c6871b1d1cee720820f0e7638fc6d6473b8102020c18f86730b7e16d42de88fd10d2220c39d89389c83020404280831e72403411a9017063a406a71fc081010608c41168f3a9c7b3d5c11790729c73083c17b4e37810e02042014e338a4a1512710c3110649385e0428e171c4205b40b88f949c43385c04080851e4e05ac7a54e1b810202147aa816d206923de06480c7010e0c44017473b811e074c79a46db817a1d542df8119010e021436d831d0b7a16d447b89211c4224e236dc5bf0b6a020404186db041e21a444188fd124e023c6d68f3703fa396a36dc29905fa0bc439d86db0b7a219c49082fd010a020c26f815302f6386c6d64927924e21a2718c081010620cc717c4ed031138b634692b10c99384604380850b5a16c47084e2b877a133a714c43308a9389601180150265388610783bd21b53876292820f077a164a70dc235202d36b6040808501063cd4806822f201d1e1674f81fd2021157e2af861a85ef021404182f71b5a1e1270cc5c104991b2634786c90a85385e040808501063ce480181731f0938561608e030c91384e93586789bd30bf46f44e1191fa1e8c47b492782a6249a6fbc081010637d66fa8df69c0b18ac7024df59bea3e5c0b88f4c9c1b1cdc3964df79bee401a704c0810106401479e81731f0d381616086471c071a843ec4e01810e02142d685b111621e8c4564dff8d3e11526fec6390cb137ee01180c7028535fe6bf84529bf3187469c4df79f1205cc79f4df582d605b47944df182e23d4a6f7c269038a07ca6f6c04d01552c265908b0f06922c22244c5fb0bfe12226f5c5ad0b961a543f88dde9bd316b410786930e6a0bc26f3c667039b072c0e6861a8b9b015c0dc85cc9bcb01fc20a870c9bc707f40dc81d49bc3067c0b04ddf8c5a19e26edc4eb07e219ca6ecd1050746443a6ebd1630c91375602e849291e713b425588dd887646ca2a4c5250a91234646e88d10696) (ReplayFast.packedGroup 6 0x9ec69f846906ea390432d8c4712160c2c114802f049623446d9ce07066934fe02d838d0ce509ee206805d00b634ec74a8ead032634fc770825b0bca38042f68f0d1e0a09ec7734d3f819e007c2e085b5044534ee23489389217034402f805b0042311c471c06b0761234602d83370ce51536244805b03da20bc77a854d0956246a2a6c05b0cae0efc28985110726130433982ad091a122c49c861b1e0e15342df88d111c60d24485477d80b6122478a81ed004200743be845f091611123bec48900b620bc78a81ed07261df241ac4db1c511df602d8ef30a2614441c780d1019a143c255848d0ce60ab4760861b0a9a016c49c8f0300be3b442f68ee90b7e07ec4688b088913127441781ed09121df425584b7107e209c3148db30c8d1df61cc83a300be017400e8013218a3fc4099905102d203940c98d3f2111122641781ed1a76144c00083930042004c2448e4f1b5a440a244c1ed105e34ec2898e510a22000424e8e55095612dc23488270ce620fc30e86290ff2039402f805d00a212248928fef21820e1c1c184810c8e1f340df81c104be179489844898b4e18a41ce86470f9e1f343cf877d0912150c2de88349cab0394000839300be017400e8013026605a433989391cb60e747f690bf1caa420a72dc0e500be01747f790c1210a39560c98d3e9ca300041c980210026393c724d04d073a413a69dce491a75393e2348e4b86f20dd42e18e409c93017c02e801d00260394724912921923fd42348193026605a469f908c9c930e74072805f00ba0074009912f1ffa433c23481930266424c0b48d3f8f36361269dd05b073a415215dc2bb1265249e02f90c7124e4312499d08b074e42220f6c1ed00b639fc02f8fa51c3a3e7a0f6c1ed105d0aee0fe887c83db0e4c0f68399073e0e7415d8fcb12370344066850e872315bc47842bb9f96161c23b805b051a017c02e802100263dfc7d38fbb1f9224e41ba85131f4223e47cd8f8d01ca04046c291890e5d07b602d81ed057620bc2598e4c857707b402d8e8700b6392c23b805b051a0e4c74282bb0b0e14442898e488577016c02f8e7700ba39bc69f8051100224cc741840d05760e4415c8e890bd239e402d805f1cee21f40fd8e748723016c0768e728577017402d8e6f032639ca0f6c05b00be39dc02e8e6f1cf603440288e730326393c7428e831bd21034076865705760e1c0f68333038201e403f8e5711223a02199c05b00be39dc12f82571d1217a473c41c18326082c95786ad0cfa07020f6c05b00be39dc0dc8e748383064c0f682b705d60c4c0da41bf838206fc34542bb80b6017c73b805d1cde34fc02887ff12360ae402d8d3f1a750ae62ab825f24c6497c1c8800d06660cc493f82bb0572191c34587cc9c9f11f44134e4d9d0a392e1cd8e829c933a0c6f489390ce5391e28584929c8b14942d485449c87185430484969c830074009916d02651b8e32683a90dc61f5a71fc5ed0fb538e629185429c6f0e648814e319c6240240b88f4e9c6305cc0b58f409c5f189433b4e1d83fa202270dd1c50c9938662e380a5080d1b5627886d49c0303440108e0091f3033400e916d02c1239e473838711f138467088e731cae05b47384e119c2239740b88e9c9c2305cc0b58e5a9c13008400985bf0aa20dda700c5bf0b6a0f421c5cdad1de5003e0078005071508ce2d882329bf710c48df4de99bd20e741d18fb89bd3016c73f83951cf936b61ce83a3220136862bb837892730084009855106f124d62e28672926310c4229492d80be016c7688929a0c60804851492780be016c1cd83a71da1236e46d849f1225248e0fd891d83fa3bb248cc6a9069d243e02e8493104d24262db83d0920346dc47ec3170e061fda47bc4f109e60dd2478c83910320e1c41348c183fe07f483848bd83fe2022458c5c51153361c15741518d561d5c1ce81508ea3095c3a846978d2e079a451c1972361228630a8619039d227e195839707111c160dc825f03cd01160228704913b01248f2471f84de1c7a44dc0c50186178a448c3f311130ce41e7487fa38e07c209ec197020204f243ac05503364aba382c0f100dd09ee02c855700fe16240de827b0e0a079a13dc27b0777085438a86c10bb109ee13d83bb0bb121ae0c48ae1020e4552434c68f0db21632431c6d90f1921760a282e290af1f3c3cf854290a710ec426c6410c351f262d787c8908f011c729482d8972472a414c34b102314942a147fd89da146a3e4c3490a851a8e351858c8f7f19c40c48187009602aa376c6ed0f491e4e3208490879319bc33683c908050da61538129056509362e380a504990d5e1ab83690059084600b82108f0b16c418081d304f2090239dc04d015d1c2e04380850f7d0bde2e5855a841b211c03bc08b00ee222444e80c9004a07c443a820d03c623042b788bd03a60324063831120f108364448081010a426c7ad823120c101de106807710221f24402808b0d1204743e480cb018e020c41681530e16196417b850f20461cec10784f912311cee042808320311c2e0118015096e04cc70442f7810e021430487a080ef08343e480770116226c435870b05ed0c8627586890ec50bde04080831202023c49481531e79083603b820d126908ce0e9854a841b083404582330d06008c00a82f702660ad217bc59f105108ce11982f709e6)) (q (ReplayFast.packedGroup 6 0x33400e816902d6236c0b0902e91b700740b480cd00060f6c1d1816111b5240e232837491b705ac0b480e500b60e3c05f805f00ba01440098e31202a3f4481580a903260fe41f983fb205a1f6c03f840b203a053c12b9220919b4b540a748bf9a7624b444cc1fd20e90f6e02d805d1d2e000c1ed8eaf032603ec09c923d0dd63c4407681b102d203b402d805d1d2e064c07d8139247a1bac066801d036205840b58ea2903f05cc06f80929003190417143db80b6017474b847707b63c4c23d891b1e291ec601c817102411dee010801309d234fa1edc05b105e11dc779877b09d21a1402d8f11071e0e4c33985bf103e38247008f0307b63c3a3bdc3930ef513360b987b084f718542394003800620ba0f6cde11d41000e13d800303da13343bec4f70519133600e801309d213b409984cc8deb017402d8e950a2f0e5474c44cd80b637a4741442989ee0344066805d00b6008400e86110c0e0b5c623915509361214284891085733b4476783951da909ee02f82b904f60e8c21490c4891345bc2798472885309ec1d182b91c39025611a809484f70ae4001827b03da0e4c41791010cae44942078fb900ba3fb427b842908ee1304233828c886b1b3441f87d50c9910a6413819b093a12cc255883f104619343e7877708ae10d4219813909fe1afc36b42b9873a0e6400181ed00ba0ae441384851fdd0ae60f68477073a0e6420c800304f6127402f805d22063fbc71d90c10cae066c827805101ca1fe415c883e866713b4146c6850a35000e1c980210026000c1bb8517051a0e4c1c8428d83da13dc02e827b07260084009800306ea117424d860d08d20aca001c4cd04f607b427b839300ba000c234865709820a34308860709350a361c984cd04f61224001c33300b63a0c0f68517066610a43be8485033613ac20c805f051a1bd479683f31f4e3ebc0018fc48deb0f64275877d03360a3437a8fae851b016c1468e3e8efb01747bf44298666145c0f6805d085212147bf44298666016c14681ed0a2e1064266827b00be01742148f7f1f4e066c3be8f2d07f20fcc1fd8fc50fb63ebc001c07f00a2000a3bec05b051a0e4c1ec803101ba1bd47d785ed0efa1fb402f8fa7019e02fc02882950bd208ac7e6825f02991df623291868deb0374018805f1f4e01440ff83851f4110a602d8e828667145c1ce81ed07b2106402d833300ba39bc0cd80d100a239cc07684290ed637943868e8100f2224472b451783da145c7df805b1cfe200402e8f7d0336103c074805f1f4a0e4c028802100261df4931815b0dea1af444c8377115f0f6421448998a7a3e7c01a81fd0372076243cc6bd0851200602f8fa504ae097c7d685e91f851df6068807900fe3cac4488fbc8a2f016c1c784cd04f60e4c010801308d20dd4244c4890d0a145a3a4c899119a22fc49d88af0d3f083c8a5467d8d3e1932328c6730caa131228bd2ab0caa1222266c27b00b613342348e7b1f660e747da44cd83da0e4c266827b09ee017433e851b0ca2130428b82ae8cfb016c0b389390ce6194426244cd80b6059c1c9827b0cde119433e84cd1c823eca33ec05b02ce11943378e411cf5133602d81670ce20e4c010801304f611941ba866f11f20fbc0f684f700ba0e747f3910d2042121426682af1222145e30c860d09350aee314864684f7145c0f68e4b0cfa1d2413d82bb124d1d2627b867d1baa0e4c02d874911b60e7c1cd8479072e240c2358f068e9313dc6ea805f00ba1df41ce90cd1ff6121484881fd10f119f600e801309da13a4099451783da13dc6ea805f00ba016c48585170e9210644008eed1e323a6c76b80ef04ae12143ff88751d8a19f40dc81fb03ca0adc77f877d061e1452400c74909ee11e4487474980b613dc6ea805d1e26393474b451789ee375402e8e55124e145c1d38ff121d611ec7274517924e13dc02e913721da3fcc20781ff04ae24cc28b905310021d2272ac4f71baa017c02e839f073a43347fd8e5521dd0c3e06780cd0d120c3a72ac41900a2066c24287ff0007039c0ff82570e1a1d6c352800300c9393e0ff887885730ae434e4e4d88f6209a725ce4b1c9a3f041d38fbe9c9b0e7c1ce8fc89c97016c7268e7e9c0f0e748874913874e4422485c5ef121615323bec4f71baa017402d8e9b090a244a13dc4f71baa017402d8f131d2e11ec48941ed872607b4417827b0efa393c1ce8399073e392c703912c9c971df4727882f04f61a141cf8399073a00041c98e4b2259393e0f6882f04f61df434289271c9e0e9c70ece1d2111393e0008393226e0e8c72791269a7709d40ff892c8efb09ec41781ed0726016c3be8d3b1cb63c4c78883a11caa3c0a72dc05b0efa34ec1c98e5b1e320e5472a8f089ce31a147254e5b80b61df469d839307360e5c7838e558d0a393a728d1c52571393e7038e4b9c1219ca720c0210026392a703c021002611ac69fc4eb06e90e1612b81b9046a053404a83850d6a4a340f3475183f61d4269dc0d1019a01743088607092e143a468c05b12160cda3bec05b1e3e3c541cd8f1a8a9b17b4339448988d2234213dc489105e07b41c9805b0042004c3be827b079a3c6c1ca8f0b08d20dd469d86851c8109ee0f6882f09121df41c985110a2615341ca827b00be016c0108013062a393c76748d19a76390213dc0d1019e016c0108013003e) (ReplayFast.packedGroup 6 0x130c2628477088e04e43678559024505d61c9877b000239c205ac3930042004c0ba8281061e04dc32b803f068a127405a8435075102d61878465000602d405b42818ade0de20bac30f026e195c1a2849d016e000c08c8393107e23c441c84770c4e191c3e78777105e07b441181259056048626d843308a501c63e784db08661dca01fc393061e02dc0108013105e00fc1bb8dbd072100fe001807101da064c1ec803f0072133201fc30f026e195c1ec800300e203b40c980b7081a03ec1c9803f06d6130423b813910f21b5a01fc00300e20c3c09b8657107e18741c9882f0ef61fe40768193016e10341ce849d01f60464010801306f2111c0f6838706fe121424384810c8e1f343ec8703024a00fc140837d0b9a1b143738121036a05d418b437d91a2017c02d875a85030e4c3bd819300be016c0e083151cc23b641fd8760838306e43a8412580be016c0288eb7061638fc0df8ebb04ae0702038c0b7073a0e4c187800301f604dc02d837d070a0bbc72e86570d6a38fc2628ea9088e04941ec83f31d6201fc1978ea5016e0e7402d805f1d4e03bc206800301f600fc2e68070824b016c02f8ea7017e00840098377015602a429e822b02d23a9401f81b903f6075c37b828102490e161be80b7061e000c1c9877b081a0e7405f805f00b600840098ea705de397471f8ea901de095c1c28377015636f429e855104563a94339803f037207ec28981d71d6a1ae424287ff10e90e1602d839d1cba0fec1c9877b00b60bbc6a9437d816e0e741c9830f000604dc08c805b01120e141be83f10b0e3ac41ef86511c124602328c3930042004c1bb856f11cd0fc6232839d0726016c010801305de0fc41bb85510ca10fc604483931c12100a1bec30f000602dc09b838508ca0e4c07d811901a20084623837d07e2038c0448079081a0e741c9805f00ba016c00e86730caa130c23b8ea7031a38fc75482570d0e1e5c15b8641054649fc17181971bc23a72328c08900b638fc75282511d5208d444a43f181a2008400983f112120dda1bec30f000602dc09b8385004211941c980130ca20ddc2a88685004203441be46518042034462386851bb50e16071803901120e741c980d100be016c028802100260dd449c83d90f62311c1f786511d4e3a943ef85131c7e3ad4754819b03f60e123efc02101a2311c6ed4651872619423d8c3931272008400983752302461a358c6b1065e17323adce3f1d951cbe8e0864c81ff064c075875a8013064c07280fb029e07fc12b86a5250a489c909872f070e0e0c00440b587260e641ce803301f6017c0288e49207e03fc7a8807901ba40e40dc80b51b0a0dfc6e340ffa072017c81f8033000201440fe81b901fe0fec1f987db20b2410c03f832f1b8e053a05ac1b903fa01e406e8d850d4a489c90985cd02720e0405a81e68ee71ddc22947618a2619ca283c4450c350c3e1c98507016e0c3c1ce839f073244b43bd80010ec238fc877476180be22f486646cb82e605ac7a245078d9602dc187839d073e03440668827090a141c8a1430f861e20ba365c0d1019a0174723430f816e0c3c1cb839b00b63c1c001847d02320e4c365883f104e008400985871b411b2e05b830f000611f408c84a5104e161c411430f816e016c187840d1e310c3e02d80031d661b2c15b8eff00b602dc1c98f19072a3c24417877b061e147a365c7f90326016c07d80510d9648d40768f188d97017c02d8ed704ae097c77685e91e41091e305861905c507b62c38826826f091c02d8ef5016e1034001805d1d26033c06680511d561fe40c980ed03da48f409b8eef056e1b2c10586ad0ec206d2365c05b00be3b340ef880883db016c02e8e930326007437581b102d205ac0f68eee848f091c031880881ff02fc010801306ee02ac07f853d04561b2c35c81d68d6b008400983f91205091e05b839d00be091c8578d8520f5091e35382470d6a000c05b839d00ba3f9c07d83930ab249cc01980cd0042007400987df06ea03fc2238f6f02421ec40b487728fbf033400e83d907e63dbc049816902e21dce0b090208d6b000c05b839d00ba3f9c07d805f215e1a94019910d00fe0cbc2e6907a87b7066c2428138848f02dc1cc839d220503fe05f8021002602a41ba81691005024611a8090816f0f6c001805f016e411481e80ff20821ad43b982470fbe40dc0fe80bf002602a402d838f0fb613b443e47df8ee6091c02d838f0fb60fe4457477380b60e3c05f80130fbe029a35ac0331e9e03743b988bf0d6a024411580cf017e0a5418e9046917f3d3c06e805f207a4a146c29036915f41341d190508ee7033400e816902c238c207fc3db016e017c45e903c816f000c1ed80330726017c02e80e511b61dcc45f80b5016e064c7f28fdd1fe23f841d183a7029e07fc7f68ff30d4a1a9c35786572426156435e88af088e048400580ff03ca381441f48af8042004c4578374917f0f6c00180e5006606c43759285117e0192401c44702411dce48783db0746200c46d800301ca00cc1c988f701f6064c3b948f780b60e3c02e802100263fb447b8e3e921f200c1ed80032212243c18e9116921f04644878393019e02fc14a85c100b60e3c32b87db09da13c4262490f80b60e3c1c980cf017e008400991370bda0e9414a87db224a36c4485c4f106e9200e40188db8006))) (q (q (ReplayFast.packedGroup 6 0x345e27c8d169ab7458c3234d518672351e02783769a8318747164d3f8c7a186a47cc5a911f134ee56784e519d5070607581c08e831d0418c4cef89ca28e2672cce509ca2b225c3c7b30e3a156a557c27922e12a8e2e588d123ea377a371c5c10dc52a8667d84df155d1fee2e487fa927716a46eb88108f4b16c434a46518696194470b87a4927310c468a492789c6249a499c4db09c23372496c8bd07a524a626d8d22924f136c55f491b8e321d12488c5cb0c5a19da470c43311c1243e1a68d769213074c8b2490389b6138466d48f98b5a2dba47bc4eb0a2923c600c85a28d1f138434748e78a46189c8b248e18c4235fa46fc4a5229d236e313864891ab17242f848bf8b5222fa45ec0d7018a22f2468c5270b961632466c8cd0b6216bc5c548cd976616cc67748bf8b5a16ac5c348bd852a21aa457c5530af20dd244cc899155e1394664489989c2138c5514895956e1394668487d84ea092a43cc5ab0b52339243bcd771aad21ae21085f090d3447488c83952229217e2d4869490af46342a2483984e617c2414c5250b5221a2411c4a313b9207e0a98a96901318bc27c926c900713bc1b68d468fff000c47047f98006237a3f3c0d502851f7e01380290452035c61a479781a603543cb47cb86c2121a3d8c6310cf10d061a08c348f331bcc3d245f5884209b43cb45138a2617d42fb859310c61352289c6931ab61e1c2894797845200ac61a477b8dea1fca3b9c6150c1212423b8c34508b11da60fd855a829b038c0a64761a306186a3adc4430c351cfe26284908e7b110c09f8d68819f376477b401f803e033c11445958a4e172c2ca47258e720a64392471f9a82453a37bc36f0aa51bd695892b88dc70a3c0ba46d786de101a366c6951af504ee02a813a8d97000c46a46b18c3e1ac2362c1c504d208a235cc5cb18a91ad692092a50cf11ac62d485251ab51a5e276886a8ceb18c46da412581ca04920a8c0e902a102360468e3c850b03bc142465581ca06c204ac03b012919462d488288b9b00d46f145a581c61e6226bc43709ad165e07187e68b1703b439f4549826a1cf2163c4e910ed071e0e382c68247068409144cd8342058201cc039103d121e2798e1888531a1c6ce40cd8b52152202fc1a30e3d0176000918a80b701ec03f8dbb1b7201f46d792db1b56359c6e0860f0c0e121a010c1650052196c0b180d5186a067c017401d803e196c0678229003a03348aa922b00ba016c16b821902020e3c01080d1186a0ec420988d100be0c5412b8429079a143c23b8197005e48a43b48310893316dc6a840518ac2014208ec68102390fde1348498848b165c1fb8245099a02ac00c801b0446035c1e845598aae003a289c5ff09a9133606180c5044600ac1e844878aae15b441d4481868a367a226c4ad08d910d6389823e87f7074c2d88da687e3098c0fb42c7858e07d2007c00f0d2d0ea621181a70a150e466d482fb05fe2a0a1c2c4db09c61384550437f9296251c252895886fb1b2c6f8900a861f13a423742c993ee137c4a54281869a0d2c583419d81e206720f6c04722f907965258a53069a29320ecc0e3082205320ebc61b0ebe06fe29a802c82eb1a1c2f8414f838a162a09bc92903fe2262092c1970f961692091c41f0a1503f62dc853707960f8a05bc5c1052902d627686851b19024608282c902850146304860f0c2a471c13181f2807f06e40f281d90d361bf2019c04d014d004e2d785428013189c29188570c91000e02e80b70012000c009839f073a3fea009c05d00b63a6c1cd8e988007017402d8009016e000c745839d00ba3f52001c0b500ba016c00482d7016e000c02f812300660e7400983d900a200fc7ef8f331c7e207c4668fe2807f017402d82d70ce219bc47c83d900be017401f8fdf1e663f4c1f78079103e03f47fc86b11fb10146009839300a21ad401f405181ca0e7402e805b05ae0344066805f00a200fc7ef83fb07e61f6c7fc8fe300fe104c12b814f0d4a1c340ca850b1ff9004e1c980e5073a00cc02e805b05ae02fc02f8021002600fc7ef837506ee119429e8e3f1fb23f8c0fe81b91b0a1a9c939869b0122075c3b88f32824702d400480b7000604641c9805d00b6008400981231cb205cc092803f06ea217c232818c824b000c004805d00b6048c72c8173016a046442f84f30319048e02d800900ba02d416b80b7072600fc35a8e3f1d22016c02e805f1d1e3a340fd887c812305cc04840b5801202dc1c9803f1c1202dc004803f00ba016c1c9877b05ae354a038c2a3056500fe02e86f507320e747f74009816e00fc05a83991c9220bc18780b7016a0e641ce803f00be4304001800100a2064c004807121ce44bc2f685110ec103ee277847280e3000c05a80b707320c3c24e80fb0232106424283db104e07b436b84b310461afc41f84ff00e2193205ac82f061e04dc05a8657107d02d601f830f093a02dc00181190726017c32280b5104e23c42608485090e13a423986470c1618543e6856d22a235aa05ac30f093a000c05b81190b0e208c32687cf0eee02d41ca8124816b0c3c24e864d0faa1b343e680030232161c411861d0ff203ec05b805f00b601441d4832b008211343128ed522a206fc33a919307b619ea01fc30f093a04dc1a2803f0cae20fc371830f026e195c00180b5032603ec1c9803302ea) (ReplayFast.packedGroup 6 0x16f41138ee509311f5e3eb8ebd1182418279cd0e520fe08b486e411185be044430d403fa1c641f411690d8801f0114007804d007e03cc05583f3052a098c47185bd0bde45b23adc6410eb53b9624185df0441242e093802c807f003c0268081007e36241f980bf9bda02fc04b41cb8f9e1cdc6c88b58807f00fc485854f001e013404085bd1116025c77284f306b61d742f88685039619dc796c2a5054e00b20e5c88b009a011404082b705461fac79484c51b6a049c0be802d039e0b4416581ca9dcb37b406180c111360c342f886851dca3cb204bc35d012d3cb617584c51b6a43f2772cded01860304186802f008a0adc3f58f2902fa04bc9558db51e360b540e5479385521e4a3aec5e701a219ca0e5d07f223a3bfc87290271fd603bc01a82010eb9053e6c18ae8807f242c2a7800f009a16f411280c304da02ac6aa85f10d0a08941358253044e072c0a780450a7a0abc15992ab05d60adc6da907f21763bfc87281fb006a00fa485c54f001e16f432d84990906179c2ef916d121536d67568a1c92170884015804d12151f5e79c8ee48e7f190439f4793855600b2379c27103e503468e6802e801f01340408f3b001e362419c8db501a2025e09786b8801f025c007812f09e216f479e87da812f3cec2de800f06ba092c0268081025e007c35c400f9e7601340528097008a16f41ba802b1e5a1bcc125800f0452354c135802e8de70a242f781f311c619ca007c04d014a0dd4015824b1bde08a406980d704a6131402680a506ea0cec8ce8345008a1e4c6e0850d001e240c794811919ea116c37987d7257234623c9c4c50a161e4c0a184929e7b00bc9688186992332442e58c8e8d730da415982a50059105e35c8c56801f451484b90f1227e44ec8688f1f2286105c2ab81fb01ce003a79dc04d014a025c2de852b0932139c6c48339043a22441b491909e7308040fd8ecc9e630bec38f4edf825e0ad204bc5bd1e62025c76f490b921619ca04bc5bd04da025c11480d5084200ac6a6802f06ea179c4404eb59d6a2742799c64108860aac30d4f318aee3cc26a9c4ed1aa53cc62dd865b0bce17a43398f2d04a120061d4850b0a0a06944004f2d83063ca615a82b305460baa63fc0a51a71115e63f84569e2b3c5422d8c1299f7324c63d84a518d133d667a84f919f53c9e50684f914093b9685088c11dc93c8e321861a9e37013c1ba82a30ebd3c5660b84dd18213c3e38d87f29e1b13b46be41098212042c30d4ad589e62b52785d15503093c1614c8ee183c6467a76fc5e90495043e08784969db31374404469781b2026434b477b8ef638ba765c4ed1a253ad64e184a113893ace4fb84a114053ac6312893a9d5f189430f893b089e1b324ffc9ff09422822753cea714010f1e1e39180976f100c1e3cbb7078e21b2756c981094a25f2755c9ff094a27824fac4a513e9260e4c184a312f93aa61a587a69d4f278c24f8a0a9d2b3fbc74a839d1fd91f7624b87dd09213a9629287c89d4713b41af91cb087a3a8433683fd10da1472750c4ed0a3d222e001888a8b2708242c94e9f877a4502007c39d001d164e1da85928b1b14942c64e9d877a336274dc12f1cb138ce3128e3298ff10cc2188c7e9d3312c46ae4e9389ee1472748cf73210d3a3e2768e3e9d1b12ec6ae4e8b89ba2792704ce090d251bee37d82408cef0bac15742c58c5e13e421b82c50ced3a26062850e99a33a2426d84dd19a13a2668084e119c53a1e1a582329d0b0d241194cf9886610dc67c4e8389b6347a740c4f108dd1f9e70e87e69cff1a1c8d383269b7313746dc4e7d8c7a186c0dfc533037d39ee31589089cf30d642394e778c06134273ac6bd0de138ce2d481d31c65242629285a9121133261808cc89ce716a47194787819a0ef43ce878709a539c62568d589cdf1c4c3a14e61888214cc69f46b78d6e109272ecdff0c9938ce32391631c65396e2508a049c8f1ddc72384549cb30bac1584e57869a0d2c6504e4b85ce392a72ac62f086e13e4162867a9c9f2c4c26e8b269c9b12bc6ac4e4b825e0ac2723c119056539062798e3f8b7e362a2c7c5250b1d1e9e8c688108df71bec3d348cd83c6156a431c8630b191e6622c8799102122fe45f88cc96032dac0e98b009c7b13dc7284e019c02276a3b8c4db08660acc2a981190ee138ee22083429c3b107c1e94e198882186a70bc3b5068a0ff2704c78709a1380624f8a049be304ac1594cc984f224020acc69502b1240e4818cc891c30d1c4704de9868e04825cacde90b6616ac5ca4de9999e16b45bf4de5886645626f1c01900560dd2664ccc909ba33ea6e1c5291b8537866f085ab0b5a2e126f0cce90b662eb236bc4a513b5028627985c301421b5a33ec67d08ad376e26d8d249bb309e418b4dd789b6320a68cccbf1a6a346469983870b9644f26e3c39d1619206600188189b83375c6e38dc09baf33d468484a31955371e25084a51961370665f849f1a3136f6261846c9b77276c2518a0497a318ac3148bd08fcf0f4c3f3849a844709841114bf38c5218ac5f94db98d261e1c8ac4db586d60ce41e84dafa322031c2854dab80aa492a5dccbb90b5616b45c64bb9977216cc6794da98b7a362a47ec8fd0cf1368619c83d49b3b012c0534d7f8c7e14d430d4d7789f234626b4c6150c1635a26b5cc7109ba320a6b4c1ef0ad9)) (q (ReplayFast.packedGroup 6 0x2fc05080030bf2003c6f884c505660abc42382eb0d96062c2a9852d08ae020c0c4418b82320d1478d86410c9a1f3c3bb89030fb6141422d8cf511b102860c583b50dde19343e791f30e6e15bc00185bd043e185c15282a70546154c05081410ff2222c75e8748843f062c00180bf001e16f41598127080e0ce461a80d5039745540c4418b800616f46c440038ade000a0a0c08718ad000e377864d0f9e1ddc05f85bd0cb619cc29585f9001e179c2738499010a37bc0c583c9080e028407e834500063cb426282b3055e049c423802d05d6087c0a081230311050632687cf0eee000c29584e7010a196c0a084450c360b3c16a82e08283124c0a080f701b1062e29585bd017e196c33985e709ce1264377864d0bf2003c10485bd0aa61c9c00c804f0b0a0ad40c5814b230e072c457d07f21ca08d47b841cb83962db2393c5bd0e4e22ba6e7cdcf21aa3da411890769b9f373c11682351ec1373e7ac822f20d936ce1048d9091b3425c7bd823521e11f6e32687cd22a21f3c3bb87db174a3cec6ef47db82422e42365c337005e36cc18540038d96000c09088d88bf302fc377800f0b7a17e46b58871186200bc3ed4dc1817a032414a4c318b7a17bc3398c4707a60d6c203426184c20892438c0d710e1099e130826709cd17e605f85098cb616f43ed441784c208820e7c6db0be104960248e52817f049427886ef001e16f42b78509017e13c42768cfb09e6136420b8baf1772073c2fc44178c3a360c6f0841705f61b3205fc4ed017e28722fcc301062e45c43a186210bf237746b88737187e08c417840bf89da13cc05f84f109b213146c185c918611cfe17590fc8a1743847b5823520f10cee1538f0a82ff034c90041258dde13c42798d6b09da16f409288a9055e1fac8ce86190c1a13143ee8dc121f9049600784ed09e21bbc2798d6b06760a5405e80c1018a03d46e7850b02fe049c15681248677003c27684f10dde13cc6b580c901a6035c2858dcf02fe049c15692a7024b04ac26282eb024a3704320845708821242092c2b709da13c426285bd09e605a422b852d0aa60cec39f814520923bfc7f58125204d115e2de8457115d373e0c28dc9056535ae3c78dce8f8f226c3e34ceb8bd21262438c0c505291bbe00785bd0d0e1bbc2768cea8ddf003c37786870b7a13c4675415f90e2057c11783348b4b00f42d24d359b660cda68cc5bd0a5617a42734d159a2a3a7468e46ef8d0e003c2de86ef19d719cc3078553003b00740c4818d01063d0408391d5009e00bc62bc339005930c66f08c5718611bbe27984d90b7a003c0c0856f0d0e14246c486ef055e1fac19183270c32183414584c50bd20c440d381a3093635ac6f08c3118ae3462377c5bd030214242b7868705ca1bbc26285bd09e6362426c81810ade33ac50e8db50c3a4ae475587cf0b5a1a5417e8d339846129461d4ceb9bc230c462b8d3519d634cc69283bd0b96450262bc61d0c9a38b43e7877705fa2e445c28b791bd22e82618cc311892105c74f8c569b130f5429687278672154a284c4f30b7a14ac10b85530672467445783cf0256142210bc21709311bbe2f483251e2a09cc93d450981aa3c2a10bc5bd0a563b940d4c019005622ba0c0c28f04a1003e2de8081001e1a1c0d481811aa600743fe91730982140c28091a71cfe0c940ba82e504e60c420d4c5bd09e204bc96486728303003c0d485bd0ade003c189804509e6060c0c082b3056a18643068617054a0a9c15181c70aa613146c4850904560a3c3ee8dc10a0a085c7e38fc108261bba10bcf27042d1bbe7d48f9d1f623f1c7e7805704ae0654075807f2465085e8788f1f2066417410b90d08dd302c490545098b7a23046f6848301e6226c0ba42838d0e0a3c125832504d709ac11441a98b7a15bc3438313008a02040b486730c1e00740b3830b0aa63624017831d066e0bbc9148f45030e0864972819105ae04040d986e90dde478c393815d0a1236cc115809904960a0c3d48def035136ce32d886f1b653d166c4802f0cb647ec7a0919d014a089c6d94f418056009c8aa91fb01aa3cfe623802e997f0b7c16d81a3028923865d78301120633ac65f8d091a4a16cc4704f3d86023762744c0c11d11132e39b869109960bca79dcba70b962e9278ac2730bc53af62d688d09ad712742498dc0839f09e4599400f839e003c04085bd0aa6185c22bc52f1be2115a67cc5bd192314ac2a9493985f60c62170c2b7098a0b82426c2fb24811c06151884c85c342ec8728eff20921c047f542d985c20b62435c52d00560f2c46087d28cfb3bac873839921d5115e1598127103200b2169ccf9127234020e7c00f0b7a14b42a940bf8cde21ac1e9400f8ade003a01fc63f0f26186a007c00f0456013402285bd007e03cc2f780ab052a0fcc13188e322d900fe007822b0b7a02fc6c4803f09da1a143ae85f0807f003c115803f017f0134040836b017d00fe0078c911d7a324c67d8d890f46153c0268345008a020495c87cf0eee3ca426288190232049c01f83c505d60ab422b802d039e0b4c8e3842f0cfa270a22bc61d04560d141ad875f0c823c546b5845705fa2e547164ebd801e3af450e4c919b12153c007822b009a16f4460802b054a0dd415984f325561d7424c886f143a3af467d8c9122413af695c87d90e060c046ec896c9183) (q (ReplayFast.packedGroup 6 0x125a75cc16d0361398e7318eb9046a3b726ccc4b91b31362e2e08d8a84f713bc1b5827b01c13e662d584e50d293e5e53a84e31875356e6ad87da987330e426f84db14e130e653984e318713e5662484df14e93e4e54384df19053e3e21083ce8f47021404387a29f1b17141b885529a47093c07980a8959b2b3426f8d229f1737bc02884e69f130d343ed46ed8aba1eb415e43ed8b5e0fb4376854a8f5b1a843d64439a41e1e020a4c1490825004621c80109f0f0274128474ba41e1d2a3d3c5230d911e9607487a488a316a43d34041808211427c2c63f05c53e0e2dd8f7f8a62139a466c635119921f617d914b062e082443e4099813209427bec2fb22e1043e08787dc9ef7074c7224f7384de21fa11ec2fd04793dc6761839f21111e0e00c87829edf012c0574f6984de0b2c43f4f618b463d7e15282ae9ebb13bc1b5846c85130a240164e038c5635cc70192b89eb316bc43b4d7383c622f2029c0531ae53d5e334824b0d9535ce02a80591d2d106e20d908f0822422220dc40d08364252032c065040235ca79fcf3f067200ba7aac04f08d91dd649884310ee93d4e14c82f09c5710dc71541cb8a62072a0eac6fd0d3607527a8c4f108e5113621d844c9733176c5cc4f3782e605ac79b4559883615627a7c4ef08e93d3631084e30d293cae7a78f2a9e4b3d347924f2f9e5e3e3c0b68f9c9e9f3e640b68f8a9e9b3e0c0b68f9280cb00d40324f4b806a019a3c3c4dd0f0d3d1608081389e7707341104f0b883e222275ec33d06ed35ce6b9827e80cb08040324e9f8042086274ec47d094d39fe01880669cbb023c4c74e4b8b763c32716c6810a3d386607681b084d3299c51c81e3159507c60e2826903e137fe02885529be30e6c2124aa18b6e2a82161c05500ae0b0a6f4c5c10495378613881f69bbb10c42508e5c9b8f107c1e74db586060c626d9c2a31c9535de27784069aab177427347f58da61fd269cc5c90dc534ce221849698af0b948de4c4385fe1a5261bc61d05fe139436648af85ca1faa36cc6d9115d30c63438324976f187427283031c592ebe4368490966746ac268488b8942222c3264ad582fa0582439c08501020924439489f881a11f444f441388260cbc1c44655832a1952228c32b072e11441a74aa18a56139a496c59b07a1249e39b82f0923b463400948eb89c637e2470c2970d1523666ff8646917b0a6415f48af8b1e082412548a38c36117c159488b8f9e1ddc49845eb8b8217ac1284151881a0542142c2590509072e2da81ca90d7029456a458d8b5216322c7c5a90b1d204634487fc8fff249c55047f98b8e1bda2fac59b0be91f6e2d4881081c3170c6aa409581c202523a9c1911145100603d875287ff100433883fe8f4b0e8c01b8066800b019400281e68ebb187c3d2475b8c3e1a520c3c14b025e061a346c4dd0d191bbe027919d026515ae023806e8a13013c1ba445789ce0fdc2b640838106310a202c081010e10121e1c13f092d0b3e09f82de85131e4c3ad414d859e186a050c4db09c223aa04bc56b0c35007e27b8518801f069c18640038b7a003c37780030ade093c1288def0522007c144836f00de16f412884f30a120f64127822b02be34e40138c310bde17a406a8409083e45b48aa8d4d079a0c2c1e1925d050e0efc10c81990076053200fc00f0b7a000c128824f10f60a24050850908ae007c1b880968143003c00182890b7a094437784f10bd2153c0d4815f0932028479447499ca6059a393cd771a4917e685381fd1ddd115e14485bd049e0214128854f0bde06a49638672888b14bc0d442898b7a093c1288553051214bc2958228844b190470c418b913617c20afc24f04a20a2411440038ade000a05fc2a31b89000e1128003093a02fc00785bd02be11140c58a1c888b1a146a9865b176e14520c5c003017e1bbc0078cfb25721f3c39b845725721f3c39b85bd0a5634cc6c185c90312139c0a58db282bf1bbc00785bd031628743428d530cb6184c6f8892d1ca600bc1438d6b02be0cda0c5c0bf0dde16f422286851aa6196c0c5444580061bbc22244578312052c6da86d71d5630ec1078d90888b33ec481861d1b6a1b5c18086cd0b66279216ac5df04ce17c211ec20f0479000e2b785bd00061a14377800f05aa45ec8c0835b117a311c8b642d585aa16f40018685017e1bbc0c5c92d03150f2619b815f050d062e2de86850eba062c2f842e18b66138455742d5800616f432d8d528007000c112c0bf025e003c0c6421f86ba10f423942178b6616b461b41cb8bb6139a0c5c5ef1ad600bc3394003817e003c2de818b080e1bbc00182168317062c0018baf03960d6c05f86ef001e16f42018c3501ae21c426282251b9d085e4708c928397003c37780bf0006062c5d7919d0a9e06a411381cb098a373a0e5c17f0395062e00187ff0b7a14ac2b78553017e1bbc007898f042e21ac0c5836f0b7a196c33986ef010e3cb4262852b0b7a17bc2f384e7056637bc4238c93043e2ccc13c891d2149087e762907720ca422c84881ff1b8d085e10f83750672085a10fc509009e37c415a82a3230e0c2445741a98b7a06a20c5c5bd080502862de8553009e1c9a001c0a1017e003c2de84030ade000c2fc86ef001e16f40c58617054a0a8c2a9822706120d143ed808d811a434c7af823520d1062e2de86ef0ade) (ReplayFast.packedGroup 6 0x5c61db817102e605ac79a505594fe054c63347658d0a17c21a8c3e7007a0e5419587650e960d427a1c07900fe3d0a6d5c07b1b55414e56384f915792a7e744851c867f0bec4964289844a0a2205fc33f017d046e54e8aab153e0e1408d5051881a10442059134a09f108c287504d87f23102117c387045d06f60de825b042941262dd8539043a139a496c61d25851086210892c999b328c666834b19d9156606e8558a08f13942708a90912b225427184e115551fa61828b52829b1e4c0a641a383461fa40bf4185a3f60612821d1951e2141066dd89e28a8b0c042d8827903a61512623c1a1083e45540148c468067100c01983fc99e3410467885b3176941062d885af17193ff621088888f93148c3e44f5d9eba1854070417b9ffa0c62044c08902f540fe10482f48fa31f447824e0da4823834782411582ca043408a849a88a3187c228503d929216bc4a9503997ae16bc5e65037952a137c65a483981020922132c30d04ca20e281ac319259a4ae261ac13f022d2cce59992408e6b054c26f8c3486f703243c98641242e0dea349c43b1b3d17f6349926d0e6a17f47535011a0221932819c60d0c2618647d9411382260592817c4ef23593ae60c88eb8921f16bc48742f78c5a0bda7d2c0ed1f4908f62d6823c9c5713747154ea3896a3a8a80dc4e920351eee20687ba8ac703d42b14e7989de39e21e4d1d7079136662778d988fdf16fc3f74e4b8cb6392a73fc0dd1cfd37a61478de8830317040c04fb18cb6313a5ccc5b517313abe2d48eae85071704141411b8c42046a302c6210c09044615581109dcb16d47724f458b82057a400c42310013a9e17d82f285ab16d416a49f593ea3a9a75cc0df1d713c460cb8f449e0f013419c83f306ed08d611a8fb1073e0e6c1cb8f06846b08d481783a507423c42817d125074e3c0a11ac235224d0e2e1c5910891ef1a1447b50038d06400a2cfc26f03ed024625780910b3d40b62e08880a0571c6c15f46378c6e0e1c29181e30ab9409e1a58774a04713c4226502183c6081280ec601057d406e25b846e9c13137c0a98e08921f138448746cd8c3a1b3280bc5231199405630f85230b5e46343e45011a59a24e2789c68509d6146a11acf13226d07560fd81b9046a00ec0ea4b738b5216c45b942f78a4e0bda807c1951c354036182808f09ca45841204cad8c3e1884656500b8af2000a4fad00b094627d2805c9d50942275a700ce0113f1402603e92809a7f14a469f42df892e04143ee42dd85ba0b7c1378d7e83f309bc0fc500785ce1faa802c3770c9e1d7a801c2e91fff0abc30686589ab318442308672992316dc30c8c9108c60aca048c43b1ab211b4027837700520cf419c8491092e06948f88143012200bc4294ffda35e0afa7fdc2990d213fe638e88cc9feb469c61847a1835e1e827f9c6870f692366218862911b13aa60c981b09cef16a475445658aca378261ad1c30fe21cdc3c48e7705e529ae5358a4705f62912535c30105fa29aa5b0c30505fe2d82584c41f18690a061408b0916292c2e00c802702652c265848281068e2c2a7f7c12b024e06fa6b9c04f0f5d0a061408b088873106423c83890872129a1e0c41507811e661a687988f5b35cc3d688cc9fdb19fc2cf4fe79a8a3f22054c04b01513f2e3388fcb1b0f361c1594fe58d0a1ed237dc5b30b5e2e8a07ec02b0442089c13680fc8a8b1bec2a24fe385fe37e27f0c4ef1c7d3f7e2df868522b5363e2d785a919c11ed632d8d8e8bbf177c3da4fdd9e5a0aca7ecc34d00250db61b680fa9faf19bc2034c35867230d27eac30305f629ca7e9c4e315253f4650e8e5b9cb627e27e7c6f309cd2e1e4688527170d3c4e7d883a31e253af62da84991d7a0f8a7e6c43b1eb93f2e1ae837108d61ae27a7c35f1e9d3f262e285529f8f17245504fc5841e0a6417e82f09b7b13c46de4fc386021d727e0c1310565342656784e31a11376e6ed8d0898ff171c63f42db8c2e182416d4fbf87e6368256ac10715a935a60758d689f7b19bc0c64fbb809a0502034c39d00d135fe8e381f29ad309649314765881a0e543b245698b76094204bc569012d1b1e0ca86c685530aa46b48d7e80cf03940334fb98d7a162a7dac6bd08491eee1ca87ba9f67073411448f1834a0512034c0e900d1158e478806e877709741dd455f8ac6157a7d8cfb11e120e748964fb1872a0e6478c4faf943a1b5e36b89f89f5b26247d5c5b313d93ea62d7897e9acb148c2ae437b8f2635920d4c02b039206a41bd4fa78ada15fa7d2c40d073610aa3f1c0e90fc53e8600683889f3f06840b142c582a60b127cec30305f629b23c2c1770f093e46180830314913e0607a807287df0fbc7854f4989c613946664db98b5636e211fc43b1a7d05560aa823e88ab10c42508454920f170c4834f2fa29e46a48a54da38d0a368a1bec37d1e5d3d1e25a8d5c920f13bc1b5840491cb0d9422647c3810202143e14863896a0c3a050c0a1120e1374472406d8102021403644cf877a16ac43184ce82b318840ac48298c3e20a2795c5c722d913568d584d4876f0edc7c041719e8e3ffc0b88f909d770324063830c89a310dc2684e6382e23d22718c87b1b8108be7188f2a845b398c1178e5f045a3992117c22f04623aea7cdc081010a023276dc087010a1e82764cec90b123b6a76ec43b0956)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a4e5b782fd183529ae5358a9318d70bfc1828b4c98d313946654c678876126a632cd171a3d318e26d84e116212ab626e8aac9893186c335846e984f054c6dc4c25a1b600fa60fd2cb19192f7e67a8e2e969f00641598a9780963d1254ac4a312d124c6098893095270c0c5354a9189b63122547cf990d1a2ab253fcf5508dd041e083816494db13e48e14a5f8b664032498c1290059207e13c92ca8e7312844fd473589c6136c5604111822232fa38ac7b10d7f1fec18b469394fe1394631453f86063d32240c107026511d687290d3152506f654a90471935061e4f1816b82d626540de853f030e26ac65d89d905fe1a1c30e8153115a16bc2d48ca123a240ba0c3c53f030e05ac4ca81bd08ea1274315868709021a4c4ec82ff0c3a1cd427c88ad09ee16bc1bf88f719391a4e65b84df05fe207c65b8e550e6a32cc33ac4f706fd120624e8c2509023e74274861d1af61a542d48fe51851120627483051fca2d3c61485c11a261844240893a8a7f061c4a344758c9a1f3c39b894713560bfc23a437f89d20dfa28ac4ab0d250dfe2558514837b26540c381bd06fe26ac6bd82ff0e6e11d639c9240837b26540b5818708ea06f44d544ff926232aa0dec64d0f9e1cdc17f8f532482054c14c87cd0e5618ac15f86750d3a1074702819b103e0bfc315861d1fa632a47f1878b0a7e16a40de84ff0d7e1c52524c3050eb911d632687cf152e29b434e85c90dc611d45248fd30eb9146627787b48803196c6c6416b830e05ac4ed8995080213a4342849d1c7a1462200cc0f0c9a1f3c39b89ab2482415432687cf0e6e4904200873982a627620b5c18702d6297c7d7849d181e2f7c5478a91093a2f8439c8c9b0b5e411c3664739893a2f8427186cd0b5e1ce40a98c9e9523207c39cd2410deb1bd439c4a8f893a2a4454b8be1151e2a541874be18d0a308a5efc685181e309460f8a6d09c61b342d78c231839297e0b5849d030e303c5f08bbd14be2f6c5ef84e317ba1cd427b88f717b20c3e2d786cc82d7061c0b5830e984713ac28f416b8c56303c3268e1b0d3a1f3c3e687d9083a1cdc3bb872b0e0626ac14c92411ea60b0415f807b0202096c82a871f2596251c4ea80ff02de05ac22a430f97c22ef452f8bdb0c4a386c27184f71fc616bc1878bde830f061c4ed478b85fa1d720c3c1870ac71a1c2768563093a147a2b1ce1b09ee2042187cf1317b1061e4ca856313560c3c4df878b030d237665a84f919611e2e24e84f111ba41020c3c29909e2453c3e78737030e3a9a187c9951356158c3c589bf02d2100424e812f1cb20c3a3c5c685205a184c74d4563932a158c3c58c2318d205a47d7840098470bec634478b8ac60c244ca89dd0f16308a200c299229e19d434e90111c0a1f3c3ec841d0e6e1c0c7a98ea7259609542004c2389da1a143da89d518463abc7554c238c5619d427b8f13219e43546fc478b89da1a1414c862b0c3a198c63282fb214636343da802f18d6319c1da852508661e2c7fd84f71b02355a2b1c309132a309461184ed0d0a18ac3da8c290b52158c5a7890915e5158e61485c10ce6181c307802f01f20ed45518c2722ae4b6c2b1824aa20b02942798188880303ac20048ad82a6137c45651039cb211ba880c6890649207e40f8cb69fa73f4c8808a9098cb307c17d8c64a203138c26f8ca8a1f3073411346c98c3e1b22878c4d90f6940b6851902d181d43ae21d8e7ca1cb137c2728c9ea1a713745474f9d94da137c6104c0f9f3a434c6074db7831a01346db507589e241d2851d0a3181e0c045a74e59825e3962871c6150ad9396630c8e58a1c32c2c159481981e602b2144c8190511053640c814c86f720641bd47a190321e827eec8191fb93f9e40c8fe6837f20640df4e7d903239f27f7c8191fdd3f2e40c8fca9feb20647fa45df9032177a7ddc8191f7500fe40c803e9a8b20646a2414190320502796c8191e591ae640c86b88f2720643c9469790321a5a0ebc81903ad0d5e40c83569a8720646a147a990321ea286ec819234d036640c80d8805b206401650db903245327c8c34d13a52d8e7c88a7f060a2d8a86ac4db09c2327a493c9270f9d434e17d82ff14fd433e2d785a919492a5627184e1151d24c62718a948a7f18a42188df90c8e1f3c3bb8ffb0a7e24c2864c5c71b49352e4878d4a88af14c422b4fd389b63f4a860c5c7014a093a85dc62b1259428e17e82fb16c5427639d8cf8a133186c0d7c819035d42562df917aa1270d64399490b903204ac4854f03820a0512767cecf0aae3c0a847c3992181156612f8558869f0cac1a7508d89d21302842c5c30175420e2d7868ca0ff1a24193507d88623fea834d069056541ee0978d3d0c323d4283ac12f1a7a18642375073a12e3c7c0fe90d09dd707ec775507185fe3822836c5bf1a91077e14c81df057d209e41382b29bab189c496483f8c4a1394496482f82660aca415c4310c09209e30c830e903320642be8819107e4ae43e69151238613dc41588271baa12c4417482b907e4ae43e69151238613e4415506b881a0e22834c61908e50046264801082e704bc0b95067814a171c12850638b8a3c3248ec5af0a46247282fc195036105e609781791ea1417626f8c42a0b7080476b505989d23d1a79ac2fd05fe296223ac2fd05fe29221dbcb3b060a296a0b9c4f108e9) (ReplayFast.packedGroup 6 0x39cc53590bb1f2a23868a787d90e061f34395862b117a0c5c0fd896c8897074c5a8432d814200441964343a12a07a41c5839507323bd2196c62b0c8e1f3c3cf8e450b5229ac1968d4109be2c02196ca4703a628ba050c0110b52191417585c1065a453c3e787d90e6e1c0c79482af10fa184c15280a11e8a02a47ef8f9516aa42ea196c5c1002216a4315864505d63ca41578613054a3d1402587c11b463e4c081cb55125902862e080c3052240cc12540118b5218ac32282eb16e6453c6ad87cd068a05e433b86190c260a5c3068617054e38ec0088fdf065a1f9c081862b1ab60d140bc85a916ce42ec05083431fe90cb68a787cd0f9e1cdc3158e730b52238485d844b13021a7c0e98af6802319143158b730cee184c30686191c7643e46ad914f0f9e187429282970d220cb4794811905d60d140bc87770f9a16a449484770022112c41a8dd321760bec5ab4011a29e1f3c8f98d370c56356c73980430a4a16a45b390bb002230ea081cd4b0896040c85d49298b52191417584bf11c2436449490ba9c7719143158677054e185c30686130c320bac6ad834502f2453c3e791f31fce1f0c05a8ff5061243f425f87e71c752dce315864505d6191c86087cf0f3e1cdc3bb8f290232391476f8b73106a2c02860c6450b8219dc3098d5313910b0e44e81668427368c308816708e60b1c423410385f60c045a84011a29e1f3439587cf0e6e18ac30e8299109a3cbc1098ffb0586040c008507d8c1a043a823c9890d3e26da72ac63d087612ac72a4fe78b5214946ad8a5b868a164a483c943136e16a429f427b86060bec52d40e181c2241c13d4f43842e2d7a13dcc9d04f530561b48c151f92185c7e0436d8c320db20b5c64502d5383617d8e0c98d703b46354e479086411a190c65b06410076335801c9be301ec7a1418f8cd209440c7824e8f5b18d43d640918c7202423ccc5af0f312e1e2e58b86835300640d444cf89ba133a032c0e700c931ae2068df0982b21ec7f34593a182164c4354bc3809e1f023f4cbc305fe1fa25e1ca7105fa293252bca57060a0bf453d4a4385fe290a52bcb5f05fe295a5ddc30105f625e25b3cbbb16ce0bf46094bbb86020bec5a94b5596aa0c0c17d894296d331ac4a24a5d97760bfc52e4b55928a0bfc4d44a87950e0bfc60c48e19786191c3e687cf167a29ac331861d1ab614941a2907b16aa2da417e8c1311c230525b4c61d13022da483e8b4c96ab29ac5e18d5b068a41ec29286470f9a1f3c331861d06020bec4c08b5511c310c44708e46a0830c04181893e97a326bc25089b0978718a43158bd105f62f0a504c4a3141140062e08da28993186415684c89e930d2c1a489e49e6f128c503893b14113c9631e843b095a1f724e2c61b0ebe118c284486390c60b1a345c4a31389112e30e85251276112c3454e79908641ec8208d3c9cc72c2424d4e2f89be2612683c4df1259132673c836c85e3187432387cf0e6e1a4417982f10992083c5a2436d854a24c41b68f2c92532e446838929041e2a42683cd07041e30ea702ce05158a13745544e0589be1394670486386ce0d5449890db10c536066c092410e3e05bc49f4adb9c0a28b41828ada8c0b10cc3024a5394a629dc1828b5a94a70bf417f8a529c13382453b83031835388e4c482fd136d382617d82ff151136e62788e228e6b1cd44fd4cdd86ca41ea667c43709f23822663ce2f09ca337208dc3850236139464dc4df198d2ad655a8a331623137451b4ab589ca137c5884aa799363d245534aad955a2ad42708aa8955b138c2728cce8237198c1c28aad023528ee51d84e51629358617f88ac95772ac422a8aba9a6318a43158bf49a2f12b46b04cfd90f234c263ecf251e6e398c80049339266332c26e8cfc98d3345c5f74a939b722a4a5fbcc7d18d1189e3138bf6a1471a1425a8ea09c4704bc7384c6998d22ac264dcf49156529e664d8e231511295653c8a5505fe2d7253cc30505fa29e282aca330b5628fa417c029003620ba816c4f12059411e0978179056241061b383551e5940b631e84ad08760b7c7384c0b9816264a0d1c1a30646069c24d5011869a1812806c2fd12f5110601484410fb9043e30c810e9feb0abc15a812b1e593f8e48582b29f9f030c06080c506223fd259ecb3d06020bec59d4b3d97760bf459e4f9d9332138c4a04cef99de2c4a63ec4e309c22a925b9cb7316cd302e4e7897b1f8a26a25a5cc0b169216a45a54c0b8b5a16c46054b7398263f1463e48f996e623e464b4f55854a438265accb517ce13945314cb589c613845304cb3996a138c6594b179632139451f4a3d947a139458b4bf78c5218ac5fb4ca589ba34825bdc37106ba00b25bbcca516ee16ac5bd4ca58b5a16cc65247c58b8e1f1274dc35d054a24c21bfc50306fd396627284df17d1395616f858696df2dbc64b8fc5183538be56084dd1549388e1828b6e99bb137c66e4e0585fe0bf45144db985f60c045ad4d81841e3cba6abc4a513f5345e26d8bfe997f04144784ba189d2130a5c8cb9109b62e82655cdef195532ee0848132996f436c2364cb5961e139451a4cb389c228ca658c5c504a132762968c9c995707cc131824a995337bc7e745dd8bba222264fc06b1c450f0e32083c29893190421d8c48993b14bc49847398e72281a64dc3010606294a553c4e1154d)) (q (ReplayFast.packedGroup 6 0x2b2c26f8d20945f28e4501c4df164d00fe6e281bf007d273e638834d18f5267e72c8a6109ba29923ccc4310f31266e53384df17f909ee13d8a5c8a871e7c3bb85430bfe11624ccc4a11a9526060428081049d254e41a812102320d146c3421589c608524a2c52514b624ea487c5ad1a8123362e588cc920f16ac547483f8b5631ca411c4e509ba2a1204cc7c31a86026406c411b8cbe046a38ace831a051a7e2d58b508ae3087c83483710d711126022891504a10db680781c0842b136c54241df86da0ac200fc34520f5004600f89a5003e004424e862b0c921f348a88a1b1d2646da00fc011003e077c10a89a1133212942244215803e00440ef8999132608544a083031d5d085600f801103be26644c986250a4a16a449d86491d5e0d141a687cf0602265c8f9859312ed077e00f8993002212740ef85711f9a265c2d5821512820c0c41f457183be007c008899b094611262bc899483bf007c4c98011093a26840ef8941060618942d4892d09be2672109c4e309b6253a00fc213003e18ac00884490c921f3c3e687d90e6e454438187150ae21a7c79e895e8ae33ab43d885cb0ae2262a38ac011003e112431586490f9e1e7c38a8823060216b485d844f09b61f6c507482393122eec7574715803e084c224862b0c921f3c39b89810d3e26ba224c01f25721f3c39b8c0a865b19142bc89f48427007c3158011093a187410984490e2a410432487cf25620cb47e687330ea642ea399c5ad0b5625fa196c62b0c921f3c820849d0c3a1ccc1968f991eba1c42399c62b0c921f3c9589041093a18748e787330b5a42ec7ae87528e6718ac32487cf2082187449f8f9912fe3f7c4c347158892007c315897b128a2da42d68d07138d14fe24e90748427007c3158011093a084c32487cf0f3e1cdc29f843b0e2a208c39983450fb6411a411d0410c5622fc48390ba8e2b12748da453f803e18ac008844914d614fc411832c8a7f004400f8213089229ac3158715093a14fc2d690bb120e472c3088fde920f192495887cf0c3a1d4e3a98f990f83137c4f44753929e1a344a4453f927e26242d48e2f217511260088215893a077e32281de8427007c4bd89cb1cf62582081cab909be344200fc645042a007c17587c0803f007c10a862b00221d4c08186490f9a1f648a8870308920c0c29f85a7042514fe181862b0c921f3c29f82c91259112631586490f9e18744a9894b0a4a24ec2248ffb120d040e10a801f0c56270c4e585a9128a138c081475392a2285c2d489c9060642ec27189f8803f1d4c274862b0022127432487cd22a246dc342801e9047243c4118a06921f16a449684df13b2128c50147538c8a1d4c43d8c1506ba0dc479686768ea7085431589c90e2b285c2d48951060624b426f8a0c8e23279c25189d2865b25342518946842b0854322832c842b1914008849d03be3f4483e867683bf13c40979102802300444d280110c56191c3ec8703139e25cc0ef8f3d1319077e00889cf12e618ac32387cf0e6e077c4ab89bb109a054c50941df845618ac32387d90e061f3439587cf0e6e05a44dd82fb0532213479888bd1e5e077c18b875303ba085413e87110d5a06c2178cb190d1a2cb2109c6850e29004630e80111326257432687cf042625dc18085ad1c6635044d082f112823e747cc80e1132d0bc6008895d1326084c32282eb05e1084e00889930c8a0bac48789410606084c3e089a08427170432687cf0f3e16a43ed8d41068a13647ce8213133d243e008864505d6243c80589a0921f19343e791f30f3e16a429287db068a3b7c2c98999121e265a178c64505e2402c5a542f18c8a402c76f82f1060238cc6348d4085e32d242928b3d16760abc6a082970c4a0bc23e5c7cb000528a6294823e91d7211c79448e18c1a043e262810e85870114423818c802318ac32387d90e061f348a8864505d6004447082c3145e23ac18186850b7a1c52475c6450f8218ac32387d90e061f3c39b88eb14521a7c5164a2f85861914175801111c21f0431586470f9e28bc54b862b0c8e1f3c30e83031f321f64381896d1bb203844bf4a2f91c20b0c32282eb00221f0431586470fb21c0c4b688eb9e7a24fa161c64505d6004447087c10c56191c3ea86d3145e0b0c535897b138616b447542c38c8a0bac00889c90b7a0b0a517ca2f05ee15bc54542f783c60bda54bc98713f216b429f47c190f63ca445882af1d361f02494c35d1e5923860088645000615e400841e587e237842f840118c56004432387cf0e6e07948238b6e83cb0794322801105d623843428e091252136427590bb0b5627b2494c5c10ce60c2470f47c19e523d5454b87c091c3004450b42c389d2368c10982c31c4d079600881e511c218ac32387cf0e6e411a196c32d0169238600881e5076a18ac32286470fb21c0c3e787770e6e1704794887d023230f441a8c4a8d7f121c0a08c7e876b19141a1c2eb1dbd0cb6309867683cb00444e540a18aea3252008c62b0b520044050832d229e356c73987cf0fb20d148f9870314d642ec1a188e10d0a07942df87ef076a1afc2c641e59966074c0f2853f176e2dfa470c8e11f2d0d0e2d4801101421914175862b14d642ec26c8d5b068a24a47a3816b06860044050832d14d6453c3e787370b5242ec6c0879f02d63a944d649298b520cb400880a10c56) (ReplayFast.packedGroup 6 0xc920f3c687205e0064015878316e611ac6b6414f85e203dc1b480cf01162dec07b80cf0116361434383c5205e0bc439d836905d20c4c2bf8555029e1ed453f8d4908de00b42f685e5055a1d7c4a68567105631bc0dc81e70dfa4a3434d8723050a17341138dce829f033c174857f01ee1a1c1e2902f05e21cec172867108d60acc306861706a2370c113814e8837176c22b43518b4615940ba414f8ada17242f4882b1b9e053a178c2f1093a08d2178c0f7019e152c00c802b16e61a1c17482e5046a130c23387530f6a0bc40c08d8d07aa02a48dd802e85e32edc2a5802b01ee033c00c8b73046a119c17484c30ea61a1c3da82a5171a15fc22f85350aaa106c451855f0bda188c2b382b90cfa0ae445f8019015e191c3e7879f06a222fc1784b8d8b7a14bc2a9454b819e022c17480f71b0a152c24e8d9f157d152e06782e901ee1a1c2a58235098613a43da82828a97033c174854b098608d22a5c0cf05d203dc045870d0afe36141b4868709d21ed48348131055a06fc3a980af0a9631a46d1830b071a0a1c113833504622e341a48bb498d315fc33485ed0c36159c15c867d92ea07fe518813703fe0e7433e4753976e3f7a2a5c6870ea50d461a88a3103aa07f42a54a3198f207ec6ad475389d2386c27b851a8e1b16f42a986170a5a1c32382cb0715ba2c3451884e5060a1b320f3c70503ce095c879435185720d4409b81d503fe0e748734351857231a464d81fb0cfa3b9c1a88ee885e3127432392b10f9e187456d8df90ea60bc20b8c17103fa31f251fca3f05e1372e06782e901ee130c2328d129b8b13945244d858c3210f4386c9310565106e06782e901ee130c2338d1283ab0ae41cc83a31eea04dc33e90892272075438240e581ca064c72441b59df60e5477e40e59c9203940da86eb0dce4a143868d850835033e5b780ce92270e9c1ce8f769153244c4544dc38bb615b26aacd55079d36b60f88565154132466488dc2858b0b1465c40cf819e1a2419380f7019e0abc27486130bda344a341c6831d99361e274851e982b17947d345179d2a305428b4a5d8b7e29721c5ca0b09f22852067c0f7055e0ad430980cf08d6352434385ed064d033e45782af0716400c30b861901ee11b43388553030e2afc067438b81ee0ad415786130986119c6d285ed0715145e28b8e969ab73ba433e83951dcd2a5654a8974957f36ec50e40f781ee0a4e3438073115e030c06082931c4103de7aa88af0d0e03dc0cf8abf05d213044fa8d871056356c2e489229ab703dc6ad8d8781ee3d5455f82e9051e17a420b8cba957f1a1c2da8429064e0abc2f48417157d356e2da81749977072c550857e957f185c2734a998b6a176c0ba49239b0625d2454d10b1c0e3bda341d0ab073a42ba313c4e707ca021c0d7438b85d21a0c19340f781ee01140c08f5516de211c03982e90566030414984c113ea2a6411388a8833f168c6e5832481ef0e2c17484c113ea0f147aa88af0d0e03dc2b78d6d03ea13640cf86430c4e258c415c82b12463b140ff90769057429482d90648c4f3d540fa83c5046a31bc4a683450a9e222c1598297124625d44b8896912ce25cc31385271055222e0278cba833f0e2c17484c113ea0f1434380f71ada13644578f550ade07d418e819f068a34dc637894d1dfe07f44ba89691116259a4a6cec521220e74845419f8982356a07bc38b05d213044fa83c5011622bc343857f030e25341928abf06e636042df867302ea0fe42f080f7033d2afe17484c1046925361c582e9098227d41e282930bda1fb426c8abf068a41346c082b302260df44ac894b111625326c0c2ad009e20bc1bc4abf87160ba426088af1a3522a61be8dcf127d1e660278378871722bc3438327055e0ad455f85ed0bd23d84309860d0c2e046445486730716400c7d3438b89b212f4275838b0f31356e11a8d368f3327844ee89d713aa1e644e9490f934e26944a0890f12ed067e2e4827301b2067c1be8d8312b134de4b189df13c626ac7018994921f0c144874d1b846a061a12dc25b04be3b8a688cd111daa0e6c7684d11873e0e9c8624c6f9dae431c1ce90cc857331bc15c4d0794ae3502681c2ff199d3296014801b026509fe1d1914281cf2b6c6fc400581ce095c13f8723250a4a340024c9b9d823b1c72f8eb71d863afc2ab835098f33b0476183951d7d31be63783a3073a42fa637d08f218931a67338e6b072a39a2617cec91da506d607281b4982b0e8c1cc8ff09817013c15a42859e323bb41428f2081170b940454bc3908e04948344bb7877e0e341ca838e972f13a42a8835d06e2344c5b9846907892cf668d84f91a550e2e1c58b3d1c6e3bd20efc46906b2077a5b9c2e501161ae2489c9131dea0e6c7794913873e244a5b7c84705692da6423812508e30acc30c847096cf083c5cb4b4b89c6136c5634b3d9b5a0e547784b3b81ae49ea58cc081010e0ffa580c61f1ced2bf60a991d0947f28fc17f8afc916322c455fcbc305692ae61a68542953b1fbc54bc86d1e252a3e6528ce6951713742728abe920f198c4838c9b1539281e2518a0695032a0427284dd149d2a0652584df170529ce54084e509ba29ca540cc2f09be29ba411c82318de137c5404a83946e136c51a49219506137c63c458d8f3e47cc3ed8e170b19219e43384df124129761e388f694b7))) (q (q (ReplayFast.packedGroup 6 0x7fc0ea8171121e25544a58957129e18d4293860483ab37d40ea41ff9c2207540ff86250c8e1f54384890f204225520ffcad715b20ae453441d595b60754520410f8c2e0ac207bc2e501ca0acc83e80ce81cb0144002831f01160ba417280cf02320ab407b80e5210a13147d78253021e0d1444586230ffe287432387cf0eee116c4fc40e5800a0c7406782e901160c7c02882ad01ee0a0c24e86ef19f20b9408c856f051e17b46b6855309b214840da806516ee0a2c0ff82df19862f9465c863503c6039216fc6250c8e1f3c3ea87770da60b7c4668bdb1c522f7216fca551a810ae60f18c2e851701945ec8c1d194e380c651428380a2033c174808b000a0c7c15680f70dde0b94129c5ed021e154a07bca2901ed014600282e905ca033c2bf863d051617a402882b30c32185c43f856c80a3001417485e90afe033c31e831f05ca0ab402882831fbe40bc2628252847f44741d1911480a3168c028823f16150a0e00282e90bda35242f4831d0afe033c172828308ce0dcc0da8186850718f4129d0e30c7a0b7a116d21d093507fe6608be3198a380c61441b583fe06d41cc83a3222d07fe8898ef9073a44420ead0551a81041e0f1895481cb0ef45c3406595ba1c142d98b0680a7196c298823e800b033c002805300ca0c8484285c301c21844303860f0c263d542a982b306de04cc0828e63005e09ac7ab406580a600140328689019e039415986190c2618341538d6d0a220c948f8849a81cb16f425586890dde154c30a860f0c1235b4288832525ca126a032c053000a1a2404582e5019e16f4087855300ca1bbc1ac40658b7a0dfc0eb8da303d6181c76e4053800a0ba4172806500a63f7c3098187056636045db405380ca3d54002835100a60acc30c86130c1a185c15382e90d120b940678325033e47c460a8d130a22126a029c00505d215fc54c82e5019e01947aa81870aaa0ab41b9868906260c940cf92e516760a0c135882f07a2041c0ff85f10ce2146c28182b900a6145c18880c304a602a46f8822d14620754072422d86e60a044ad80e5045907fe0c383730b920ae40ff892286b341f4159435180ca0dcc0c241b79d5a129436682fd135d061617481b680cb001406782e505d239542bf4005800a01940708f550d0e170c17480e1098a022c17280cf021e154c1ad836f1e5a00b42f882b3020a124c1d48324821f185430b860905be0aca032c2e5019e0194159860d05d2001404584c9021d01963438185009e019409982f180520de2032c005030a013c032418585d2061413fc4c5036f0b9468d4185800a04c4032c32525ca0c9427782e5205e1ed401092dd061646ec19b83c91676016c0539229252a026c14182730752178c0f88d67036e0f342aa8315076210543a8400585d200140458065098a075c343818483af3f2c2b84185830a00141748065098a0b9415982a5033e119430986730c2e183460a418585d201942628005056618642398671064a0a9c8f8860d019e17c41d48c6680cb0ba400282b300ca3ebc618860d0c2618647b480af905625b2032c0cf000a0acc153861908de19bc192860d0c3247c424b40058d0e0b94192827f05d20014262813106d2033c21d8325055a022c0c24005864a4b9417482e5019e0c4c0eb8faf1eaa1bbc0cf882b000a012c057822b00ca0a047218fc880cb3c2486190e9210e095c032400585d23ebc37792e5019e0c4c0028e43056316f42a94005905615fc14085551e12430c8748e910009075e19282e503ae09fe8dd80a883af04c41b480cf08760c94156808b05d206161e48e7d01ef15fc6b6846b03ad033e07b80cf108e394c0398045002e03d47de8185064907e683a8372829f3bb4877839d21d903de07b814f04fe15dc07b80cf029e09fc1748c0b0ae60ac425e837306f241fc6a78e4100560ce447188af03f10ac61748ede84ff033c26084c3025e2b84026827f03bf04bc421835916e6077a13fc003025e2b840268377067a315c3438783033e34f4309860d182a368a0a7c0f7019e09fc0a7428589e213cc1b9427f8d0e0ba432c85770c0e183472082b102f304bc1b9414f819e053c83a80cf000603dc34389f506e60f148d6414f81ee033c27884f300060dca07bc14f0d0e03dc067827f05d205e425e907f1a9e22bc14681a7240a153213fc0cf20f613020a7c0cf115e400c0018d1a81ef033c27884ed097a03dc0678577000503de80188af019e13c42768e01030e3c9c282913304fe3c7a067c0f7019e0ba40a78b6917422f0a0f3c37d12b1053e06782e905ca053c0f3856f1a6d079e06782e905ca061a0ebcb8d0e19053e07b83690d0e033c04582e905ca0bc40a7849d157e2a54274882702620ab423181d7051e37a46c6833703e24a2c18a41d78d0e2afc27487b5152a12740f38d6d03ae15fa0f3c1e70672368443688f683cf1b2c18e802e83af0d1481781d70e76188c79b898f144625644f981d309ca023c72f83a707d9053e178834501ee033c343808b05d2053c261846908ca2e5c15987b50c2613246e58d8d0b4e079c4f98975131e288c1c58a2712b226f450a81d302a61e1a0f3c6250c8e1f3c958879f03ce0a1454086cd1a0e24ec52942858466331c52986cc83cf187456d86cd147e24ec663414f85e21a1c06782e501ee0f1481781e7029e0a3c0c08c412376) (ReplayFast.packedGroup 6 0x30346958b3d0bee054c59940e781ce19dc27ac575000908c655084990442035c44440479ede04cc58580470461118683c90a71dde07f44ba423183ea0bac1849079214e3dac77781fd12b6142c118841721ad09be84f906f03fa3b8a073c6430566039c137846109ea141c25f8fd10266011c1e288830bbd141e23080e7061212fc7e8873e88c309bc07382b30c8604c433b868706a21b0c4b643518f6a1184192c65b213109be07382b30c8609bc28388030a0a0c240088bb90e4e38d4332426f826219dc6a2800506ca33e42a986690cda186c13790db11420984437832481cf0acc08c89570cee25fc0998047009e001408d83b3093a1b9431286470f9e1e7c3bb835101ce35043f48a5314aa352c46c83fb170125fe33b90590009255e40186768a0f196c283494f893a0eca283c5b70a56141a439cbad0b522ea2040c081105621ca4a5c1c91a8a03240f9492981023d12439cdcf10e5248e3998972891733bc672848b1243074c540491d8546214c29c89309227375450c472f8e5e26fa445c52b111633e2487c5bb035e0214191490783d215fc1d78406812f025c37948f398ae3ca2470ca411636023c57448cd826e3b440fd8ee8916339bc79e48a398ee32641de8c8a85db1e248f9869505da379204cc5c1013116461fd898685db0bb42c8487f8c560a6470a43b7876e0bf4521486983c6313242bc1fb057d21364268ac709ba2aaa426c4e509be338a072c0e5060a0bfc5a8482f9eaa0882402c1d30515200e2bc80048fdb0bac458479d9ebe07d23a9ce390ea61e723f3c34d12391f4e5988c031a5e380c62947bf8f46115467c47a78b6216cc66b46c38d861e1e50b81d3130d09be1f881f704de0c92271ca8309be138c58e4763903217c23b0c44504411d4e3958f048ea3054c70646fd972a16cc2d6812119c11b9637e8a228d87285c50d8e450f3a1b0c4da898713d61b94506448b9a76122c67246d586d23c922efcca51616177a332c6650daa324a332cd090ea21992283c5070aa51d4637f8c59159e324c6928153109a301a391c86d0a351bde2e186170dee3cb2141cd550505058e06a81628e1b185429b837708e51c166fb88048dfb269c4de8299134e27cc5128a0b140218d4291843120211bee10e83228dab0c0c17d8a7c8d370ab44e24341880e012c05383fd018a0d0233ec61d1bf2191c311caad070a1f3c958890680d300d4034435d86ba24c2283c75f0a0d181602581328bf7029c079854c8bbf14ec3b045cd8bbe139a20ac129026200b43af84148b4717ec145459b948a138c5a945718ae2138c26f8b8e8ae3293426d8a4e8acf348426d8d048acb16bc332455fa0723d4c60d85af182115462d785b112fd153644d876486b316bc2d88b6485930b241ac8b748a97187c3d3435186a20c7a1acc2c906b1145e2df84c986be35da246c2fb0d2a19943a186ff10f9122e4738a8e88df11a422b405180a239b208fc8dd023d0f2601583c888bf27547c889dc88af32943cc411f9f6e412c814811f1e0110560988cb684ff115c20a827e88af444477c839f222911561b88928882b0e941cb8efa8573130415c43279e4e0c9a1f6c86907da444c1cd911087db0e5c1d0911687ab274417d89bc87a3343c2e58d0c845b343c5b38c3e81fb14dc07e822c879314dc14143a38b36089a1bfc6310cf240ac3f9437986f20e6c1d38f1686f33c741cf913886b30c0c52c4351906a115437d8cd2863f0c7c2d785b116fd0c9e780911b073a447a191cd2304950c7e5c985b319950c765a58d0109be2ada10ac21512410c462d885af17090b7e2d88faa85930c141808a8c857327d487e42978cb61d8a149d11d1dfe0e7488c423f847e3bfa139cf2d01fa09ca145c61f10ad0a0e2da8ee507c509fe77f8399223109ce30b822d1e59084e10982c884a73b6c144422d87961f4a0cfc613019f211c159400585260012045c24904a216ec7d94005915e0014214808b00ee001406782af0c321834343819f16760c8a0ffc4ab1b0d077e30982ae83ab3cd45b08a7c83472b4c6958c5f1ac230320cfc28f0d0e068c86e41858c7a06fc2b6408b8d0e0014193405192263de2002c0cf05ca0ba4045800500a206140ea819e83af06440c9821923c20b5a0eac0031f9e3c4c0c385030a022edc86e8f3f0f5249120cfc18500a2001417480cf033e131409786111ea2200c0ef419fa36a3ebc1e2418580a2001417482e5019e06144798003030e0dcc5db41858c22196c303819f005e0c7430386690c2205d413983a904590146002805101ef13cc8364051800a0ba40018185000a014414283730fda04bc6db4051830a001404580cf00a203dc4084051819e001402882e904fd0616002818505d2000a0c2c005030a0a141b9812f01160b943438d8d031a3f3c6f6418585ca00140c282e9019e014426291010d1213b428d848b091a3dcc0d38ecb011602d47e787bf0afe30546e48fef0565014621d86d4800b001418e80f900a106de3ee8029175d067e3f3802907a905c625282c9036d043e23486ee81ef140c28090dc81cb2a945548a4b155639ec530405181160ba417280cf00a2039415981d701ee421447040f785d20b94002831d00a2039404581d705660a5c152831f033e03dc08785510fda13640898345093a09d42b7828f0bd21cec20b8cbb1b42)) (q (ReplayFast.packedGroup 6 0x1f3c3bb86250cfa08945bb8b95068e23cc08c8835170616b467040ad815a226c3b1405183aa03f44578051021e19140d1835b06de106c099810b0786053c26241a38c8a068a112c6fd172a04845c185ab174d075607e88af14d601443228125068a043c26089f5078a075420d81191616089c7ef864d0f9a45443e787770a0a1ffc366845b19ea2f7c86f85831435075632288af03471bbc794414f8d0a13ac1b785bd0bf61c8c2014051821e03f415186450cb614ac2db805113ea1b5c1128685029e0b546f1876105050146322812500a2043c07e88af1e5216dc295865b11162c2c3208ca90422130441540518af2043c07e88af00a233e453581a31d563ab42d684e30d99068e08780fd115e014467c82b10b7a068c1dd834109d625b20d1c62514d632cc4918df880a3043c07e88af00a2068c0a784e314d618946fc83450cbe19343e7877714d618744b38121165a2cac6f58ae2834722bc5358cb3089501461a281a306de03f44578a6b0c4a16dc295810f1ca6053c02884e31bf1053e24e8be10dad014632f865b115e191432687cf0eee0144380842f08a6259a028c4c112c6256c4a682370472053c028826725b1068e0d1810f8ade03f4151810f056604c409488af0562351415385151065043e07e8365024a038445782a30c8a075431f8529021e0a8c32d8c90821f368408781da83ab0e1495c87d90e0603f44578a6b01c207541ab86cc83ab0e1418f80fd115e03840ea92b90fb21c0c24c881f0e6626321c2d2b90f9a454418f80fd115e29ac07083850897248c3664385947a2c5c2e58dde863f0d9407e865b054614ac42988af14d6038495c87d90e060e1418f898308961b34539881f0d161a4a225c5b3138209e4965844a863f4ae43ec870314d60c7c6a0835786ae208a18fd2b90fb21c0c3228365024a126424592cb1b0609d42e48aa1063e37bc34284c3105512664e085b312f5122e4bc844b8b6626b21c2c0fd01c222bc1c2868512d9106e07e83bb915e191479443859b06172418fc4990b6e17c44388888854f0a8c3048d451296031c75d885c83b72714794410f805e35ac36540fd900619140878047002233e41b083450a5629ac07092b90f9e1f343ec87370eee454438181db01fa0a9c18f84a517962ef440f8b3e863f4ae43ec8703054e1f3c3bb812117a62d1440f8bc4854f2f3c5a1881f178103f6322810f008e038453580110a5633e41a2836125721f3c39b87770f9a45440ed80fd0dee170c153831f094a360c2e48dcd04123d4c3b88c20863f29ac008852b054e4ae43ec87030f9e1ddc39b81211b0617246e682091ea62d5c79e8c16854f4ae43ec87030f9e1cdc0088d830b9237341048f53182637645a941db8c4a004433c85c91b9a08241538f5305ea076c51542a795ee2bcc57c84a50241076e0a98aee821f1e8c03b8010808f011c08781da854b16bc2d88b40842f16bc2d88ade83b70a9c31282a5000a4ae43e6872b05720c7c1db8385042e360c14c863d1ca221fc15f85c909ee04d40ed90e309350e1695c87cf0f3e0e143f48979060a08cc1a68a6e870b4ae43e7879f000a1b5452a83fb12f10c7e15c92b90f9e1cdc3128311125a29cc4cf8625125a136495c87cf0e6e1e7c9208f531c0639442638209070a2a044848233068a113455381cb19fd0c4645f85af0b622d445a08f531c0608240e58b88857318945298cc7125a22fc15c81dd169216cc5f642a595b60a94002865f09b232cc51d844d068a1b540048a3c854f0a9c188831f198d0d5e79e8a80863f0c24175892120f10c461888a6b0d990c46535855125721f64381801105720c440eed2b90f9a1cac3e787371b06394420e86250b02380c14c8f53057e08240ee81cb077616cc6764311a0723cf45a442b9986616cc5ad42a7854e197c6598cef147614541a280091caa28f2153ca6b054b189495c892d0f9e046c3ae85af15bd085e1db8e0314a9043e401810e83ab3d0c10b869e821f043c00881a39b06172467c84450461043e0088dad19f2427418487bf06ca0bac1598125021e360c7b590fd1dde429c07390f7073e1562072c5b50835011e072804719e207540d189bc8423105c68c40e581ca200c18482eb0af20ae2072c0e50c2e1154158411b95ca16cc58a40e78bf241e2023c0e501ce011c08d84f50c2e084415282a7154e32cc65a88e71c06074c2cd42a78c4a24b43f4844b076d0a965298bf70e723502108c687117e169c16a882f0db6139a08dc11b09ea011a08dc0e501ce011c0028619054a218c108811b14a62b6c52a878711cd046e312811a84230c4450b404781ca0a9c3068011042216d4794841b008d08460088a6b01ce1894072860d0c2616d46d1841b0fa60c4408dc48b1259039e0728803054e0a94184801105d633e43df835705710396073850701ca0acc33b800510060844343811b0aea22541d9849d0dc9039633b80050aea039208dd2bd0eaa4a9c0618e2081cb141c07382b3021619dc40181190236189407286430c4a196c30d8521063e1b343f483b714a6112e56d8a550012239c701834d08950c7e18f86491bba1f3c3d3879f173a3f645c0450786d2039a072c6490f9e22fc49687e914a62b6c55c80e4834721340d18ad3158e2af4555861f1db1068e0d1861f0a0e2fec6678c008a0f22b450a41a38346) (q (ReplayFast.packedGroup 6 0x189430f80bb02ea0bfc12d905d18863d3407e8261054b41642b842619212416467f425b8b5216c457e8ba682eb4ae43ea86d304d2295c1828adb076e0bdc2ba8b5c8003085c95c87cf0e6e1894188800102ae1e2c5284157959a261c7e2899a8003189410b8311008e00141c985bf25721f3c3cf83d90c8a14f427580bb0002008402d8d830b9205d42ba890704c20a941f88219062a0efc12d925d02ae1044374431194f629144848a2c84d34ae43e787370c4a09a426f875d0d9a16a45af426996ae313c48480fc842f00140238321042e4ae43ea86d30aea0c4437185c904d20bfc57d845f202e3152134c6251596148c134855a8623085c02380050aea0c8495c8311060a261a188c7cf0f3e294451c83fb15950a965278a3707f62b0a10bc2170cb64ae43e7804720da13643ae8357130d085e190804683bb4ae43e787371b063d4c2e482091b99046e2ba8a54808f011c087811b13d9011e152810f0236331c3668047023602260878a16808f011c2d58217023601dc08789cb0546046c087831105660464510811b25721f3c3bb865f0b4e043c32d80891b462aea023c21703ba046c08780470b4e34c43248e510f9e1f6439b870306de21f462284f918950dbe5fa84f917fd077603b810f023640e454480110cc2077460d4217842e043c08d8077198e116210bc2170236043c2d58a20842f046c03b810f0cb60dbc23a82a30932214c10b83e10915085e32d82a310a614dc433821719c911d632d811b021e126402385bb08ea368c672404780ee1914184810f0236011c44b8dc11f351266087811b17ee11d2245ca790d9911d603b810f0236116670486cc87c33f041b4890e86df16cc322836f023601dc08783e113123ca408c80898cbe198495c89b70f9e1f643708703062e283c13a8153011215a21f0c10f20790dbe03b810f0236272a0eecb0503ba30da0b8c17102bd046e08d82a580ee2d5212fc4f906dd094e314899882df0d3422c411b823605bc36687c11291085e32d891d0b0d046e10b85a902de27c408d84e90b4e357a08dc11b042f05bc4f5411b82de046c4f282a30566046495c87cd22a21f3c3bb8217093a3a4c8e14217906a27a20b7c16f15160c3a0b7c217061e137427285af25721f3c3cf8e0502de3a941f08aa308ea15d45614217842e13a47f24217842e16bc3128252842f0c3c26c8fe5113105be7588e04823701dc5aa811b0916128410b89970c5619243e787d90e6e1c0c24c831902de490453942178942122c08d92b90d9a1f3c3ec87370e06097c95c87d90e061f3c39b85a7021e085c43e89ac84bf169c53082a5177e0c5c13a824b0412097c5f444a180ee208c03b848b179a046c008810f25721b343e783590e6e30442af8d831c0608242e48f8318e9122e18784e50916046c4cf862b0c921f3c3ec87370e06126626c80770022196c79e84990b7619cc43e868514e91266322884b008d122e03b8823061d046e245811b15d618ac03b8aff0c921f6438187cf0e6e28cc3668db502de490457a411b89162bac315807715fe192408785a702361f6438187cf0e6e21f457a448b861e1394588445f94ce0bfc5e3445b869232ba22acf4908bd112e08c854288370a8c83e43eb887a424a1e1c2fb0bf90e1607686c6832f065c6d5436f886e133a1b2c6e30b921b621aec4b50a3d01de03b83578db61b8a1a0c5a3125901de45780050aea01dc4b692b90f9e1e7c03b810f142e164450c431f9692380c5ad4311821e0b7a03bc07709da38f4146407780ee191402342b984b21d9a10bc66106220ae208dc21702350b7e7d682df1f510b7654f8c40856304fc16e42a7870e3dda0b8c04b02e10a0e2d986cc84cf14ac2db84830bba2a8212fc1531b21094e30e86490c4624b209bc137119a3b02096c4f1025a06320e0c33706160ec41778315077e01fc0eb840b038108e64f284a113cd08de07a8250844f054c17a41d984be0762112c4e507d5075622e84ab1e45043e322900b015f191405782a300a221ec30b8fc908aa15e400287ec815f014415988030c8a02bc070857903aa2d3c00881330216043c02882b303aa2d3c05780e11006004409981051eaa3d142e2856f195615e44238645044a3f2430786091fbe0b8c262826b013609d411a8c0f0e5d089695c87cf0eee042c00881190c8a0d141f9822525561ffc1e1845b19ea386a0eac0af0af2038402882b3100604642b785c50c8a196c2958cf91fbe1fe41a292ab0cee3d5436b88471956094c32687ff0a0a1f3c3bb845b19ea053e84b90d11e3e07f44b640af80a20acc401856f0b8a053c5a78011064637bc1138b0b0a5e2e342bc846b08c611a44238da11aba02bc6dd864110a6379c0ea40af8566211c234846b078a36342f780ae844f05c47a2414f80a20acc67c8579029e1bba112c6851fbe075606881a391c617c20b8c3230152030c114414f99f2013c2e2887b01c21bec1ae410f893a0f0c4fa40fd95de2cb45718fc515f101460288645201501462b7857901fa22bc535810f00a233e40a78eab1d5a16b436681711fa5053e3228051056214b4304861519f2043c07e814f03462a7426283c3083604cc0258baf07fd068e3228051029e33e408780fd115e130420d884717c208d453584ff0d9a32f42d68b78829f03f4457810f14d6014467c86450c9a) (ReplayFast.packedGroup 6 0x4c411a8fe12009044e00282eb0cfe041c27484b70a3d041e1e38107000a0bac72083730676047c32b8234820f047c002810700e6049406080c3060e0bac32b83ec820f051c08f800505d60f1c0bc84bd1c0200147aa82b303ea053c71f8113046a0fe41be822f18de041c4a04179800a0bac32b811f078e00147ef837304fd053e25e8e0106e60c2411f4147800a0bac32b811f078e115c4238234823f00140a3811f029e0acc18481c70306073405a89630a0a23740bc41cd93b6001460783c705d6117c0e641838b8211620a7c11f000a0bac33f81471b1a211c0a780b50306380425e850511ba09248398962829f047c0a38f5503ea211c00282eb078e195c0fc8e010a0a23740a741f9800a117c60781cd93ba27544ef831113a505e68408f0103fa42f208fc00505d619fc0a38d8d09e205e4092846b08ca0c2408f4179800a0bac0bc81bd8cae11c20bcc147000a0bac33f8d8d09e21f142e081310646356415683690c9e0d440e68170828f0f1c00282eb037a051c720865703f1051e0de83c7000a0bac0bc837305e2051c32b800506123f7c70091191fd6275c242843082f305e40de8005061204941758657023f0acc41381130a0a047a0bcc1bd078e001417584151c8205e220ac1bd055a0f1c00282eb08de115c2358fe10f06193c20a41bd800a0bac32b81bc88eb13b471641bd837a41ec19d897d12c611d4700848903e20fc42cf8f3889130014415817f10e2143446e907288eb06f41f0c4ed000a38b417541bd800a0bac4be83c707c206f4700850511ba425c4b681d3142d06f67ef81bd000a2d8c65689dd13aa277c3f389d287c319fc0028d8711ba0f844b6424983e20fc4124433b908e07a403982b301820cea22fc68122b90bc600b82f088b713ac14b445983d208dc039443192c60f864be8995199226fa13fc30904fd0f1e002857705d508be4b1896912e208bc49e41118c160442158d1bd0c820a8c21d88530262471c15841f3966e2ce429381f287732c8c59b8ae907722ce2153cb0d166e2c944708a95054d0f1613c8a5e85631854307852d0c821e4c158802c859f1904167425f82fe21c428741f3964a2c6c597825f167106a62de8dff035207ca096c2ab02590e8e29384ce817302e42cc83a311810ede69a830a86df2c7c26d8b2686cb034c0a2435d92ca0d344b342cf85560b3a088c6150c320442188c61f09c21f9a16dc431093e194216ac53d199a0d3422d4295839a0c8a139c93d09be25aa134cdd718f509862da85cc83670d4c0d9425b8e960d3a096c4431869027e04f812c817f196c05f8b98844f3aec2b082da83bb049c35f40d581a603542f14087810a20e2041c001010605cc008864518fe0f2c04381dc825717bc795408382e61914000801109e60bac041812a83bb0bac7fa412b8cee0ad40958272836716e4279840510d60f2c7fa4173800205a4343817309da1ed44088077000a0e4c18983d90b7e3f7c1e381e9077e0bbc05881d7036639d42164173800a000473c8173000201dc24e8687000a191427985bf052e41b48b78d951fa2360c0db85c9005e17c42ba859f2576327a0b9c005000239e40b941858d0e16fc1af848882e719140008077000a13cc836820d1f9e184c1ec839305661d541e283bf097e0eac1c78477071a0cac206906b24be02c43b7842682af0d7c0b9413b8756121a086c5b11009000602380010022196c7ef810d0aaa14c40e582090002055c09d8a8682af4ae43ec87030f9a45443e787370c4a0004008858102ae19e40c291b7062e452c18c8195083a03ac12c85d90d8222dc45a815a830b4ae43e7873717fa299c1138bc682af0004008804717aa077460c410d821a189432487cd0e560004008865b008e3f7c0c2813b86060bec53a410d8c4a19243ec87030f9a1cac8a887cf0e6e0004008865b008e055c7ef822b04c20e4c0c2810d0f620c5c18c85c9062246dc0ca80eb0f62096420e862500221604184813b10761764360892f02b504ee07587b104b246dc16a8afb116a22dc0f18385217104361c986250022196c7ef8c050c921f6438187cd22a20c2433c85d50bae0c5c728831901d62ff453388a5114e2f1c27c838502a604ec812810d1fd1061600080110cb6011c7ef8993191e00041344157830a15d40008a6b02ae189432487d90e061f3439587cf0e6e00040088581052a096c18b831906ba03ac5d58b5905ab452c45e8f050e41096e0ab825b168d0a5631286490f9e00047c9875d12f5055e000804702ae00420c2c0010022011c13081cb041207c40c282952082000400885310aaa00040088581008e4ae43e787cd0fb2454438182d5062e07748db87b104b20c6420e81950bb203ac360835d110a221c0ad435d9f8609e451742d593361d745a34295800229ac0008f9325721b343e785b10e6e2d1c7a98b4c830b072c29885db0b721c2c275868505aa17c411082950032009c14681851d110c460fa8def03923732134cc191e0a2c0a130c53d0c8a15fa12dc6250c921f3c3cf8af107f6301208dc35f0235085e275835c82eb17242c6415789d63f9208dc68922be0b1a07ec5c7051e0d92000c357042e4ae43e787370c3e14f4002800101fa046c0ab8c43149221ca08dd2b90faa1b4c1348afb14ae0edc17b811a81fb011c10b8001000a16fc95c87cf0e6e))))) (q (q (q (ReplayFast.packedGroup 6 0xe61d590a8800f00f401a8007215202ac2b58ecd097a11dc01c90ae815742c401e8faf015619fc6fe40aba16200f47004007815600f40038e012161001e00380ab80be3b3485790ab073a276a003c477215642c40558ecd01e20f6485780072075019e8be8fda800f10341cf8c6b0ede497c9428389000e019a078d0ab073e00f401a8509067242b407884131eb61d5c620817d0d5a40ec0b490130322386485740ab809e00d4037403da15602ac85890af0736276c01e80ab216242ac0a48a04829739fc35786bd029611e4859903b18d60f7c6e390ac829739fc0a586aa8487371c859403d872602ac85890af088e00d423b90ab007a408c45c8242807b02ac85587bd08ee0e4c85890af088e00d40548f5b007a42a41d782439d9a05440a5c6b3094d00f63dd803d07ce096a0a4c47908fa42cc65f8fda815742bc223803508d242a40a580ab07b205240f6c7551d9905260a481ec829742bc12183d90295090e85784692152052422380350ad63b340f6c0370f4a1a9c354834f215505261ca90aa815702ac23490a9215e00d425689e707ce3d6c09780a8815711a485490af088e11dc055839321560cac0a581df1d9a00dc0a487a483bf00d43aa414b88d242a401a83e71eb6012c054903b02d205f4809814b22fe3b320a5c19101da1e6c3d240aba15611a48548467215e0e54055414992321a9a055c0351be6274c26183e71eb6012c6c580aa825723c485940f1873e052473f40db806a45fa04ac3e70d6e1692034cfb90de1017e1d6884680731e94352920f0f7642aa01ad0af006a1034855403580d242c401c8ecd215e1f8c01c8ecd006a4182020c40b215900e685580f11eb601a48588095215e010485481df215e103481d80f11eb601a4858814b018231ac3b7876d24be49cc01c8fa301b6001c1c4847708fa017a06dc0f11eb604ac81d4041a07603c47ad814b215e036c1f3803d18d61dbc3b6925f0e9e49cc44f834f0082024c7ed84471f4605a40f64069812a42ac0348f5b048642a4857840d07ce052c06d8e8908ee10948ba87ba8487227403490ab012a3d6c76690af081a052c06d824d0ede0664854842503bf0f641ef81d99e1642b2095c0db018200e40958092833310341f3842680d342ac85780f101e601a485790ab081a052c06d87e081eb11dc2094095a16642ac0cc8f5b207601e402c90af02960e1412190af081e052c0ef8ecd01ea428412a909b03b21dbc3b6925f1b3649cc04a90ad065e0f7c20983c1090a404c8f08fda812b42bc04a83d907ce108419c90a8848742d412190a101ea3b3481d814b215e162c3b7824d82960bc2121c07900b242bc0a58259070a40ea0ccd0ab216603cc07890af033201a676687d700d241820ccc6af0d7a052c857840f0331077e857840f0296036c3f081de82db05b480941df829639fa0ecc14b215e066606d842a825704ac7d1414b872642bc34190ab072a04948544095812a4182095c16902da365c809409d899a404a02fcf031fb50146028805f04d204ac1b785730aee02742b38715103e246c1fd412b86de376c95c87d90e060144134805f103e0272028c05f04561364457812b0296376c0b980510e29052e17481df1b4904ae2df890280bf017c457805f0ffe240c5c883270256376c0b9871482572e44481805f0ffe136486480a5051e475a02fc90300be376c5c887ff0cc609a4058809c816704ac83340b1a5721f3c3ec87370e06441418b8275029640fc126405f80be2e4204eca911875017e3ff84d91b16401c18480f90afa0cea02ec49f1bf500ee32d805f0d8a0df4010805b0c26183c303861107b21714115829306c20d6c2248e9f06160c5402b809d04a20a1c471803b0bea01741df83d70332076204ec65b0d8a0c5402b808507b23efc04e8243005e0ec41df8337081603bc12b88d507ae1ea41c783cd065e0f040cc85d280bf183c3fc865b06fa1714115824f1b7e026c7df8915005e238c19a83b1061602c40eb805f0bd206ec059875905ae162412e80552011075e0eb82ee86fb15dc3e543518f2e4552193c7cb060f15ec00242a78cb616ec6a942938aa619a430d402387260014151830905260a9c01142f1a50a39fa15fcd0119c60d1c65c41178c2a185c08b42a7874e0e7c88b427f90560a9a124c005061108fe25b9074847b18c415f8f0f236d0476173811c84630b9c00a422f89da3f92107c94d1ee20e9c1cd8ec083fb16ac468416382c60f3a0fcccc30b9633120e6c66d1fad06f68cb849282f30c0455740bf825e02fc1dd814e82eb179c8d2414f82e600420a3c5e10ad902fe0a380bf0c7e14c476d85db01ca14c432d9049013e30920a3c173076902e605c82308263083c11e87170b1d047e310868e8227187c2d9879f0e261a5411983e90481041e184802e819f1a1427585bf02ea17c204cc4b51e9d02064c7820f13790096913920f090a10647d083da80473bec1cd8efc802b00141758573000a005430980cf061203e200ac00505d6195c08380050046210c06380c9002a394c01281f50196021404c8dc101020f847004023820e031c00280c9060e1c1400282eb0cae00141758577000a0bac08380151ca6008c098881c8047031c0648307004600540998704820f041c00282eb0226211c09281bc82270014089811f0a0a0c241934131855a) (ReplayFast.packedGroup 6 0x17c2026c04d1a3900ce2bb900b1e2613ac01185bd0d0a15bc3398d950c22183c309803b05262c2401940938b5a1b32047c62d11f901961bc913c809b149c3168cd91a2a16ac2e586a28093032406585e280471a1422d808f00ca15dc00c80930af215bc011852b0b7a043c2a98ca9009201341b8900b13ea130413f408f8126019429585bd0aa6013412840658af2394c04985790aee02e406385bd0cb6354c002868500ca008c4eb862f16c642742f885c9021e329c5be8a9b18da139404785b304f235c470940db800a043c5868ca716fa2a6c636808f04f23d8a063c0b90d0a024c2de85f10b92196c05a85790046275c2bb810f153630ac65384e5058902e62bb8579004602e48468fe481731a143da80930d0a16f42f884e909da024c2bc8023046a3ff416e837519620f22057c9f31cba2562049cceb0046196c2de86851aa615dc2b785e91f16024c00c8017003602bc67c8a251f76013c108893502c60acc1f7888905462cec8918df520a5024e2f48aa10af200142bb856f0b7a3e2c32d8d5319d614ac3d18685021e154c19c8f2d06ea13a449a8d5d02fe105c6b5849d08d20754013809305b1008e2de85770a56043c2a98579000a02e41848dad0046227417584608047008c05cc52b0af200142de85530aee196c151864103b5008e295856f0b7a154c2bc80050aee043c512865b1aa6368c06d8267088a02e42248023018d036e2bc80050aee19da063ccb918da30ac54d8be50ea22c32055cb8b0b962e2204ec36b06be15fa019c5bf080600cc079818a812b39046d4837281270dc410f80270a5e024c22e814d0e7605946fa895881271cec0b281e680d313ac6be40678f3a001a020c2e5085100f62be80048073148c08640378b621f3c3ea87d90f3e1c4c08987090e0608cc1208207063600dc0bb80aa806b13ac276804680631e3c1714025818e068408b802c801b108c78a4007856a42ac01e90a9007242c40068007072e00c422384e908da042c01a8fdb08fa3a743c09227004a3c4404e90b2806b001c01884e9007a00e4236810b0a2a111c854832b21620e5c21c812a806300340188f5b0096019c01a8039216200f4854839708fa01044eb805f8eaa0eca020c039216211f409a80311eb600f485480070926140c56a901301e242ba018d0af007242c401e90a9072e003401a840d049a038c01884251d9a1dbc394925f113e3f6a01ed0af215600e4858800d006a0e6c01e876f250a01a485680411eb639fc0f6404187e602a201ed0ab00be024c01c90b10736103400681df1d9a03a4020803d084a3d6c85683d91cfe1aac3598047095211e41214093801a329201ec0e9008200f42124069807242c41cd925f00d2104a02fd0ab007242c41cd840d001a00d4049802906720fac8568c411eb6038c1ef805f084a3b343b7809524be03d2049c447215600e4858839b001a001c01a8df30126025476680db0ede4a1473f8f5b1fbe02a206dc0e9007242c41cd840d008210947ad83d902950256855803921620e6c0a483af13ad024e22390ab007242c41cd840d000e11dc25387810e1e483c3b78413215a147420f8dc711220f647ad80e30849017e01c90b1074e39fc35786bd0d561ab406e800d084a103c85984cd20263ae481d4041801a42bc01a80a9007242c407483a7008100e601a87551d9a42ac01c90af0d0610340748031215211a402f83d90125017e01890a901d2003401a8c410a123d6c19c8e7f215a1abc1ef8fb4807342ac85780350eaa3b3420680390063003412687a523321d1a006c16900623d6c025817d2076404c0c8800d215242bc07681b10dd64a143d280db1d9900360188f5b207605f4809819102d242bc07681b10de21af4855840d001a1a0c215400da15e42ac206903b02d203b401a805f21620e6c006404187b20fcc0208424806305a404a90a901be3b3481d90af0d06037473f80310d5642cc356905e81bf40ec85780952152037c01a805f216205a4855839b081a003600687291fb500360c98ea908fa00343734095812a037e06f903a812b05a401a81390ad642bc8558393081a025209cc1691d9a165c85740ab9cfe03743f2403d87be3d6a003c0ab216242bc0038393006a40ec01e872921563f6c23e840d032600343b58fa4801b483c9138389001a04e201ed0af20760664854804f000e0e4c766803d02a205b47ad415181da00d405483d907e642b42058093849e109201ececd215e40ec01e90b3033242a4003839302d200c40a88f5a806303b40188e7f0d4e49cc0498dd107b207620a8c1691d9a02ac85890af02fa404c0c88e190d5a42ac0a8806988ee052201ed0af000e00d401e816904aa3f6c3948ecd20760e4c034865484ab02ac858847b026a13dc12a403d815642c427b81992152013c01e917d1fb611ec12ac493140905b601e848102da2542127c76f250a3d2c8304199a0760d140558007006a06647ed8729076506660cc81df1d99066685780ed000e0e4c3d286ab0d5e1ab435e8ea902d2093421640aba15e00d405581ec81e3410c3dd40ab815640ec0788198849b00d41ec83e701523d6a0ccd0a9000e06641268f5a83331e9435786bd01da0e4c0cc90aa849b00f47128ca500963cb415740f1815642a43d286ab0d5a40ec07681690b2e3d6c0be9013032206c2055c3ab000d)) (q (ReplayFast.packedGroup 6 0x9f420e819502b61b042ec85550afd00de180803680bb04dc02e85cb026315cc4ef405d829600144df89ab05f604c44ee8581030605344a389db13b2137c0a988291d3e3f7c02e414d8262060c002813713b602d41eb80f90ae64732098c005022a052c06c897d13ba26fc13c81311355052e2bb8136827300144df4137826e278c08a92b90f9e000c3cf91f313ba1f6c7bd85a90a4a0d144be859320f6115209bc94713c6187400289bf06064ae43e787d91f321c0c4e98137259626aa09bc275021e277406789da82571a0425b812b2036367c274865904621a6c2a780908257182c21d82310cb1047625b90751569045608e81150256196c09b4115823a25d408a813912de020c27992b90f9e1f6438188af12c225b47f2897312be033c13a92ca826f047408a812b0b6a354c4b6412b827225bc4ba8625022a25cc49d834520f60d7208ec11d0256259426e896a8257047408a896d09da15f4161803d1fbe25ac26d80f912ce36cc184411d822a25b4276857d058600f409c896f0cfe1ed44b985250b5204ac30f813712ca3f7c4b5880901f225a408e8308826f258c095813912de0d243644115826e15cc08a84e3025604e44b789750d9a16bc0a54137822a138c4b3812b027225bc4b8813712ea1b34188814b8b5225944b9865b1fbe25b209bc9710afa258c09c896f022a259c1a584e3025640542a5845112ca16c44b9895b0cb6117c4b64115827225bc0a5811525721f6438187cd22a21f3c0028961127a04ac405880712da257c6c191c3206a4b2c27b841d035606b412c8f1323b637144b2411592ea04dc0a5800512c204e44b78fed0ae625a44b8811512d904de0a5823105ce04dc2b9897312e2257431a813912de16a4095861f0b9609cc709414ba0b225b2095c12b0296259c73c893d05fe257a0a5c4470cc6198409c896f029625d4312814d12ca0d741298d4b12d2127495c87cf0a86046420d82b2829b05344ad82fd12bd05360a58975027225bc04192b90f9e47cc312812b0cc220344af82fb05fe258449e82e5128a3fd40d98972829715f4095c0050255052625288768273008c4b641378cfe04dc28c8964826f15dc4b7861f0ae625c42be89631fda16bc3e48719026e1a344b5413785d204ae4b082fb12bd045649e811509ca138c4b284b717c1045649e8303022a259480a812a822b04541c3812b8afa258a08ac63309d63a347168f1312c6127425b84f7204e259a089c4e102dd043676d82608217187c3f340f591c60702079c52b0e1903c67cf811481db15dc4ee40e98b52251201dc6670075001e2cf800681c7054c26a8d9081bf0d7c3de84b5042e073454f8d9c81bb3cf418084350e85036e2e390670c0a094206cc9dd03a625f206ac045024a101a01bc7cf04f200dc3ae40cb86d21f72056c3cd20d9013602684b9096a2872032c2eb1c8d013624e84b5095a281415d8a0d0f9a45445364049a2f607a41d94023821e008a019c5772015008e032856f0aee15e402480330046289480580cb15b22aac54d8ab7158e01341a381fd0f661de405640cb819615dc2b780650af200cc0118005144e27441818cd1144a28042d585cb0c5a188470940cb8aee00cc4f940b98b960bdc3fa87b0815b048424e851c80eb00147944065809213a4146405d93b227841de89d2809b2b6456383bd1555012601980231c3a1a140568065034e00bc02485111269012603280230ade03542de86850be215dc032856f004603540d281a101a601242bc805d0066387427b8685021e289428f81f3009a13a40d482d301720e1c82b9139219640c47fb905101da07840f1819680cb01242b785790aee017427b803300463a24827810f144a013406584e90a220b4c05c8387227244f403283a100ea44aa065c049209e02b4371850f01ae1a1401980231c3a0c340178934817328946628ca7074632e2056c023100601242de868504be15bc05680d50be102b682785f08093200c0568049017200cc02e85770ade402c08780d9109a008c34281ff0066111411187c70aee2ee480582c9144a032c27b83b904de08b4316815881b315e47c040ad8b7a008c2b785790a9a01cc34285bd0be200cc0118e1d009202e42b785010bc609c40688f1503fe15dc80580ad0af2043c164884d0772036c063851102e9031e4158137041e34441cf839b1dd502e62808503004616f46a180b90ade153205cc5010a06350c2de868501b2092c13685f0809321ec0118579000a16f43428dc10ade01242f8405d80ba17242de86850be215e40028e3080bb00cc34280b9018e017406e80df0ade16f40f28263056206a206fc0b90066037428085031a86043c40185770af2000c02e856f144a008c70e85c9000e155c8849045220e4144451807f01da20647b683df19e623fc55585cf03561d9a06ec6850ade15e402e810f018e15dc5128033004613dc0fc804d070e35b4274851107a2127c885405d8172043c06388030aee1a142de856f144a15e427b80330046354c0fc884d01ba18b4026805d0a2235b202eca2503f20e1c28f84e907a2017424f87750efe0afc3bb895281bb1a140ff85030b7a1a142b785790066032c7c082eb0546190406e848f04ca0b8a06ec6411e523c6c11a40cb84c606a2063c5790066008c70e85bd0d0a00bc0d3800504c902e634285c90b7a) (q (ReplayFast.packedGroup 6 0xec02180a9018207ac02982eb0c72125a029c00d0daa226c3714043807600341b484ad08761f7431c818105d500a62be800d00520bac01dc4ad08360aba014c28f089a19c481187bd095a09440ce83b2804b00ac2dd8539043a01ba007c39d00b900360068db9001a010c45784ad0f7a0a8c012843b00a611b453f83550fd6003c429803b005214d4494400f8c8219a40b883231b42086c017800f059a126a01dc0250f7a00ec15186410876214c2e0809680a7003402187bd004a190421d86710cd60212021c4ad0f7a00ec15180250c8210ec73880531a2e312474086710cd60d9c09b898121d6025a006c2a3056617041518fc1054600344298043130200ec80389310a6a15fa021c2a3001a214c01d90070a6615fa006c09d00da048c28a8025056e11dc185838d05ae010c02a800d00560ca40af924d00b6086409e81010d9e192c0dc81bb062a4b6c19a400d82ce199c21d812d027221b401782cb001a068a09cc64118cd04b60b386410936183c320886d005e0b2c1d4856c8247190421d8469092d00a621d8029007d02764c0803b200e0a8c0128641087604fc0918469009e01b4096875f007e02741bb412d825a0ce45d74085810a05c2096c16723e200ba091c2a31f82145409f89810076401c151864100da1fac2bf82d1037e43ac18a830b12da07ec2b685e9066d00ee15182b3054600ec42985c51302327201dc60f0cd63e3447287490ade19ac472860f1f1a0a8c0128477007600bc16582cd056e394c1d882b305ae0c54471807f23aa0cdc10c81d72452095c080927f252a102478a403b807617140128d88812f14ec042c019052901be2738f8f090501b6022823700dd014e1aa8d16804b16ec32d864108760a8c7e0870100a614e429b80850b0e315c0368139027e04b40128123012e0b8c5738d4d07c9025e32d8def012e0f92042c65b08761c0429b85390b762604498406d8e7a10ec1518fc10b761904192808500da17a431341399b5e0c9209bc13f088600a409686411f3e126a014c13f0c8234cc1d58029026e04a43cc4137802e394c221813f055600a4320813706f60b3c0b38d3f1afd04de09f86411a660b9c01192aa822707c41f8824a82073f642ff8112811333f443c85af19d101260248089004601240818a0702610126081804914362824098d05900b9012608181311b7639e409885a900921b344a882ff136904c60818eb1093a41645f0805d06921c42081c04913fe0cb439c85a90d9a0cb439c814f0c8a22bc75a82fb17a10126024853f0261012675984dd047204dc081849d0c8a1ce44fa85c306c2012209bc9ff026e113c7584137826e3a2c7594137820612745f04131820612745f080468207040c6dd849d00a2283426e815713d5040e7938103094640dc3bd8acd0b9615d452d411785ce15f4257801481e719fc078c4f30801039631c82ad0ebe35cc7f08d4681ab0c042d887130f0a1d6a01bc9b5006b007c340803701aa26a45aa8bbb09da100408a89bb01ca18ec4c880b90069039606a89a9006e007c3408b5509da2eec20089bb0cc612dc25d84b3135e017416189b104620b6c0b39063136d035601e801e806f007c2be805d003e008c4db8037135a0d2406a85b51376114427084e5135e08fc4a140d5935a0d2406a801f1e1a250c27290150069035632d89bb136613742284037800a007c27580370c22196c334860701aa059c32b823105ce03660db8106806f16fc034801e806b15cc4dc401f803e008c4da401f936a26dc01b87cf0f3e03644dd801f12f23dec08a401f937a00dc3e780350c4a24ec1a286850f9a45443c4801f1362170433989b309f2244471589b9135a15d406a8bb700b9036634289b701b2196c2da80f10c7e03cc07240f18b6a196c34289b7006e1f3c3cf89b901e225e4079c01f136226f4339915d09d226b412989ae81e30fec08a40d9937a053c000865b0b6a354c4da4037a57226f200fc01f136e043c4de401f937a036400f8083054634f44de801f01b24ae43e791f30c4a00dc4bc80f101d226ea078c65b01b200dc4bc80ed816a26d201bc9af137a007c06c84f3022a4ae43e7879f1ef6074c74389bb006e0a5c4d486891369007e06c8115137a4ae43e7879f135a007c07689791d0a08cc02e834d1b7226ba00fc9bd25721f3c3cf862513763e2449d801f135d03b64d680d9137a4ae43e691510f9e204c2dd80ed132205cc17583090f623fd476f85c90a6e26bc1f1834d067243d2076c65b135a0a8c07689af025e13c47e08db901e6214a076c5af09c20d3422582b281b326f402389bd000203644578b5481b3250c4de92b90f9e03644d78f4d0b5226ec32d8fdf136903664de80011286189406c892d09be26ca06cc43b0c820a8c40985a91376196c7e08853064a04a409f80f1022d017606c89e300ba043c4ee40d981da017609c813713c604c402e82fb13550176291813713c619fc02e89e10cb6052c6c684d901b20a2c2d789d308be276a0a5c0d9026e278c33f805d13c225f42b983010b62277c29190f10515036609b89e30cfe0c4c29e861f00ba27842da865b022a03646c69007030613644ca857313560c244ef82fb091a1f442d7854104ea08044e9856907f23be209bc53d25721f343ec91510e060454322805d1036205c4d582fb206a4b2c8e18d8304ee) (ReplayFast.packedGroup 6 0xe45118023143900e601c8a01003a274408a8037131e207c3a18fc309b6285201cc01d13a2045401b898f103e1d0c02189590072288c30f85b120ba285201cc0e1003a274408a8037131e207c381874304f20f544f985b30072288c02d8a010086256405784e5188603742f98209010223f47e38a2680b718843d5403993e600744e88115006e263c40f87430a7a3f0c01c84e11401007600e84f5144900764018a23006e045429188af134e007469c87ac803b200c5118037003a27cc4c7803905fa0c44500401d800a00dc50a85791446187c02d804309e600745008ff3131e10cc51388af05fa149404089a70c621c947a9405b800a28544ac806500b61ef45008433006e054c26f82ff1666287427b84b111ed019650a803712b2054c26f82ff14160e2c26887910dfe490402dc8af134d00e6511804312b200e44c74053862600cc5118043140200744f9834d09c213b47f28a2707aa114200eca1d014a3f7c00e9094808704bc73c8074807304540e989f30c3e139418283c513a200142ba80391449008601087cf008500ee6a9800880430084322801f0e6e021401d8043a572008201dc81510061f3c39b8021115e05cc45588bb00f601f417c40218086205401d8021101d00ee40588310076074c0118836807700ec13c830300f201f4458823a8077014c422804310a20084424884100f215dc2b988651076148c2a240219062008c02d80910076247c02188c9060616ec420868100a60084200806909d223a404e89048077016c42086810122019404f803b106e0c0c04e840109d2209201dc04300f601fc03c88cb007616bc630834d012e1e3204fc4df10821a04021807b00fe01e426b878d0da21004274809f119635d4462409f80fe10dc26f807d01c600da032c5bb1082014c01080691041016e4208681012201ec03f807d00ca1ee43db86ff0df202a4011805b09be318426b84d309ee00ec18185130d6216ac78988f48077210434080530042010c462803b118d016e021807b00fa016a032c8410d02027c03280a980f601fc49284df18c2135c269890d0cea245a032c07f00fa019204fc84100fe01f437c8023013e01962ca8064813f014c0108043119e249449b830309be187c34c85af1fbe23ea048c05310c20244420868100a6216c010807b00fe318426b885510b200ee274803a81231e4437f8090813b01fc03c85af069a047c04bc6d10449025630f85648123014c021807b00fa213c6c88850810b01ec03e8d9080a72104029883080cb15cc41d405b91923644459405389da01947258d8b00fe01e403e805b010a35bc0298d78810b016c7a080a5010a09ac114802f01ae0f4a042c05b23c201fc03e8d931c1615246238e0e80cb1a0403f807d00ca016c93e8e0b188e1ff2032c0430afa019423a84b304620ad2032c065010a04bc2768094810b04bc78685a709da01941618e8f010a05f40488115013a17b404b409d902a09e4407409780f23d9473283991ecd024603c807d118622344b188d711a60c0413c8155023d0216276818909da019478686810a3e12cc118807b00fa02141229018810b01ec03f901e80cb1a0425d8ea080a71f7c1a840218042016a021c03d1081009605a8d2e801314f4014864502e6053c04280530002020c0218843004a36f403285af068a00242dd8bf3136a19243e787d90e6e1c0c0488c8f10fa3012048c053017e0002042c0650b5e01bc000805300522de41a48009017e2eaa032c06f01062e14014853d0c8a01940c34025887e10f4012809f005901960b98053010614f4322804317e619243ea86d319aa2fac0328637162501960008053010602fc67340538052020c028805313f2395c0328beb11de328446f84a502921f3c3e687d90cc21e7c3bb872b0e06114c2ff8603012e394434e871f062e151c8cf8555083a0db2032c08313f200a472b80510a7a16bc0a4816a80a700a40b9864519f601440418c71139e3d644fc402980ca00a4029808302e631c412989f8805305cc014805319010196032800080a70004029806582e61914032405380a20214187809c805302a4029802900a216bc04840a99b720002029c0290b5e05cc000806f0152014c811902d068a00245b840a993f200a42d78173069a00242ba8c8e805305cc0418c71010601bc5c2802900a202762ba809781062fac03788ed11de05cc3228ce711b639446c187d9083a175c38180910cc20c5c81a80eb032a476c0f182eb00cd0246366808585f626d2037c087010a01bc322812f1e5101be2d88625045629ac4968f9300de28e495c87d90e06207c7ca4085810a021e4578172810b021418089c8810b189402885b1125901be2d8806f03a60c1450186cc80df05a400083050b620d0445792b90f9e1f643818a2f1f26035418d406d8046145425584e9008623dc7f28b090109010e0378029008635440368085801a041c800404380a6003428a804280df161c036c053001a010a029c12f00520014006805309e2393400885871439014e2788e4d08763d440148401201636c4029801b0672179c75e405388763d44014809f06ed010e50e8001142d00ee3e28029126a0242014c02906ce0d5400680430d7200340218db900520d9c1aa87bd126200ec2dd86fa808702f406480871302083405b403b9b7212b43de800d0876)))) (q (q (ReplayFast.packedGroup 6 0x1f6021900b141d019e021806700fa13c40588d291fca347a058c04300fa02c40528517007d02c603e801d008602fc27892b90f9e1e7c0588fe519c234b43e48130816301f400e92b90f9e1e7c00e8043017e336c69087c91cf2017203ec04300fa3ec4076407d80ce007495c87cd22a2010c03e82fb238602c427b803f0aea0ccc17d801d00a2244c4f485af141d01f602180dd1912196c05a8c8280e30bec8a482f50c020a8414f815d0dbe1b7435d807100fa176406fc0590ab9037600e8087141e00cc0214015807e005206bc34b00b9033e2da865b1e660a2410e825107ea1e82021c0cf0afa010a067c0cf0039010e06780430039025630f85af012a45c4364918f0d42180442b404381be283c06b8115000a01740218213138e27dc58080d51426261432d8a0d08be27a408585731421035e002803f01be038c08b80150c9e035c506803f002a145406e858681c701745b78a0d096e22a206fc0cf0aee008c69240cf81c600fc2bc80e325721f6438187cf007e011c067804301fa04044c2806f0eba026406f84e282032ca46258ba3103e321207ec8af01c7000407e810f17fe312c0408e0301c503f6000810f1651037e32f8047019e189400092b9007e1f3c3ec80df0e0601bc48480991872041c40f83210429033e08280cf0b5e27a406781050b5228342758fe51425033e080803f141a010c36680cf20b230e2067c10100861b3426c810525721f6438187cf0faa00fc50680470aea3f942e09059020e033c2c680fd04ea172c9658c86820f010c5628f4d19fd04160878a0e82032834087804300022ffc6258b290102380c0028d271b061bd47a981010d9a331c08d8734820308242d385c90b063dfc69440f584ea1d9206fc2a5130d026606f809881cb40742ae40e389ea349a021cfd501ca0bfc57c8c1701c6314480380430ae621a45e240e381ca0bfc0718c4b1faa03d460b40e59faa038c5428ac101ca2b1c07ac8af0001039651b9007008615cc53281e31585038e7ea810f01c60bfc5428307158d038e60b830718a1024e17e809281030adc00080811c12306c14c82b7002218ac5828e03192a072c10489270c91020607182b70002004431586491b0639443e787cd0fb21cac38180e50e6e020456881cb0412452c53b408184b210742c08db5032a03ac2ec807f8d821aec03f808100ae0af2071c2b70022038c07a82750b6a03fe34281ce81eb0adc000862b0c921f6438180e59c120c5a071c0010c5619243ec87030f9a1cac3ea86d31b061754728892b15920c0c6da83170356025c91e8b3103c63b8415e8601053a0f6c2ae40e181d6065403440dd81ca08c206cc0a50cb604ec52e40d78c22196c06c40d58c3e16c40bc40cd833e03e2064c58507ee091a063c83f192d03164c485ad144102f62768400816f137c34a40af85223e1a054c03f029e16d432d803f1aa60002003c55503c6001c87e402180421e5204fc0210571027601091fe812f00846b4409180424822042c02101fd0206010887480ff00840ad407d8042082a03ac02125bd01c6010874c80d300848ed406589c615c479e8214807f0174006c7eb00d200341738fdf00ca1fac173807d007e003403a80230afe01a47ef8071054600142f282a900fe011c83d84c11cc2242c75d81b480ff1fac173801c80eb1fac173807480fb1fac173800511d501c63f582e7000a23ac01f823480cb354c0324069833e00fc5db400d801a00fc034833b046901a63f582e7001a00fc50e804f008e171c22c8234801b1fac17384c3098a0034027ca1d021e01e201fc0710ade01c431f812500d20a8c002807d02ce46f402781051ae6118c30d8227007d01f6034807105ce0a8c31f82cd05a201f43af8085010201fa042c0050b7e351c7944081854601a4038863f059a0b4403e82e70102049400286850bde3ca495580c712d90206159846b0ce501fe3cc82b280fb183c0a38f3e80e301c403dc57700cd01c6803857e80d31fac17380690fd60b9c15180050c7e01c4794807d1f0a07bc2b785c1130201ec0c78f07005d01ee3af807a80fb0b9c0028f290c7e049415182cb000a3aec2aa856f0b8201f42b685e70bd2094478380f51ae61f1434d407d8c1e14d419e807b926235ca038c63f0fd60a8c0028071009e01ec69e812700fa21c46e081bf0ade17a43d7856d05963cfa03ec0710fd601ec09382a31a7a013c31f812500fa15bc6b9407d854618441db807d1f0901ee092800500f601fc2b7845680ff013c31f82a30252118c03e82e31d760edc01f407d8c7e0a8c0f783f70ac205047ab861a80f7013c31f82a3000a21c46e0856f0bd2115c0948463037e00fc2b68b9b1e7d01e650e806d930e01bc50b40698afe019e087801c80cb011c00e405b9b1e369c02d834919bd016e0668da71a59014e06180c50d2d010e174857300cd00e631886b4803b016c5008621143a010c32d8581007208ac01b801d13a20f5408a883d00a6008c7ef8a15063a256451189f302a602542d783c30dfe3df427d84fd05e60bd413b827d053e402202dca1d0086196c80080388087287400e80370072016c500804300ca282c4ac8a270046288c50a861f0b52340a032c06d1439016e5138a1d00b616a40118a2280b7188401c8037003a27441ea8053142a25642199071184e13dc78989f28073) (ReplayFast.packedGroup 6 0x1a52015c0010189006e62e85ad16b5003634282fb00de169c02140018002006c0038e79008d002673c80068003012c006814f00120a9c000400d800e012c00d804105460acc3f5800d02324ae43e787770f3e006c4f5810313f1003602387c30b82354c342800d0aea00ac068802f07621d945cd806a805702f470e87fc801b003495e80528037020c0258007005a006c015802305460acc0ee8ca4805b020c02592b90f9e1e7c01d91f30b5214943ed83450b26001c0118f5500be01942e3815f014600b40f488af0c8a012454b807480931fbc0288b550d9900ee003807909d6012c011808300be019401d8f5500da028c01685c700920ff443687df09d6026c2f7851a8093000c95c87cd22a21f3c3bb834500d201240908a6d19ed01e602f8a1a80eb008c43683b30e7a12fa036c05f0096001c011803b1eaa171c0af40418082012a01dc0a5007602ca032c04b0b8e260202fc06d00ca001c011804b0cb63f7c32284bf01060a8c2e382b3015e017a036c00700ca012c243865b1fbe020c95c87d90e0622bc036807900ea272203cc0230c820a8c32d82b301b6026c2ce810880eb09d45aa831680db012c003808300ca2c644578003090e008c15192b90fb21c0c3e787770b8e0ff41ff80a303d201b403a82750566046441a89c307220c5a03ac66f0aea190432d8fdf0b8e033c2f886150a7206bc379813f1002126a037d2b90fb21c0c96587fb1b0501b64a7800680cb001c02580830b8e01944c0835306c6008c03484f3014a196c8bc818d121617ac8244069826e04cc7ee4065800e196c7ef80231cb60d1495c87cf0eee000c090865b1fbe001c01189f88097021c032806f00f201d46bd804b0c3a01b4028806880db012c036804280df012c2d8804300dd01e602d80bf00fa01e4001407d80e201ba03cc07525724ac4025861d210602ac6c14075845e01bc95c87d90e061f348a88169009626d45b68893206a360c96591c301d609640ca841d013901c6851800680db16a42d892b90f9a45442768fe50006001c5368e99173d0196036800700ca008c0234065809614f4001806509be01e403888f90d9901c626f92b90f9e012c30e8fc3016e169c2d4807516bd019695c87d90e061f3c025807d00ca1b343ae85a700e2291203ec2150eba291a03cc65b0006012c26f80790d9a3f7c1ac40798006137c95c87cf00963f0c36685af0006137c36685a70cb601d47ef8b5080eb4ae43ec870300e3360c96585c901e901b629e806c80d3217c4c6406785be1a5202dc023000d013e2ba8006809b136c366404b8c8a007c5dd900c80871b3472884d90ef900ee33586690cb6057c7a081888063039c08a4029846a0ecc02e4007807e001a011c57d0af2145c0f487bd00961414011804d0052010c2778031007602b2026ca1d0097012c336821680970d7c16386190c22008c05d86768087428c66e812f00461ef4282803b030a0c24021403b80761c9a021c2eb21fd00ee0148c648063020460140238046171c26481e906be01341d94023a00e008c01d804e8047008c1af85b90992010c07d804b006204a43134043804618546e6803189de196c0ba402380b6315c73c84ef06be11cc21f85b907fa101426483cb00861ef4011822106ca0322011c60b0032071405380c1004600c202dc35f00b620b41638cf900f1016e2dc84c900960d7c27783fd080a0f2c021865b0f7a182c86d81c5022239e402580a71ac6008c1728030808718643c9804b01f500ee751809880473c0c0a2843f08e50036322875500ee3ca2003c10f000e02a40044007800a001c04089a0800f00143228343000d002e0758068800f001c322800513960bec00f4007800a01746ab86450c9a1f6438187cd0e56454417580110cb616044d089cb010246dc34e871f062e045420e8259201e03ac2da8d5300fe131400385d88007002c00189c6801700340024003800615dc0058a0e801b15f4001400b800601c40058393001a2672005c115004602e4509800b0b820adc02180230aaa044c0f1800306260c2433f865b1e56170444084010a7a15f41428455216d008e50885730005002e001867f0016136401d87b515c6008c5d3403b80160adc189803b1e7a074c3a1879f09b2000c33f87b50ae6019c001805b00e315f402e403b8016136400182b7062600ec0338c63023a2c72033ce3f061215f4066403b8016000c0218051025e3b7c2d08e4f1b3208c2005c61f001626140bc8114804715cc05c8ba48017000c02185b10b5216bc4c28a1301e627a2001c07d003a037400180110b6a196c01d804280070074312800b00ce000c48481148007002c033801d008601c404980750046000c66e805080eb019c115801d01624ae2038c0432016312a033c0670016007495c87cf23e61e7c3128043021e00fc50780e91cf227a47c489f680cf2d5c06e8b6b05f6007481a92b90fb21c0c96580eb111e1f348a891c3032a360c12c800b0ba2010c0b4809c8017007495c87d90e061f348a887d50da61f3c39b82b70c4a0374021816900ce038c5b5888f16ae0bec81a92cb1b06470c0ca825901d6107403880752012478c00581c302ba3a9a071c01d2572019c02180ed201602c42da865b01c503b6033801d25721f6438180dd1912313c5d3881f1659038e6a9806e81631f6438180dd0201)) (q (ReplayFast.packedGroup 6 0xdfc3f986011ff1002629187ac8003002c018800f0b7e17040008b35001200346854001801e00c4005804f0b8216fc334801500a6092400b801b00020dcc03b82d5007d003e018800f0016004450f801d009e014c1248017009203e46a98003007a136c00c401d8016003c0188a1f0022013c00dc0530092014400cc11500d203544c54011943e286400680430c62013c124801701f219cc8ae8d5309b20b5408a806913de01e404a400d80920032007c00b0062268a005c04f008e002c030805b0492003a005c115009e005c03d80470016172c4d280470016268402785b50022011c019805b0016074c4bb85550b9241240fa80530092106c22089811fc60acc02e879901ae3b3a008c0470016172c02780170066016c03d855506163b140088ec107ba07d40fb80350042009400c81c9004e034c75f87af021a01245fc4005800a29c2008ceb70aae3b02005c00b009e01ec0298115009201bc316806b006e148c06b804b0ea5002e2eb800b022a18b46648f3d03c609e43a287070e361c7477082bd05360a7402a819b0406081407281d1009e00b401d801a8017002c17d8036801701ec2e485cb0016045401b804f00a6078c02d801f05323c1413a823d0e5a13dc39b8f53041200445d985b50ee6139a008c0430b8217c2005c1150a4618b40f1800b00aa0164376400b8016078c00882bd001a187c2918041053a17542eb8477026a016c24984f70e82021448040118d421c6c3fb8745236e0c5c18c819500060074008802e808318b4348872d1dc1002e291803300b617542eb862d085e180c00581e31dc208f40bd87310e3613dc0ca86d30e8a359418b8059066211fc04b849124be0104029400b8c0618b400582c10e620114369805701bd002e027842f0066016c02a8135001613dc24a805280171d04480819300150116350871b0fee1d1433d831901c20c5a00ac015008900d60e38044806701cc0224029808e0922007c035001e008c0198efa801f3bfc0079118804f011c0608027008a014c03a8143009206f46118de3005100f60028ab28057011c124802b2225005603880148057011c036911d00563bf2004c03d00110006095800080fb00f413d4079807a2d5203bc4b3000101d6329800080e7193c00040718c720002037c03d138501b601e830880d700f44e54069807a2732033c03d1325017e000805d0cfe15dc5f785b10b5216bc5a1805f17e101960028ab080c7001451a405f81e22f9a02ec00514c5016e0008657008900be02780470492005c77e8001008a00bc32b911c806b3bf488e802f805e445a00dc091006a006a029c01500890036022804f00290016006800500f627ea026c0010aee2c82002c11513f2000c000857d0ae627f401e8001002e0014173824901f2270c06a8303009a014c7ef87511859014e000800505ce1a045a1915d17cd01160009007000215f412490f70492005c777800f21f500fe88a8ef9005e4442002c0010d02001425d8ffe800b00042b98004806315cc0004005800a005c01f83090f3a00c200bcb6f0002011401f80050612005419d88471ca601cc0cf8f810c72005c06180c102c20acc30c808b1e7637d4046893e809f15f4000404d8b5e001c2a5404b8532197433081e31e0a08f439684cb0005012600084af0c72011c21d80ca808f401c00040438cfe000201ec03d000101061c9838880770e0402e403587060172019c39b00b900be1cf805c805b018c02e402b874a0172012c39700b9008e1d3805c80430e1c02e401181de004200fc2fb0fa1007630f90828037015401040118822027a004c62117623254676830105c1001e1a4805c8003007408780230036000400f80070d0e3232003c00700120a9c00840238012004402780070cb6000446d8024803f002400880070cb602d43ec87030f9a45440088169022a000449589b5238624e49658d83083a065412c827d0139006e00080110012001c2dd80bd003626d40378c8c80370d5c004c023021e002400880070cb60454000801b1792007c17e87d90e06207c5eb8ff301ee13641418bec8037043c008804f000e196c000801b0b6a354c6974023821e0024027811500020c7c5d84009802200cc01b80010022001c2da865b1aa600242798ff325721f6438181151752207c6464009800222bc54980070b6a002495c87cf0022196c30e8d5300a2019a004c0090021007e027800111b63022008c10f0002004450b401b822a380c322801e8023001c32d8fdf008d001e0878006801b137c0014007800e00ac00d8011001a000401188bf198e1b32015c011001a0004529401b802200340008a53001a006c00087350d99006e01580118b82004400d828f01fd006e2e08011006a1a14000806f139500460008a16801b000495c87cf23e6000c0068c5d002230cc1de81fd000e15d462d4011801a00b4001802f002202d406c800680234ae495880010c3a2a4c00d868d009a30cc02d8c3c801b0044457802d007602d4000800325721f3c30e800701b201c4499800d0d2a0bec4e18c9718e60bb42e580a0801b000400680c6807700045498043001a23e2008c011005f158c016c007005a26d495c87d90e0600ec0178e7900a100ee00080a520ce060413a8c1e805f0004312807701120cfc646402d800e39e401592b90f9e000430e80511c46) (q (ReplayFast.packedGroup 3 0x1e7c38e808f0ed2151a002c029002e011c07c807b0b7e0084017800d004e0014004c00b0011001e0238019003e01ec003802d0022009400e85230c6a002c00992690cf1001e023862d001619e400787f1002a006c019879f000e38e200fc01900f6007c0148017022a00d406b8ef900b64454011802a806b003c02389a080330064023862100f6287c4d189ef000218c42d784e1006e0bec709400d801a0192019c00d00bd00be006805c805b00340264027801a018a012c00d05010086021916c803f00341b9401d801a2c3a00dc00d17cd00160068004803300344fe4015801a2fba008c00d15d9003e00581e30f62) (ReplayFast.packedGroup 2 0x4f0002011c03d8031022a01ac03480370012019a000c0310052005c003800501f216fc010807b008e000402389a3006e255403c803902a6000a002c00500a6002c4b6807717c1002e03d8047001e26842df80d70a46003c005862d0052005c02380f90cf200843f887f300fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33550 : (runProg 6 (evenMask 217) (s33550,get4 s33550 0) p33550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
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
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h31 h48 h63 h64 h76 h80 h82 h84 h90 h93 h94 h99 h104 h109 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33550 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3947 u48 48),(R Z7294 u80 80),(R u1 Z4 1)⟩,⟨Z982,(R (R Z4866 u12 12) u76 76),Z982,Z982⟩,⟨(R Z1973 u104 104),(R Z5486 u109 109),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2946 57),Z6452,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4171 u84 84),(R (R Z7536 u31 31) u82 82),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1205 u56 56),Z4980,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2204,(R Z5618 u48 48),Z2204,Z2204⟩,⟨(R u126 Z3302 126),Z6742,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4548,(R (R Z7741 u28 28) u99 99),(R u1 Z398 1)⟩,⟨(R u62 Z1515 62),(R (R Z5119 u84 84) u109 109),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2432,(R Z5766 u109 109),Z2432,Z2432⟩,⟨Z3503,(R Z6853 u31 31),Z3503,Z3503⟩⟩,⟨⟨Z687,(R (R Z4774 u12 12) u76 76),Z687,Z687⟩,⟨Z1768,Z5259,Z1768,Z1768⟩,⟨Z2719,Z6108,Z2719,Z2719⟩,⟨Z3725,(R Z7054 u82 82),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4007 u12 12) u76 76),(R (R Z7357 u28 28) u104 104),(R u65 Z27 65)⟩,⟨(R Z1070 u93 93),(R (R Z4890 u12 12) u76 76),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2019 71),(R (R Z5524 u93 93) u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6544 u28 28) u99 99),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z291,Z4332,(R Z7578 u28 28),Z291⟩,⟨(R u57 Z1254 57),(R Z5004 u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2245,(R Z5656 u48 48),Z2245,Z2245⟩,⟨Z3339,(R Z6769 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z462 u12 12),(R Z4628 u109 109),(R Z7793 u31 31),(R Z462 u12 12)⟩,⟨(R Z1654 u94 94),(R Z5151 u84 84),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2507,(R (R Z5818 u48 48) u109 109),Z2507,Z2507⟩,⟨Z3546,Z6880,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4807 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1829,(R (R Z5285 u48 48) u109 109),Z1829,Z1829⟩,⟨Z2767,(R Z6216 u104 104),Z2767,Z2767⟩,⟨Z3778,(R (R Z7090 u82 82) u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4043 u12 12) u76 76),(R (R Z7437 u80 80) u99 99),(R u1 Z44 1)⟩,⟨Z1102,(R Z4919 u84 84),Z1102,Z1102⟩,⟨(R u121 Z2123 121),(R (R Z5551 u93 93) u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3060 121),(R Z6632 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4404 u93 93),(R Z7607 u104 104),(R u71 Z320 71)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5030 u109 109),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2292 u76 76),Z5698,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3388,(R (R Z6799 u82 82) u99 99),Z3388,Z3388⟩⟩,⟨⟨Z538,(R (R Z4736 u12 12) u76 76),Z7839,Z538⟩,⟨(R u65 Z1704 65),Z5211,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2579,Z5960,Z2579,Z2579⟩,⟨Z3614,(R Z6925 u99 99),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4827 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1893,(R Z5421 u93 93),Z1893,Z1893⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6292,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3830,(R Z7154 u99 99),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z141,(R Z4095 u48 48),(R (R Z7491 u28 28) u82 82),Z141⟩,⟨(R u71 Z1158 71),Z4955,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2169,(R Z5577 u93 93),Z2169,Z2169⟩,⟨(R u62 Z3192 62),Z6718,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4506,(R (R Z7688 u28 28) u31 31),(R u7 Z337 7)⟩,⟨Z1392,(R Z5064 u84 84),Z1392,Z1392⟩,⟨(R u62 Z2365 62),(R Z5728 u109 109),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3452,Z6821,Z3452,Z3452⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z4755 u12 12) u76 76) u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1750,(R Z5233 u93 93),Z1750,Z1750⟩,⟨(R u116 Z2643 116),Z6028,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3663,Z6978,Z3663,Z3663⟩⟩,⟨⟨Z924,(R (R Z4845 u12 12) u76 76),Z924,Z924⟩,⟨Z1929,Z5448,Z1929,Z1929⟩,⟨(R u120 Z2857 120),(R (R Z6364 u28 28) u82 82),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3874,(R Z7241 u99 99),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z3978 u12 12) u76 76) u84 84),(R (R Z7300 u80 80) u99 99),(R u1 Z13 1)⟩,⟨Z1023,(R (R Z4872 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1977,Z5494,Z1977,Z1977⟩,⟨(R u121 Z2955 121),(R Z6468 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z247,(R Z4200 u93 93),(R (R (R Z7547 u82 82) u99 99) u104 104),Z247⟩,⟨(R u120 Z1212 120),Z4985,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2210,(R Z5628 u109 109),Z2210,Z2210⟩,⟨(R u126 Z3306 126),Z6747,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4564 u48 48),(R (R (R Z7749 u28 28) u99 99) u104 104),(R u65 Z421 65)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5128 u84 84),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z5772 u48 48),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3512,Z6859,Z3512,Z3512⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z4778 u12 12) u76 76),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1787,Z5263,Z1787,Z1787⟩,⟨Z2735,(R Z6136 u31 31),Z2735,Z2735⟩,⟨Z3735,(R Z7059 u31 31),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4016 u12 12) u76 76),(R Z7367 u31 31),(R u65 Z32 65)⟩,⟨(R Z1075 u93 93),(R Z4904 u84 84),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z5528 u93 93),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u57 Z3021 57),(R Z6560 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z295,(R Z4344 u48 48),(R Z7589 u28 28),Z295⟩,⟨(R u121 Z1276 121),Z5008,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z5664 u109 109),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3353,(R Z6782 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u90 Z476 90),(R Z4644 u109 109),(R Z7800 u99 99),(R u90 Z476 90)⟩,⟨Z1659,(R (R Z5166 u84 84) u109 109),Z1659,Z1659⟩,⟨(R u121 Z2535 121),(R Z5824 u109 109),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3551,(R Z6892 u31 31),Z3551,Z3551⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z4813 u12 12) u76 76) u93 93),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1844 u52 52),(R Z5292 u48 48),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u62 Z2777 62),(R Z6240 u82 82),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3787,Z7103,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4055,(R (R Z7457 u31 31) u80 80),(R u65 Z65 65)⟩,⟨(R (R Z1123 u82 82) u94 94),Z4925,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2138,(R (R (R Z5559 u48 48) u93 93) u109 109),Z2138,Z2138⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6656 u104 104),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4439 u109 109),(R Z7615 u99 99),(R u71 Z325 71)⟩,⟨Z1370,(R Z5036 u48 48),Z1370,Z1370⟩,⟨Z2302,(R Z5710 u48 48),Z2302,Z2302⟩,⟨Z3417,Z6806,Z3417,Z3417⟩⟩,⟨⟨Z545,(R (R Z4740 u12 12) u76 76),Z545,Z545⟩,⟨Z1724,Z5216,Z1724,Z1724⟩,⟨Z2585,(R Z5976 u82 82),Z2585,Z2585⟩,⟨Z3620,(R Z6933 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4831 u12 12) u48 48) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1900,(R Z5425 u93 93),Z1900,Z1900⟩,⟨Z2825,(R Z6308 u80 80),Z2825,Z2825⟩,⟨Z3840,(R Z7163 u104 104),Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z164,Z4108,(R (R Z7503 u31 31) u82 82),Z164⟩,⟨(R u71 Z1167 71),Z4964,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2177,(R Z5591 u48 48),Z2177,Z2177⟩,⟨(R u126 Z3197 126),(R Z6724 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4523 u109 109),Z7708,(R u7 Z341 7)⟩,⟨(R u90 Z1433 90),(R Z5071 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u126 Z2386 126),(R Z5734 u48 48),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3470,(R Z6832 u99 99),Z3470,Z3470⟩⟩,⟨⟨Z652,(R (R (R Z4759 u12 12) u76 76) u84 84),Z652,Z652⟩,⟨Z1754,Z5238,Z1754,Z1754⟩,⟨Z2652,(R Z6044 u80 80),Z2652,Z2652⟩,⟨Z3677,Z6988,Z3677,Z3677⟩⟩,⟨⟨Z941,(R (R (R Z4851 u12 12) u76 76) u109 109),Z941,Z941⟩,⟨Z1942,(R Z5456 u109 109),Z1942,Z1942⟩,⟨(R u120 (R u116 Z2911 116) 120),(R (R Z6384 u82 82) u104 104),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3878,(R (R Z7260 u31 31) u104 104),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3984 u12 12) u76 76),Z7320,(R u1 Z18 1)⟩,⟨Z1038,(R (R (R Z4878 u12 12) u76 76) u109 109),Z1038,Z1038⟩,⟨(R u7 Z1987 7),(R Z5510 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2959 121),Z6492,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z268,(R Z4224 u109 109),(R (R Z7557 u82 82) u104 104),Z268⟩,⟨(R u120 Z1224 120),Z4992,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2236 u99 99),(R Z5634 u48 48),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3321,Z6753,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z428 65),(R Z4590 u109 109),(R (R Z7769 u31 31) u99 99),(R u65 Z428 65)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5140 u84 84) u109 109),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2481,(R (R Z5789 u48 48) u109 109),Z2481,Z2481⟩,⟨Z3522,(R (R Z6864 u99 99) u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4799 u12 12) u76 76) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1791,(R Z5270 u48 48),Z1791,Z1791⟩,⟨(R Z2743 u61 61),Z6184,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3741,(R (R Z7068 u80 80) u82 82),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4023 u12 12) u48 48) u76 76),(R Z7382 u99 99),(R u1 Z36 1)⟩,⟨Z1082,(R Z4909 u84 84),Z1082,Z1082⟩,⟨(R u57 Z2086 57),(R (R Z5535 u48 48) u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6580 u31 31),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z304 7),Z4356,(R Z7593 u28 28),(R u7 Z304 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5015,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2273,(R Z5673 u48 48),Z2273,Z2273⟩,⟨Z3372,(R Z6787 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u90 Z486 90),(R Z4660 u48 48),(R Z7811 u104 104),(R u90 Z486 90)⟩,⟨(R u1 Z1674 1),(R (R Z5172 u48 48) u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2544 121),(R Z5839 u48 48),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3577,Z6901,Z3577,Z3577⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R (R (R Z4817 u12 12) u76 76) u93 93),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u116 Z1864 116),Z5298,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u62 Z2790 62),Z6252,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3803,Z7124,Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z88,Z4071,(R (R (R Z7469 u80 80) u99 99) u104 104),Z88⟩,⟨(R (R Z1128 u82 82) u94 94),(R Z4930 u48 48),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z2151,(R (R Z5564 u93 93) u109 109),Z2151,Z2151⟩,⟨(R u116 Z3114 116),(R Z6688 u104 104),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4470,Z7627,(R u71 Z329 71)⟩,⟨Z1375,Z5042,Z1375,Z1375⟩,⟨(R Z2318 u61 61),Z5715,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3425,(R Z6811 u99 99),Z3425,Z3425⟩⟩,⟨⟨Z606,(R (R (R Z4744 u12 12) u48 48) u76 76),Z606,Z606⟩,⟨Z1735,(R Z5224 u93 93),Z1735,Z1735⟩,⟨(R u116 Z2598 116),(R Z5992 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3642,(R (R Z6941 u80 80) u104 104),Z3642,Z3642⟩⟩,⟨⟨Z876,(R (R Z4836 u12 12) u76 76),Z876,Z876⟩,⟨Z1920,Z5434,Z1920,Z1920⟩,⟨(R u63 Z2839 63),(R Z6328 u80 80),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3860,(R Z7181 u99 99),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4123 u84 84),(R (R Z7512 u28 28) u82 82),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1174 71),(R Z4969 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2186 u122 122),(R Z5601 u48 48),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u126 Z3207 126),Z6732,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4528 u48 48),Z7727,(R u71 Z361 71)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z5095 u48 48) u84 84),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u126 Z2393 126),Z5741,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3475,(R Z6840 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z657,(R (R (R Z4763 u12 12) u76 76) u84 84),Z657,Z657⟩,⟨Z1758,Z5242,Z1758,Z1758⟩,⟨(R u116 Z2695 116),Z6057,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3696,(R Z7005 u31 31),Z3696,Z3696⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4855 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1956,Z5469,Z1956,Z1956⟩,⟨(R u120 (R Z2928 u104 104) 120),Z6408,(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩,⟨Z3882,(R (R Z7273 u99 99) u104 104),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4002 u12 12) u76 76),(R Z7333 u28 28),(R u65 Z22 65)⟩,⟨Z1049,(R (R (R Z4884 u12 12) u48 48) u76 76),Z1049,Z1049⟩,⟨(R u7 Z1995 7),(R (R Z5514 u48 48) u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),(R Z6516 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z287,Z4234,Z7567,Z287⟩,⟨(R u57 Z1248 57),Z4998,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2240 u99 99),Z5648,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3327,(R Z6759 u104 104),Z3327,Z3327⟩⟩,⟨⟨Z440,Z4608,(R (R Z7778 u31 31) u99 99),Z440⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z5144 u84 84),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R Z2503 u80 80),(R Z5800 u48 48),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3528,(R Z6874 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4803 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1822,(R Z5277 u109 109),Z1822,Z1822⟩,⟨Z2758,(R Z6200 u31 31),Z2758,Z2758⟩,⟨Z3757,(R (R Z7075 u80 80) u99 99),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4030 u12 12) u76 76),(R (R (R Z7406 u80 80) u82 82) u104 104),(R u1 Z40 1)⟩,⟨Z1095,(R (R Z4914 u48 48) u84 84),Z1095,Z1095⟩,⟨Z2105,(R (R Z5543 u93 93) u109 109),Z2105,Z2105⟩,⟨(R u121 Z3047 121),(R Z6600 u31 31),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4396 u48 48) u93 93),(R (R Z7600 u31 31) u104 104),(R u7 Z316 7)⟩,⟨Z1355,(R Z5022 u48 48),Z1355,Z1355⟩,⟨Z2282,(R Z5685 u109 109),Z2282,Z2282⟩,⟨Z3382,(R Z6794 u82 82),Z3382,Z3382⟩⟩,⟨⟨(R Z515 u12 12),Z4680,(R (R Z7826 u99 99) u104 104),(R Z515 u12 12)⟩,⟨(R u65 Z1692 65),(R Z5188 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2551 121),(R Z5918 u31 31),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3593,Z6920,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4821 u12 12) u76 76) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1876,Z5308,Z1876,Z1876⟩,⟨(R u126 Z2806 126),(R Z6268 u99 99),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3809,(R Z7145 u99 99),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4087,(R (R Z7474 u80 80) u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),Z4935,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2161,(R (R Z5570 u48 48) u93 93),Z2161,Z2161⟩,⟨(R Z3120 u122 122),Z6714,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4482 u109 109),(R Z7648 u28 28),(R u71 Z333 71)⟩,⟨Z1388,Z5052,Z1388,Z1388⟩,⟨Z2348,Z5723,Z2348,Z2348⟩,⟨Z3441,Z6815,Z3441,Z3441⟩⟩,⟨⟨Z618,(R (R Z4749 u12 12) u76 76),Z618,Z618⟩,⟨Z1743,(R (R Z5228 u48 48) u93 93),Z1743,Z1743⟩,⟨(R Z2634 u52 52),Z6008,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3649,(R Z6955 u82 82),Z3649,Z3649⟩⟩,⟨⟨(R Z888 u26 26),(R (R (R Z4841 u12 12) u76 76) u109 109),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1924,Z5443,Z1924,Z1924⟩,⟨(R Z2848 u56 56),(R Z6352 u82 82),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3864,(R (R Z7210 u82 82) u104 104),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4154 u84 84),(R (R (R Z7522 u28 28) u31 31) u82 82),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1193,(R Z4974 u93 93),Z1193,Z1193⟩,⟨Z2194,(R Z5609 u109 109),Z2194,Z2194⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z6737,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z387,Z4534,(R (R Z7735 u28 28) u31 31),Z387⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R (R Z5107 u84 84) u93 93) u109 109),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u63 Z2413 63),Z5759,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3495,(R Z6848 u31 31),Z3495,Z3495⟩⟩,⟨⟨Z676,(R (R (R Z4770 u12 12) u76 76) u93 93),Z676,Z676⟩,⟨Z1762,(R Z5251 u48 48),Z1762,Z1762⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6080,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3710,(R Z7027 u104 104),Z3710,Z3710⟩⟩,⟨⟨Z969,(R (R (R Z4861 u12 12) u48 48) u76 76),Z969,Z969⟩,⟨Z1968,Z5477,Z1968,Z1968⟩,⟨(R u57 Z2937 57),Z6428,(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨(R (R Z3895 u12 12) u76 76),(R Z7278 u104 104),(R (R Z3895 u12 12) u76 76),(R (R Z3895 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3974 u12 12) u76 76),(R Z7295 u80 80),(R u1 Z5 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z4868 u12 12) u76 76) u109 109),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1974 u104 104),(R Z5488 u48 48),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2947 57),(R Z6456 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4176 u84 84),(R (R Z7539 u82 82) u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1206 u56 56),Z4981,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2206,(R (R Z5625 u48 48) u109 109),Z2206,Z2206⟩,⟨(R u126 Z3303 126),(R Z6743 u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4554,(R (R Z7743 u28 28) u104 104),(R u1 Z405 1)⟩,⟨(R u62 Z1516 62),(R (R Z5120 u48 48) u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2434,(R Z5768 u48 48),Z2434,Z2434⟩,⟨Z3505,(R Z6856 u99 99),Z3505,Z3505⟩⟩,⟨⟨Z696,(R (R Z4775 u12 12) u76 76),Z696,Z696⟩,⟨Z1770,(R Z5260 u109 109),Z1770,Z1770⟩,⟨Z2723,(R Z6112 u80 80),Z2723,Z2723⟩,⟨Z3727,Z7055,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4010 u12 12) u76 76),(R Z7359 u28 28),(R u65 Z28 65)⟩,⟨Z1072,(R (R Z4892 u12 12) u76 76),Z1072,Z1072⟩,⟨(R u71 Z2023 71),(R (R Z5525 u48 48) u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,(R Z6548 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z292,(R Z4340 u109 109),(R Z7581 u99 99),Z292⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5005 u48 48),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2250,Z5658,Z2250,Z2250⟩,⟨Z3341,(R Z6772 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4632 u109 109),(R Z7795 u31 31),(R (R Z464 u12 12) u26 26)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5155 u84 84),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u57 Z2509 57),(R (R Z5819 u48 48) u109 109),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3547,(R Z6887 u82 82),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4808 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1831,(R Z5286 u109 109),Z1831,Z1831⟩,⟨Z2769,Z6224,Z2769,Z2769⟩,⟨Z3780,(R Z7097 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4044 u12 12) u76 76),(R (R Z7439 u80 80) u104 104),(R u1 Z45 1)⟩,⟨Z1105,Z4922,Z1105,Z1105⟩,⟨(R u121 Z2125 121),(R (R Z5552 u48 48) u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3069 u127 127),(R (R Z6636 u99 99) u104 104),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z321 71),Z4423,Z7608,(R u71 Z321 71)⟩,⟨(R Z1365 u28 28),(R Z5031 u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2293 u76 76),Z5700,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3390,(R (R Z6801 u82 82) u104 104),Z3390,Z3390⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4737 u12 12) u76 76) u93 93),(R Z7843 u104 104),(R Z540 u76 76)⟩,⟨(R Z1706 u99 99),Z5212,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2581 u52 52),Z5964,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3615,Z6926,Z3615,Z3615⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4828 u12 12) u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1895,(R Z5422 u93 93),Z1895,Z1895⟩,⟨(R u126 Z2815 126),(R (R Z6296 u80 80) u82 82),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3833,(R Z7157 u99 99),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z160,(R Z4096 u48 48),(R (R Z7494 u82 82) u99 99),Z160⟩,⟨(R u71 Z1161 71),Z4956,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2171,Z5587,Z2171,Z2171⟩,⟨(R u62 Z3193 62),Z6719,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4514,(R Z7693 u28 28),(R u7 Z338 7)⟩,⟨Z1393,(R (R Z5065 u84 84) u109 109),Z1393,Z1393⟩,⟨(R u62 Z2367 62),(R Z5730 u109 109),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3456,Z6828,Z3456,Z3456⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R (R Z4756 u12 12) u76 76) u84 84),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1751,Z5235,Z1751,Z1751⟩,⟨(R u116 Z2644 116),Z6032,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3665,(R Z6983 u31 31),Z3665,Z3665⟩⟩,⟨⟨Z926,(R (R Z4847 u12 12) u76 76),Z926,Z926⟩,⟨Z1933,Z5450,Z1933,Z1933⟩,⟨(R Z2877 u127 127),(R (R Z6368 u31 31) u82 82),(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨Z3875,(R Z7243 u104 104),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3979 u12 12) u76 76) u84 84),(R Z7303 u80 80),(R u1 Z15 1)⟩,⟨Z1027,(R (R Z4874 u12 12) u76 76),Z1027,Z1027⟩,⟨(R u7 Z1981 7),Z5495,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),Z6472,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z263,Z4206,(R (R Z7548 u82 82) u99 99),Z263⟩,⟨(R u120 Z1217 120),Z4986,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2216,(R Z5630 u109 109),Z2216,Z2216⟩,⟨Z3317,(R Z6749 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z422 65),Z4566,(R (R Z7750 u28 28) u99 99),(R u65 Z422 65)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5132 u84 84),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2451 u109 109) u127 127),Z5774,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3517,Z6860,Z3517,Z3517⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4779 u12 12) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1788,Z5264,Z1788,Z1788⟩,⟨Z2738,Z6172,Z2738,Z2738⟩,⟨Z3737,(R Z7061 u99 99),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4018 u12 12) u76 76) u109 109),(R Z7370 u99 99),(R u65 Z33 65)⟩,⟨Z1076,(R Z4906 u84 84),Z1076,Z1076⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z5530 u93 93),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u57 Z3022 57),(R Z6568 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z296,Z4347,(R (R Z7590 u28 28) u99 99),Z296⟩,⟨(R u121 Z1277 121),Z5010,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2269,(R Z5665 u48 48),Z2269,Z2269⟩,⟨Z3355,(R (R Z6783 u28 28) u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u90 Z483 90),(R Z4649 u48 48),(R Z7802 u99 99),(R u90 Z483 90)⟩,⟨(R u1 Z1663 1),(R (R Z5167 u84 84) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2538 121),(R Z5826 u109 109),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3572,(R Z6894 u99 99),Z3572,Z3572⟩⟩,⟨⟨Z761,(R (R (R Z4814 u12 12) u76 76) u93 93),Z761,Z761⟩,⟨(R u116 Z1858 116),(R Z5293 u48 48),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u62 Z2780 62),Z6244,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3789,(R Z7108 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4056,(R (R Z7458 u31 31) u80 80),(R u65 Z66 65)⟩,⟨(R (R Z1124 u82 82) u94 94),Z4926,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z2141,(R (R Z5560 u93 93) u109 109),Z2141,Z2141⟩,⟨(R (R Z3094 u28 28) u64 64),Z6664,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4447,(R Z7617 u99 99),(R u71 Z326 71)⟩,⟨Z1372,(R Z5037 u48 48),Z1372,Z1372⟩,⟨Z2308,Z5711,Z2308,Z2308⟩,⟨Z3418,Z6807,Z3418,Z3418⟩⟩,⟨⟨Z599,(R (R Z4741 u12 12) u76 76),Z599,Z599⟩,⟨Z1726,Z5218,Z1726,Z1726⟩,⟨(R Z2586 u52 52),Z5980,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3632,(R Z6934 u80 80),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4832 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1903,Z5431,Z1903,Z1903⟩,⟨(R u63 Z2836 63),(R (R Z6312 u28 28) u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3854,(R Z7164 u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4116,(R Z7506 u82 82),(R Z166 u12 12)⟩,⟨(R u71 Z1169 71),(R Z4966 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2180,Z5594,Z2180,Z2180⟩,⟨(R u126 Z3198 126),(R Z6726 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4524 u109 109),(R (R Z7713 u99 99) u104 104),(R u7 Z342 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5091 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2388 126),(R Z5736 u48 48),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3471,(R Z6834 u104 104),Z3471,Z3471⟩⟩,⟨⟨Z653,(R (R (R (R Z4760 u12 12) u76 76) u84 84) u109 109),Z653,Z653⟩,⟨Z1755,(R Z5239 u109 109),Z1755,Z1755⟩,⟨Z2657,(R Z6048 u82 82),Z2657,Z2657⟩,⟨Z3689,(R (R Z6992 u28 28) u31 31),Z3689,Z3689⟩⟩,⟨⟨Z942,(R (R (R Z4852 u12 12) u48 48) u76 76),Z942,Z942⟩,⟨Z1949,(R Z5457 u48 48),Z1949,Z1949⟩,⟨(R u120 Z2913 120),(R Z6392 u82 82),(R u120 Z2913 120),(R u120 Z2913 120)⟩,⟨Z3879,(R Z7261 u31 31),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z3996 u12 12) u76 76) u93 93),(R Z7322 u28 28),(R u65 Z19 65)⟩,⟨Z1041,(R (R (R Z4879 u12 12) u76 76) u109 109),Z1041,Z1041⟩,⟨(R u7 Z1990 7),(R Z5511 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2960 121),(R Z6500 u31 31),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z269,(R Z4225 u48 48),(R (R Z7558 u82 82) u104 104),Z269⟩,⟨(R u120 Z1228 120),(R Z4994 u109 109),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2237 u99 99),(R Z5636 u48 48),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3322,(R Z6754 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z430 65),(R Z4594 u48 48),(R (R Z7771 u31 31) u104 104),(R u65 Z430 65)⟩,⟨Z1606,(R (R Z5141 u48 48) u84 84),Z1606,Z1606⟩,⟨Z2486,(R Z5792 u109 109),Z2486,Z2486⟩,⟨Z3524,(R Z6865 u99 99),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4800 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1818,Z5271,Z1818,Z1818⟩,⟨(R Z2744 u61 61),Z6188,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3742,(R Z7069 u80 80),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4024 u12 12) u48 48) u76 76),Z7392,(R u1 Z37 1)⟩,⟨Z1086,(R Z4910 u84 84),Z1086,Z1086⟩,⟨(R u57 Z2089 57),(R Z5536 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),(R (R Z6584 u31 31) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4391 u93 93) u109 109),(R Z7594 u28 28),(R u7 Z309 7)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z5016,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2274,Z5674,Z2274,Z2274⟩,⟨Z3373,(R Z6789 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R Z488 u76 76),(R Z4666 u48 48),Z7812,(R Z488 u76 76)⟩,⟨(R u1 Z1675 1),(R (R Z5176 u48 48) u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2547 121),(R Z5845 u48 48),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3579,(R Z6912 u104 104),Z3579,Z3579⟩⟩,⟨⟨(R Z782 u48 48),(R (R (R (R Z4818 u12 12) u76 76) u93 93) u109 109),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R (R Z1866 u99 99) u104 104),Z5299,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u62 Z2792 62),(R Z6256 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3805,(R (R Z7130 u28 28) u99 99),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4080,(R (R Z7470 u80 80) u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1129,Z4931,Z1129,Z1129⟩,⟨Z2157,(R (R Z5566 u48 48) u93 93),Z2157,Z2157⟩,⟨(R u116 Z3115 116),Z6700,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4471,(R Z7634 u31 31),(R u71 Z330 71)⟩,⟨Z1376,Z5045,Z1376,Z1376⟩,⟨(R Z2319 u61 61),(R Z5717 u109 109),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3427,Z6812,Z3427,Z3427⟩⟩,⟨⟨Z609,(R (R Z4745 u12 12) u76 76),Z609,Z609⟩,⟨Z1739,(R Z5225 u93 93),Z1739,Z1739⟩,⟨(R (R Z2611 u82 82) u122 122),(R Z5996 u31 31),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3644,(R Z6942 u80 80),Z3644,Z3644⟩⟩,⟨⟨Z877,(R (R Z4838 u12 12) u76 76),Z877,Z877⟩,⟨(R Z1921 u109 109),(R Z5435 u109 109),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u63 Z2840 63),(R (R Z6332 u80 80) u104 104),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3861,(R Z7183 u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4124 u84 84),(R (R Z7513 u31 31) u82 82),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1175 71),(R (R Z4971 u93 93) u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2187 u122 122),Z5602,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6733 u80 80),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4530,Z7729,(R u71 Z363 71)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z5103 u84 84) u93 93),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u126 Z2394 126),Z5748,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3489,(R (R Z6841 u28 28) u99 99),Z3489,Z3489⟩⟩,⟨⟨Z663,(R (R (R Z4764 u12 12) u76 76) u84 84),Z663,Z663⟩,⟨Z1759,Z5243,Z1759,Z1759⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6060,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3706,Z7012,Z3706,Z3706⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4857 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1957,(R Z5474 u48 48),Z1957,Z1957⟩,⟨(R u57 Z2933 57),(R Z6412 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3883,(R Z7274 u99 99),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4003 u12 12) u76 76),(R Z7334 u31 31),(R u65 Z23 65)⟩,⟨Z1050,(R (R (R Z4885 u12 12) u48 48) u76 76),Z1050,Z1050⟩,⟨(R u7 Z1996 7),(R Z5515 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6524,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z288,Z4248,(R Z7568 u28 28),Z288⟩,⟨(R u57 Z1250 57),Z5000,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2241 u99 99),Z5653,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3328,Z6760,Z3328,Z3328⟩⟩,⟨⟨Z447,Z4614,(R (R Z7779 u31 31) u99 99),Z447⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5146 u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R Z2504 u80 80) u104 104),Z5805,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3531,(R Z6875 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4804 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1823,(R Z5278 u48 48),Z1823,Z1823⟩,⟨Z2761,Z6204,Z2761,Z2761⟩,⟨Z3763,(R (R Z7077 u80 80) u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4031 u12 12) u76 76),(R (R Z7413 u28 28) u80 80),(R u1 Z41 1)⟩,⟨Z1097,(R Z4915 u84 84),Z1097,Z1097⟩,⟨(R u121 Z2112 121),(R (R Z5544 u48 48) u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3048 121),(R Z6609 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4399 u93 93),(R Z7601 u31 31),(R u7 Z317 7)⟩,⟨Z1361,Z5023,Z1361,Z1361⟩,⟨Z2285,(R Z5687 u48 48),Z2285,Z2285⟩,⟨Z3384,(R Z6795 u82 82),Z3384,Z3384⟩⟩,⟨⟨(R Z518 u12 12),Z4694,(R Z7827 u99 99),(R Z518 u12 12)⟩,⟨(R u65 Z1694 65),(R Z5208 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2556,Z5950,Z2556,Z2556⟩,⟨Z3595,Z6921,Z3595,Z3595⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4822 u12 12) u76 76) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1877,(R Z5418 u93 93),Z1877,Z1877⟩,⟨(R u126 Z2807 126),Z6272,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3823,(R Z7147 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4091 u109 109),(R (R Z7480 u80 80) u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1141 7),(R Z4952 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2162,(R Z5572 u93 93),Z2162,Z2162⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6715,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z334,(R Z4486 u48 48),(R Z7654 u31 31),Z334⟩,⟨Z1389,(R (R Z5059 u84 84) u93 93),Z1389,Z1389⟩,⟨(R u62 Z2354 62),(R (R Z5725 u48 48) u109 109),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3443,Z6817,Z3443,Z3443⟩⟩,⟨⟨Z620,(R (R (R Z4751 u12 12) u76 76) u84 84),Z620,Z620⟩,⟨Z1744,(R Z5229 u93 93),Z1744,Z1744⟩,⟨(R Z2635 u52 52),(R Z6012 u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3651,(R Z6961 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z917,(R (R (R Z4842 u12 12) u48 48) u76 76),Z917,Z917⟩,⟨Z1925,Z5444,Z1925,Z1925⟩,⟨(R u120 Z2852 120),(R Z6356 u82 82),(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3866,(R Z7217 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4160 u84 84) u109 109),(R (R (R Z7526 u28 28) u82 82) u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1194,(R Z4975 u93 93),Z1194,Z1194⟩,⟨Z2196,(R Z5610 u48 48),Z2196,Z2196⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z6738 u28 28),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4539,(R (R (R Z7736 u28 28) u31 31) u104 104),(R u1 Z389 1)⟩,⟨(R u62 Z1504 62),(R (R (R Z5108 u48 48) u84 84) u93 93),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u63 Z2415 63),(R (R Z5761 u48 48) u109 109),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3498,(R (R Z6849 u31 31) u99 99),Z3498,Z3498⟩⟩,⟨⟨Z677,(R (R Z4771 u12 12) u76 76),Z677,Z677⟩,⟨Z1763,Z5254,Z1763,Z1763⟩,⟨(R u116 Z2706 116),(R Z6084 u104 104),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3713,Z7031,Z3713,Z3713⟩⟩,⟨⟨Z971,(R (R Z4862 u12 12) u76 76),Z971,Z971⟩,⟨Z1969,Z5479,Z1969,Z1969⟩,⟨(R u57 Z2939 57),(R Z6432 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3898,(R Z7283 u104 104),Z3898,Z3898⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3976 u12 12) u76 76),(R (R Z7297 u28 28) u80 80),(R u1 Z6 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R (R Z4869 u12 12) u48 48) u76 76),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1975,(R Z5489 u48 48),Z1975,Z1975⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6460 u31 31),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4197 u93 93),(R (R Z7541 u82 82) u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1207 u56 56),(R Z4983 u109 109),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2207,(R Z5626 u109 109),Z2207,Z2207⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6744,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4559 u109 109),(R Z7744 u28 28),(R u65 Z415 65)⟩,⟨(R u62 Z1520 62),(R Z5121 u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5769 u48 48),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3506,Z6857,Z3506,Z3506⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R Z4776 u12 12) u76 76) u109 109),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1771,(R Z5261 u48 48),Z1771,Z1771⟩,⟨Z2729,Z6120,Z2729,Z2729⟩,⟨Z3729,Z7056,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4011 u12 12) u76 76),(R (R Z7365 u31 31) u104 104),(R u65 Z29 65)⟩,⟨(R Z1073 u93 93),(R (R Z4896 u12 12) u76 76),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z2052 u48 48),(R Z5526 u93 93),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z6552 u28 28) u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z293,(R Z4341 u48 48),Z7584,Z293⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5006,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2256,Z5659,Z2256,Z2256⟩,⟨Z3351,(R (R Z6779 u80 80) u82 82),Z3351,Z3351⟩⟩,⟨⟨(R Z465 u26 26),(R Z4635 u109 109),(R (R Z7798 u99 99) u104 104),(R Z465 u26 26)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5163 u84 84),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u57 Z2512 57),(R (R Z5821 u48 48) u109 109),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3548,Z6888,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4809 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1833,(R Z5287 u109 109),Z1833,Z1833⟩,⟨Z2770,Z6232,Z2770,Z2770⟩,⟨Z3782,(R Z7100 u99 99),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4051 u84 84),(R (R (R Z7446 u28 28) u80 80) u99 99),(R u65 Z62 65)⟩,⟨Z1112,(R Z4923 u93 93),Z1112,Z1112⟩,⟨(R Z2131 u109 109),(R Z5553 u93 93),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3071,(R Z6644 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z322 71),Z4431,(R (R Z7613 u99 99) u104 104),(R u71 Z322 71)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5032 u109 109),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R Z2294 u76 76),Z5703,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3412,(R Z6802 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4738 u12 12) u76 76),Z7850,(R Z541 u76 76)⟩,⟨Z1712,(R Z5214 u109 109),Z1712,Z1712⟩,⟨(R Z2582 u52 52),Z5968,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3616,Z6928,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4829 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,(R (R Z5423 u93 93) u109 109),Z1897,Z1897⟩,⟨(R u126 Z2816 126),(R Z6300 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3835,(R Z7158 u104 104),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4099,(R Z7497 u82 82),(R Z162 u12 12)⟩,⟨(R u71 Z1163 71),(R Z4958 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2173,Z5588,Z2173,Z2173⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6720,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4516,(R Z7701 u31 31),(R u7 Z339 7)⟩,⟨(R u90 Z1421 90),(R Z5067 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 Z2368 62),(R Z5732 u48 48),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3458,(R Z6829 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R (R Z4757 u12 12) u76 76) u84 84),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1752,Z5236,Z1752,Z1752⟩,⟨(R u116 Z2646 116),Z6036,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3668,Z6984,Z3668,Z3668⟩⟩,⟨⟨Z938,(R (R Z4849 u12 12) u76 76),Z938,Z938⟩,⟨Z1934,Z5452,Z1934,Z1934⟩,⟨(R u120 (R u116 Z2905 116) 120),(R (R Z6376 u82 82) u99 99),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨Z3876,(R (R Z7250 u28 28) u99 99),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3980 u12 12) u76 76) u84 84),(R Z7308 u82 82),(R u1 Z16 1)⟩,⟨Z1028,(R (R (R (R Z4876 u12 12) u48 48) u76 76) u109 109),Z1028,Z1028⟩,⟨(R u7 Z1984 7),Z5497,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),(R Z6476 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z266,Z4207,(R (R Z7549 u82 82) u99 99),Z266⟩,⟨Z1222,Z4989,Z1222,Z1222⟩,⟨Z2221,(R Z5632 u48 48),Z2221,Z2221⟩,⟨Z3318,(R Z6750 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z424 65),Z4575,(R (R Z7754 u28 28) u104 104),(R u65 Z424 65)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5136 u84 84),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2452 u127 127),Z5781,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3519,Z6862,Z3519,Z3519⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z4780 u12 12) u76 76),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1789,Z5266,Z1789,Z1789⟩,⟨(R Z2740 u61 61),(R Z6176 u80 80),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3738,(R Z7063 u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4020 u12 12) u76 76) u109 109),(R Z7377 u99 99),(R u65 Z34 65)⟩,⟨Z1077,(R (R Z4907 u84 84) u93 93),Z1077,Z1077⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z5532 u93 93),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6572 u31 31),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z297,Z4348,(R Z7591 u28 28),Z297⟩,⟨(R u90 Z1317 90),(R Z5013 u109 109),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2270,Z5666,Z2270,Z2270⟩,⟨Z3357,(R Z6785 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z484,(R Z4652 u48 48),(R Z7808 u104 104),Z484⟩,⟨(R u1 Z1668 1),(R (R Z5168 u84 84) u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2541 121),(R Z5828 u109 109),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3574,(R Z6896 u104 104),Z3574,Z3574⟩⟩,⟨⟨Z772,(R (R (R Z4815 u12 12) u76 76) u93 93),Z772,Z772⟩,⟨Z1859,(R Z5294 u48 48),Z1859,Z1859⟩,⟨(R u62 Z2781 62),Z6245,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3792,(R Z7121 u99 99),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4064,(R (R Z7461 u80 80) u99 99),(R u65 Z68 65)⟩,⟨(R Z1126 u94 94),Z4927,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2145,(R (R Z5561 u93 93) u109 109),Z2145,Z2145⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6672,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4450,(R Z7623 u104 104),(R u71 Z327 71)⟩,⟨Z1373,(R Z5038 u48 48),Z1373,Z1373⟩,⟨Z2310,Z5712,Z2310,Z2310⟩,⟨Z3422,(R Z6808 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z603,(R (R Z4742 u12 12) u76 76),Z603,Z603⟩,⟨Z1729,(R Z5222 u93 93),Z1729,Z1729⟩,⟨(R u116 Z2587 116),Z5984,(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3633,(R (R Z6937 u31 31) u80 80),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4833 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1918 u109 109),Z5432,(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨Z2837,(R (R Z6316 u31 31) u80 80),Z2837,Z2837⟩,⟨Z3858,(R Z7166 u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4121 u84 84),(R Z7508 u82 82),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1171 71),(R Z4967 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2183 u122 122),Z5596,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u126 Z3201 126),Z6727,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4525 u48 48),(R Z7714 u99 99),(R u7 Z343 7)⟩,⟨Z1455,(R Z5092 u84 84),Z1455,Z1455⟩,⟨(R u126 Z2390 126),Z5738,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3472,Z6835,Z3472,Z3472⟩⟩,⟨⟨Z654,(R (R (R (R Z4761 u12 12) u48 48) u76 76) u84 84),Z654,Z654⟩,⟨Z1756,(R Z5240 u48 48),Z1756,Z1756⟩,⟨(R Z2665 u99 99),Z6052,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3690,(R (R Z6994 u28 28) u99 99),Z3690,Z3690⟩⟩,⟨⟨Z943,(R (R Z4853 u12 12) u76 76),Z943,Z943⟩,⟨Z1950,Z5458,Z1950,Z1950⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6400 u82 82),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨Z3880,(R Z7265 u99 99),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3999 u12 12) u76 76),(R Z7325 u99 99),(R u65 Z20 65)⟩,⟨Z1046,(R (R (R Z4881 u12 12) u76 76) u109 109),Z1046,Z1046⟩,⟨(R u7 Z1992 7),(R Z5512 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),(R Z6508 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z270,(R Z4226 u48 48),(R (R Z7560 u82 82) u104 104),Z270⟩,⟨(R Z1229 u84 84),(R Z4995 u48 48),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2238,Z5638,Z2238,Z2238⟩,⟨Z3323,Z6756,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z431 65),(R Z4595 u48 48),(R Z7772 u31 31),(R u65 Z431 65)⟩,⟨Z1620,(R Z5142 u84 84),Z1620,Z1620⟩,⟨(R Z2501 u104 104),(R Z5794 u109 109),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3525,(R Z6866 u99 99),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4801 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1819,Z5273,Z1819,Z1819⟩,⟨(R Z2745 u61 61),Z6192,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3754,(R Z7070 u80 80),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4026 u12 12) u76 76),(R (R Z7399 u80 80) u82 82),(R u1 Z38 1)⟩,⟨Z1088,(R Z4911 u84 84),Z1088,Z1088⟩,⟨(R u57 Z2093 57),(R Z5537 u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3033 57),(R Z6589 u31 31),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4393 u48 48) u93 93),(R Z7596 u28 28),(R u7 Z314 7)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z5017,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2279,(R (R Z5680 u48 48) u109 109),Z2279,Z2279⟩,⟨Z3375,(R Z6790 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z493,(R Z4668 u48 48),(R Z7822 u99 99),Z493⟩,⟨(R u1 Z1677 1),(R Z5178 u84 84),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2548 121),(R Z5848 u48 48),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3589,(R Z6918 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R (R (R Z4819 u12 12) u48 48) u76 76) u93 93),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1871,Z5301,Z1871,Z1871⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z6260 u31 31),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,⟨Z3806,(R (R Z7132 u28 28) u104 104),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4083,(R (R Z7471 u80 80) u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1132 7),Z4932,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2159,(R (R Z5567 u48 48) u93 93),Z2159,Z2159⟩,⟨Z3116,Z6708,Z3116,Z3116⟩⟩,⟨⟨(R u71 Z331 71),Z4474,Z7639,(R u71 Z331 71)⟩,⟨Z1377,Z5047,Z1377,Z1377⟩,⟨(R Z2320 u61 61),(R Z5718 u48 48),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3428,(R Z6813 u104 104),Z3428,Z3428⟩⟩,⟨⟨Z612,(R (R Z4746 u12 12) u76 76),Z612,Z612⟩,⟨Z1740,(R Z5226 u93 93),Z1740,Z1740⟩,⟨Z2613,Z6000,Z2613,Z2613⟩,⟨Z3645,(R Z6947 u82 82),Z3645,Z3645⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z4839 u12 12) u76 76),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1922 u109 109),(R Z5436 u48 48),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u63 Z2842 63),(R Z6340 u80 80),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3862,(R (R Z7197 u80 80) u104 104),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4136 u84 84) u93 93),(R (R Z7515 u82 82) u99 99),(R (R Z193 u76 76) u84 84)⟩,⟨Z1182,(R (R Z4972 u48 48) u93 93),Z1182,Z1182⟩,⟨(R Z2188 u122 122),Z5603,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u63 Z3228 63),(R Z6734 u82 82),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u71 Z366 71),Z4531,(R (R Z7733 u28 28) u31 31),(R u71 Z366 71)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z5104 u84 84) u93 93),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R Z2396 u109 109),(R Z5754 u48 48),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3491,(R (R Z6843 u28 28) u104 104),Z3491,Z3491⟩⟩,⟨⟨Z664,(R (R (R Z4766 u12 12) u76 76) u84 84),Z664,Z664⟩,⟨Z1760,Z5245,Z1760,Z1760⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6068 u31 31),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3707,(R (R Z7017 u99 99) u104 104),Z3707,Z3707⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z4859 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1959,Z5475,Z1959,Z1959⟩,⟨(R u57 Z2935 57),(R Z6416 u31 31),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3884,(R Z7275 u99 99),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4004 u12 12) u76 76),(R Z7346 u99 99),(R u65 Z25 65)⟩,⟨Z1056,(R (R (R Z4887 u12 12) u48 48) u76 76),Z1056,Z1056⟩,⟨(R u7 Z1997 7),(R Z5521 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6532,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z289,(R Z4316 u93 93),(R Z7569 u31 31),Z289⟩,⟨(R u57 Z1251 57),Z5002,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2242,Z5654,Z2242,Z2242⟩,⟨Z3333,(R Z6764 u80 80),Z3333,Z3333⟩⟩,⟨⟨Z458,(R (R Z4624 u48 48) u109 109),(R (R Z7787 u31 31) u104 104),Z458⟩,⟨Z1637,(R (R Z5149 u84 84) u109 109),Z1637,Z1637⟩,⟨(R (R Z2505 u80 80) u104 104),Z5812,(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3534,(R Z6877 u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4805 u12 12) u76 76) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1825,Z5279,Z1825,Z1825⟩,⟨Z2764,(R Z6208 u99 99),Z2764,Z2764⟩,⟨Z3775,(R Z7078 u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4041 u12 12) u76 76),(R (R Z7416 u80 80) u99 99),(R u1 Z42 1)⟩,⟨Z1098,(R Z4916 u84 84),Z1098,Z1098⟩,⟨(R u121 Z2117 121),(R Z5545 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3058 121),(R Z6612 u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4400 u93 93),(R Z7602 u31 31),(R u71 Z318 71)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5027,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R Z2290 u76 76),(R Z5689 u48 48),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3385,(R (R Z6796 u28 28) u82 82),Z3385,Z3385⟩⟩,⟨⟨Z519,(R (R (R Z4733 u12 12) u76 76) u84 84),(R Z7829 u99 99),Z519⟩,⟨(R u65 Z1695 65),Z5209,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,Z5956,Z2560,Z2560⟩,⟨Z3596,(R Z6922 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4824 u12 12) u76 76) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1879,(R Z5419 u93 93),Z1879,Z1879⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6276 u104 104),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3824,(R Z7152 u99 99),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4092 u109 109),(R Z7483 u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1145 7),Z4953,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2164,(R Z5573 u93 93),Z2164,Z2164⟩,⟨(R u62 Z3188 62),(R Z6716 u80 80),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4490,(R Z7656 u31 31),(R u7 Z335 7)⟩,⟨Z1390,(R Z5061 u84 84),Z1390,Z1390⟩,⟨(R u62 Z2356 62),(R Z5726 u109 109),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3446,Z6818,Z3446,Z3446⟩⟩,⟨⟨Z621,(R (R (R Z4753 u12 12) u76 76) u84 84),Z621,Z621⟩,⟨Z1746,(R Z5230 u93 93),Z1746,Z1746⟩,⟨(R Z2637 u52 52),Z6016,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3656,(R Z6972 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z919,(R (R Z4843 u12 12) u76 76),Z919,Z919⟩,⟨Z1926,(R Z5446 u109 109),Z1926,Z1926⟩,⟨(R u120 Z2854 120),(R Z6357 u82 82),(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨Z3868,(R Z7220 u99 99),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4162 u48 48) u84 84),(R (R Z7527 u28 28) u82 82),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1199,(R Z4977 u93 93),Z1199,Z1199⟩,⟨Z2198,Z5613,Z2198,Z2198⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z6740,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4540,(R (R Z7737 u28 28) u31 31),(R u1 Z392 1)⟩,⟨(R u62 Z1509 62),(R (R Z5111 u84 84) u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u63 Z2417 63),(R Z5762 u109 109),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3500,(R (R Z6851 u31 31) u104 104),Z3500,Z3500⟩⟩,⟨⟨Z683,(R (R Z4772 u12 12) u76 76),Z683,Z683⟩,⟨Z1764,Z5256,Z1764,Z1764⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6092,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3716,(R Z7046 u99 99),Z3716,Z3716⟩⟩,⟨⟨Z973,(R (R Z4863 u12 12) u76 76),Z973,Z973⟩,⟨(R Z1971 u104 104),(R (R Z5481 u48 48) u109 109),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2941 57),Z6440,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3914,(R Z7284 u104 104),Z3914,Z3914⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z3977 u12 12) u76 76) u84 84),(R (R Z7298 u31 31) u80 80),(R u1 Z7 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4870 u12 12) u76 76),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1976 u104 104),(R Z5492 u48 48),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2954 121),Z6464,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4199 u93 93),(R Z7542 u82 82),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1208 u56 56),(R Z4984 u48 48),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2209,(R Z5627 u109 109),Z2209,Z2209⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6745,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4560 u109 109),(R (R Z7748 u28 28) u99 99),(R u65 Z418 65)⟩,⟨(R Z1600 u93 93),(R Z5127 u84 84),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2449 u109 109),(R Z5770 u48 48),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3510,(R Z6858 u104 104),Z3510,Z3510⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R (R Z4777 u12 12) u48 48) u76 76),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1773,Z5262,Z1773,Z1773⟩,⟨Z2731,Z6124,Z2731,Z2731⟩,⟨Z3733,(R Z7058 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4014 u12 12) u76 76),(R Z7366 u31 31),(R u65 Z31 65)⟩,⟨(R Z1074 u93 93),(R (R Z4899 u12 12) u76 76),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R Z2053 u56 56),(R Z5527 u93 93),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3020 57),(R Z6556 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z294,(R Z4343 u48 48),(R (R Z7588 u28 28) u31 31),Z294⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5007,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R (R Z2264 u12 12) u48 48),Z5661,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3352,(R Z6780 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u90 Z472 90),(R Z4636 u109 109),(R Z7799 u99 99),(R u90 Z472 90)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R (R Z5165 u48 48) u84 84) u109 109),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u57 Z2518 57),(R Z5823 u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,Z6889,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4811 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1836,(R Z5288 u109 109),Z1836,Z1836⟩,⟨Z2772,(R Z6236 u80 80),Z2772,Z2772⟩,⟨Z3783,(R Z7102 u104 104),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4052 u84 84),(R (R (R Z7454 u31 31) u80 80) u99 99),(R u65 Z63 65)⟩,⟨Z1118,Z4924,Z1118,Z1118⟩,⟨Z2136,(R Z5555 u93 93),Z2136,Z2136⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6652 u99 99),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4435,(R Z7614 u99 99),(R u71 Z324 71)⟩,⟨Z1369,(R Z5034 u109 109),Z1369,Z1369⟩,⟨Z2299,(R Z5709 u109 109),Z2299,Z2299⟩,⟨Z3413,(R Z6805 u82 82),Z3413,Z3413⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4739 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1723,(R Z5215 u48 48),Z1723,Z1723⟩,⟨(R Z2584 u52 52),(R Z5972 u80 80),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3619,(R (R Z6932 u80 80) u82 82),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4830 u12 12) u76 76) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1898,(R (R Z5424 u48 48) u93 93),Z1898,Z1898⟩,⟨(R u126 Z2818 126),(R Z6304 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3837,Z7159,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4100,(R Z7501 u82 82),(R Z163 u12 12)⟩,⟨(R u71 Z1165 71),(R Z4959 u48 48),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2175,(R Z5590 u109 109),Z2175,Z2175⟩,⟨(R u126 Z3195 126),Z6723,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4518,(R Z7707 u104 104),(R u7 Z340 7)⟩,⟨(R u90 Z1424 90),(R Z5069 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2370 u48 48),(R Z5733 u48 48),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3469,Z6831,Z3469,Z3469⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R (R Z4758 u12 12) u76 76) u84 84),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1753,Z5237,Z1753,Z1753⟩,⟨(R u116 Z2648 116),Z6040,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3675,(R Z6985 u99 99),Z3675,Z3675⟩⟩,⟨⟨Z940,(R (R Z4850 u12 12) u76 76),Z940,Z940⟩,⟨Z1937,Z5454,Z1937,Z1937⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z6380 u82 82),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,⟨Z3877,(R (R Z7252 u28 28) u104 104),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3983 u12 12) u76 76),(R Z7309 u82 82),(R u1 Z17 1)⟩,⟨Z1032,(R (R (R Z4877 u12 12) u76 76) u109 109),Z1032,Z1032⟩,⟨(R u7 Z1986 7),(R Z5509 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2958 121),Z6484,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z267,(R Z4221 u109 109),(R (R Z7551 u82 82) u99 99),Z267⟩,⟨(R u120 Z1223 120),Z4991,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2222,(R Z5633 u48 48),Z2222,Z2222⟩,⟨Z3319,Z6751,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z427 65),Z4576,(R (R Z7759 u28 28) u104 104),(R u65 Z427 65)⟩,⟨(R Z1604 u127 127),(R Z5138 u84 84),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2453 u109 109) u127 127),Z5784,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3521,(R Z6863 u99 99),Z3521,Z3521⟩⟩,⟨⟨Z705,(R (R Z4782 u12 12) u76 76),Z705,Z705⟩,⟨Z1790,(R Z5269 u109 109),Z1790,Z1790⟩,⟨(R Z2741 u61 61),(R Z6180 u82 82),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3739,Z7064,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4022 u12 12) u48 48) u76 76),(R (R Z7378 u99 99) u104 104),Z35⟩,⟨Z1079,(R Z4908 u84 84),Z1079,Z1079⟩,⟨Z2083,(R (R Z5534 u93 93) u109 109),Z2083,Z2083⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z6576 u31 31) u99 99),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z298,Z4350,(R (R Z7592 u28 28) u104 104),Z298⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R Z5014 u48 48),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2271,Z5667,Z2271,Z2271⟩,⟨Z3359,(R (R Z6786 u80 80) u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u90 Z485 90),(R Z4653 u48 48),(R Z7809 u104 104),(R u90 Z485 90)⟩,⟨(R u1 Z1672 1),(R (R Z5170 u84 84) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),(R Z5838 u48 48),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3575,Z6897,Z3575,Z3575⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4816 u12 12) u76 76) u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u116 Z1860 116),(R Z5296 u48 48),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u62 Z2789 62),Z6248,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3801,(R Z7123 u104 104),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4067 u93 93),(R (R Z7463 u80 80) u104 104),(R u65 Z70 65)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z4929 u109 109),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2147,(R (R Z5562 u93 93) u109 109),Z2147,Z2147⟩,⟨(R u116 Z3106 116),(R Z6680 u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4455,(R Z7624 u104 104),(R u71 Z328 71)⟩,⟨Z1374,(R Z5040 u48 48),Z1374,Z1374⟩,⟨(R Z2316 u61 61),Z5713,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3424,Z6810,Z3424,Z3424⟩⟩,⟨⟨Z605,(R (R (R Z4743 u12 12) u76 76) u109 109),Z605,Z605⟩,⟨Z1734,(R Z5223 u93 93),Z1734,Z1734⟩,⟨(R u116 Z2589 116),Z5988,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3635,(R (R Z6939 u80 80) u99 99),Z3635,Z3635⟩⟩,⟨⟨(R Z859 u82 82),(R (R Z4834 u12 12) u76 76),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R Z1919 u109 109),Z5433,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2838,(R (R Z6324 u80 80) u99 99),Z2838,Z2838⟩,⟨Z3859,Z7167,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4122 u84 84),(R Z7511 u82 82),(R Z190 u84 84)⟩,⟨(R u71 Z1172 71),(R Z4968 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2185 u122 122),(R Z5600 u109 109),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u126 Z3202 126),Z6731,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4527 u48 48),(R Z7723 u104 104),(R u7 Z344 7)⟩,⟨Z1464,(R (R Z5094 u84 84) u109 109),Z1464,Z1464⟩,⟨(R u126 Z2391 126),Z5739,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3473,(R (R Z6839 u28 28) u31 31),Z3473,Z3473⟩⟩,⟨⟨Z656,(R (R (R Z4762 u12 12) u76 76) u84 84),Z656,Z656⟩,⟨Z1757,Z5241,Z1757,Z1757⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6056,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3691,(R (R Z6996 u28 28) u104 104),Z3691,Z3691⟩⟩,⟨⟨Z958,(R (R Z4854 u12 12) u76 76),Z958,Z958⟩,⟨Z1955,Z5467,Z1955,Z1955⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6404,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,⟨Z3881,(R Z7267 u104 104),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4001 u12 12) u76 76),Z7332,(R u65 Z21 65)⟩,⟨Z1047,(R (R (R Z4883 u12 12) u48 48) u76 76),Z1047,Z1047⟩,⟨(R u7 Z1993 7),(R (R Z5513 u93 93) u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),Z6512,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z273,Z4232,(R Z7561 u82 82),Z273⟩,⟨Z1235,Z4996,Z1235,Z1235⟩,⟨(R Z2239 u99 99),Z5639,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3326,(R Z6757 u99 99),Z3326,Z3326⟩⟩,⟨⟨Z436,Z4607,(R (R (R Z7777 u31 31) u99 99) u104 104),Z436⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5143 u84 84),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R (R Z2502 u80 80) u104 104),(R Z5796 u48 48),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3527,(R Z6868 u99 99),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4802 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1820,Z5275,Z1820,Z1820⟩,⟨Z2755,(R Z6196 u28 28),Z2755,Z2755⟩,⟨Z3756,(R (R Z7073 u31 31) u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4027 u12 12) u76 76),(R (R (R Z7404 u80 80) u82 82) u99 99),(R u1 Z39 1)⟩,⟨Z1089,(R (R Z4913 u84 84) u109 109),Z1089,Z1089⟩,⟨(R u57 Z2095 57),(R Z5538 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3034 57),(R Z6592 u31 31),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4395 u48 48) u93 93),(R Z7597 u31 31),(R u7 Z315 7)⟩,⟨Z1341,Z5019,Z1341,Z1341⟩,⟨Z2280,(R Z5681 u109 109),Z2280,Z2280⟩,⟨Z3380,(R Z6793 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R Z514 u12 12),Z4679,(R (R Z7823 u99 99) u104 104),(R Z514 u12 12)⟩,⟨(R u1 Z1678 1),(R Z5185 u84 84),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2550 121),Z5886,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3591,Z6919,Z3591,Z3591⟩⟩,⟨⟨Z811,(R (R (R Z4820 u12 12) u76 76) u93 93),Z811,Z811⟩,⟨Z1874,Z5305,Z1874,Z1874⟩,⟨(R u126 Z2803 126),Z6264,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3808,(R Z7142 u31 31),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4084,(R (R Z7473 u80 80) u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),Z4933,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2160,(R (R Z5568 u48 48) u93 93),Z2160,Z2160⟩,⟨(R u116 Z3117 116),Z6713,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4475,(R (R Z7643 u28 28) u31 31),(R u71 Z332 71)⟩,⟨Z1384,Z5049,Z1384,Z1384⟩,⟨(R Z2321 u61 61),Z5719,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3430,Z6814,Z3430,Z3430⟩⟩,⟨⟨Z615,(R (R Z4747 u12 12) u76 76),Z615,Z615⟩,⟨Z1741,(R (R Z5227 u93 93) u109 109),Z1741,Z1741⟩,⟨Z2632,(R Z6004 u99 99),Z2632,Z2632⟩,⟨Z3647,(R (R Z6950 u31 31) u82 82),Z3647,Z3647⟩⟩,⟨⟨Z887,(R (R Z4840 u12 12) u76 76),Z887,Z887⟩,⟨(R Z1923 u109 109),Z5437,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u63 Z2843 63),(R Z6348 u80 80),(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3863,(R Z7203 u82 82),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z194,(R Z4148 u84 84),(R Z7518 u82 82),Z194⟩,⟨Z1187,(R Z4973 u93 93),Z1187,Z1187⟩,⟨Z2189,Z5606,Z2189,Z2189⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6735,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4532,(R (R (R Z7734 u28 28) u31 31) u99 99),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1472 u61 61),(R (R Z5105 u84 84) u93 93),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2401,Z5757,Z2401,Z2401⟩,⟨Z3493,(R Z6844 u28 28),Z3493,Z3493⟩⟩,⟨⟨Z667,(R (R Z4769 u12 12) u76 76),Z667,Z667⟩,⟨Z1761,Z5247,Z1761,Z1761⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6076 u99 99),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3708,(R Z7018 u99 99),Z3708,Z3708⟩⟩,⟨⟨(R Z968 u84 84),(R (R (R Z4860 u12 12) u76 76) u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1960,Z5476,Z1960,Z1960⟩,⟨(R u57 Z2936 57),(R Z6424 u99 99),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3886,(R Z7277 u99 99),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4006 u12 12) u76 76),(R Z7356 u28 28),(R u65 Z26 65)⟩,⟨Z1062,(R (R Z4889 u12 12) u76 76),Z1062,Z1062⟩,⟨(R u71 Z2018 71),(R Z5522 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6536 u28 28) u31 31),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z290,Z4328,Z7577,Z290⟩,⟨(R u57 Z1253 57),Z5003,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2244,(R Z5655 u109 109),Z2244,Z2244⟩,⟨Z3337,Z6767,Z3337,Z3337⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4627 u109 109),(R (R Z7788 u31 31) u104 104),(R (R Z461 u12 12) u26 26)⟩,⟨Z1650,(R (R Z5150 u48 48) u84 84),Z1650,Z1650⟩,⟨(R (R Z2506 u80 80) u104 104),(R (R Z5817 u48 48) u109 109),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3545,Z6878,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4806 u12 12) u48 48) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1827,Z5281,Z1827,Z1827⟩,⟨Z2766,Z6212,Z2766,Z2766⟩,⟨Z3776,(R (R Z7088 u82 82) u99 99),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4042 u12 12) u76 76),(R (R Z7418 u80 80) u104 104),(R u1 Z43 1)⟩,⟨Z1100,(R Z4917 u84 84),Z1100,Z1100⟩,⟨(R u121 Z2119 121),(R Z5549 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),Z6620,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4402 u93 93),(R Z7605 u99 99),(R u71 Z319 71)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5029 u48 48) u109 109),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2291 u76 76),(R Z5691 u48 48),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3386,(R Z6798 u82 82),Z3386,Z3386⟩⟩,⟨⟨Z535,(R (R Z4734 u12 12) u76 76),Z7837,Z535⟩,⟨(R u65 Z1703 65),Z5210,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2566,Z5957,Z2566,Z2566⟩,⟨Z3613,(R Z6923 u31 31),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4826 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1885,(R Z5420 u93 93),Z1885,Z1885⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6284,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3825,(R (R Z7153 u99 99) u104 104),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4094 u48 48),(R Z7489 u82 82),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1148 7),Z4954,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2166,(R Z5575 u93 93),Z2166,Z2166⟩,⟨(R u62 Z3191 62),(R Z6717 u82 82),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4498,Z7682,(R u7 Z336 7)⟩,⟨Z1391,(R Z5062 u84 84),Z1391,Z1391⟩,⟨(R u62 Z2358 62),(R Z5727 u109 109),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3447,(R Z6820 u31 31),Z3447,Z3447⟩⟩,⟨⟨Z626,(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),Z626,Z626⟩,⟨Z1749,(R Z5231 u93 93),Z1749,Z1749⟩,⟨(R u116 Z2640 116),Z6020,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3658,(R Z6973 u31 31),Z3658,Z3658⟩⟩,⟨⟨Z922,(R (R Z4844 u12 12) u76 76),Z922,Z922⟩,⟨Z1928,(R Z5447 u48 48),Z1928,Z1928⟩,⟨(R u120 Z2855 120),(R Z6360 u82 82),(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z3873,(R Z7222 u104 104),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4168 u84 84),(R (R Z7535 u31 31) u82 82),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1203,Z4979,Z1203,Z1203⟩,⟨Z2200,(R Z5617 u109 109),Z2200,Z2200⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6741 u99 99),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u1 Z395 1),Z4545,(R (R Z7738 u28 28) u31 31),(R u1 Z395 1)⟩,⟨(R u62 Z1510 62),(R Z5116 u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2423 u48 48),(R Z5764 u109 109),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3501,(R Z6852 u31 31),Z3501,Z3501⟩⟩,⟨⟨Z685,(R (R Z4773 u12 12) u76 76),Z685,Z685⟩,⟨Z1767,Z5258,Z1767,Z1767⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6100,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3718,(R Z7048 u104 104),Z3718,Z3718⟩⟩,⟨⟨Z976,(R (R Z4864 u12 12) u76 76),Z976,Z976⟩,⟨(R Z1972 u104 104),(R Z5482 u109 109),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2945 57),Z6448,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3939,(R (R Z7293 u80 80) u82 82),Z3939,Z3939⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33550 ok33550)
