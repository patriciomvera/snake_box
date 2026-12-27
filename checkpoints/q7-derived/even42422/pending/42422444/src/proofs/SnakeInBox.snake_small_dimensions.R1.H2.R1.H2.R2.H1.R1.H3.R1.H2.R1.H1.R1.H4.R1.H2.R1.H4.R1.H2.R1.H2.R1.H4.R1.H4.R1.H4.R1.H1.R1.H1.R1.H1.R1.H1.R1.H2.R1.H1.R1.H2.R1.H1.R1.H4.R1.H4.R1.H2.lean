import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s19005 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94568469659676) (lf 90117) (lf 90117)) (node (lf 95668720124038) (lf 972885284000301124) (lf 95668720124038) (lf 95668720124038)) (lf 6107619411) (lf 3178785)) (node (node (lf 95118293082253) (lf 136347495612500) (lf 95118293082253) (lf 95118293082253)) (lf 105564995961004) (lf 123710025195679) (lf 3342687)) (node (node (lf 12013756563) (lf 7674737322161552801800) (lf 12013756563) (lf 12013756563)) (lf 106115691421873) (lf 1908841) (lf 85767678558219)) (node (node (lf 2214846491) (lf 936849887898239002) (lf 2214846491) (lf 2214846491)) (lf 14564335753) (lf 2105589) (lf 123154362794070))) (node (node (node (lf 1204363) (lf 1116978477548617756) (lf 1204363) (lf 1204363)) (node (lf 1342097980609806346) (lf 1044957171689521246) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 53332287348821) (lf 3506491)) (node (node (lf 253963) (lf 126458870415456) (lf 253963) (lf 253963)) (lf 1396149972701069334) (lf 123710025212121) (lf 3408249)) (node (node (lf 86871553228934) (lf 7453232280287582666764) (lf 86871553228934) (lf 86871553228934)) (lf 1597507) (lf 7449944145) (lf 102258474123275)) (node (node (lf 14966579355) (lf 828753601907441700) (lf 14966579355) (lf 14966579355)) (lf 981897982156300426) (lf 140753462083774) (lf 1867787))) (node (node (node (lf 9463472261) (lf 15302492212) (lf 9463472261) (lf 9463472261)) (lf 792728653582860428) (lf 1794139) (lf 3211591)) (node (node (lf 1433759) (lf 828750301493461000) (lf 1433759) (lf 1433759)) (lf 105015911276715) (lf 9445746396616225063072) (lf 11542921227)) (node (node (lf 85232590831888008332066826) (lf 828752501456273430) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 178125514752004) (lf 2023651) (lf 136348502523956)) (node (node (lf 123708011454623) (lf 7674638259462424887334) (lf 123708011454623) (lf 123708011454623)) (lf 5436465227) (lf 3227913) (lf 15302230040))) (node (node (node (lf 9739988966106397196292) (lf 12482953274) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12819243183) (lf 14832853197) (lf 3359063)) (node (node (lf 10805715085) (lf 7674593206973476683784) (lf 10805715085) (lf 10805715085)) (lf 4362592315) (lf 61029808365639) (lf 123151744958475)) (node (node (lf 2214830093) (lf 7305766419586253045782) (lf 2214830093) (lf 2214830093)) (lf 14564253893) (lf 2040055) (lf 1035933476472012864)) (node (node (lf 11476967587) (lf 936849888971980842) (lf 11476967587) (lf 11476967587)) (lf 16040714439) (lf 3277077) (lf 15301509144)))) (node (node (node (node (lf 155659) (lf 1116978477548339228) (lf 155659) (lf 155659)) (node (lf 3288653861) (lf 972886383511928902) (lf 3288653861) (lf 3288653861)) (lf 14698569875) (lf 3326241)) (node (node (lf 112710479093893) (lf 1117015860944044116) (lf 112710479093893) (lf 112710479093893)) (lf 434227) (lf 14967070879) (lf 3514795)) (node (node (lf 3557007385) (lf 5682272791614206427148) (lf 3557007385) (lf 3557007385)) (lf 106115691323553) (lf 991337) (lf 10470088732)) (node (node (lf 2080595991) (lf 828753601639006240) (lf 2080595991) (lf 2080595991)) (lf 1044949476048404616) (lf 1810621) (lf 136348502523990))) (node (node (node (lf 1597603) (lf 125357211877440) (lf 1597603) (lf 1597603)) (lf 102816082649251) (lf 53332287348761) (lf 3375425)) (node (node (lf 81605370723245044590002182) (lf 5903633718300100444168) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 1396180759831953430) (lf 123710025179297) (lf 3506553)) (node (node (lf 2214797335) (lf 972878683977744396) (lf 2214797335) (lf 2214797335)) (lf 5033746499) (lf 663601) (lf 9060384820)) (node (node (lf 1318945) (lf 8560036937906308562980) (lf 1318945) (lf 1318945)) (lf 114912724082829) (lf 17249018081) (lf 1117019160754192486))) (node (node (node (lf 13221601413) (lf 688180) (lf 13221601413) (lf 13221601413)) (lf 1433647) (lf 1558297154224275482) (lf 3162443)) (node (node (lf 1187857) (lf 8191075019440519381000) (lf 1187857) (lf 1187857)) (lf 855787295844221098) (lf 15369789635) (lf 102263641554968)) (node (node (lf 102814874558611) (lf 7969741119849947774998) (lf 102814874558611) (lf 102814874558611)) (lf 125907840311491) (lf 1859763) (lf 102260219002891)) (node (node (lf 123708011454609) (lf 882806693175001126) (lf 123708011454609) (lf 123708011454609)) (lf 5302214727) (lf 3195149) (lf 426008))) (node (node (node (lf 221195) (lf 15302492244) (lf 221195) (lf 221195)) (lf 16040452267) (lf 14832738461) (lf 3178841)) (node (node (lf 11879456905) (lf 8781397851398063046664) (lf 11879456905) (lf 11879456905)) (lf 11732417495893935505438) (lf 108203214782563847118798918) (lf 1138712)) (node (node (lf 121506840682651) (lf 6272613645666841002010) (lf 121506840682651) (lf 121506840682651)) (lf 15638077639) (lf 1693419988264484952) (lf 15302492299)) (node (node (lf 12013854883) (lf 936849889374634032) (lf 12013854883) (lf 12013854883)) (lf 6510223439) (lf 3227927) (lf 126450683002904)))) (node (node (node (node (lf 1106053) (lf 85767679016988) (lf 1106053) (lf 1106053)) (node (lf 7046832167) (lf 936859785516154954) (lf 7046832167) (lf 7046832167)) (lf 52232775721031) (lf 3391797)) (node (node (lf 7526974222789667537028) (lf 16643981396) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 12550824099) (lf 53332690018337) (lf 3457393)) (node (node (lf 5704687645) (lf 7010456379322219577356) (lf 5704687645) (lf 5704687645)) (lf 106115288670369) (lf 16712016101) (lf 11543150603)) (node (node (lf 6375596055) (lf 8560081971703559094304) (lf 6375596055) (lf 6375596055)) (lf 1663051) (lf 17248805055) (lf 1117012563415990362))) (node (node (node (lf 2483101701) (lf 1035947772606201946) (lf 2483101701) (lf 2483101701)) (lf 837765199679471754) (lf 66526426865689) (lf 3522881)) (node (node (lf 1433745) (lf 828744803935240200) (lf 1433745) (lf 1433745)) (lf 2031801) (lf 123709622460577) (lf 3416479)) (node (node (lf 48930482233367) (lf 8781559983183671934988) (lf 48930482233367) (lf 48930482233367)) (lf 13624713411) (lf 811091) (lf 5771788299)) (node (node (lf 53330676293657) (lf 936849888569327652) (lf 53330676293657) (lf 53330676293657)) (lf 114912724033677) (lf 3195139) (lf 837755296490422296))) (node (node (node (lf 188423) (lf 14630469684) (lf 188423) (lf 188423)) (lf 3154468903) (lf 122610245066955) (lf 3211601)) (node (node (lf 5435957261) (lf 828752500516749320) (lf 5435957261) (lf 5435957261)) (lf 855786745484361882) (lf 1099005867797004484) (lf 13690404875)) (node (node (lf 6862900449933387776138) (lf 7969786155846221561878) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1026932878448541828) (lf 2007269) (lf 12483387450)) (node (node (lf 1008911880453079184) (lf 972878685722574886) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 14027448523) (lf 3162383) (lf 1008908577555300376))) (node (node (node (lf 1269899) (lf 136353133035606) (lf 1269899) (lf 1269899)) (lf 1450033) (lf 53332690001999) (lf 3359067)) (node (node (lf 14027202705) (lf 8560081958509419560968) (lf 14027202705) (lf 14027202705)) (lf 12819325103) (lf 131407143526599) (lf 85770967089180)) (node (node (lf 121506840682637) (lf 828753601236353050) (lf 121506840682637) (lf 121506840682637)) (lf 15637995657) (lf 136905775456473) (lf 119855827861588)) (node (node (lf 1351717) (lf 8560226095687728234544) (lf 1351717) (lf 1351717)) (lf 15101206735) (lf 3195163) (lf 15033171992)))) (node (node (node (node (lf 1597573) (lf 10469670940) (lf 1597573) (lf 1597573)) (node (lf 7046733833) (lf 1044949475108126800) (lf 7046733833) (lf 7046733833)) (lf 52232641372183) (lf 3408183)) (node (node (lf 139271) (lf 1117015860944044118) (lf 139271) (lf 139271)) (lf 4228276247) (lf 12986944728738332016672) (lf 3424627)) (node (node (lf 5838675991) (lf 8781343810401557757964) (lf 5838675991) (lf 5838675991)) (lf 9445602264933595545760) (lf 7449927727) (lf 11543863380)) (node (node (lf 12819112095) (lf 999900283084193824) (lf 12819112095) (lf 12819112095)) (lf 120410282221763) (lf 16040845503) (lf 15033491552))) (node (node (node (lf 4630618117) (lf 16644407416) (lf 4630618117) (lf 4630618117)) (lf 103915728511141) (lf 12691900407449987498008) (lf 3227973)) (node (node (lf 1695883) (lf 8559964864919107715080) (lf 1695883) (lf 1695883)) (lf 1414164371814629418) (lf 8302034753247350751392) (lf 9060122635)) (node (node (lf 5972893705) (lf 7969714098252183502870) (lf 5972893705) (lf 5972893705)) (lf 14161633475) (lf 2023669) (lf 126452897726516)) (node (node (lf 87046201075363972919820304) (lf 828755801064947750) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 990906280989769868) (lf 3547567) (lf 1116978477548142616))) (node (node (node (lf 1237127) (lf 15435874356) (lf 1237127) (lf 1237127)) (lf 7449468967) (lf 999920078253867162) (lf 3375445)) (node (node (lf 3288604689) (lf 6494001586253917896712) (lf 3288604689) (lf 3288604689)) (lf 12953559213) (lf 1892455) (lf 9060401176)) (node (node (lf 1286173) (lf 936849887629803542) (lf 1286173) (lf 1286173)) (lf 12027736546106338197510) (lf 991351) (lf 105558753935371)) (node (node (lf 3422871587) (lf 7969885243834116915238) (lf 3422871587) (lf 3422871587)) (lf 13893198023) (lf 3326223) (lf 15302492184))) (node (node (node (lf 9887580933094851559428) (lf 123151745466452) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 532529) (lf 12913153249393756454942) (lf 3539291)) (node (node (lf 1812127763) (lf 999900281473581064) (lf 1812127763) (lf 1812127763)) (lf 35738356162593) (lf 8781695141208057757862) (lf 85770967351324)) (node (node (lf 8117414157133615939724) (lf 7453250302382673575962) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 15638143173) (lf 9445854497302812360920) (lf 126452897726548)) (node (node (lf 125355869642914) (lf 999903583229689918) (lf 125355869642914) (lf 125355869642914)) (lf 15101206673) (lf 3391773) (lf 15435874328))))) (node (node (node (node (node (lf 155653) (lf 125354794975260) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 999906881764573252) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 6107586627) (lf 3211553)) (node (node (lf 112710479126669) (lf 14630469716) (lf 112710479126669) (lf 112710479126669)) (lf 97318457409680) (lf 15101321423) (lf 3408225)) (node (node (lf 14161240211) (lf 7969930263337716285448) (lf 14161240211) (lf 14161240211)) (lf 106115691421857) (lf 8121032807) (lf 981870486713761803)) (node (node (lf 2214846487) (lf 972878684917268506) (lf 2214846487) (lf 2214846487)) (lf 15638077577) (lf 2105565) (lf 123151745466379))) (node (node (node (lf 1335435) (lf 9150593952646429409308) (lf 1335435) (lf 1335435)) (node (lf 1342104577880973322) (lf 1071984267011932264) (lf 1342104577880973322) (lf 1342104577880973322)) (lf 66526426882133) (lf 3522875)) (node (node (lf 647179) (lf 1117019166726881382) (lf 647179) (lf 647179)) (lf 1396180759832051750) (lf 123710025212065) (lf 3424633)) (node (node (lf 10134634630) (lf 7453250294686092181516) (lf 10134634630) (lf 10134634630)) (lf 4765294659) (lf 7449944113) (lf 105562176487476)) (node (node (lf 12819095703) (lf 7305658340891777351716) (lf 12819095703) (lf 12819095703)) (lf 981897982089117834) (lf 2105593) (lf 136354743648267))) (node (node (node (lf 11074084997) (lf 1671220) (lf 11074084997) (lf 11074084997)) (lf 846773498580123788) (lf 52232909840411) (lf 3227975)) (node (node (lf 1695903) (lf 7010483398720960593928) (lf 1695903) (lf 1695903)) (lf 105015911276699) (lf 1859683) (lf 11543863320)) (node (node (lf 85232590957989897410068490) (lf 7969732112650693017622) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 1459212463387459588) (lf 2023635) (lf 136347495333899)) (node (node (lf 106113677893777) (lf 7969786164642314584102) (lf 106113677893777) (lf 106113677893777)) (lf 5436465223) (lf 3260681) (lf 1409048))) (node (node (node (lf 79174032212100) (lf 8486484160886587736122) (lf 79174032212100) (lf 79174032212100)) (lf 16040468655) (lf 14832853149) (lf 3424599)) (node (node (lf 11879456909) (lf 7969741112153366380552) (lf 11879456909) (lf 11879456909)) (lf 35738356244527) (lf 56631493189671) (lf 15301926936)) (node (node (lf 1279039888305635340) (lf 7969930271034297679894) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 15637995717) (lf 16712130791) (lf 12885426187)) (node (node (lf 12013838499) (lf 972878685991010346) (lf 12013838499) (lf 12013838499)) (lf 16040845519) (lf 3326229) (lf 126450682986520)))) (node (node (node (node (lf 286739) (lf 837755298369716252) (lf 286739) (lf 286739)) (node (lf 2617548809) (lf 999907981276201030) (lf 2617548809) (lf 2617548809)) (lf 119860928987282) (lf 3457321)) (node (node (lf 112711552835717) (lf 1867860) (lf 112711552835717) (lf 112711552835717)) (lf 3959857203) (lf 1008928926708908190) (lf 3539297)) (node (node (lf 5704491033) (lf 6125012663782550487052) (lf 5704491033) (lf 5704491033)) (lf 141300197744801) (lf 136904835916005) (lf 10469212171)) (node (node (lf 4228112411) (lf 7674593220167616217120) (lf 4228112411) (lf 4228112411)) (lf 1044953874094915720) (lf 140753864720572) (lf 1008926169741606923))) (node (node (node (lf 7158066364012550996100) (lf 1671340) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 6862972516324592599178) (lf 66526426882073) (lf 3408193)) (node (node (lf 1187979) (lf 6051207670890045292552) (lf 1187979) (lf 1187979)) (lf 1573049) (lf 123710025113761) (lf 3539321)) (node (node (lf 1677910025) (lf 999900281742016524) (lf 1677910025) (lf 1677910025)) (lf 5570617411) (lf 7047094321) (lf 5637570571)) (node (node (lf 53330676293663) (lf 828759099465662500) (lf 53330676293663) (lf 53330676293663)) (lf 112713566560397) (lf 17249018049) (lf 16643981323))) (node (node (node (lf 13221798021) (lf 136347495596084) (lf 13221798021) (lf 13221798021)) (lf 3288719403) (lf 1558295504352788506) (lf 3195211)) (node (node (lf 1140957193) (lf 8560009900915381501960) (lf 1140957193) (lf 1140957193)) (lf 855787295844221082) (lf 15369789603) (lf 102258473893899)) (node (node (lf 120407060603027) (lf 8191102048734865047574) (lf 120407060603027) (lf 120407060603027)) (lf 15369609413) (lf 1728691) (lf 102263641784378)) (node (node (lf 864779649745649808) (lf 891813892429758502) (lf 864779649745649808) (lf 864779649745649808)) (lf 6375989323) (lf 3244301) (lf 136347495333912))) (node (node (node (lf 352267) (lf 1671252) (lf 352267) (lf 352267)) (lf 12819226791) (lf 1008927827197264028) (lf 3211609)) (node (node (lf 14026940553) (lf 828759097586614280) (lf 14026940553) (lf 14026940553)) (lf 12953575611) (lf 108203214782563847118798886) (lf 136348502523928)) (node (node (lf 103914386186381) (lf 828750302701420570) (lf 103914386186381) (lf 103914386186381)) (lf 14027382921) (lf 206716307161192) (lf 1671179)) (node (node (lf 15235080355) (lf 972878686393663536) (lf 15235080355) (lf 15235080355)) (lf 1513262256791076880) (lf 3277079) (lf 704536)))) (node (node (node (node (lf 1138821) (lf 1008892084881096732) (lf 1138821) (lf 1138821)) (node (lf 7046750217) (lf 972888582535184458) (lf 7046750217) (lf 7046750217)) (lf 52232775720983) (lf 3424565)) (node (node (lf 7527046280383705464964) (lf 125359358738518) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 12550824083) (lf 53332689952801) (lf 3482023)) (node (node (lf 5704687621) (lf 7305604284502109274124) (lf 5704687621) (lf 5704687621)) (lf 141300197630113) (lf 136355080093924) (lf 11543863348)) (node (node (lf 6375858207) (lf 891813892027105312) (lf 6375858207) (lf 6375858207)) (lf 1486230763019452426) (lf 16577847519) (lf 1117012562409111563))) (node (node (node (lf 4630585349) (lf 1035951071141085280) (lf 4630585349) (lf 4630585349)) (lf 97318390292645) (lf 66526963769369) (lf 3547567)) (node (node (lf 1695889) (lf 7674521149379438624776) (lf 1695889) (lf 1695889)) (lf 16644571321) (lf 141302345441441) (lf 3383707)) (node (node (lf 48929945346057) (lf 6125039690877872898070) (lf 48929945346057) (lf 48929945346057)) (lf 13624729795) (lf 811059) (lf 119855827861556)) (node (node (lf 53330676293649) (lf 1044936279626416164) (lf 53330676293649) (lf 53330676293649)) (lf 121509793800333) (lf 3260675) (lf 125354794778648))) (node (node (node (lf 319495) (lf 15033172020) (lf 319495) (lf 319495)) (lf 4228243499) (lf 122610245066907) (lf 3244369)) (node (node (lf 2214731785) (lf 7674584199774221926408) (lf 2214731785) (lf 2214731785)) (lf 12953559227) (lf 1099005867797004452) (lf 9060384792)) (node (node (lf 8043492070650799079562) (lf 8560081966206000955414) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1630279) (lf 2023543) (lf 1116994970222805003)) (node (node (lf 1335331) (lf 999900283486847014) (lf 1335331) (lf 1335331)) (lf 14027448519) (lf 3211535) (lf 125356808290328))) (node (node (node (lf 1400971) (lf 14631403610) (lf 1400971) (lf 1400971)) (lf 4362477615) (lf 53332690001951) (lf 3391835)) (node (node (lf 1204243) (lf 891813890416492552) (lf 1204243) (lf 1204243)) (lf 12819325087) (lf 135805726941383) (lf 85771235524636)) (node (node (lf 846764701413228684) (lf 6494019610548032061466) (lf 846764701413228684) (lf 846764701413228684)) (lf 14564335813) (lf 136905775456441) (lf 119852807913483)) (node (node (lf 125905692565667) (lf 891817192172601406) (lf 125905692565667) (lf 125905692565667)) (lf 15101206733) (lf 3244315) (lf 1117015860944044056)))) (node (node (node (node (lf 1204359) (lf 1116978477548601372) (lf 1204359) (lf 1204359)) (node (lf 7046832137) (lf 999917876880851032) (lf 7046832137) (lf 7046832137)) (lf 103367511432038939215151174) (lf 3522871)) (node (node (lf 253969) (lf 1117019159478976598) (lf 253969) (lf 253969)) (lf 3422871575) (lf 1585320401457315872) (lf 3506547)) (node (node (lf 5838659603) (lf 6125039685380314759180) (lf 5838659603) (lf 5838659603)) (lf 9445602264933595480224) (lf 16040911055) (lf 15302230027)) (node (node (lf 14966595743) (lf 7969885240535582031904) (lf 14966595743) (lf 14966595743)) (lf 120410416439491) (lf 140753999085790) (lf 1117015861950873696))) (node (node (node (lf 303109) (lf 1008908577555300404) (lf 303109) (lf 303109)) (lf 97318390243469) (lf 12691900407449987481624) (lf 3260741)) (node (node (lf 1302663) (lf 6051252706886319079432) (lf 1302663) (lf 1302663)) (lf 1414164371814629402) (lf 9445746397716005191840) (lf 85770966892568)) (node (node (lf 48930482233353) (lf 8560009908611962896406) (lf 48930482233353) (lf 48930482233353)) (lf 15235375299) (lf 2007267) (lf 126453166161972)) (node (node (lf 87046201075363972919787536) (lf 7969759143044550311974) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 990904631520952460) (lf 3383707) (lf 11543150616))) (node (node (node (lf 1368199) (lf 1117019159478976564) (lf 1368199) (lf 1368199)) (lf 7449600047) (lf 999920078253801626) (lf 3391829)) (node (node (lf 5436088337) (lf 828753600028393480) (lf 5436088337) (lf 5436088337)) (lf 12953559197) (lf 61029942616135) (lf 119855827861528)) (node (node (lf 2214830107) (lf 972878684648833046) (lf 2214830107) (lf 2214830107)) (lf 12027736550504854511622) (lf 7986798679) (lf 105562176667712)) (node (node (lf 6644097059) (lf 8560181054193896308774) (lf 6644097059) (lf 6644097059)) (lf 14966972619) (lf 3178773) (lf 1671192))) (node (node (node (lf 9887580933094851559428) (lf 15301525588) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 106114751783085) (lf 12913153249393488019486) (lf 3162463)) (node (node (lf 10403111059) (lf 1044936277747367944) (lf 10403111059) (lf 10403111059)) (lf 175926223028272) (lf 9076843046387410583718) (lf 85767544340491)) (node (node (lf 990895282651873420) (lf 7674611231267590848538) (lf 990895282651873420) (lf 990895282651873420)) (lf 14564237449) (lf 9445854497302812360888) (lf 688139)) (node (node (lf 125355399856260) (lf 1044939579503476798) (lf 125355399856260) (lf 125355399856260)) (lf 1008921229322190992) (lf 3440925) (lf 1117019159478976536))))) (node (node (node (node (node (lf 548869) (lf 1035913683047710748) (lf 548869) (lf 548869)) (node (lf 126455045701766) (lf 1044942878038360132) (lf 126455045701766) (lf 126455045701766)) (lf 6107586579) (lf 3244321)) (node (node (lf 112711552868493) (lf 125359358738516) (lf 112711552868493) (lf 112711552868493)) (lf 105564995960976) (lf 15101321375) (lf 3440993)) (node (node (lf 5704458259) (lf 8560226073697495678984) (lf 5704458259) (lf 5704458259)) (lf 106115691389105) (lf 860263) (lf 1008892084880637963)) (node (node (lf 4228128799) (lf 7969732118148251156512) (lf 4228128799) (lf 4228128799)) (lf 15638143113) (lf 2105533) (lf 15301926998))) (node (node (node (lf 1335443) (lf 11543412788) (lf 1335443) (lf 1335443)) (node (lf 102816082665643) (lf 8560226103384309628990) (lf 102816082665643) (lf 102816082665643)) (lf 48934106603545) (lf 3162431)) (node (node (lf 385055) (lf 134702523662358) (lf 385055) (lf 385055)) (lf 1396180759832051734) (lf 123710025179345) (lf 3449251)) (node (node (lf 10604437638) (lf 828759097855049740) (lf 10604437638) (lf 10604437638)) (lf 5033730115) (lf 7449747505) (lf 105557411659787)) (node (node (lf 14966579351) (lf 7674593222366639472676) (lf 14966579351) (lf 14966579351)) (lf 114912724082885) (lf 2105569) (lf 15435874315))) (node (node (node (lf 13221568645) (lf 15301509172) (lf 13221568645) (lf 13221568645)) (lf 846771849111306380) (lf 50033349713947) (lf 3260743)) (node (node (lf 1695919) (lf 7305631303900850290696) (lf 1695919) (lf 1695919)) (lf 105015911211163) (lf 6913024035) (lf 9060122648)) (node (node (lf 102815008792731) (lf 6494001593950499291158) (lf 102815008792731) (lf 102815008792731)) (lf 178126521409540) (lf 2023603) (lf 112162669420602)) (node (node (lf 123705863938193) (lf 8560081975002093977638) (lf 123705863938193) (lf 123705863938193)) (lf 6376005711) (lf 3326217) (lf 15301247000))) (node (node (node (lf 1138699) (lf 12885590080) (lf 1138699) (lf 1138699)) (lf 11745452199) (lf 15101305037) (lf 3490135)) (node (node (lf 14026940557) (lf 8191102041038283653128) (lf 14026940557) (lf 14026940557)) (lf 4362592303) (lf 65428391780423) (lf 126452897726488)) (node (node (lf 88521223397517) (lf 8560226081394077073430) (lf 88521223397517) (lf 88521223397517)) (lf 13356277897) (lf 2023655) (lf 1116998269764829248)) (node (node (lf 15235063971) (lf 882806693846089776) (lf 15235063971) (lf 15235063971)) (lf 8781650092566125297862) (lf 3162391) (lf 688152)))) (node (node (node (node (lf 548883) (lf 112160655704092) (lf 548883) (lf 548883)) (node (lf 7046750245) (lf 1044943977549987910) (lf 7046750245) (lf 7046750245)) (lf 5973385285) (lf 3162411)) (node (node (lf 112711552966797) (lf 136354743648340) (lf 112711552966797) (lf 112711552966797)) (lf 483379) (lf 1843297) (lf 3457383)) (node (node (lf 5704458245) (lf 6272586616372495335436) (lf 5704458245) (lf 5704458245)) (lf 106115557171377) (lf 15638257893) (lf 1116978478555529244)) (node (node (lf 6375596059) (lf 7969741125347505913888) (lf 6375596059) (lf 6375596059)) (lf 1044953874766020744) (lf 17249001695) (lf 1035947770123173978))) (node (node (node (lf 872488965) (lf 15302230100) (lf 872488965) (lf 872488965)) (lf 783720904639398026) (lf 66526963769429) (lf 3440961)) (node (node (lf 1187975) (lf 6124994647185017716744) (lf 1187975) (lf 1187975)) (lf 16644571321) (lf 123709890961569) (lf 3187075)) (node (node (lf 5972893719) (lf 1044936278015803404) (lf 5972893719) (lf 5972893719)) (lf 6644359235) (lf 1657385142991847472) (lf 9328820276)) (node (node (lf 53328528777241) (lf 7969786163542802956324) (lf 53328528777241) (lf 53328528777241)) (lf 121509793849485) (lf 17248821441) (lf 16644137080))) (node (node (node (lf 1105927) (lf 126450683002932) (lf 1105927) (lf 1105927)) (lf 4228259887) (lf 122610379350219) (lf 3244363)) (node (node (lf 2214731789) (lf 6125057697579801018376) (lf 2214731789) (lf 2214731789)) (lf 855787295844155546) (lf 15504007331) (lf 105562176487448)) (node (node (lf 120409073885339) (lf 8560036930209727168534) (lf 120409073885339) (lf 120409073885339)) (lf 13758931077) (lf 1108019663920054450) (lf 1035930177937129530)) (node (node (lf 1008894837821505680) (lf 909828290939273254) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 6375989319) (lf 3260685) (lf 112162668757016))) (node (node (node (lf 614411) (lf 136353133035604) (lf 614411) (lf 614411)) (lf 16040452263) (lf 1826911) (lf 3227993)) (node (node (lf 11879587985) (lf 7969786148149640167432) (lf 11879587985) (lf 11879587985)) (lf 12953575599) (lf 108203214782563847118569510) (lf 136347495104523)) (node (node (lf 121506572230797) (lf 7453205266386399789082) (lf 121506572230797) (lf 121506572230797)) (lf 15638143175) (lf 206716307161176) (lf 9060401236)) (node (node (lf 12013887651) (lf 1044936280431722544) (lf 12013887651) (lf 12013887651)) (lf 14027448525) (lf 3326231) (lf 136347495612440)))) (node (node (node (node (lf 1204357) (lf 125354795237404) (lf 1204357) (lf 1204357)) (node (lf 3288637449) (lf 972891881070067792) (lf 3288637449) (lf 3288637449)) (lf 48934106488855) (lf 3506485)) (node (node (lf 7527046286980976582794) (lf 1035951066443415638) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 102266595197074) (lf 53332287299617) (lf 3359091)) (node (node (lf 10182836931263069306884) (lf 7453178237092054122508) (lf 10182836931263069306884) (lf 10182836931263069306884)) (lf 7121298999747529801888) (lf 1957999) (lf 102266124582923)) (node (node (lf 10805829787) (lf 936849888300892192) (lf 10805829787) (lf 10805829787)) (lf 12175256455500754599946) (lf 16577847487) (lf 125359359058016))) (node (node (node (lf 106501) (lf 1867948) (lf 106501) (lf 106501)) (lf 97318390292621) (lf 12691792317210438565912) (lf 3178821)) (node (node (lf 1302667) (lf 7969669054559328321544) (lf 1302667) (lf 1302667)) (lf 1531963) (lf 141302345375905) (lf 9059893259)) (node (node (lf 2214797321) (lf 828750302432985110) (lf 2214797321) (lf 2214797321)) (lf 14161600707) (lf 679987) (lf 119852807651339)) (node (node (lf 87045020344130017658339344) (lf 7969930278730879074340) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 990906280989769924) (lf 3350935) (lf 1035913683047514136))) (node (node (node (lf 581639) (lf 126459138850868) (lf 581639) (lf 581639)) (lf 7449468971) (lf 122610245001371) (lf 3260753)) (node (node (lf 3288473609) (lf 7969732104954111623176) (lf 3288473609) (lf 3288473609)) (lf 12685107373) (lf 1099004218327990436) (lf 5637341195)) (node (node (lf 8043618172539944263818) (lf 855785094336987158) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 56630687883331) (lf 8121147495) (lf 112163071459335)) (node (node (lf 2617548835) (lf 1044936279760633894) (lf 2617548835) (lf 2617548835)) (lf 14966989007) (lf 3244303) (lf 12482723864))) (node (node (node (lf 1663115) (lf 1117015866581385312) (lf 1663115) (lf 1663115)) (lf 401455) (lf 12913153249393756520526) (lf 3440987)) (node (node (lf 188435) (lf 936849886690279432) (lf 188435) (lf 188435)) (lf 864796144299262110) (lf 9076870068535266394310) (lf 864776894657298443)) (node (node (lf 990879889489084556) (lf 7010528444612839030810) (lf 990879889489084556) (lf 990879889489084556)) (lf 15638077637) (lf 136905775325369) (lf 123154362794068)) (node (node (lf 125905692565637) (lf 936853188446388286) (lf 125905692565637) (lf 125905692565637)) (lf 14027432081) (lf 3277083) (lf 126459138850840)))) (node (node (node (node (lf 1335431) (lf 1008892084881113116) (lf 1335431) (lf 1335431)) (node (lf 1333122667527847972) (lf 1044953873154637912) (lf 1333122667527847972) (lf 1333122667527847972)) (lf 103367511432038939215151126) (lf 3359035)) (node (node (lf 385041) (lf 8486511200076538052698) (lf 385041) (lf 385041)) (lf 4228177943) (lf 12986944728738332016672) (lf 3252619)) (node (node (lf 84023517438318590189256710) (lf 828750301761896460) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 9445602264933327044768) (lf 16040911023) (lf 136350985551883)) (node (node (lf 10671579287) (lf 7969930276531855818784) (lf 10671579287) (lf 10671579287)) (lf 8043708269824413548682) (lf 140753999085758) (lf 1117015860944044043))) (node (node (node (lf 565253) (lf 12482723892) (lf 565253) (lf 565253)) (lf 103915460010125) (lf 16711950553) (lf 3342661)) (node (node (lf 1433735) (lf 6125039683181291503624) (lf 1433735) (lf 1433735)) (lf 1414164371814563866) (lf 9445746397716005126304) (lf 85763786211339)) (node (node (lf 1269787) (lf 6125057705276382412822) (lf 1269787) (lf 1269787)) (lf 1613893) (lf 2007251) (lf 425991)) (node (node (lf 106113677910173) (lf 828759099599880230) (lf 106113677910173) (lf 106113677910173)) (lf 990906280989720716) (lf 3178761) (lf 102266124582936))) (node (node (node (lf 1630343) (lf 16643981364) (lf 1630343) (lf 1630343)) (lf 11879702699) (lf 990912328639266970) (lf 3424597)) (node (node (lf 5436219409) (lf 7010510420318724866056) (lf 5436219409) (lf 5436219409)) (lf 12684992669) (lf 61029942616103) (lf 119852807421963)) (node (node (lf 18143888236557) (lf 999900282413105174) (lf 18143888236557) (lf 18143888236557)) (lf 1035941177349128326) (lf 974951) (lf 1008911878707740736)) (node (node (lf 6644129827) (lf 8560226090190170095654) (lf 6644129827) (lf 6644129827)) (lf 16040714443) (lf 3195157) (lf 5772050456))) (node (node (node (lf 1206973497100812292) (lf 126450683002964) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 106114751766673) (lf 123710025195727) (lf 3211615)) (node (node (lf 12013723795) (lf 1071957875511640072) (lf 12013723795) (lf 12013723795)) (lf 175926223028256) (lf 9076870068535266164902) (lf 85771235786780)) (node (node (lf 990895282853224588) (lf 8191120065332397817882) (lf 990895282853224588) (lf 990895282853224588)) (lf 15637979273) (lf 9445854497302812229816) (lf 136348502523988)) (node (node (lf 125355869642884) (lf 1071961177267748926) (lf 125355869642884) (lf 125355869642884)) (lf 5839167571) (lf 3490077) (lf 16643981336))))) (node (node (node (node (node (lf 155655) (lf 10469408796) (lf 155655) (lf 155655)) (node (lf 126455515504774) (lf 936857586492899398) (lf 126455515504774) (lf 126455515504774)) (lf 14698569923) (lf 3277089)) (node (node (lf 95118293049477) (lf 15033172052) (lf 95118293049477) (lf 95118293049477)) (lf 105564995944592) (lf 14967070927) (lf 3490145)) (node (node (lf 5704687635) (lf 8560289124092278980616) (lf 5704687635) (lf 5704687635)) (lf 106115691389089) (lf 8121032807) (lf 125354794778635)) (node (node (lf 6375612447) (lf 6494001599448057430048) (lf 6375612447) (lf 6375612447)) (lf 972891882010476680) (lf 2007229) (lf 126452897726550))) (node (node (node (lf 1597587) (lf 1409076) (lf 1597587) (lf 1597587)) (lf 102815948431523) (lf 66526963769431) (lf 3350935)) (node (node (lf 647199) (lf 134702523793446) (lf 647199) (lf 647199)) (lf 1396180759026647062) (lf 141302345490649) (lf 3473785)) (node (node (lf 86871553228934) (lf 936849886958714892) (lf 86871553228934) (lf 86871553228934)) (lf 6644342851) (lf 860241) (lf 13690634251)) (node (node (lf 14966841503) (lf 7969741127546529169444) (lf 14966841503) (lf 14966841503)) (lf 121510062301387) (lf 2105537) (lf 1117019160485757030))) (node (node (node (lf 11074117765) (lf 126450682986548) (lf 11074117765) (lf 11074117765)) (lf 846773498580074636) (lf 1558297154224275530) (lf 3342663)) (node (node (lf 7600842271574581133446) (lf 7969714090555602108424) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 102816351084699) (lf 15504023779) (lf 9328558104)) (node (node (lf 120407194837147) (lf 828753600967917590) (lf 120407194837147) (lf 120407194837147)) (lf 15369543875) (lf 1859795) (lf 102263641767994)) (node (node (lf 123708011454621) (lf 855785095410728998) (lf 123708011454621) (lf 123708011454621)) (lf 7449747535) (lf 3178765) (lf 126450682724376))) (node (node (node (lf 106507) (lf 123158993305684) (lf 106507) (lf 106507)) (lf 12819226795) (lf 15101304989) (lf 3539287)) (node (node (lf 10805715081) (lf 8560036922513145774088) (lf 10805715081) (lf 10805715081)) (lf 4228341807) (lf 61029808136231) (lf 1105944)) (node (node (lf 103914654638235) (lf 6125039693076896153626) (lf 103914654638235) (lf 103914654638235)) (lf 14564335815) (lf 2039929) (lf 13691314260)) (node (node (lf 11476983971) (lf 891813893100847152) (lf 11476983971) (lf 11476983971)) (lf 1712209) (lf 3211543) (lf 136347495596056)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13691486236) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288653833) (lf 1071965575314260038) (lf 3288653833) (lf 3288653833)) (lf 1531272257522516036) (lf 3375413)) (node (node (lf 6346382602072256233604) (lf 1117019159478976596) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 417827) (lf 53332690018385) (lf 3285391)) (node (node (lf 5704687641) (lf 828747003226963980) (lf 5704687641) (lf 5704687641)) (lf 106115557105825) (lf 16712016103) (lf 1116978477548142603)) (node (node (lf 4228112407) (lf 8560036935707285307424) (lf 4228112407) (lf 4228112407)) (lf 1044953874766004360) (lf 17249001663) (lf 14630469643))) (node (node (node (lf 73733) (lf 1409108) (lf 73733) (lf 73733)) (lf 837765199746654346) (lf 53332287332377) (lf 3506497)) (node (node (lf 1302673) (lf 6493929528659879837704) (lf 1302673) (lf 1302673)) (lf 16644571321) (lf 123709890896033) (lf 3219847)) (node (node (lf 18143619768329) (lf 7453376395475658784780) (lf 18143619768329) (lf 18143619768329)) (lf 13356277955) (lf 974899) (lf 9060401204)) (node (node (lf 53330676293661) (lf 8560081973902582349860) (lf 53330676293661) (lf 53330676293661)) (lf 121510062301381) (lf 3162371) (lf 94568469200920))) (node (node (node (lf 73735) (lf 704564) (lf 73735) (lf 73735)) (lf 7449485359) (lf 122610379350171) (lf 3178833)) (node (node (lf 3288473613) (lf 6493992579054663139336) (lf 3288473613) (lf 3288473613)) (lf 846779546229620890) (lf 128108474179749) (lf 13691314200)) (node (node (lf 102815008776339) (lf 828759098526138390) (lf 102815008776339) (lf 102815008776339)) (lf 125907840311429) (lf 2040053) (lf 12483354682)) (node (node (lf 8265006124671624773776) (lf 936849888703545382) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 7449731143) (lf 3326221) (lf 102260219002904))) (node (node (node (lf 1155211) (lf 119860458373206) (lf 1155211) (lf 1155211)) (lf 16040583343) (lf 53332690034775) (lf 3277145)) (node (node (lf 14027071633) (lf 8191147077034557440008) (lf 14027071633) (lf 14027071633)) (lf 12953575583) (lf 131407277777095) (lf 94568469200907)) (node (node (lf 103914654638221) (lf 6272640667264605274138) (lf 103914654638221) (lf 103914654638221)) (lf 14564253833) (lf 206716307046488) (lf 5772050443)) (node (node (lf 15235113123) (lf 7969930285327948841008) (lf 15235113123) (lf 15235113123)) (lf 123709085573325) (lf 3162395) (lf 14630469656)))) (node (node (node (node (lf 1335429) (lf 1035913683047972892) (lf 1335429) (lf 1335429)) (node (lf 7046832165) (lf 999913478834339920) (lf 7046832165) (lf 7046832165)) (lf 47834326425623) (lf 3359031)) (node (node (lf 139275) (lf 15033172054) (lf 139275) (lf 139275)) (lf 169328347856932) (lf 1585320401457315920) (lf 3391859)) (node (node (lf 10182981046451145162756) (lf 8559982881516640485388) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 9445602264933595545776) (lf 7449927759) (lf 11543412747)) (node (node (lf 10805829783) (lf 972878685319921696) (lf 10805829783) (lf 10805829783)) (lf 120410416455883) (lf 16577716415) (lf 1035951068658057312))) (node (node (node (lf 2483134469) (lf 136354744074360) (lf 2483134469) (lf 2483134469)) (lf 95119232770189) (lf 12691900403601495457816) (lf 3195205)) (node (node (lf 1433739) (lf 8191029983444245594120) (lf 1433739) (lf 1433739)) (lf 34638576050203) (lf 9445746397716005191888) (lf 85771235328007)) (node (node (lf 5972959257) (lf 7305631311597431685142) (lf 5972959257) (lf 5972959257)) (lf 15235342531) (lf 1666396739890462770) (lf 123154362794036)) (node (node (lf 87046200935750735069642768) (lf 8560226089090658467876) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 936861435992506508) (lf 3482023) (lf 10469212184))) (node (node (node (lf 1122439) (lf 1867828) (lf 1122439) (lf 1122439)) (lf 4228243495) (lf 999920078253867210) (lf 3342673)) (node (node (lf 5435957257) (lf 8560027915313891016712) (lf 5435957257) (lf 5435957257)) (lf 12685107357) (lf 1099005867796758692) (lf 9328820248)) (node (node (lf 8043618172539877081226) (lf 891813891356016662) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 12027664488512300269574) (lf 8121147479) (lf 105562176651328)) (node (node (lf 2885984291) (lf 1071957877524906022) (lf 2885984291) (lf 2885984291)) (lf 16040730831) (lf 3260687) (lf 12885426200))) (node (node (node (lf 1155085) (lf 1867980) (lf 1155085) (lf 1155085)) (lf 4362477615) (lf 105784551419033653416149022) (lf 3490139)) (node (node (lf 221203) (lf 972878683709308936) (lf 221203) (lf 221203)) (lf 1581121) (lf 9076870068535266394278) (lf 112160656121884)) (node (node (lf 990895282853224602) (lf 7305676349792728727578) (lf 990895282853224602) (lf 990895282853224602)) (lf 14027366537) (lf 136904835801273) (lf 15301926996)) (node (node (lf 94569074278532) (lf 972881985465417790) (lf 94569074278532) (lf 94569074278532)) (lf 123709085556881) (lf 3375389) (lf 1867800)))) (node (node (node (node (lf 1597575) (lf 10469687324) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 1071975470918910040) (lf 1400875) (lf 1400875)) (lf 1777753) (lf 3391803)) (node (node (lf 647185) (lf 1035953273654001760) (lf 647185) (lf 647185)) (lf 7986274327) (lf 1585320401054597152) (lf 3375481)) (node (node (lf 86871553228934) (lf 828753600296828940) (lf 86871553228934) (lf 86871553228934)) (lf 9445602263833815416992) (lf 131407076245678) (lf 102263641554996)) (node (node (lf 12819095707) (lf 6494001601647080685604) (lf 12819095707) (lf 12819095707)) (lf 927853687049044106) (lf 140753998954686) (lf 126459139121254))) (node (node (node (lf 4630814725) (lf 12885426228) (lf 4630814725) (lf 4630814725)) (lf 846773498580123812) (lf 16644833497) (lf 3162439)) (node (node (lf 1695879) (lf 6493974564656153624584) (lf 1695879) (lf 1695879)) (lf 1414162721943142426) (lf 9445746397715736690848) (lf 85771235328024)) (node (node (lf 85231410240267290920763402) (lf 6493992586751244533782) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1459212463387459588) (lf 2007219) (lf 425995)) (node (node (lf 123705863954589) (lf 7305703377987562766374) (lf 123705863954589) (lf 123705863954589)) (lf 1695823) (lf 3211529) (lf 11543412760))) (node (node (node (lf 1122313) (lf 13691732026) (lf 1122313) (lf 1122313)) (lf 11879702695) (lf 15101305051) (lf 3490133)) (node (node (lf 9731940489) (lf 7305658325498614562824) (lf 9731940489) (lf 9731940489)) (lf 1564735) (lf 57731273252903) (lf 123154362794008)) (node (node (lf 1946378253) (lf 1044936278686892054) (lf 1946378253) (lf 1946378253)) (lf 14027382981) (lf 974935) (lf 125357211574336)) (node (node (lf 11208532131) (lf 8560262118987189125158) (lf 11208532131) (lf 11208532131)) (lf 14966972615) (lf 3227925) (lf 123151745450008))) (node (node (node (lf 1206980094371930122) (lf 704596) (lf 1206980094371930122) (lf 1206980094371930122)) (lf 864788446912544912) (lf 15101321435) (lf 3277151)) (node (node (lf 14161207443) (lf 7969849198544423469064) (lf 14161207443) (lf 14161207443)) (lf 175926222913568) (lf 9076870067985174806694) (lf 85770967367708)) (node (node (lf 1302559) (lf 8781415875692177211418) (lf 1302559) (lf 1302559)) (lf 15638143185) (lf 9445854496202495295672) (lf 136347495596043)) (node (node (lf 843815) (lf 936856486981271620) (lf 843815) (lf 843815)) (lf 6107603027) (lf 3522845) (lf 94568469397532))))))
set_option maxRecDepth 524288 in
private def p19005 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf4c18e46b387c2031a29dc34b0a761342358c02d00f106d60da86af8c0a19962e080608a6f199429b46ad81ca0ec404946a5831a174234ec5a314811a6e0338aa08d3315645584405819a2a8a201c403080916d61e485b48d2b035c1f5469381ee2b3203cc06700f11a3e0c18ad68d1b0f0c56c468980ce2b7a030c04f00c104fe034813e80fb019c03e422180d608820a0c0690281050e034814286b301541ac439380da0e4a1abc05506ad0d6e02a835a823b014408e407b80ce01ea03fc06700fd0e560368394844701ac111466d8d4a1a62331c6a50cc517e635885f88c931a7433645df8d3a177a2e8c6ad0ba116be35685ae8c671ab432446318c6618c2311c6330c4517fe31985fe8d0f1a2434346778d1219da332c6890cc9197e344865e8bfb1a242fe46818d261a322d9c6b30b65189e31386808caf189c32b463d8c4e18f233fc68f0cfd19be347866e8c0f1a3c30346378d5e18da29bc69b0a6d16ce34a8536801f16cc00745af8b5e003a576c18115d929ae2a78a6a8aff153c2bf4a4d8a9e29321cec0750739024e037809289a71544269439f80ea0e7a102c05b0409080e02d8202846301cc118422b80e608aa116c0730459079e03981e68af3153c2bc409180de0242047c06f011d025603780948243016409044d18aa2134226bc55109ad13562a884d48af7153c2bd457d8a9e15f20a9c07102a50546038815095e716942c54af184de2aba540c05900822a02577c13b036d2bb603480f702b604fa568c197024905d602c8ad082e705d42c4817294a312ac528435d833612a40e6431d80ba0d7218ac31d0b0a0c52532c04314c92bae2e385ef8d5a17ba348c05b0d2108060ef826d040128ce0cb80c68baf01cc51940a98bae02a2031c04100ae018a524c04314912ba607883d5018d2a86550807c8bc31a3c2f04ae785f206d256dc63f0b7916d6027806d0b6a2b6a325c6af0c952b96039825d018d0e8603a83a095c703b40e64a9981522a6408e43a380ea0e8a570c0b3018a0a0a103c05b040d2b7e016807c95bb02cc1424adb8782013c194835895b3013c1ac45d98bb202a256bc04f025e047256ac0c105052b4e2e086528ba3174405446978d621a5c29b4a93809e00cc0304a8f81522a3c0dd45b1801e02a454985b0952f01cc54b412780b2049a31cc69d0c71048e02c812295a3065c09046478c4e191a567c56705612a8655080a88ba7174c0544a95856e02a454a813e947f02a41f58a3f0ba12b36017804f01a6056c03085dd02292af655e82fe80f3013c065807900c22b2e2e085ca9593100423784488c3f1ac430f4ac781c62ada562c57705652b0e07682849583195c31385ce957f038c11d827e954b01bc071823b15492af632d862c9577206455cc7c91092042c403481995720424087881895731f9408887b6956f08ec141460b8d26182a55aca6d09351a8e11d817c8ce71ac4339465b8d4a1a8a30ec6b10cb516ee17d85bb0c392ace14582968bbb177435785be95630a2c15d861d0d661a7c2b54aaf87ae031a54fc0df153d047e02c81a3023d07ae14581ea8c1b1ab43064aad83460492555c6050b831a742e0412580b204920f5c29703d60aea554c6b30c392a9e14b86298c5215aa2e4c6af0b912a96023808e954706040ae80a900f62a862e886ad0b8d2a7e0378041011d16d632380a90b6a17622eac5d50151190e34e8642953b01d454dc3d1018d17a634e85e8953317a434e85d48bcb1ab42f24a8b81522a2c2de420180b608022fac68f0be917c635785f0952f0784118463f8d5a18fa54ac5f115271abc2e94a918c0206da547ca8b0c010556038815480c7037c0314a8d8c06295e35785dc83fb01cc0fe422f80ea295a0fec267045d07e60fc801703f9055e03880fb02ad2a2e35685d08d23077c10045b78b6e1a42544c019005207da540c0e700c5186e03881568b7316e430d41eb950218720f4c1e903d61532543c083077929d653a861c8c531a84308c6b10c2116ee2dd8628950b0bf415286290c2f1acc30b4a83835e0bf2540c6b30c1d29fe230858a94fb0ff451b4a7b851207fc15146998d3214da32ec6a50cb919c633886b30bed29e62b0859c94ef19c453ac6b30d3d29ce29b86750d4a1a6232cc6590cc31acc3304a7185960b34148822c8c271a943094a378abe10a408c841c8a7714ec51b440587fe101419f800f0c6a1ab42d74a6f8ad2125c536c6a30d4a1a12535c5a30af529a616582cf00e60784133822c94cf0f7c5274a6580ae03a403144b5866612d2531c07507b20ccc1d1457f8b5215fa530c0af0166122a312c6ad0c49297e2d38a5d85b2162a52dc0b30186073252cc6450bd71a3c2f54127834a049a05cc0b9017e00aa0f2c1e303ca153252bc3db0745295607381970395294e1f180c6877311941dc4a5187aa293e0cd848a949b16ac2bf4a4b81ce065c0e64a4981ce291e02b80628cf71ab433d4a4588ca0ef2521c0ad0176073a520c54f0ac215f251fc6ad0c9d12d603a83d9073912be25a84af0b1528f60cd81cb039a16b4251858a947701d419883a507a20e7251cc46905ba162a51bc2db146b11a42c54a3384d208ba0f3c1e7045528c629e8a2f88ca162a1f8c3f107f2031a516c557085615b2515c5590ad928a614682e10571289e23784478802111a10ec1ff0439) (ReplayFast.packedGroup 6 0xc6c33382df161918565508b968c1f168c2b080bf017629fc182848b0b3d12760d485a30da61db43a381ad0abe04641468ab30df2183c16d86170cc20a9451b82df08020c6c53f87708933238424c87290eea1b7c55986150d0e127236fc1f109ae1dda24cc8e109321a1639b810f0dbd126624c86830d0a184433189050d8a29f43974905821e2acc0f8890189ae1b8a470c7470e3e043c36448d388c6162a32cc41d0cb2103a459c0bd015a016c02c805711a622cc48289dd12ca083c4f88285060a0a7451248b38ac22ee402e805b00b2015c49389011166238426f878702321b92493c5611772168c05f80bd015a016c10d821313820a1428f8bb691a72e3c02d8057124e25644d2821311a5256602d8057041a0864470492780b6015c48289dd041626da180c5a30ac2153c05f80bd017602b402e805b00ae0134535837906fe2eec4ff8a17140e273c47a848b041e082c01989e913620a0c11d82330602249c4f0858b00ce0944231844d089e07345088981132a0f24202430180b6273c02c895906020a744fa4bbd841e082c4d54bbb80ae23d402d89cf017a02b4142820f13d12ee602e805b09f7131c27d4b8f802200740fd4a7f8b56153c05f80bd015a0a0c5c782d914fd2ede53c8561060a29aa5d5c5c30c8a0d5c002806095d703440c6815f088601ec5758baa976b118c0be4bb387820e5419f89918c7219324c7c991041e263a5d8c0c3016607425d7c3ab175b0cc41ce4bab81ee057c0a04ba988a6186a5d3c2d714692e9619d854c9747115425a4ba181fe04825cfc1c907ee12f25cec3dd06760e7a5cdc1bf0ea1200e09e82ba8f8b1f1440187b3021e2052401c10902221f823e2c7c51006042c4224b978d761b4c08886c495432a84378810f0df12a8608581090e51058e338816294bb0b4c2c549118aca166a3d4c5550ad11da62d68a5c87170e2c550838e8ea3119c25e473b83322dea305c4c7122115f616e808d0485087635f821d0afa182c2888b968afb1afc10e857d0c17158410e457d8b562e5c2be837906fe01d403783b70ed108763d487510d860b6403780730486091413881f10f5a15642b586a10d4e18443058ab3043a1cea3d4c6bf0a022e6c5ce8b970a1214143d44b9d8a122e6c28285610f512e6e2b285090d7e14045cb87ac9733158c5cbc5ab0af52d8e2b0857a965b16ac52049118a1a1342484c2510ba11cb61f984c08e27122c2d046f388be1bca361c6c30e251b1e16d806f00e21b1a38cc90912160a7448846fd8d42184455946bf8d7e0ac2379c07500e211fc22d46d78a1215aa363c467038e05e235fc54f0b561afc59686c70e260c4416d807316c51b1e16d8b2d062201bc03982430d871c6408786c28d7f1afc37986c702221b5a379c10b02121cb235fc6bf0de6043c37e4b2d80de01c40b9402385b201bc00980730046297c5968244972b004c01181fa8b7316e42b54b938ab20a942b685b98b721aaa565c02d00c22b2c3444a858ab20a341708a849723162418f41ef83da07bc2a645818b0a1604148854d03de0b3a5c7c0f107f52e3602981d50b5d2e2e03683cb0ba12e2610d89d4970f095c0c985d4970b038c11a8092970703b45c0c199018d2dfe07689318336031a297c19904c20c2417a42a992620d5a150c2a10a5e0aa25bec5f50b9a01ea09fc18901f204fa566c03d15992dee0398267018d2de620684348bbb103403085dd022d128e2518171039d2dde080861a9533014454c4b7580962dce26781fa96e316942cd4b6f84fa0b64042824296db092c0eb822096d70f3c26d835896d306745b3c0fb02412d960cf82c504ce0bd2143c0e301250a0614380b105012d8e11f8243047b05c411e4b6188d202340be4b5f8b56162a5aec0e501252d6e2bc854109a52d660a6817a96af16b425b4b5388c62d4a5aac683092d2d4e0a6845896a3132c015465f8cbe1aa42b64b4f86960ef25a6c6370ca12d2e350856c9693132c264802a968f10b4207833d02fa0ef40d483e7093d2d162a1845696870b542c541bf838a06fc06342bf85160afa5a0c1e104592cfe0348067167b06bc0b14b3b87fe112a59cc06f01c2031a59bc01503ed2cd62c483b4966701240484b318b921902597c16100f52cb62a881fa9657119c0be4adb80660d64498cadb00c124be49884e7125d2ca60208090964f098c1eb851e964b03ec0ba44bf833a03ec0a844b9897e160c25c4afd80f62bf40db4b23949a15fc0e74b2181a200e403e44f382a20554081845689e313c4279854c866f10f41594335866e0cd42a64a9580d6094c54a4b1f84c20c1458b44af82e212bc189830f0b1512be0b784af050a0a1c062808d07f52c76234817696370104552823b012611a40bb82db050d2c6633285f2962f03c41424b15878a1742589c4ab03a12c460168061159601ea587c02d00c12c362dc82a4961700545234a3380b228ca584c0c103952c1e184826115852c1612a85d4806300c40304b03834e0bd2574c261034e2ba2580c1a714a52bfe24a83ea95e30c8c1ab41a3834601645784afd8b92180a57dc3df0639294e1378a5295f3177c2e54af7955606da57ac28b05712b7e05880af05e92b6624a81b6847b08f42c54ad783d60452548c5d115212b36206811695632ac417a432f865e0c72558c26f0b352a8e19183589543)) (q (ReplayFast.packedGroup 6 0x2e0a4fac0d116211a4e09a869293e3118c4f849438782250a478c1a111e1230e01a88c28d9f11a4367468981961a22081c1a1020526562d1899484cb168c53c41e784ca079a4f0c9e10126005c00c822d018a0e7a4f8c14d08b527be0a684590a960b3a15fc06900d60afa4f0c0b1016608b4014839e93bb0f8c13480c693830f742cd49bf96761dea4dac545059126c6281856a8ea3071c3a8425f84be081a4cec025002a07ea0efc1df040926161ee82690a3d25962d2859e8207040c5d4495980ae037c529495381be2ca24a1c325072924ee01f8340911300e406883c30646222457886410c8618dc329833f085e0faa444c03901a21094214833f169a0faa2d8c06901f206242d84781884a10a421588888ed307343b481ca8eeb1e043ba84270ed91e0621684230f0124ce234817c920b0594048440f87fe103a480c279037523c622a815291cf07dc26a48c98aa21da2462c191083204720b7c16f0b15230e0b080cd00f522f601a815f022d22ee01e8aea853f00d4066829e9173131c268467f88ee189c2f6447b8c8a19fc23d48b785ae054a455c5ed0c4e11ea3bbc5570ad9076e10789ea83b3076c0ec85b28e6f131c269470d8e6e239a27ec70d035e1d92202c069080913e627e854109f10a7e0b0829e8d9f02341de4685860e074232cc32907290c363508611052d0a7e03d8af9022d06b63bb830d035a0a7c2bb80bd015a016c28786cd050a0c0413c89bc853f1ddc0d68577061a08e605d80ad03a21d1a0d6c2390d9e04ac0d64239835a02ec18680ad0d9e074402d8059026a24ec1098932835b02ec18680ad0d9e074405f80bd00b6016402b81ad117222dc456848b0422083455088af1156118c13f8239157e05f20d6c0bb061a02b436781d10eee107c0d683e700ba016c02b81190eb61e04342838912ca232c45e88c5067a158426f829d053e19644d888c29167158453546cf8d9e06b236fc2d70dbd1b3e02e805707ce0e24367834b0dc51e160198061068218dc2df430d861a1b9a3a3c05912090c3618687470a1e240c08789b68e8f1ddc18685770e8e016c02c87798256251a3a3c05b00ae236a351cb3100f50c362d5854f017e02ec186874709162a842bac2db11a50c363bb85ab16c615d42a787850ef20844106830d017e02ec02b8011003a04a455088bb11661a8c46748bb817e02ec02b8011003a0c4446488bb0d47122c0fb846314bd0c3600880bf0176016402b801d116e22bc4558aa109160c3418881f708c61a8a3bcc05900ae1de445c478580b2084c107877912a60c4409a893a8ef31de402d80570256239a3bcc01100ae00743bc8bb903f604ac46b81290412232c18888f08ef304644a546598ef21e1c1fe81190cb11dde3cf85ab132a1444371879f0f0a1ddc02d8011003a24040fd894312b226744d349438416083c4a18311135923fe28783008f3f0aac34e47858eee02f4056805b00ae004400e88e30d3a15842d185790f3e14443c2479f80b6015c4718059116a004400e851103f6235410488ed060a0a7447f479587fa103a3c2c1fb11aa08244c24777835a0f9c02e80570f2a0e323aec27905fd183e1918ada835b06b430789b50eba15842d185790a221dda3aec5610b4615e43cf8511017a02b4142878504f21d74210875a8f0b017402d8059137e251420a87848f3f144428781ff0f3d26de0ff8738936b15840d685a30af2183c05e80ad00ae004400e8511050a07ec4db89b50412082c47649b7802200740fd8987815a02f4142805b00ae238c4c389a6936b015c46a89b5041e02f4008801d162e14440fd89ac9363166427e4985850a23b24a1c05900ae250c46a812f1309269609688aa931b04b4457495980b6016402b88e3129204bc4c6460f8ac225640d6805b00b2015c008801d0b5615e4307879511c6252428881fb0dc6269c097898d133b0c444c3c21513851e5e02d805900ae04b409c88ac8f2b14443c286e308521e52307c5ab035a15842bc860f0a1e1e5c4a5490383fe1de2307c9590b5606b402b8011003a261c48185610c1e15e4476820911aa14440fd498792b206b44c3805912c616ac008801d0ac2083c105857913de26d418881fb133a142c0978300930f25640d6898692a3083c4a849878b56261c4cac5610af1261e008801d0a2207ec307820f041626b24c0c637067d1e5e180842903fe1e5a4b2c0bb015a015c0d881d1119125660d6869c929707fc3c34901817602b402c890112b204cc09d894b1269256648080bb015a01644ad812f1296265a480c0bb015a24044a5cb2d03a12406480805900ae249e47b813111612416477890500b2015c483c1291161241602c88ef1203015c46048ef826a04ac49a48bf83a20b6c0e648b380ae241c10888ee8e8f016c02c805711ca04ac4a54737841223c237cc2dd16c11b7e231814d02ed1a163c081b10eb50c060ff86e4835b0c042bb841f11660dcc0d64683917a084445f4667817a02b414244998426086c4c341ad9166168c2b0854f017e02ec05682ab0c1e06b424c82eb05a6167c18d848b039a118c52e41ad893a168c0d481ad05d60b4c18d449d8d0a1dd20d6c1a90b461b7c24b86830c221be40d68667021e127237cc6c515661b2236fc1f1120206a40d68667021e1b7a333c72f0e521c7c3788119051a157c1fe82db146e) (ReplayFast.packedGroup 6 0x33e0d38958806f033c01b44a381c2128a54ac5a315292fa62318be88ccb04b433244af81ca12ba60bc03b14a70c8c347c40d06850aa60c18bf2800704bc52985eb0d1e003400182a8982b09f413d80c69817169422f8c0a952b15842cd826f15292c9e59385a0982707246064c11872e115a607c26316fd303617782ed018d302e23f84bc981306bc24d4c0791ee04ac4ad4c05848e091413d8230877701bc03a83ba980701c403a845c9803037c04948af826a04a44574bff85b6071c5954bfd899607cc2694bfb832a186a483c19902e5219e219886691df23bc48388c08b0b16140be4bf580ea2fd25fcc1a705952fa60a58be8940f00e45034bf7833e186a59bc025166d2fd6198802a97e703d408e4bef918e22d409a8938918f04a409588c697d7099c1184bbd84d6080a05cc4630812052c05c85f508b902e62318beb08b20e7c0a580b8942b051c22c4a13805e01824c1c98311a22ef44d040ff81fe1532356c0490d59260e5f98bee84b3285450989d113ee282447b8a1f13060964273818b0b692fce10a820911b52fc647d89ed041e27525f7c9bd177a23aa5cbc467172d2d3e2348b4e97cf2f9c4de821311d52fb623483ba97d7118c22b4be9881211625f3c2110436236a5f2c2dd010209f41214be3880e0e7a5f0c3df07191fae5f0842308621faa5f0c87f08561f92396c5630e59112620084488e5b16a421e850f0af10bce2d4843d0e59051616b82f3028a0b2a2c0c2f10b020b221fbc3f707de031a5edc1b1023224d2560cac107d522162ac8884979b198434f44498abe04642244b119792031a224cb1108912f160a28bb38b462a545aa848a8cdb0a242af866c971f168c2a78ba696ab168c13283e315292c465d9841c94e30f6c2454a6987ba2e941d149e187da2e3a359c05d0d6526d60a68bda9107220c428401f803e20d23fbc10f0fed239e237849a8cc71004237866315910cd619a831c8f3314444ca4591818a09a42c8471387c6122a2c8c5a70e250b3e5d98a26816b0f6c1d0408994ae190200fc01f0f3216ac5e280b5029a118c2c882cf08c6053416b854b08ba0f6c1cf8019011102d600f879905ae02d23ccc01f0a221e62441c883021e1fba3ccc2ab1165197e200846f146d102e0128029081517d61ed839e8b23053423189e108b5007e00f882a873316bc149c635068105e62ac865f081d003e2fa800e811305dc0bd80e10125007e5e2846905ae007c0a681790b220b2c166854b052601cc22e8399011205ea2c6c397076905e60bc89f0803f0d2c00f43bd85220b220a4c0ef150d007e5e2846905ae169c2c683bd0292020c05d801f0f320ed41f38a7103a20abc09e87470db21bac36d842716a9163e4ad822993a20a744fb41db93a2076c47b4149978a11a416b83bd029201bc04485450b1e08a4164414988d20ef40a4806f01122f345884229936a02f41148b1082930b5c2a3854b081613540a48a688b1b00a400c84c911cd02d62b082eb17a209941f1848b016a16325aacac908de2d525efc3a117bb0f6c1ee887a859f0b5c167817702f6005c0e1809297b70b5c53882cb033205da5ecc2cb059a01cc1484bd780e201cc1664bc787c6293a588c2d7052200ac0a482ce85230a44149802a94e305dc0bd80e103a10ef61de83ba8b1b06845e3458184d216721ccc14d05ae2f141cc858d0b2216045888a7097ab03142454bd3822e2a340db4bd18b4e0bac2cf4bcf86620e7a5e6c5510522132c2a64bcb88de2d545134bc983860c6a5e3c0c1034e29c25e2c551174d2a9e0f88aa693c3118c4f7817913c1198e33a8663146d2ece331867490f7168c5e244f585a613d42d3887a859f0b3c1658267045923d64e7820f11e92d4655a856c936b26d41164b4b84e22f1a543c469150d2c5e5d98568936b132c58b488585121a5c5a5487b85d626d21a7c4d709a60d3c5a8473b90f622120bcc2d708c20e5c0a689ef08b2151c2a58a690596135413383ab045a05e45e4801d0e750c361868a2a9793020c0bd4bc783520bfa5e2c5610b352f0e3ca884e852f0a2414b49ef88c60b5c4f74ba586722e92449c423085a224a4f0c9e116b30b5c5ac4bc187ba031a5dfc54308b12eee2138810977310844384bb787a20e7a4dac9b50b3d2076211881c861b0a241864bb38d4219cc51343bd87460f441de4a6d893629b42b44a7794ee112a5d5c2d916352ea62d18a9496ab19cc5aa4b8f87ea031a00fc01f171d2e5e2a785a90b152af655e856c90f7109c43d4b8f817e0e8a5a3c4690d421aa430e8687168d2e1e2d289109707169c2cd4b6387ba09a45b144ff8aca13fa5b1c23100520e8a44bc423112d2d8628187a896bf0d2c3054b4d833a03ec0a94adb867a135227ac2eb15b5131e28584c709e922e628588b889eb158c27a4b2d803207ea594c5390b152b6e2d38ada9637153c5af4b1783c2135227bc50f09ed2c4605e802a961b0fcc21e84b695fb0d2c26a4af9869e07d426a4aef832a031a575c25d05092b6e2d0859f0aca261255fc0b1015e08c40128150952b15842cf4a7f884e1f720e7c195039d29f60668afc94f3062c54a4a6b81c62c6a529c0d71755263e1928bb2893312644c74a2580a62e1a508c0d315dd16d606b85b492b301bc4ac48bd81ee22f201bc03700f9281e068807a8947066c25149ff84c2))) (q (q (ReplayFast.packedGroup 6 0x56c0698b1902810a3e0c8841317e50a361e68af084a30f0c20a8af084530f24194835683bb03ec478410d812200641cf4105805e177201dc30b0606162a00dc0e507a20ea404880190739003e00784eb0e5d003e00d849d00ba0164007803b035a168c4ca869d08da167c08282a3020a06b424e805d00b60d54249810d0232106447f89d8821b016c02c8057116a25244b18b1f12a1041605d80ad0d0900ee24e810d020a077424e8119021a003c05f80bb015a01740e882af0d9a265c150803b035e122c35d86df0595077624e810d020a0464007805b05960bac1588228821b109c21486ea820b003c02c82b112b5003e2af801b093a02f405d804d083e10fc0d685a308da11cc237859f05be138c08c84ed0d721ccc39483fd04a20bd438f82a5051a186434b861f0c3a1e54086810b020a0c9c15d82b90282077400742518036127405d80ad17a2074439182510dbe06c420b828e89db138c0d6849d08de043c3b8801b0b4606b4236859f017602b455084ed11c22f440e886de89db118c05e80bb056a0bd416d8b1a89c7168c00d81ad08da167c24e846f0db6138c30a82db08c62c6a271c49d08de1b6c05e80bb015a074417a86df0c290a962d3859f17a20b7c38f828d05490b2e36286eb05961b22238cba9087d105e214805d00ae18ac316862f0c3a196c3438a2d0e8215dc394879517da127a1aac05d00b224e420c899a85970a2c21385570eee1a84308861d15661b4c0f883fd0f2a1a5c19e84c309aa1b8a153c567087d0a8e2098411092224da0ecc51103f60a144c1403b94361054505401b8ac2006c3ba801b0f361e2200dc03b003606b452e8740803700ec00d85610f11006e2b0803b003615943d38543055a1274237879108da02f405d805d00b60164151895713960a740ec82f516a613f452189928547016c02c841903fe251a150c05d00b2282420c895a8077006c01d87230aa615043ad830d03e215b4350861d0eae1e5419e84d50ebd00ee150803b093a0a8c36d846f0db10a8e2a9849d0ada1aac3188567003602ec056805b00ae06c40e882ff055e2304107898885430a842b3801b00b2015c151846314860a9c21f8bee854f1aec08886d28547154c24e82a10ada1a8430f803b08da150c22c813d054606bc16582a705c20d52165c01b0076150c23682a3093a06c40d78567017a02ec15786bb16a60bd436482e103b10a9e37f8b530e950a8e2a9856d0d5618c43ae42a1807611b424e85530a86013435c8a2b0d421aa435585f90c3e1a1c318872f08e611bc238873305420b7c17282e10e3e2d4c37881af093e2af406e85d30b920a8c09e8b3d006a01f2151c5450a8611642c482ca85430a3c5a984630e3e116414cc28d10050a3e54186f083b3017402c8955083227ca01dc567003600ec15782390db100ee0ec8553093a159c00d856d0d521a1c34f8617055e02b405d81d10a8a01742b2828f0d8a1b34372803b1812164c2cb86bb05321b241708c1b13fa139c4f9429988c626d2147c567055e1d1a128c05917b61c8a0ecc01b015a02ec0e88567017e01642458565055e00ec4ae81190d8900ee02e805b00b2015c4ae8a0b13a623e44cc8417025e1b94271888480370a846108539093a02fc05d85a70eea00ec245859704a2006c2a9856d0d521a1c29c80ad00220a3c2308a5f011e1c240ec849a851f15b43548687015a0044048849b03b21bda00dc44f0035094629c82db0b4e234a01dc5531842127414785650eea15b4350861f0b4e0a842a18299007618542318459027a30642d082df06aa1d3a0ecc05b00b2056c0b087188077154c2b2856d0d521a1c34f86170d420a9c16f84970936036c27686610c2e19cc30f8611009a0a2415182a503fe1e1c3a68401144e2b245598af50836076419483c9007609442d844ed94f61e32153c5a70b42159460c42998b4e1594175829885430a3c24e8c21054e0a82270c4f508ad0a9e153842708661b62153c61508da169c2a9856d0d42187c15384e109d71b64087876c89c311bc08c86da854f15942a1846316a6116409e8c190b420b7c153835502321b221aac28b05750a9e3c3874b0a061a62150c28f1842154c2b282a10f0e0a244a585070b720a9a150c5a70aca11b4147849d1842109c1448b9305be0a6660c85a0851f1cbc24e828f184211b42d384270aa615b4353869f0d02185c14c89b70aca1ce42a982a7054214cc16f85a10a2a141c27542998aa6159439c846d083207fc213856d0d3e185c353868105320b7c175871f051a0a8a14cc5a70b42145428384ec851f308424e872f084e154c14787770d3e1ca433083fd08350a3e24e8c21136e159439c872f084e154c02d80570ada1a7c30b866106aa107414788e50b26165c47488dd09c20a642d943558a6a105c153428f8aa6308424e872f084e159439c856d0d3e19841aa86b9009a107451b811b0e52109c350869f0d5218743438795093600cc06980610b7a16bc14784c50b6526de2b289b6984330842b087409843158452ec77d021e1baa0dac0d30369006e05d801b14ba162c16d815096a310b45a84c1f80ba016c4e5841913a5307646d84e711e5306e14682e10545306605f80bd0a3d2fb619e83e707111e6e3ba877d08421e6a586c46516190aa609482a892b302345f642f388ca0bca3a8c5ad0ea1) (ReplayFast.packedGroup 6 0x1ea435486870d4e1a042aa83e90a2e125c41383cd05ba02342748531168d045639e873f0baa18e42ef86911326214c14c883f0a5206c40d7803d0682003408a4691876a21742c6899310a6212421687a90d4218745e145299326214c14c883f076a2174424842d0b1a1ea43548687093e15542948abc8b1b26bc1dac5a3076a210a281c54f14710ed655c854f1472209a14cc843053221742a789fd08d22ae214cc3b5053214f450a8842876b213c4c98853084e214442189a9133e1b2435086a907ce19cc3438a271592239c1c8885706960ed40ad88068533210c427899310a6109c4d4899f0d421aa430e86730d0e21243ca833d053221444738a2715921b240d48391027a056c1f38b35163a201a14cc4611326214c4278427133e1a84281884907fa1a7c330861f053211b451b87c88533169c2d082df05d6116414c883c8a07213c4c98853084e266c4fd83bf0a36216428187a90d42187433988490f2a00f4421884f1326214c42b86910b1a289c428499b85da098c42188491326214c2d3884f133611b4237859f10a214e450ac46113fb297c413499b9326214c427855716a206a44cd49fb93b2147a423c5a7108d27ce55a8776898f078431542018ac6131c27d82010e6d16362308b5f0696147c1f6858c93b3215c5af8842871b0e3c197838c938b143c5cc499f96c2267c42c49b788ce0b6c57949b585b6119c0e381769367119457949938b4a264a4d7c50910b926a6281899f96be215a4cdc31b05b2209a4ccc5510b15264e3e4884910ae209c4218551021628e4403499187ae23a2266c4cd046125ae07681d0825f26244a3812f11b5258e4dc82b7138d211e423859e89c700e419f84e300f52546087882c80070f0c001493b830606da49cc13708ed166e09b8acc854304d415044838aca120c28d859a926f0d2c26b48478b4e0c6418b86e50b391f8e1358b028f8f02c458446838d061f8c08581110f8d1f8e3f18109108d027e21a86690c9218fc3028357014e027c0db4935879a124420883570e9a10d2498c5650b3d249e558859e923704dc23b8a8d1599243e07b81048f5b12043d64907807203340ae8b7d028122de1758b5490f30b740bb4781916e0b22217c781085e10c4219887884db01d402d826d178122661e883a90741220603a83db126110be3c0842f11311fce1f98a44885f1e0421788808fdb065437845898b120c623efc7df0fe61f9c21087ec91ff068453848fb980e04b409c88b08fbf1ed444b87de8f6b10b453f45038a0621622d8c5b10f6923e61e281930ba123a61378b80919f036446748e585b60c6a2c2c5830b0923760cf890691b30ea45ae8019176d235e06d8b1491a301245fa480589521d3a359c2630d6501160228a4684bb097440248cf849e1752466c3c3154523060c288c09197061c5c548c185f206ea451c0f111451d3e1ed874e8287050c22083a2916b13bc20b48a384c62aba412c0d302760182110c2550441205e131851e901307bc118447b882211ec146480584660a0a401c3c1064a0e4a400c325127503fe07e80fe8fff061412685d089fb01ac12985d486730f6c19c43a5874a13f23dfc45514c51eee16b89328f6b265c460813312691ebe3d787b51002043c3ff47b58212042c41247af8f7e1ebc08887ba8f5b118c50a43b588d20ed21a8c32316d5012e02583508f4f032c565479b87c20c723c4c00d06ad1b3610689b313aa082c47d420d8d9a084c10688d08d9b268410c88da8d071ed440b810f100912665f38bf0842f126434188ca84231b3410b878904221b3410b8789119d085e36682170432083446c42118422233222ec07500e601c416682d10b12152c22e4791945629d4514478d88ce2bca3aec5090eb91e26109821b0432267a1ddc34b07751e1e0af891a8eeb01cc038877185a60b323aec5010eba22cc3d6475d8d7e0aaa14ac029004e0a523a5c2dd0e951d6e1cb847d08ad1d5e06b860e8e9f115452746298ab218a414b474d8c7e19a23a5cc1516211ce624683fa8e6718fc31a471f87622cca351c0d10d4608a238cc0d715251c3640d810f10111c2601e8a5288a327544af829d13f50ce619c845107451bc607381cc8dcb0f8c60746db83422fe2366c6cd0e1a235a366c6cd041e082c4d746cd935208544e240a9809e035412580a88d93155c2378a6e8d7703d40c18bd28d73117c23381528d3316241214691864a0e4c342c991068119f60208c0082f310b40bc45dd8ab21b5a2dcc67d0b72177233ec1610bb9196e0b0815b12150aa620a82a88bb3061406d85d88c5b147c1f1859e8c5709a411845bb94520b842dd46198c3226cc4f6820913a9186630c8217041a26f230cc9ab042226822fcc5a7181a167a2eec91d02b6243a2dcc15f12d514162848505114516c6493813b025e256a2b6c02d00f514d607c811c8a6707bc1154515830604bc0da44ff8b3213fa283c24d151d13f61e88bce89eb069409244ed80d601a448644eb93960a744f944e38c7a173a24ec5a9098111de06d8ad888531a4402180b1148d105e1ec833306390d5619885f48677117c23f8458864f09b4103430b8a8e116422e833b0be90b2e23b81410be219f215dc08d169d0ae62218970854b139c26e8a0c8547065403880ef153508160ca815082df05c40b741e983d20812150c02f01ee)) (q (ReplayFast.packedGroup 6 0x31a104c00f07e100ae007802a83ef11bc4f941d988fe0cec5f1845a82fb2d1405d411989e6116a089c00f011a1be43678959054605ea085c00f0aca120c2fc40ff846218ac133859c817f023412240bd801e11fc3798691017711fc5b840ad97a2150c22f84e080bb11fc2d284ba80b7003c4f78b53044e20fa02ccbfb02f9015e1628154809b1064413401d81da2baa008c0ff0241003e0078011015a016c02c8057009a1b64396830100ba007420a893d115a0864371851112990076056804d001e1cb4180801d0022016c02b88e30dc6269c10c851113bd017600880ad00ba016c02b89a311be0864371851113b5013605e801d015a01343cb80bf084a143c05d40bf801e02b4396894a809b013400e800f00b2015c5f781c70c2902f600e804d015a16ac2bc8563017602f4087872e817b0074008805b00ae109405e8210803b07640564011801e02b4008801d03ee041c30a40bd809a016402b88fb06222fba056c00f056202fc37380bd00b6016402b810b015a04644a38213116102f62548746815b013405e80ad00b6016402b810b0232251c458895f041e082c1bf8379129e25043a8828304761fcc089410b8eda013402c8057021623bc0e386fe835b251c09588da817f085410485dd0d3e156402e805b00b21b6436980bf07fa256c4e88a09053606b418084190b66286c26184fe842b1bac104c05900ae23ea05fc42b0db2108c36940bb92061db402d805902321e5c4a4404d809a02ec56280be82271d9c08586f6817f085c0898057017e235410a866711d902fe104820f0cce02fa104c9870227044c10b841d017a016402b879702722b0c13f8209134909fe02c80571319085e00e8011066e07ea089c41d026e0b9205fc41d00b602fc09989ad0416270a05fc05b00b224fc10589448177007400880bb00b6015c05680bd04fe044a05dc05b00ae02f40568285083a013405f805904f20acc05d88af042d02ee05d80ad03a2041c0e5441d8dc60cde007804d066e1e641594337866e013220dc3c306ad0cb6220814085cb016402b8139025a22a210ac05b00ae085410488e28473109c4f941db85ba0234123411383ee0842083c2dd172d026e04d8060809b08e4369804d04721b12026c2390a6602fc00781070226044402d8059091a076c20f86eb0db2155c3bb83fd0d5618c4026846d05ca106c1968c1f128d0cb603085c30c0e1ad402e8059065a029c1e681b712ae0a7417e441b81a6035455e432d80c2170c2e08607144a0bf40c381b685cb017402c805711621064479404d883e1ddc35586310d3e19842ab86b5091a016c02b841b083a013417e82fb030603640db86050c02170403088db061a22141968b8c809b1ad4246805b00ae01340c7829d11b6307c25484a505ca26244e780d307862a420edc48d0dd61b6402c80570aae108c4ad88f703b6060c06986af036d076e02d8057157a09c40ed42398a6602fc05d80ad00b2015c21888ef0472072c259810f0e8112ce02c805711f623bc25684b30352043c3978119114a2a1447082d70b1510c602d805900ae10c439488fb083e1db418681191162082c4a344318a661df2215c43108561db20d6c1ad00ba016c275829d082a27420d6c059035a255420a89f6835b017402d8059035914ce34e81d9887a003a0d6c4eb12c102fe05f80bd015a016c02b8011003a06b43b281d9116506b60d68761017e02f4056805b00ae0a142aa89830d4207c430882970e4506b60d680bf017a02b402d8057050a12620d6c0bd015a004400e850d050a07ec05f805b00ae260a05fc533017e06b421e87990ebd02fe05e873d0eca11b443d80bf0a3e1cf43b2872d001d14ce39e8764858f1534163853290cf099c38f485d89ea2ab45d448598696134242bc07115dd214e5c182f490a300e4427c323119a1ccc1a0484b80ce01b448a42d185a2186a3efc3cf06b510be21787de9093103449a4343881a00f41a148438a9a20fe204840700551e06260819b096d1a462d2896509761a4425b42d18f020b4241ec3dd073d209e2c88b311641201e03989dc8d4b01a435246fd8dfa15a2164c2d305911f2e51182a513a91f262ce86e50b3d1ee60b98bb502ad1ed6035824b0ba91ea61ee8bac8eb706840aa473f89862b6a2aac55513611cde28687368e7b159c15641d583ae07544dd470d8e7a1c34085810910951cf63f387b902221f2a12bc43110cd094e12b825313711c7e2a2853f0a96202208fc0fd023d1a9e2ab840108de15a45e6841a8d2303bc4c842a183020a82219c4330f691a0616d8bc8815301ac054467f83362c4a05cc0250171145e06085168cb3083c5c445b7879219622c8c3c315e1163622f875a8a6b032c587428f825a0a3a146c4110519125e23284968a6316a458644838b4a120a276c06709d9055e0ce81568a5b039438f452985b2301227bc56309ed02e600a80b88a2f0bb42c844e9825a231a24bc5ad173d0ed633f8bf2857707e40fd81e10d310a66070890484ef115447f41b3831214d20d8c269168106ae1358206822b04544ec8858822b0a6441f899310a614a40d881ab04ee06cc08a42779326214c14c883f076a2174424842d0b1a14a442181af100e1ea435385b704ee1464296885707ce0aec41341b19326214c14c883f076a2174424842d0b1a14a442181af100e) (ReplayFast.packedGroup 6 0x1f2400e486588d2216e2a88a5e902f0d2c4ac47fb90b6223c08787fa8b1b034c5484533887a14ca151c47f08ca169429e85870a72116405d859f033e09bc2c682a3010a2afc60580ed04851bfe1ea86fe8f6f10f429883f30f6d16760358b0484d30b6c2a885a7146908062b088b70b46153c13488b906c20802134c2eb05a616745e886e3102e02c4134831b048605bc51e48578a1218a213cc27910511f260fa81f30055126e24d87c890ab015403683c90ba9212e2e58639108f0c8c1a044298852182a213c427162d210e2a88a2e907f0f0434a42c385862dda417c06b12111e262f2863f08320f343c488c4904f00cc030871901a6262a0f2c40b03c9208e0918125002a02bc52348218332066c5d444e997de04e4274813711511fbe25482050fdd20760628adc90232e945db480f92d603045614807974a0e723ffc1ab064e09923d6c583172114a64e583cd13a509fe3d6887a81172ff401581f504fd005e00b81f5011614a2265c4cb03e613523fbc46117551e1e2a785a3147111f623e8397023116262c1858887eb02cc1fa87868b1b1194601858d018d16062438c10883b13844e041458b4e0b6c17581450b022f4420e859c87c30f7c1f085a08a37121c28d8910805300a45964093936a024c30d47f3804e054a373c5590dce1a5a3f8c1ff10a9044e16e8112890316b424046c387c61b0a214c37d08511e460c0890685f70bec5db46c7977e2e0a34bc3ff10ed0e6e363846707361e4230ec295174915a6038807508b510b616e8484881f13541be84d28127024c5ff43ff90d61fc402d8551136e0ffc216889687ff21ac28485590ad21a8408a8289081e135426186970fe60ffc439440f90d60cf43f985090ab215a4350861d0f2a103c43747f390561fc42a8846314be016a3f8c86b022a044440747ef88be11621dac19107691f5e0318a650485157e1eb83d50b4114de2af8536850f011c14341ef83de03fa3eac875177221b229bc5370cbd15762ae855f11351f26411881b084220823e3c2ef02a11f0e00b808e8f6f2f841c647ad952a147a0fec5d703fa167227acaad09ea167a3cbc155033e06842cf442f887e10ba3c8c7ad018d155600c802900ea15541d04787863a0e1a3bec3e117050a1619b828482672744099894689b7136c26e84df141d136e4e584db13ad196e0ff865a8eef0edc23547718196034c48e429d93f2257414e89d28ecb02c406081cc8eaf2b540e6473f81a606ea0ecc45f03b11ba607783fa8c2b283c4eb84df14451216231899885f7009c0a8405d88be0172122c07300de0912170c5a50909087e23f8b8680b71fac02d41798212204202dc6150f8618543eb805b0f6e1f94088811480b714242ac85690d5618c402d87d505c21e4417d821f04e215f43ed405b822a1f9416e86e90a1215642b486a90d0e1a8430882970e5207c42a8878d0fe2016c3f783ff02f21cfc4424615957618543b281148c2b04543ab85090ab215a435586310d42184430a810f10d51db6087888a8eaf04540878864817f0e141b6837911d6279c3ab89e4803b076c00e80be8ecf150c4b247658f86043c41747298fee222a259c7c70429053e37984b2804300840a7448188be1202353c4270d4d15b6065856c8d93109c364472381b61c8a001c0d3000509fe264827e80af067c02b467f81de19fa05cc0270171132626487288ec301a442546658582219a165c18d0595142e01786648403142c100475f8272243a3a5c0d90ffd1d1e0c388d688f70f3423d472387862bfa082c13902090ef65eb83bc89371c8c2168bba885f10bc50e4087810624ca02dc4630dbe2d640d48087093611b402d44b388fe120c2d28b870a3a12ca143c23b050d1d060928aad032e0c6205ec56501790a16593831a844b0f541eb8852829f0b540138015077a0a14112814f018d196e32d878712cd1cee449873a890307042404485890a051c23f89268e7b03045ea472f85ba2662394c34909a113ee18c80ed050512f605880c507f5120624084bc88530d9421484fa8e4720744094713882e0eda049c01501251bfe0d380c68def0f8c13180c6817b117c05e439b88fa115c2c6875107362eda20ec3e308391bae28e851b018d1b9e1448aa6822711a408946bb82521aea260c46509811b962d681c711c907de21381f682c7058c22546e38c5a167236cc5a103320bd2026ca0d125a288450c895f009a2812369c0b30186072a362c00f0b391b0e0e181bd149e003c0a687708d6b149447e44ff8b4e0c2427f46918d860cda242cbf70c3612144b2405980b205ea333c59f178e1672330c2b1063d185614b81f10c2914ce2b0853310f5185637c8b4b03b502fe16e80be8b0b161449388dd0b3d17e625981bf018e039459545dd85d6169c5e887130b3902b623f80ac801f003c40345b3801e215a2aac00f108514ce007869089ff003c3e444eb801e211a270c00f110112ce0078b9a8863003c54e442b801e2342212c00f1145108e00788e8883b003c3a543f7801e2d221f8c00f0bf10ef600783bc869f003c60a4337801e3032180c00f18250b9600786e48547003c1fb429b801e2782148c00f05210a160078bd884ff003c1a74267801e2b92113c00f16fd08660078b7a842f003c4ff4215801e2ce20dfc00f037d084e0078b008417003c57440c7801e)))) (q (q (q (ReplayFast.packedGroup 6 0x236c06f8a7d123d03be0c28183138e017e08f8946806f037c01a891e805b03844c480010a92151405788a7026200444a3400381c2262407289cf00be03ac08d8947030603bc4e884950006272c1b180370b86181c50881610059000e20a800282430a844b840ef81c2262408d89470306017c075804f000203944e780c906c2272c1e180ef01c601244de812f0b821ed44dc81ed024201b403489cd12e2040421541218002017c070898906c2272c07780e3137a013c08d8947030603944e783c3019203ac024812f0b821ed44dc81210cca271a097c05f0002260c01b81e316e5048602f80e113120d844e580ef01c626f407289cf078603ac027874b0b7a0de401b411b800202bc07e812081d7038400085490a8a02bc4538011025d038600085490a8a02bc45380e711b603844e480eb002204cc254843f06f222ca075c0b3016202bc10a891f01ce046a070c0b3016202bc10a891f01ce236c07289cf01c225c4075815f13e903ae05780e711b600042a48545114e00443bc40e1815e02c40598215123e03944e780e711b61a243d385c701c218cc2548a6104ee01fe220807e81c32da4099407f9286273201bc8db0a6a00b648f80e30931000610d891f01ca273c07189bd098e03944e7822713960f0c10d891f005a274403f88db01c2262407189bd006e09d4412800101d604ec02781850e96074213ac0e5139e086c48f802d13a201fc46d80e1131204ec24a80e3137a00dc06485c30c0e166446089c6844f089c4e4821b123e039443389ce844f00b44e8807f11b6086c48f80e1131204ec07289cf092a038c4de8037067a06c441385c50cae149441f89d7139a0ccc57d84ef071d086e03f88db005a274409c807f02371e9c46d40ab8782273203fc0e5139e01fc4e580e9014b26f4295837113a901fe07289cf01ce262406f891f005a274403f872280af1c8c32986390e1100b601680e9137a03944e7852b070a2752016c21b123e046c4e58037016602c405588db01de262411389bd014a015c01683230d12172c31c834081df247c46d80ef0b96230a10dc11b01be038c07088db137a0a440d889c904360de44ea41b181c626f406f88db01ca273c4e583c3019202cc058860f09b2149428f89d6823703944e7836d13aa046c48f80e302bb14ac4de411b914e02cc01b836d13aa0d8407289cf02ba26f40768989036214844eb811b0b260cd208dc9c901ca273c03b89d5006e032405788a709e20ce44e683b707820fac2468a6111661104229850912e221c45d087910236251a0d8c98900ff19442e488c2806f03944e789d3006e124c247898913a203b44de807f139605761b680a581ca273c29589d480ff274c05780b1016603944e784931312085448f80e711b600b402780ed137a123c4e883c501921a242e586430cb209d434d84730b22015e1bc89c8806f274c02b89cb014a247c01b898901ce236c07289cf078a03241f586510b921a2201bc06700aa03944e783c5019200dc3a38816806f06c407289cf078a155446d80e9137a093412589c7137221d432885c9019200dc4d081e10c560b140ae807e8363275c0d889bd01da262407488db0aab03944e783c5019203bc32983ea81df170407741b181ca14944e740a580ae272c4e980e5139e038c4de80a50362131e29289d68363274c4e680e11312061c07189bd01be236c07289cf016602c40d889b9049616d426c851e8363038c06f80b1130608dc5a040a581ca273c1e280c907d603844c480df11b6015407289cf078a0324327887301c626f405988a7049a093c4e389d7014a0e7c5ce85950aa9029607189bd049626e412789d701be06c202bc9d31046015c4e680a5123e038c43289bc836302140d88982814b274c4118057139a02942e585c110ca26f407680e9098d02964e98823014a236c0738876814b015c4e680a5019221944de80ed131204d40b08af70a6905760ae897080af03944e783c510ea194432585c900ae26f407180ed123e21de461898880af03944e7824d0496271c4dc8877123e015c4e483630cb20d9446d40579286281c220844302b2015c4b8487784e2037c24c80e5139e0d8c40189c890eb03944e780c907d5219e07188671379208e07289cf13a6208c48f80df01c6038446d89bd10ea219441f89cc90eb236c027898901ca273c1e280c90c9e21ce43786a510da04ba437c04f0ca6193c2e0874700020182432c0e5139e149429589d7116a2752411c0e5139e274c1e280c900ce208c4a38051032228fa411c0e5139e274c1e280c91046262407388db009e2194352886d96d225c2433c52b06c62752411c06701ca273c4e983c510ca1d1c027882311b5219607289cf0192205e32783ea8f9301444a3471f8a4a26f229dc187030a274c075c599138d039607588db01e226f407289d104360dfc4ea44c791b62624077c1350a69039607580e5123e03bc4c488db005a20942df85c901d6236c072891f00fb00b4064807c877725c41a4cb69128d0a464c4813511b5074630080d5092a24020a5c551146905262d585110a75044e0ed84c70af9022e148871e803b1be400e855105ba1e3200ec865011a11a416e83bb1762205c08983a302920074045814b02f500763678865099e00720a4c86508d20eec33f8be90f91044e43283490292074406081128f93) (ReplayFast.packedGroup 6 0x271a0dcc1811272273c069875f139228ec22082a0836b060407b8947036a236c069850b0ebe17cc4e48141088228ea0dac94701ee004c1bb89c9159a176c2f282a903630dac4e541ad81b22b9a0c5c0f5083222ac462417b891a05ec4c484b10316064459289468317274423d83a5139105ee03383cd00aa004c0008187019a058454881b70492181421885e9033a251c20c8bf282eb00d42468013031a057c0b489d1096229f44c4416981ee0f3400984110596110451d89c901130a340448acc827f10641a4413182620d9409889cf11b6035c017801306c60d8403089d50b7a170c2f28607027e1d74000852b0a4226f435989d6827f2744246813b13a612e41478197128d04ee00981a5033606844a3898912e2056c49d41318262273c1b6852713a904de00987190b8a195c34a41338e322b4c41f41319392273c4e8840d091a004c09888db0e3217141c78657107e273420b850d0fc104c64e489d1081a004c1b889d50afe04be28487e6806700cc41240eb875627341e0836506c6236c4ea80d70156193c2e8824901d62f9a096c44114c504a61bb88da81570eac05583ea81df060c49d841501de180208fc377139104761bb89ce8237170429a41018492031a07ec3d50066272c3ae80510026000406981830a2a2a4c30785bd09b617bc2e885990492271c06382e3034204fc4b840f991b6004c29a84990d9a2a9448f40ef8c7e17941ab800d023900c60c380db0026194c32a886f0b82181c29a80310e7e247c13989a1154a26f2002c9d506a6236c00986430b8214d4030891f000a1264366868d09b6098c56340eb958e1b32074c495091e262453389d281cf1c6419280e5930216fa05bc3d507f501163a684368027004c022405f86be272a009c013139e0e0400989cf00be262405b84ab13a627441bb89c906d6272c14686410c6e292460b89a0816f274402f8989025a251c52580b70b0611a44e8825714821f5205bc05f131227440968947149600040cb88bf016e2da40bd4013802602de03180448027004c022c0b70359004e00989c900020112071c37d13a9032629089d6816f017c568898880ff2b444a34013923e0cf41f3805f1312004c03f80e3016e2c1c0648ac281c7017c4c480a911b6013c58380e31642173c32b8695091a203c0728ae3032e1de2072c05f13120c3c1898b210b8e271c05488a7037a0d3c072825b13ae162c17283dd02d2274c4e688bb12e103964e380d100ce0392071c05f13122c1c4e380a911b6013c06880670002038c0ac8a070b8e0a0c12480e58ba2063c0c583ba81c7017c4c48b07138e02a446d804f01a2019c00080e30ca2193c32582830492174447c818f0316274c401894712e207744e640e38d2a12343ab40c9938e01c403980750eea25c44dc83b7056e1d1203fc01311b6247c0648639002601fc48f40c98b961a2203fc9bd11b600e432c813913a2211c1b689ca8027247c03f8013002a010c06489d50c3200e402f89890152038c07289cb0c720dbc1a2840d13a10396068805f1312172c3298a0707d605640af848d0fda25c2071c03900be26241a9832310a20d0426d863505ca18fc4e985910832037e0ba894681930e141b889d11112272a054c3c7078a275c17289d280bf017c094894680ff0004523405f96d204d446d8001026e017c4e8407d8002017e585837b139225c40ad812713a60e041b789cf0a52036c249805f0007018c48f400180fa01fc48f80df052201fc48f80df11b6038c4de800313a601f44c480e5139e032405489b9000208dc4c140a9830e124c1e280a90c0e2402000c07f123e037c46d804f01c626f400189d300fa26240c380e5139e124c1e280010a9215142a580c90162229c0f6822b058e0b044b889c700d20be4283407f81ca273c00189d300fa262424983c5019200d40b08ac100f501f603f85cb015e02c40598215123e039c03e88da80ff02bc05880b3042a247c07388db0002170429a812b00fe251a070c15b131101fe07e817480bf2b0450340378cf611e2016c0551395004630481b68007000407289cf019203844c480ef0006272400888db01d6209c01985bd0b7e170c2f785c90c0e00b44b88037140e06d40db891f091a038c53089bd08820be40a089c701f2017a01bc0e1131200b40ad8970805b000c4e480e501c2004407588db104e16f4319802d0002273c057810102a623c403f401181c2262406f891f02c20042016c00313920004070898901de03944e780c902b200b44b8803701d2037c4de891f0072281c54385cd0c0e14944eb8599138e0c5417c824d0eaa06e4202849507862744040c36f139500de016897102b2000c4e4800101c2262407780e5139e032446d80eb104e00cc4fa85bd0b8606d448f85ef0c0e038c0db89bd091a0be453089c70882047c0a080f9128d00b60ac800313920004070898901de15242a2854b01ca273c06480b1114e00b446d80eb009e209c4fa85c1123e038c0d88081010626f41638ba3137227341e087b4805b0564008c00313920004070898901de15242a280e5139e032405788a701d2037c4de891f0072281c2e686070a4a275c2cc89c705f209340dc83e900221f2434d40038006236c016837b13a100b600188db01be247c070898902c2000c46d803701ca273c01680e11312000407784950006)) (q (ReplayFast.packedGroup 6 0x56404489c907560ddc4e7848f05960df422089d50f52136c27c87e8805b00644e9800912e201dc48f89d10722000446d803b021a03544e789bd07a20ea40908287139600b40ac873902d100b620880130a5a1a5c4e4840d008a0a3200cc00912e203dc03b891f13a20004453801907520eac1d689cf139200b4046807b11b6035c082815b1312066c3b4407b803201dc48f83ab13920ea44e789d100f6272c38486350c7218fc32982510e46027e4a380999502262203dc01900ee247c016808d13a20eac4e4840d007a00244b880f70026026403d815b1312066c1b8815b131227444e4840d0002275426b8b230a12223204cc01900ee247c016808d0752273c55280a4805b274403b891f00320eac4e4840d007a0ea44e7800912e203dc0098001005a023c0ac807b959a178c31e8344805b2744206803d0026010446d87190b7e18dc1a24019805a00642fa402d86aa27241ed800912e203dc03b891f13a2004c000809102b22b342ed85ef005a26241d080b9088205040c480de805b2744004897101ee004c56685df0302246c4e780cb034a06d2004c00913a600b40ac8192805b029c4e789d100ee247c00489d307b611545d789c9002600b44a380f5159a176c31f82510f7e272a016c00913a603ec0934009814e273c03b891f13a20e44009848f013203740b28989030e027c06d81b70c0a18042f48649051e251c0ce800913920eac1cf83d9005a01ea004c0db091e004c0c381b70c0a19242ef860100ea0e44000859b000e002403d81010e8d037604c8077123e0e4405389cf021a2744247846d12a60eac1d689c9081a204c25c84b70b5205ec40d89470a12073c4ea83711395026603b891f0722029c4e7810d13a2123c1e2815912a60eac4e4803d081a02641f586530c720d1204cc0a7139e274403b891f02b20e4408689530756272401e8a9f091e0f1409e80130132025c06d80dd131226f40bd8235154a251c4dc89a10826075c1da840302c5043646d80d70075029e03b891f00020f441d480a702b20432053c00100ee247c1d483d1021a01dc48f80a713a60ea41e889d102ca26241cf809f8922004c1908331066627244e5840d0822027a053c455113101de4e8800100ee00d40538989019a05840ba800d13a6047c4b88455034228ec21889c9081a04bc4a386bb091a09da097c45503ba06cc0ab82d7165612f208fc0a7131205d44e98161001a274407b8181036a069406585df0b36047c4e48603147617c419640cb8c0a06b2053c013014e236c29a80cb03a225c2065c0a70722032c4e9845514a20e4405380cb13a6115409789cb07b6273c006815903ba293c0cb8946825f0e4405380cb13a6236c09787bf12e104be0af8226814f029c1b580a707b227444e7800d02b2057c4b8817b128e04bc3df89d2825f03441e2841303d9029e4e589d10026062c1bb83831392275420680a7128e04bc4e9828d0c82295c45e886c825f19fc526812e814f272c1918013082a083457880a717e6179c31b8342841b103401a89810c81073e1478a590519062e4e589d10026273c006815902be25c40bd8947032e1d3c4e9848f0315065e009848d0316274c0c9c45511e2009c117418b878606440c5417b832a077452a8a4b01f61ae45ab41758722032c4e88013019a061c0b08491001a06dc1bb86051392190c14681b08197236c065803a82430ea41b4836b13aa236c06a89bd050e083201dc9d1139a236c01780130076273c24783c500c2171432b83ea80f719ec31f83c5091e273400983d907ba272c4eb84110a421f7c272841b087214642b5847506561a9453b4079832e067409089888077274446d800107a201ec1fd83d1005e004c00088a707520e9c48f806100f216f40ac816102be18942f2898912e20a3c2d981cf128e092417b803b097e271c15a819305d101ee1f988db00f60dd424c86cd06be0a1c4e5891f02f605d44b8407b891a274401780131392103403085bd0b8618fc337828d0876272c1b4850913a9003611580350026095c0068365139e272c1e1800d046e274413a80d1006a004c000807b0b96173c32185df0cae045c1f58723091e10844c489d306b613841be89d50a56136c13189bc84eb08dc4e780d1006a004c03d85cb0bbe045c0068013006a273c4e889cd00f2236c068807b0b9e195c1e083eb08421a8c139c3651395095e03c88da846f08dc11388da846f0dec006c9cf1392004c4fa88db006a00344e880811096281a115c0f501ee0eea006ca070b96177c068840d159a00342714227806a086e009807883db019c009800101ea064454c8bf30492179c2d985c910ed07462df85c903a1078e25883fa83a3057c2b641b3969a1eec0ab401b80360e0446d401b8366272c00980d303a216f42e1860703c605640b0891f003611544e987890691078e1e8800107f6004c24684a5036e061c4e941d181a600bc0dcc01300c106ce009838111b600bc06986af13960e0446d80d3005e25c40c0815b083e0f9c1c88013036e0dcc03082a1139216f42e08bcb0c7e17940d681b315e2251c0d28528823f056c07b801313a206e4566811f11b506b6000843107a217cc57681ad137a099c1308962835b03dc0c085f3028211040008431035a275c0e88a63139507460c0806900aa0f3c46741ad8026098c13789bd035a) (ReplayFast.packedGroup 6 0x82c038806f12e205cc2dc891f0d6e101201bc383137a148c4ea400b806204a4069802f13a600c400489d1104a16fc2e4800b165e247a005c5bf14ae16f430685c101a600bc02781a700020f5410c89b905be004c037852d04261bfc105815913ae09244de82210b3a088c5b6800b03022b5a018c00913a2274c00189cd002600044e7801901b6125448f806f0426275c01888db005e04cc41289c90b7a171429280490c1a195c4de80ab170a0a1c4dc89a103ae0882018c019123e00244e889cf13a600c44e5803700ae272201bc9cf0002274c00c891f00de084c4eb852101c500c6000806f0426275c0d383df018e098438f40098012274a00cc1610019002600c8003139a00244e5832907920154036801300020dcc1bd8379139e236c4ea80db005e01843ae80050b7a17cc31f835909b6084c4e381850e9613f44dc800f034206944b8894702b62bb42dd85148033000c4e6800913960f2402a806d002600044e4801907aa0e041bf88db13aa034c3078a930eba136c2de853b0ba2092406381a1034a25c44a3815b01f900664e48003139a00244e583290792004c4e78019070a236c38c80218b7a18cc1c940199392273c4e589d5003225c40d0801b8eba00042958521137a1bdc4eb40198eba000c4e689cf01b600f419483c900aa01b400080f702b6003448f852b0a4200644de89d71342098c1098801138e18d453c85af1372074c11a822c803300042958521137a275c1318ab68013000c4e6801306c227241928367139e036c1b7878511b5000e00d891f000626240b0800d0032272401e800900260e0412b401b8006262402089d3030e006c1d489cf008200dc0ac801b0752273c00189890082274c24983c50042272c06d800907d60dbc01888da808300844e58003131200243df836f12e2236c09682a0806f000c4c480db0026274c0208493036d0086001898900360ea44e78019139200844b88069030201dc03d8045006e01d40008249018e069c4e38253049a26f411a87c3045901ee0018989004225c40c08069008a00dc00d83a9139e0eb400c89c900ea0004367817705ae01dc12480c7034e271c12d82530bae275a03bc3c30646015406d803d0ba20a4a010c04500360eb400488a7004205ac2c584a704ed008601b800100ea01140d080c708aa23c43ad8015011e0bc4010404580360ea44e7801913920f0c001898901b6004c4e98041030e124c0db83eb02b6194c4b88643027e164201bc01b0752273c1e180031312036c00983db072e274c0208187092606dc1f5815902b6193c4b88789169a251a00dc003131200644e480130002006c4e780db008a030c1df83db13a601040c38493036e05640ad8953012225c446d80150e32054c2de8441006d011602280031312002403b89cb096a2e8c220836f12e20a8446d4077808a000c004807711b6254c33e807b094221e422a80b480f701dc46d867d12a60114001827710f2118c1d040778036273c1e1801913920c8c02a804508da000c4c480db007a0e4400987190c1e16f431f85ef0b22156c03b848d04ee25c403480f70302056c349814115da16bc22384010516131453940778026006c4e7801913921c642e186070786015402280031312036c03a80010276031c124807712e211541d0407780d206040ad858c808b000c4c4801b139e036c00989d3078a061c2498041036e05644a988db139e006409b89c8808300644e48009002618142e0871911b6020430080130032272430285c10e32236c32189d3000626240048591027e1e2401dc07d128d006e001898900120d9c00d40038012000401d891f00060f441d481e2800700644e48075002600044e7800311b6013c06b87190b7a17bc020804513960f641998077018e13842d9817f0332274c4b889c7078a1a94173814280ef004c03a8009139e000c02289cb07b20db456889470032272446d87190b8203044e788db01ae013c0008077138e063c03d80a904ce13f44dc407b93aa05744e7407793aa273c13780c8808b01fc1e180090082004c00c89c90006236c38c85bd0bca170406b804f000223144e984a904ee13844b8824900d206242ea404181e603d406f4003800600ee0048019007625c40af800d0702236c4e4803d043500ee00c89c90012004c592894701ea20144e9803b0082272c294802c80830d9c004403b80122c944a3880513a6064407a805100ce00644e480130002273c00680d102b200ec1e289cb07b216cc1b7836d04922a2c07c403b878600b646284190bda191c57840198012004c00c891f06c2272c01689cf001a03440b0815f131225c41bd88db142616f459289470f1220144e9402d86e6002200cc01900120de41b989cf13aa0f74064401987562f3a004c02d007600241b289c8801301040ac803b06660f64016800912e200644e9818d01ee01dc48f89d100262b342ed85e50bde0a3c0a0894708820e741d489cf12360262020c03b00ee247c01680410032274c004897113a2004c000809107520eac4e789c9091e103402284350876104c2b38131128e126c52580e0808b03dc009866b0cd2295c2f28acd051e056c04f403b80ee247c01680410032274c4e880011396104401d809107520eac4e789c90b221ccc384403b8032274c4e889cb082214a4016800912e203dc03b891f0026))) (q (q (ReplayFast.packedGroup 6 0x213a006c279001a0a0400d401984f2003414080190a26006e15689ec803309e441b800d0ade1aac318882905fe0a0426c82b313da27ac1b6837f070a279c4f488eb078604d405f401388ca1a5a006c509106d002e0df800988fe02ec1378964800f0b6c0e18086800b1e6c14a83348007001c15286148003004c00388db005e000400589c906be273c06b80610b8a195c00189cd07820d8c4ea800913a200144c483eb091e274c0cd801a801700244e8800711b600bc00080051312000c4e68013114e103407389cf06d2002c2df853501f2247c2578498801700244e8840d000e236c00189cd064a00bc4c04009800e236c0008003139a004c1b38361139e002c4e4400780020d9400489d1000e273c0008003139a004c4e4803d064a103419f898f0c761104337837113aa142421d848d01d100261b78000800f0dac000c00513122b444e58005131200044a380070012106420a89d313a20d740ac8063123e0e040064009800627344e582290006273419483c90c82192c1c94007928e272c00189cd0026236c0178009000e08a2004c01911b6251c4e58419082a274c4e8802f000627344e583290792004c00489cf01ae00840304009939600144c48003139a004c528800908820ec42db891f0236193200cc8db005e251c07a8003139a272c19483c9000a262400989c9005a274c00c89cf14a2110434285b68033000c4e6801300171c642de86331005002600289890952000405b40078c8a191c2f585c501362fca002c0070012273c24980db000627341e58013000a272c00589c9007a0c9409983eb11b6194c1b786390d1e2742005c0051396002400c891f000e273c249818700062734036800106c20d944e888db009e002c0758030800b002400c891f000e273c24980db030e000c4e6801300020ca401989c9000a2744208841b0c8a190c3038653009211da019c003139a0ca40038009139e124c06d83cb002604cc1f588db0ca600ec321841a800b002400c891f000e273c24980db030e004c000837b06f200143028653009206da018c159166500260038187000627340098009139200f4019803107020d9c46d89cb01a601842e088548063274400189cd00da00244e480070796061c019803111b61034192801306d624d44e54033800e00dc019803511b500ee0038411027e106401d89d0806b0dac1c089cb08222742019c037013a092400489c9007a000c4e680070796004c01980610b7a01144e5860f08221e244e8894706fe00d402089d5137a1d7421284da808b00041b383d306d227444ea828f0eba251c0638041800627340ce82b900f100de04e803711b600244e4803d0006273400383cb002601842de85c30c7e19bc57889cb06ce27442488b78806f000c4e6800913920c94003801306d60e044e5884913a100d6000824d0496093c4e389b913ae01cc0d140338bd6170c04e8009139200f40dc4009801200cc4b88071006a06740948003139a001c1e5818700260004027802f01a601842de85c30c7e18cc4658607049206dc06383d313960ca4114846f072900d60038013128e0ddc46d802f01a601842de878900bd00ce0038003139a110c1508128801700bc4128aab142100260ac81610a5a247a003c003139a001c1e483c11396273c004835f139100260048003139a274400588db005e20942df8637081a0c9419f400b8006273400383c913960f0402240078066275c00589c7030a00244e889d3000627340368001000e236c01780d3104a01d42df85c3049a094c2e48607137a003c461813b0342247c24a8971046a273c0ad875f0d5a2722003c03313ae002c4e3800913a2274c00189cd000200dc003803504a6003c0d0897101ee056c020837713920c942cd83430c7a178a020c9d30066275c000800b138e00dc003803504a6003c0d0897102b603dc0d28947030a00244e88013139e125448d80ef04e62722003c00913a201440038055128e272c1b289c9081a010201bc9d3001227440d4801301b6033406c89cf123e26f4037842507060684535837709ae272420687e0806b274c01989d707c6002c4e381850012274400189cd00da004c00085d50ba6174431c85c90c02230c48f806f006e056c4b881a1018e098c4de82f90376125401a4037830a000c4e6806d0ba218042ea8639002611dc01ac9cf06ee00dc4e440338016271c0c2800913a2000c4e6806d04b600cc4e48057123e00d40668019025201d6027807480af002c4e3825b030a00244e88003139a01b402b88db009e00bc06980759516209202bc0331392002c4e3825b001227441b289cb00aa04740c28003139a01b4009800101b612542ec8a910cae01260ac80ab166500ce00489d1081a00cc02880070082251a022c36b139d010600189cd064a00f4009833f0c6a18ec31985e1072a045c220815902b62d344b8403380062734036800913a2002c4e3818504b600c446d803301b6273c1c189d5006e18d431f8351036100de00189cd064a0d0a019c003139a01b40c2825b064a103401e85d50c720cfa018c04f01a62a2c019400b8012274400189cd0016272401e840d064a00c446d80e5006500c600489d10016272420689d30026000401889d7019e084c48f8071053e03dc4b840318016272401e89d3034e000401883d5043226e40d48255006e) (ReplayFast.packedGroup 6 0x1ac24e84b70f0207140b78167121a1d8400781e71232242c27384171225018e2d4843d00c6071423383f30f0214c42a7806900ce01ac5cb816f02ce0ee448683db001e0864132403d807a01bc21e802a80df01bc040870e80ff04443a1406f8e8600f4034806d00061e4c0378753057e188433b8b3b0efd01be01e846705b616b4032871d16521e3429f8144807b01bc03f803d0dda01fc037803d0e86043c3bf403d8112022c36a808b00da00f43b7408b822a01b40348b3b0cf2188c2d5854f021e044415f86cb0d7a2e9c36840898dba1cd40878772810f01a40368b3b144e1dba03fc06f0f3a1e2c3c184010056107c034806d0896045433c8623057e00242b08bd108da1124370406f80de1d0c043807f0e1d021e3d182db0b4e1212040c74300ff04443bf406f822a153c2d3857500de01ce37d810f0d7901be08481110da9018e1f984c080c3253c09588ea80b30ef43f982cc808f05c43d6402b932a144408a802b0fb200ac087886880870e0c4ca4035895614ca015c115005601643e2402b80c200ac02c87ae80572eac03f80430fee1a742a7802b0ae6144428781e500522e540fd8b75008e0fd4031838707da0fc419b848b006a0992031c3690e2500ae5d5807f00861fdc02c869d0b5615e403785450a82158c42c81df07162e544ce83b3069a0ebc091802b05760e340f08311060a030c16884e900e5010e16c806314ca1e64021407f80b216ac3e2851116b5016634e85ab0a9e0b6c2348ba7029201fc37c87f7011a0c4402c899d03b501fe0a489510f8101f62d585028087091c02182ba80f70b6418b8233059101e60d5825f062d01de25688c880eb198c01e84450a6d01ce3fa865b0f6501c6559800880df1324014401d8fa604543e781110f621f3400e87bc80c31444179893714921cb43db405f80e6022a02ec4290e6d0156029882e809f155c213402f818600ba026c4610b0101262ac855c808b067c1614041838e1b0a017c0c50449009e21e869c801b0d1c305400b85b6169c340831b03361baa004c83b110e043c3e840038012000c02d800d0e190026004847f0906159400186f317d2002c36f80270a960b8419d402780121594379848300161b7c0a7800308fe009c01783a90b0900be0138009029e087c28e847f0b4a24c424185650de60764408819f0b0e17e2013c00908fe1bcc22f845b0aca120c00586df00062fa4170400d801210f405e4009804e002423f8c0b001a09fa013c02f064e009a017c009181601741bf80270012302c006802f006b030428f402f804e002460586f3084a000c1578009181601741c08498804f11fc43d8003055e16942d080bb0a860cec0cf845f08ae105c0048c0b00ba1bcc02d87fb04120dfc1358032801b11fc22f83d107ae05f2004c009000611fc2d2845f001a2ea44b285a10a86115c19d8b69032a009c136802f006314142898450805f2ea41564027801a11fc4b285430b4a168422f845707ba02c428f400d88fe003405981c504fe000c02d870c801b066400186f308fe0034211826f07ba0bd44f881ca801b06640048027000611fc22f80bb0a86115c19d8b65005e03140e58035001a15f41208029073d003623f800310f60032017c47f0176150c19d80030de6169401880c6804f000c3798027103a085a013c0ed08fe169422f89650b42150c131845707ba00ba004c00308fe169422f802708b6115c0ca8543124e002405d814d0da6147a01ac165096500c606286d3029a1b62013c00308fe009c43d85a50176150c19d805b0aa21c340b388d2804f0f74013851e805f1bcc23f85b308461d9c19d40278006169422f80b10182009c39781ca804f11fc54a800300b620e2001c6f308fe117c0568041000600bc0e381c10602072408c89650a860cec1028015004e023c1cf80310f8a0d2c5224031800611fc01781c708be02b40e081190de60c044b285430676081401383f3073d00be001804108fe02b42d2845f181600bc01886c70b420bbc3488497006900c60178c0b000602b423f845f006202bc24b803503b100c60178c0b000611fc05686f308be0fc42a1833b006203041f98034806311fc00186f30216147a017cc0b08fe169401886e512ca168413180f1005d00c6605804100060fe43484003808211fc05685a508be031405980c30006302c1e883ef0abe0f5c01881188007169428d80c301660314020847f015a117c0e3847d023202541e883dd07b22f7420e84b70d8e16842a187ef16d20c1c1848025177a01141c2837b0005011659b8982808311fc05686f30b4a117c16c8999008a0104024805508ae013c06183d107ba054460585a1004a005414c830917d6267412040038712013400180578a121fea027c0410de6015402740418de611fc3a88045028e0104176820880ab02b422f82a314bd013e22f847f0b4a02b4022804908ae0b641cf802702a20814057848102160a12024c54308121f1c2cf404585b211fc2d2845f0676116c3638407146220f2020c5a50dca157c1a7403d859e197a01dc3df0ef900de28888b2806b0bec279403389b61f2a018c853012600be2a1839a805b154400e801f136e016a010c1ff0001006e39481148033307447e400d850209e400c800d0a2613640fc82b30f82006c09c88ea80370df41c18371135627944f489e7007e)) (q (ReplayFast.packedGroup 6 0x220c16c8243043a154c42d803115660a6c5b783ad066e0f941a986a700b2202a006c01b0a82159400a80090006145c54b4009809a0b64001856705d600341588008802b159c1ff803309a5003600d804d05d6169c16c800317a2177400a873d0342152437182cd00ae003402f404d803620ac13487ae804707c4032401f86220042001c0630006007c39d869703e2013200fc0630006007c03382d90912121c2d38461022a008c594873b069e0c340f8823f048e021419b86c4809b0c34420401f822a007c033804d0a121b9a026c5a708c2297c2b4853d0a72013422c859f17060cdc13e8b6f02262afa033c0631069007e175845d05a6159c158801f09d501963f5830d0229018e2d385510aea2aea024c567009215ac34f86170d42184455980650d9229ec031406594f6218a031c84d0fd2043c43e4059822221fa02bc1f515f20ffa007c00f073101563dc88ee808b132c5f540439012102c118403d80561e7a01cc7ff004100ce57e851280631bf442f402580e2045200fc5610562004600485a70aca01e400085390b1615842b2801103fe015a008c4610ac215940ff87fb0d2e07c431481148013169c2b280790632158456880310b4e159403c8561003e169c0048843062e159418c81c115a2071c07680790d2e09745248011004a01dc3f5858e804b03b42b2828315c22a2413183a1063a16843f58a5109520962004c5a70aca01e400480211141002601285650b4e01e40048319062e15942b08001003e2b44018850908da15842a985410ad61aa4343842f005a08cc11d84cf08e22b440d4843312b6127c500892913ee278c0c783c51642034402a85c6804b169c004831708da168413184fa803f00843fd40098b4e0c640d483170aca01e400485530ac2007c01085650ac21fec41981f71061007e03c8021004a1fea004c01f001206a42b285530042009644a85090fd629b2004c01f03521594004823900422272004c01f0352169c2b281f70012009444f40098352007c0fb81150b4e154c2a085450012134c0f888568013140401681f100f600243f586fc805b2bf41ff401f8b4e15842b285410ff6009400f81bd087e1ff409288fb1492103a00fc5610aca169c3fd80250066216c13d80ed003e00b455284cf007228cc527829c8073169c2af83e1007213843bb4039940624ac5058a17164200e44254033800215942a084d100860f8401985930079010e527832f007b288426f8a0a804b15842b285050a26009451083e1149d00b62a0885b15fa11aa012c5610aca14142898a210b2600ca00fc775043900565e885dd05a61b6a008c15502a6005402c400f801e004436b8559001d00463508011003e1e8442d8673004a1e3c230876a804b01a403689be803f003c350861f0e36007c1ff87110e2e0afc0888715005a1bba00fc6a10c2207c414b87108023016c007c00f0e22018c00781090d81003e08a800f0022007c01e81110ee6221c3ac80870ce22cfa007c011003e003c034806d0e061c1437d8b3b0cea184c0324011803e003c02180110e061cd408887728023003c385806900da26fc3bd86790c4600442a7806b022228a439082d513661c9a00fc115007a019c0128067003e00442d180450a9e00f4034806d167e06bc2fd85fd0c2618bc14b811105fe0bf40f8827105be2ea43a482d51686091c227844d094625b200fc0670006007a033c00f00e50116022806280cb0a5c38081f10cba0ff4210866d0f2a130c19e84d50e0d018e007870a808b0114001801f02290116021801100d201ac59f85f715520afc15e82df0e562cfc2ff868b175211b439884211811010e007803d0dea1c94012c1110eb1007e088888680231dfc007807f0e1d003e3d5803d001e009400f80250a9e056404b80a301420194034806b0ac2168c0218bdd008a018c5d4887b03fa13b44be8adf0c3a108c4b488d9074625ec220849308f2221c08a8627021e0042031c04500862f7401285a30ac2153c034806b00c6019c13289750c3a01a403584ed00ca01bc24485f502de020c4b480c704c625cc17c876280df29a414a822e80cf01a40358045004a010c03184ed11b225ec2cc897f034e2f74032848b08c6019c1858083018e0984292897280cf01ac034897f0fc625bc27b87a5082e139c4bb40638b4615840fe4045808609dc5d48a95033e0bd2021c0250b461584034806d00d6010c0fe89788087009402185a30a9e05ac0b6858a8087168c2b0806d00ce01ac0fe8922804b01b4033806b0086018c040806f008a248c3b08ba9152a2fdc0128230808b2f7403780630086153c04484ed0ac21e1c5d48045100d0226037808100c62d8c43d406f8102018c021806900ce01ac03781a1034e1d844868b6304c901be0318081008629c42b0854f0ec2186c5bb8103004a1534245806700da01ac49180c507c60f7c266806f0f4902065c7806317be010c033806300da01ac4918761058a2f12037c92f04062482031c2dd0a9e168c4694043811a1daa01ac54f0b15003e08380630e5a10f423385a9172e003c01a84bb00de06845b38043010101be23385a9087a12ec16b872d00de19f45ae8015024e020627486c080df1e94034806700d624343b081e7130a242c48c84e709ba244c1b48916806b01942338034801f2e5c16b87a508ce16a42a7806900ce) (q (ReplayFast.packedGroup 5 0x16ac16d8319063e098400a8007050500460088002802b01f40014013800600ac1c288ee8013000c5d587ae8007000c08a80091121004621e803c801f1184441400d85b6052a005c003111a168c2a78845001620544168a3910d1002e08487e08013043c3fe40038006016a002c02b0ac200141758bd104ca01043e2820110550016015800d0952002c41085610b4e001401b8009060e18b45d98765085a20aa002c5610016003c18382650a9e00ac5aa8005001a12a44108bb30aee08743ff8011149200a402586e9071100462b084ff005612a4410854f0b4e08442ba86f0801f002c01587ff001a22cc009800106da0e141bf8561043a13fc42e854f0b4e260c0fc82d9062e01842cc820f0022003a009c0210ff100360158ba9060e22cc2978303152a002c41085610a9e169c10383850026144401381cd006a05c4231804304860032009c87b152a002c059851e8017002c0098ba8801715840098265002a13fc0058aba802b1afc4e24013860e2712008c159130600040fc823d002223d410786b4802323ac49280610d61003e00c8682801b07e44c1400984ca0c1c01b400380360134001885b0046004a001c0650012006c02681f107fe005c16c82450fd6000c00685a70aa2017401689370696151c1fb838506e207a40f780f303aa08fc13d86e3060a00045048a0100a60c8c01f800e8007005400882ed009a007c56381f106120c1416f800905b2000c0b98055027a00740f581148007006c026885b000611ac00880150b4e007c284800903e200343cb82ed158e0c2418282ef16be0d2c441821d0ab20a6c2dc8024803f0134008800d0012005417782d9048a0d3c017803b003e159c21f8386803f006c1a583fe802b0044004801b009a216c16c801507fe08fc12383b3008900562b385a7009a0b64330801b009a07cc008800d0012216c2d38307002a011c07f8698802b0024008804d003607cc16c82ef05da2fac1218a5b04290046026800d0b4e006c42d80030ace199c1588588801b1fac0268009001a007c00d85650a82005413d8ac704fa097410e82a7002100961db83910049004600d804d0b4e15042b2801505b2159c15887d70e82278c4ad801111ee265c2d8892900a2060c2ca83370a6a1dc450f83bf0b82167200fc2d90a5e007a012c56b0d421844012804f103d003602682d9159e00440018883001a006c02685410aca00540f88009043a0b7c2cb85950a121fac2b786a10c2200c45f28337004a142408a8ab300920f9c430804f0d4e0e441a983e48063045400d804d0a8200342ca85090fd615bc35086110012159400a81f1004a000c2cb82ef05da) (ReplayFast.packedGroup 3 0xa000c005800d000e00243f88000801b001c3b6400b800e002401087f48007000c007800d0015000e2d18002801f158c001400d8a1e000a005c57b000500263ff8002800b0aac001800d000a002c2d582db029621aa002c003001a045400a8109101a00440058009001e0a244438005005615dc42c8013098601d200ac00d0fc9002e005800d801a045408787da801b0454087800d002a2062006c0030b561ebc00687c0802704540bc87dc800b000c00289c500721a0a003c0370005001600182db000e00143c385ab029620d2003c0031166144400387d9000616ac01588b30ae213d400940078006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19005 : (runProg 6 (evenMask 217) (s19005,get4 s19005 0) p19005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  intro h10 h20 h27 h28 h30 h46 h54 h56 h64 h76 h84 h90 h91 h100 h106 h107 h117 h120 h127
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u36 := (R u100 Z1818 100)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s19005 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4927 u22 22) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z7744 u28 28),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,(R u57 Z2095 57),Z3469⟩,⟨⟨Z287,(R (R Z5759 u106 106) u107 107),Z287,Z287⟩,(R (R Z1230 u84 84) u120 120),Z2431,Z3757⟩,⟨⟨(R u65 Z430 65),Z6864,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1634,Z2666,(R Z4087 u107 107)⟩,⟨⟨(R u7 Z707 7),(R Z7357 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u100 Z1862 100),(R u126 Z3200 126),(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5027 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z7766 u28 28),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,Z2243,Z3595⟩,⟨⟨(R u7 Z308 7),(R (R Z5843 u53 53) u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,(R (R u27 Z1362 27) u28 28),Z2481,Z3859⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z6965,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,Z1659,(R u56 Z2884 56),(R Z4259 u90 90)⟩,⟨⟨(R u71 Z746 71),(R Z7491 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1921 u117 117),(R u127 (R Z3261 u125 125) 127),(R (R (R Z4679 u50 50) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5367 u38 38) u50 50) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1125 u118 118),Z2295,Z3644⟩,⟨⟨(R u71 Z330 71),(R Z6783 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1484,Z2506,(R (R Z3983 u22 22) u76 76)⟩,⟨⟨Z621,(R Z7205 u28 28),Z621,Z621⟩,(R (R (R Z1735 u36 36) u38 38) u50 50),(R u121 Z2955 121),(R Z4306 u90 90)⟩,⟨⟨Z794,Z7583,Z794,Z794⟩,(R u7 Z1981 7),Z3353,(R (R (R Z4778 u22 22) u50 50) u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z5555 u53 53) u107 107) u117 117),(R Z163 u36 36),(R Z163 u36 36)⟩,(R u71 Z1163 71),(R u126 Z2382 126),Z3716⟩,⟨⟨(R u71 Z362 71),Z6813,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u27 Z1554 27),Z2625,(R Z4023 u76 76)⟩,⟨⟨(R u10 Z663 10),Z7258,(R u10 Z663 10),(R u10 Z663 10)⟩,(R u100 Z1846 100),(R u127 (R u121 Z3045 121) 127),Z4450⟩,⟨⟨(R u65 Z843 65),(R Z7647 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2022 71),Z3417,(R (R (R Z4862 u50 50) u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4950 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z971 20),(R Z7750 u28 28),(R u20 Z971 20),(R u20 Z971 20)⟩,(R u121 Z2128 121),Z3475⟩,⟨⟨Z291,(R Z5772 u106 106),Z291,Z291⟩,(R u57 (R u27 Z1239 27) 57),(R u127 Z2443 127),Z3763⟩,⟨⟨(R u10 Z452 10),Z6901,(R u10 Z452 10),(R u10 Z452 10)⟩,Z1640,(R u56 (R u20 Z2684 20) 56),(R (R Z4106 u53 53) u117 117)⟩,⟨⟨(R u7 Z716 7),(R Z7413 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u100 Z1867 100),(R u126 Z3209 126),(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5241 u22 22) u50 50),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1060,Z2249,Z3614⟩,⟨⟨(R u7 Z317 7),Z6749,(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R u27 Z1366 27) u28 28),Z2487,Z3863⟩,⟨⟨(R u10 Z547 10),(R Z6997 u28 28),(R u10 Z547 10),(R u10 Z547 10)⟩,(R u1 Z1672 1),(R u56 (R u54 Z2894 54) 56),(R (R Z4274 u90 90) u106 106)⟩,⟨⟨Z758,Z7499,Z758,Z758⟩,Z1954,(R u126 Z3302 126),Z4704⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z5378 u53 53) u90 90) u106 106) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1129,(R (R Z2318 u46 46) u61 61),Z3661⟩,⟨⟨Z334,Z6790,Z334,Z334⟩,(R Z1495 u125 125),(R u121 Z2541 121),(R Z3994 u76 76)⟩,⟨⟨Z631,Z7223,Z631,Z631⟩,Z1744,(R u121 Z2962 121),(R Z4383 u106 106)⟩,⟨⟨Z804,(R Z7589 u28 28),Z804,Z804⟩,(R u7 Z1990 7),Z3373,(R (R (R (R Z4795 u53 53) u76 76) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5711 u38 38) u50 50) u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u71 Z1171 71),(R u126 Z2394 126),Z3725⟩,⟨⟨(R u71 Z366 71),Z6817,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1577 u63 63),Z2634,(R (R (R Z4036 u53 53) u76 76) u117 117)⟩,⟨⟨Z682,Z7295,Z682,Z682⟩,(R u100 Z1850 100),(R (R Z3092 u58 58) u64 64),(R (R Z4532 u38 38) u50 50)⟩,⟨⟨(R u65 Z851 65),(R Z7692 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u56 Z2038 56),Z3425,(R (R Z4871 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5012 u106 106) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z977 20),(R Z7754 u28 28),(R u20 Z977 20),(R u20 Z977 20)⟩,Z2194,Z3564⟩,⟨⟨Z295,(R (R (R Z5784 u53 53) u106 106) u117 117),Z295,Z295⟩,(R u121 Z1279 121),Z2461,Z3829⟩,⟨⟨(R u10 Z459 10),Z6923,(R u10 Z459 10),(R u10 Z459 10)⟩,Z1649,(R u100 Z2706 100),(R (R Z4191 u22 22) u90 90)⟩,⟨⟨(R u7 Z723 7),Z7442,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1871,(R u127 Z3247 127),Z4642⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5287 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1075 u117 117),Z2258,Z3619⟩,⟨⟨(R u71 Z321 71),(R Z6754 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z2498,Z3875⟩,⟨⟨Z553,Z7026,Z553,Z553⟩,(R u65 Z1692 65),(R u57 Z2945 57),(R (R Z4279 u90 90) u107 107)⟩,⟨⟨Z777,(R Z7526 u28 28),Z777,Z777⟩,Z1963,Z3319,(R Z4737 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5393 u53 53) u90 90) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1141 7),Z2332,Z3690⟩,⟨⟨(R u7 Z338 7),(R Z6796 u28 28),(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1499 u125 125),(R Z2607 u118 118),(R (R Z4007 u38 38) u76 76)⟩,⟨⟨Z646,Z7244,Z646,Z646⟩,(R Z1763 u106 106),(R u126 (R u121 Z2996 121) 126),(R (R Z4408 u53 53) u117 117)⟩,⟨⟨(R Z809 u76 76),(R Z7593 u28 28),(R Z809 u76 76),(R Z809 u76 76)⟩,(R u71 Z2007 71),Z3382,(R Z4819 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5723 u38 38) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1182,Z2406,Z3733⟩,⟨⟨(R u71 Z370 71),Z6837,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u127 Z1594 127),Z2651,(R Z4058 u90 90)⟩,⟨⟨Z693,(R Z7322 u28 28),Z693,Z693⟩,(R u100 Z1854 100),Z3105,(R Z4558 u106 106)⟩,⟨⟨Z864,Z7725,Z864,Z864⟩,(R u100 Z2061 100),Z3443,(R (R (R Z4885 u53 53) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5017 u53 53) u106 106) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z986 20),(R Z7761 u28 28),(R u20 Z986 20),(R u20 Z986 20)⟩,Z2207,Z3574⟩,⟨⟨(R u7 Z303 7),(R Z5800 u107 107),(R u7 Z303 7),(R u7 Z303 7)⟩,(R u27 Z1353 27),(R Z2476 u46 46),Z3837⟩,⟨⟨(R u27 Z503 27),Z6931,(R u27 Z503 27),(R u27 Z503 27)⟩,Z1655,(R u56 Z2832 56),(R (R Z4216 u22 22) u106 106)⟩,⟨⟨(R u71 Z739 71),(R Z7450 u28 28),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1902,(R u127 Z3257 127),(R (R Z4658 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5308 u22 22) u53 53) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1113,(R Z2267 u36 36),Z3635⟩,⟨⟨(R u71 Z326 71),Z6762,(R u71 Z326 71),(R u71 Z326 71)⟩,(R (R Z1469 u30 30) u61 61),Z2502,(R Z3911 u90 90)⟩,⟨⟨(R u10 Z561 10),Z7198,(R u10 Z561 10),(R u10 Z561 10)⟩,(R u65 Z1703 65),(R u121 Z2949 121),(R Z4294 u90 90)⟩,⟨⟨Z782,(R Z7568 u28 28),Z782,Z782⟩,(R Z1974 u118 118),Z3339,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5408 u53 53) u90 90) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1148 7),(R Z2344 u125 125),Z3707⟩,⟨⟨(R u7 Z342 7),Z6807,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u126 Z1541 126),Z2613,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z652,(R Z7252 u28 28),Z652,Z652⟩,(R Z1788 u36 36),(R u57 (R u27 Z3022 27) 57),(R Z4431 u106 106)⟩,⟨⟨(R u1 Z825 1),Z7614,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u71 Z2016 71),Z3390,(R (R (R Z4853 u38 38) u50 50) u76 76)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R Z5754 u106 106) u107 107),(R Z268 u22 22),(R Z268 u22 22)⟩,(R u56 (R u20 Z1200 20) 56),(R Z2425 u63 63),Z3741⟩,⟨⟨(R u1 Z398 1),(R Z6845 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1614,Z2662,(R Z4082 u106 106)⟩,⟨⟨Z702,Z7337,Z702,Z702⟩,(R u100 Z1858 100),Z3118,(R Z4570 u106 106)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z7738 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u100 Z2074 100),Z3452,(R (R (R Z4894 u53 53) u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4946 u50 50) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z966 u84 84),(R Z7745 u28 28),(R Z966 u84 84),(R Z966 u84 84)⟩,(R u57 Z2100 57),Z3470⟩,⟨⟨Z288,(R (R (R Z5764 u53 53) u106 106) u117 117),Z288,Z288⟩,(R (R Z1231 u84 84) u120 120),(R u127 Z2435 127),Z3759⟩,⟨⟨(R u65 Z431 65),Z6874,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1635,(R u56 Z2671 56),Z4091⟩,⟨⟨(R u7 Z710 7),(R Z7358 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u100 Z1863 100),(R u126 Z3202 126),(R Z4595 u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5040,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1047 u22 22) u53 53),(R Z7768 u28 28),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,Z2245,Z3596⟩,⟨⟨(R u7 Z310 7),(R Z5855 u50 50),(R u7 Z310 7),(R u7 Z310 7)⟩,(R (R u27 Z1363 27) u28 28),Z2484,Z3860⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z6976,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,(R u1 Z1663 1),(R u56 Z2885 56),(R Z4262 u90 90)⟩,⟨⟨(R u71 Z748 71),Z7494,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1923 u117 117),(R u127 (R u126 Z3291 126) 127),(R Z4687 u50 50)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z5369 u38 38) u53 53) u90 90) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1126 u118 118),Z2310,Z3645⟩,⟨⟨(R u71 Z331 71),Z6784,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1485,Z2507,(R (R Z3984 u22 22) u76 76)⟩,⟨⟨Z625,Z7211,Z625,Z625⟩,(R (R Z1736 u36 36) u50 50),(R u121 Z2956 121),(R Z4307 u90 90)⟩,⟨⟨Z798,Z7584,Z798,Z798⟩,(R u7 Z1984 7),Z3355,(R (R (R (R Z4780 u22 22) u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z5561,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R u71 Z1165 71),(R u126 Z2384 126),Z3719⟩,⟨⟨(R u71 Z363 71),Z6814,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1555,Z2629,(R (R Z4026 u50 50) u76 76)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z7283,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R u100 Z1847 100),(R u121 Z3046 121),(R (R Z4455 u53 53) u117 117)⟩,⟨⟨(R u65 Z845 65),(R Z7648 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2023 71),Z3420,(R (R Z4863 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4970 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z973 20),(R Z7751 u28 28),(R u20 Z973 20),(R u20 Z973 20)⟩,(R (R Z2131 u106 106) u107 107),Z3512⟩,⟨⟨Z292,(R (R (R (R Z5775 u50 50) u53 53) u106 106) u117 117),Z292,Z292⟩,(R u57 Z1242 57),(R Z2449 u107 107),Z3764⟩,⟨⟨(R u10 Z453 10),Z6919,(R u10 Z453 10),(R u10 Z453 10)⟩,Z1642,Z2694,(R (R Z4107 u53 53) u117 117)⟩,⟨⟨(R u7 Z719 7),Z7418,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u100 Z1868 100),(R u126 (R (R Z3210 u118 118) u125 125) 126),Z4623⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1070,Z2252,Z3615⟩,⟨⟨(R u71 Z318 71),Z6750,(R u71 Z318 71),(R u71 Z318 71)⟩,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z2489,Z3864⟩,⟨⟨(R u10 Z548 10),(R Z6998 u28 28),(R u10 Z548 10),(R u10 Z548 10)⟩,(R u1 Z1674 1),(R u56 Z2897 56),(R (R Z4275 u90 90) u106 106)⟩,⟨⟨Z768,(R Z7512 u28 28),Z768,Z768⟩,Z1957,(R u126 Z3303 126),(R (R Z4715 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5380 u90 90) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1132 7),(R (R Z2320 u46 46) u61 61),Z3663⟩,⟨⟨(R u7 Z335 7),Z6791,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1496 u125 125),(R u121 Z2542 121),(R Z3995 u76 76)⟩,⟨⟨Z632,Z7224,Z632,Z632⟩,(R u100 Z1750 100),(R u121 Z2963 121),(R Z4386 u107 107)⟩,⟨⟨(R Z805 u76 76),(R Z7590 u28 28),(R Z805 u76 76),(R Z805 u76 76)⟩,(R u7 Z1992 7),Z3375,(R (R Z4797 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R (R Z5713 u38 38) u53 53) u106 106) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u71 Z1172 71),(R Z2396 u106 106),Z3726⟩,⟨⟨(R u71 Z367 71),(R Z6829 u28 28),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u127 Z1583 127),Z2635,(R Z4042 u76 76)⟩,⟨⟨Z686,(R Z7297 u28 28),Z686,Z686⟩,(R u100 Z1851 100),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z4539 u38 38) u53 53) u117 117)⟩,⟨⟨(R u65 Z853 65),(R Z7693 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R Z2052 u36 36) u38 38),Z3427,(R (R (R (R Z4872 u53 53) u76 76) u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5014 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z980 20),(R Z7755 u28 28),(R u20 Z980 20),(R u20 Z980 20)⟩,Z2196,Z3566⟩,⟨⟨Z296,(R (R Z5796 u50 50) u107 107),Z296,Z296⟩,(R u121 Z1280 121),Z2463,Z3830⟩,⟨⟨(R u10 Z460 10),Z6925,(R u10 Z460 10),(R u10 Z460 10)⟩,Z1652,(R (R Z2714 u84 84) u120 120),(R (R Z4192 u22 22) u90 90)⟩,⟨⟨(R u7 Z725 7),(R Z7446 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1894 u38 38) u53 53),(R u127 Z3254 127),Z4643⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5293 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1103,Z2261,Z3620⟩,⟨⟨(R u71 Z322 71),Z6759,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),Z2499,Z3881⟩,⟨⟨Z555,Z7189,Z555,Z555⟩,(R u65 Z1698 65),(R u57 Z2946 57),(R Z4282 u90 90)⟩,⟨⟨Z778,(R Z7529 u28 28),Z778,Z778⟩,Z1968,Z3323,(R (R Z4745 u50 50) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5399 u53 53) u90 90) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1143 7),Z2334,Z3691⟩,⟨⟨(R u7 Z339 7),Z6801,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u126 Z1530 126),(R Z2608 u118 118),(R (R Z4010 u76 76) u106 106)⟩,⟨⟨Z647,Z7246,Z647,Z647⟩,Z1765,Z3018,Z4415⟩,⟨⟨Z811,(R Z7594 u28 28),Z811,Z811⟩,(R u71 Z2010 71),Z3384,(R (R Z4820 u50 50) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5728 u38 38) u53 53) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u20 Z1187 20),Z2408,Z3735⟩,⟨⟨Z387,(R Z6841 u28 28),Z387,Z387⟩,(R u127 Z1595 127),Z2656,(R Z4060 u90 90)⟩,⟨⟨(R Z699 u74 74),Z7332,(R Z699 u74 74),(R Z699 u74 74)⟩,(R u100 Z1855 100),Z3106,(R Z4559 u106 106)⟩,⟨⟨Z897,(R Z7734 u28 28),Z897,Z897⟩,(R u100 Z2067 100),Z3445,(R Z4887 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5019 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z989 20),(R Z7763 u28 28),(R u20 Z989 20),(R u20 Z989 20)⟩,Z2210,Z3579⟩,⟨⟨(R u7 Z304 7),(R Z5809 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u27 Z1355 27),(R (R Z2477 u46 46) u64 64),Z3840⟩,⟨⟨(R u27 Z509 27),Z6933,(R u27 Z509 27),(R u27 Z509 27)⟩,Z1656,(R u127 Z2868 127),(R (R Z4231 u22 22) u50 50)⟩,⟨⟨(R u71 Z740 71),Z7470,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1908,(R u127 (R Z3258 u125 125) 127),Z4666⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z5333 u90 90),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,Z1114,(R Z2268 u36 36),Z3637⟩,⟨⟨(R u71 Z327 71),Z6779,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1470 u30 30) u61 61),Z2503,(R Z3974 u76 76)⟩,⟨⟨Z564,Z7200,Z564,Z564⟩,(R u65 Z1704 65),(R u121 Z2951 121),(R Z4296 u90 90)⟩,⟨⟨Z783,Z7574,Z783,Z783⟩,(R Z1975 u118 118),Z3341,(R (R (R Z4768 u22 22) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5410 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1149 7),(R Z2345 u125 125),Z3708⟩,⟨⟨(R u7 Z343 7),(R Z6808 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u126 Z1542 126),Z2619,(R Z4018 u76 76)⟩,⟨⟨(R u10 Z653 10),(R Z7253 u28 28),(R u10 Z653 10),(R u10 Z653 10)⟩,(R Z1790 u36 36),(R u57 Z3032 57),(R Z4434 u107 107)⟩,⟨⟨(R u1 Z827 1),Z7616,(R u1 Z827 1),(R u1 Z827 1)⟩,(R u71 Z2018 71),Z3412,(R (R (R (R Z4855 u38 38) u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R (R Z5755 u50 50) u106 106) u107 107),(R Z269 u38 38),(R Z269 u38 38)⟩,Z1210,(R Z2426 u63 63),Z3750⟩,⟨⟨(R u65 Z424 65),(R Z6846 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2663,(R Z4083 u106 106)⟩,⟨⟨(R Z703 u74 74),Z7338,(R Z703 u74 74),(R Z703 u74 74)⟩,(R u100 Z1859 100),Z3119,(R (R (R Z4575 u53 53) u106 106) u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z7739 u28 28),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R Z2080 u120 120),Z3454,(R Z4896 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4947 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z7746 u28 28),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,(R u57 Z2102 57),Z3471⟩,⟨⟨Z289,(R (R Z5768 u50 50) u106 106),Z289,Z289⟩,(R (R Z1233 u84 84) u120 120),(R u127 Z2437 127),Z3760⟩,⟨⟨(R u10 Z444 10),Z6876,(R u10 Z444 10),(R u10 Z444 10)⟩,Z1637,(R u56 (R u20 Z2673 20) 56),Z4095⟩,⟨⟨(R u7 Z713 7),Z7407,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u100 Z1864 100),(R u126 Z3203 126),(R (R Z4598 u50 50) u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5198 u22 22) u90 90) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1051,Z7789,Z1051,Z1051⟩,Z2246,Z3606⟩,⟨⟨(R u7 Z314 7),(R Z6194 u28 28),(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R u27 Z1364 27) u28 28),Z2485,Z3861⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z6982 u28 28),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,(R u1 Z1666 1),(R u56 Z2888 56),(R Z4263 u90 90)⟩,⟨⟨(R u71 Z749 71),Z7496,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1951,(R u127 (R u126 Z3293 126) 127),(R (R Z4695 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5376 u50 50) u90 90) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1127 u118 118),Z2313,Z3647⟩,⟨⟨(R u71 Z332 71),Z6786,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1487,(R u57 Z2522 57),(R (R Z3986 u76 76) u90 90)⟩,⟨⟨Z628,Z7216,Z628,Z628⟩,(R (R (R Z1738 u36 36) u38 38) u50 50),(R u121 Z2957 121),(R Z4380 u38 38)⟩,⟨⟨Z799,Z7586,Z799,Z799⟩,(R u7 Z1986 7),Z3359,(R (R (R Z4793 u50 50) u76 76) u90 90)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5613 u53 53) u106 106) u117 117),Z194,Z194⟩,(R u71 Z1167 71),(R u126 Z2388 126),Z3722⟩,⟨⟨(R u71 Z364 71),Z6815,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u27 Z1558 27),Z2630,(R Z4030 u76 76)⟩,⟨⟨Z680,Z7285,Z680,Z680⟩,(R u100 Z1848 100),(R u127 (R u121 Z3055 121) 127),Z4462⟩,⟨⟨(R u65 Z847 65),(R Z7689 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2024,Z3422,(R (R (R (R Z4864 u53 53) u76 76) u106 106) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5002 u38 38) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z974 20),(R Z7752 u28 28),(R u20 Z974 20),(R u20 Z974 20)⟩,(R u10 Z2151 10),Z3517⟩,⟨⟨Z293,(R (R Z5777 u50 50) u106 106),Z293,Z293⟩,(R u57 (R u27 Z1248 27) 57),Z2454,Z3789⟩,⟨⟨(R u10 Z455 10),Z6920,(R u10 Z455 10),(R u10 Z455 10)⟩,Z1643,(R u100 Z2695 100),Z4114⟩,⟨⟨(R u7 Z720 7),Z7419,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u100 Z1869 100),(R u127 Z3243 127),Z4630⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5271 u22 22) u50 50) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1072 u117 117),Z2254,Z3616⟩,⟨⟨(R u71 Z319 71),Z6751,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R (R Z1442 u84 84) u90 90) u91 91),Z2493,Z3866⟩,⟨⟨(R u10 Z550 10),(R Z6999 u28 28),(R u10 Z550 10),(R u10 Z550 10)⟩,(R u1 Z1675 1),(R (R u56 Z2903 56) u64 64),(R (R Z4276 u90 90) u106 106)⟩,⟨⟨Z771,Z7518,Z771,Z771⟩,Z1959,(R u126 Z3306 126),(R (R Z4716 u53 53) u117 117)⟩⟩,⟨⟨⟨Z88,(R (R Z5385 u90 90) u107 107),Z88,Z88⟩,(R u7 Z1137 7),Z2323,Z3665⟩,⟨⟨(R u7 Z336 7),Z6793,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1497 u125 125),(R u121 Z2548 121),(R Z3998 u76 76)⟩,⟨⟨Z635,Z7225,Z635,Z635⟩,(R u100 Z1751 100),(R (R u121 Z2964 121) u125 125),Z4402⟩,⟨⟨(R Z806 u76 76),(R Z7591 u28 28),(R Z806 u76 76),(R Z806 u76 76)⟩,(R u7 Z1995 7),Z3376,(R (R Z4815 u38 38) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5715 u38 38) u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u71 Z1174 71),Z2401,Z3727⟩,⟨⟨(R u71 Z368 71),Z6835,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u127 Z1588 127),Z2638,(R Z4043 u76 76)⟩,⟨⟨Z687,Z7301,Z687,Z687⟩,(R u100 Z1852 100),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4554 u106 106) u107 107)⟩,⟨⟨(R u65 Z854 65),(R Z7695 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u100 Z2057 100),Z3430,(R (R Z4874 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5015 u50 50) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z982 20),(R Z7759 u28 28),(R u20 Z982 20),(R u20 Z982 20)⟩,Z2198,Z3569⟩,⟨⟨Z297,(R Z5797 u107 107),Z297,Z297⟩,(R (R Z1282 u90 90) u91 91),Z2472,Z3833⟩,⟨⟨(R u10 Z461 10),Z6926,(R u10 Z461 10),(R u10 Z461 10)⟩,Z1653,Z2825,(R Z4199 u22 22)⟩,⟨⟨(R u71 Z733 71),(R Z7448 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1897 u53 53),(R u127 Z3255 127),(R Z4650 u50 50)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,Z1105,(R Z2264 u36 36),Z3632⟩,⟨⟨(R u71 Z324 71),Z6760,(R u71 Z324 71),(R u71 Z324 71)⟩,Z1447,Z2500,(R Z3895 u76 76)⟩,⟨⟨(R u10 Z557 10),(R Z7192 u28 28),(R u10 Z557 10),(R u10 Z557 10)⟩,(R u65 Z1700 65),(R u57 Z2947 57),(R Z4283 u90 90)⟩,⟨⟨Z779,Z7557,Z779,Z779⟩,(R Z1971 u118 118),Z3328,(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5403 u50 50) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1145 7),Z2336,Z3692⟩,⟨⟨(R u7 Z340 7),Z6802,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u126 Z1535 126),(R Z2611 u118 118),(R (R Z4011 u76 76) u106 106)⟩,⟨⟨Z649,(R Z7248 u28 28),Z649,Z649⟩,Z1779,(R u57 Z3020 57),(R Z4425 u38 38)⟩,⟨⟨(R u1 Z814 1),(R Z7595 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2012 71),Z3385,(R (R (R Z4822 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5736 u38 38),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u56 (R u20 Z1189 20) 56),(R Z2422 u63 63),Z3737⟩,⟨⟨(R u10 (R u1 Z389 1) 10),(R Z6843 u28 28),(R u10 (R u1 Z389 1) 10),(R u10 (R u1 Z389 1) 10)⟩,(R Z1600 u91 91),Z2660,Z4071⟩,⟨⟨(R Z700 u74 74),Z7334,(R Z700 u74 74),(R Z700 u74 74)⟩,(R u100 Z1856 100),Z3107,(R Z4562 u106 106)⟩,⟨⟨Z909,(R Z7736 u28 28),Z909,Z909⟩,(R u100 Z2069 100),Z3446,(R (R Z4889 u50 50) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5022 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z7764 u28 28),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,Z2212,Z3589⟩,⟨⟨(R u7 Z305 7),Z5818,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u27 Z1358 27),(R Z2479 u64 64),Z3854⟩,⟨⟨Z515,(R Z6936 u28 28),Z515,Z515⟩,Z1657,(R u127 Z2869 127),(R Z4247 u22 22)⟩,⟨⟨(R u71 Z742 71),Z7479,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1919,(R u127 (R Z3259 u125 125) 127),Z4667⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R (R (R Z5336 u53 53) u90 90) u117 117),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,Z1119,(R u100 Z2285 100),Z3641⟩,⟨⟨(R u71 Z328 71),Z6780,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1471 u30 30) u61 61),Z2504,(R Z3975 u76 76)⟩,⟨⟨Z599,Z7202,Z599,Z599⟩,Z1712,(R u121 Z2952 121),(R (R (R Z4297 u53 53) u90 90) u117 117)⟩,⟨⟨Z787,(R Z7578 u28 28),Z787,Z787⟩,(R Z1976 u118 118),Z3351,(R (R Z4770 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5413 u53 53) u90 90) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1158 71),(R Z2346 u125 125),Z3710⟩,⟨⟨(R u7 Z344 7),Z6809,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u126 Z1546 126),Z2620,(R Z4019 u76 76)⟩,⟨⟨Z654,(R Z7254 u28 28),Z654,Z654⟩,(R Z1817 u107 107),(R u57 (R u27 Z3033 27) 57),Z4442⟩,⟨⟨(R u1 Z830 1),Z7625,(R u1 Z830 1),(R u1 Z830 1)⟩,(R u71 Z2019 71),Z3413,(R (R (R Z4859 u76 76) u106 106) u107 107)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5756 u106 106) u107 107),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,Z1222,Z2429,Z3752⟩,⟨⟨(R u65 Z427 65),(R Z6847 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2664,(R Z4084 u106 106)⟩,⟨⟨(R Z704 u74 74),Z7340,(R Z704 u74 74),(R Z704 u74 74)⟩,(R u100 Z1860 100),Z3120,(R Z4582 u106 106)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z7740 u28 28),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u57 Z2086 57),Z3456,(R (R (R Z4899 u53 53) u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4948 u53 53) u90 90) u117 117),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z7749 u28 28),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,(R u121 Z2126 121),Z3472⟩,⟨⟨Z290,(R (R (R Z5770 u53 53) u106 106) u117 117),Z290,Z290⟩,(R (R Z1234 u84 84) u120 120),(R u127 Z2441 127),Z3762⟩,⟨⟨(R u10 Z450 10),Z6881,(R u10 Z450 10),(R u10 Z450 10)⟩,Z1638,(R u20 Z2675 20),(R Z4099 u50 50)⟩,⟨⟨(R u7 Z714 7),Z7412,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u100 Z1866 100),(R u126 Z3206 126),(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z5204 u22 22) u53 53) u90 90) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1054,Z2248,Z3613⟩,⟨⟨(R u7 Z315 7),(R Z6410 u28 28),(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R u27 Z1365 27) u28 28),Z2486,Z3862⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z6996 u28 28),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,(R u1 Z1669 1),(R u56 (R u54 Z2890 54) 56),(R (R Z4271 u38 38) u90 90)⟩,⟨⟨(R u71 Z751 71),Z7497,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1952,(R u127 (R u126 Z3294 126) 127),Z4702⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5377 u90 90) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1128 u118 118),(R (R Z2316 u46 46) u61 61),Z3651⟩,⟨⟨(R u71 Z333 71),Z6789,(R u71 Z333 71),(R u71 Z333 71)⟩,Z1490,(R u121 Z2535 121),(R (R Z3988 u76 76) u90 90)⟩,⟨⟨Z629,(R Z7217 u28 28),Z629,Z629⟩,(R u100 Z1741 100),(R u121 Z2961 121),(R Z4382 u106 106)⟩,⟨⟨Z800,(R Z7588 u28 28),Z800,Z800⟩,(R u7 Z1987 7),Z3372,(R (R Z4794 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5710 u38 38) u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u71 Z1169 71),(R u126 Z2390 126),Z3724⟩,⟨⟨(R u71 Z365 71),Z6816,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u27 Z1564 27),Z2632,(R (R (R Z4034 u53 53) u76 76) u117 117)⟩,⟨⟨Z681,Z7294,Z681,Z681⟩,(R u100 Z1849 100),Z3071,(R (R Z4514 u38 38) u106 106)⟩,⟨⟨(R u65 Z849 65),(R Z7690 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2030,Z3424,(R (R Z4866 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5008 u38 38) u53 53) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z976 20),(R Z7753 u28 28),(R u20 Z976 20),(R u20 Z976 20)⟩,(R (R Z2157 u46 46) u58 58),Z3563⟩,⟨⟨Z294,(R Z5781 u106 106),Z294,Z294⟩,(R u57 (R u27 Z1250 27) 57),Z2459,Z3823⟩,⟨⟨(R u10 Z456 10),(R Z6922 u28 28),(R u10 Z456 10),(R u10 Z456 10)⟩,Z1646,(R u100 Z2700 100),Z4115⟩,⟨⟨(R u7 Z722 7),Z7421,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u100 Z1870 100),(R u127 Z3244 127),(R (R Z4635 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R (R (R Z5273 u22 22) u53 53) u106 106) u117 117),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R Z1073 u117 117),Z2255,Z3618⟩,⟨⟨(R u71 Z320 71),Z6753,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R Z1443 u76 76) u90 90) u91 91),Z2495,Z3868⟩,⟨⟨Z551,Z7016,Z551,Z551⟩,(R u65 Z1689 65),(R u57 Z2941 57),(R (R Z4278 u90 90) u107 107)⟩,⟨⟨Z774,Z7520,Z774,Z774⟩,Z1961,Z3317,(R (R Z4734 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1139 7),Z2325,Z3689⟩,⟨⟨(R u7 Z337 7),Z6795,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1498 u125 125),Z2602,(R (R Z4006 u38 38) u76 76)⟩,⟨⟨Z637,(R Z7238 u28 28),Z637,Z637⟩,Z1757,(R u126 (R u121 Z2992 121) 126),(R (R Z4406 u53 53) u117 117)⟩,⟨⟨Z808,(R Z7592 u28 28),Z808,Z808⟩,(R u7 Z1996 7),Z3380,(R (R Z4816 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5717 u38 38) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u71 Z1175 71),Z2402,Z3729⟩,⟨⟨(R u71 Z369 71),Z6836,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u127 Z1589 127),Z2645,(R Z4055 u22 22)⟩,⟨⟨Z692,Z7320,Z692,Z692⟩,(R u100 Z1853 100),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z4555 u106 106) u107 107)⟩,⟨⟨(R u65 Z856 65),Z7723,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2058,Z3441,(R (R (R Z4879 u53 53) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5016 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z983 20),(R Z7760 u28 28),(R u20 Z983 20),(R u20 Z983 20)⟩,Z2204,Z3572⟩,⟨⟨(R u7 Z302 7),(R (R (R Z5798 u53 53) u107 107) u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2475 u46 46) u64 64),Z3835⟩,⟨⟨(R u10 Z462 10),Z6930,(R u10 Z462 10),(R u10 Z462 10)⟩,Z1654,(R u56 Z2831 56),(R (R Z4215 u22 22) u106 106)⟩,⟨⟨(R u71 Z736 71),(R Z7449 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1899,(R u127 Z3256 127),Z4654⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5301 u22 22) u50 50),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1108,(R Z2266 u36 36),Z3633⟩,⟨⟨(R u71 Z325 71),Z6761,(R u71 Z325 71),(R u71 Z325 71)⟩,Z1461,Z2501,Z3898⟩,⟨⟨(R u10 Z559 10),Z7195,(R u10 Z559 10),(R u10 Z559 10)⟩,(R u65 Z1701 65),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4286 u90 90)⟩,⟨⟨Z780,Z7559,Z780,Z780⟩,(R Z1973 u118 118),Z3335,(R (R (R Z4747 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R Z5404 u50 50) u53 53) u90 90) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1146 7),(R Z2342 u125 125),Z3696⟩,⟨⟨(R u7 Z341 7),Z6804,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u126 Z1536 126),(R Z2612 u118 118),(R (R Z4012 u76 76) u106 106)⟩,⟨⟨Z651,(R Z7250 u28 28),Z651,Z651⟩,(R Z1787 u36 36),(R u57 Z3021 57),(R Z4430 u106 106)⟩,⟨⟨(R u1 Z817 1),(R Z7596 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u71 Z2013 71),Z3386,(R (R (R Z4834 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨Z247,(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),Z247,Z247⟩,(R u56 Z1191 56),Z2423,Z3739⟩,⟨⟨(R u10 (R u1 Z392 1) 10),(R Z6844 u28 28),(R u10 (R u1 Z392 1) 10),(R u10 (R u1 Z392 1) 10)⟩,Z1606,Z2661,(R Z4078 u38 38)⟩,⟨⟨(R Z701 u74 74),Z7336,(R Z701 u74 74),(R Z701 u74 74)⟩,(R u100 Z1857 100),Z3117,(R (R Z4566 u50 50) u106 106)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z7737 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2071,Z3451,(R (R (R (R Z4890 u50 50) u53 53) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5025 u53 53) u107 107) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R Z7765 u28 28),Z1023,Z1023⟩,Z2242,Z3591⟩,⟨⟨(R u7 Z306 7),(R Z5838 u50 50),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u27 Z1361 27),(R (R Z2480 u46 46) u64 64),Z3858⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z6961 u28 28),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,Z1658,(R (R Z2874 u117 117) u120 120),(R Z4258 u90 90)⟩,⟨⟨(R u71 Z745 71),Z7490,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1920 u117 117),(R u127 (R Z3260 u125 125) 127),(R Z4674 u50 50)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5348 u53 53) u90 90) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1124 u118 118),(R (R (R Z2291 u76 76) u106 106) u107 107),Z3642⟩,⟨⟨(R u71 Z329 71),Z6782,(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R Z1472 u30 30) u61 61),Z2505,(R Z3976 u76 76)⟩,⟨⟨Z620,Z7204,Z620,Z620⟩,(R (R Z1734 u36 36) u38 38),(R u121 Z2953 121),(R (R (R Z4299 u53 53) u90 90) u117 117)⟩,⟨⟨Z788,Z7581,Z788,Z788⟩,Z1977,Z3352,(R (R (R Z4774 u22 22) u76 76) u106 106)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5538 u38 38) u53 53) u117 117),Z141,Z141⟩,(R u71 Z1161 71),(R u126 Z2377 126),Z3713⟩,⟨⟨(R u71 Z361 71),Z6811,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1553,Z2623,(R Z4022 u76 76)⟩,⟨⟨(R u10 Z657 10),(R Z7255 u28 28),(R u10 Z657 10),(R u10 Z657 10)⟩,(R u100 Z1845 100),(R u57 (R u27 Z3034 27) 57),(R Z4446 u50 50)⟩,⟨⟨(R u65 Z840 65),Z7628,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2021 71),Z3415,(R (R Z4861 u76 76) u106 106)⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),(R (R (R (R Z5757 u53 53) u106 106) u107 107) u117 117),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,(R Z1229 u84 84),(R u127 Z2430 127),Z3754⟩,⟨⟨(R u65 Z428 65),Z6852,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2665,(R Z4086 u107 107)⟩,⟨⟨Z705,Z7342,Z705,Z705⟩,(R u100 Z1861 100),Z3123,(R Z4583 u106 106)⟩,⟨⟨(R u27 (R u20 Z926 20) 27),(R Z7743 u28 28),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,(R u57 Z2089 57),Z3458,(R (R Z4921 u22 22) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19005 ok19005)
