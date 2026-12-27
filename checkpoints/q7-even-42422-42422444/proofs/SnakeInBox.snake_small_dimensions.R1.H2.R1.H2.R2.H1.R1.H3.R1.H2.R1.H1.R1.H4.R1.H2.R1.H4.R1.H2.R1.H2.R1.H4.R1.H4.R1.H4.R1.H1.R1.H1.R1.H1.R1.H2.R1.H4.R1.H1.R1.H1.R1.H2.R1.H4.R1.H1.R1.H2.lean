import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s18027 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026930672914923592) (lf 57349) (lf 57349)) (node (lf 4765294659) (lf 972878684917268506) (lf 4765294659) (lf 4765294659)) (lf 13355938164705535279146) (lf 109960223260744)) (node (node (lf 9887797105876965343236) (lf 1117012562812010586) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 110514207752328) (lf 8781560015069509140550) (lf 110514207752328) (lf 110514207752328)) (lf 2105595) (lf 125351036977192)) (node (node (lf 119857170497674) (lf 1130525562596212762) (lf 119857170497674) (lf 119857170497674)) (lf 51132995624981) (lf 3391803) (lf 900814489917128748)) (node (node (lf 26941055131661) (lf 693629114774667272) (lf 26941055131661) (lf 26941055131661)) (lf 1810637) (lf 3375485) (lf 981884782781349942))) (node (node (node (lf 1335435) (lf 8412670172889455689804) (lf 1335435) (lf 1335435)) (node (lf 97926681115943860034904068) (lf 101166210334758) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 1949872) (lf 112159515197516)) (node (node (lf 5435957257) (lf 1117019159881777254) (lf 5435957257) (lf 5435957257)) (lf 1679437) (lf 3318163) (lf 1035940071326973992)) (node (node (lf 11476967587) (lf 137999850012710) (lf 11476967587) (lf 11476967587)) (lf 16577667271) (lf 3342663) (lf 954857686116761644)) (node (node (lf 3288719403) (lf 101164197216264) (lf 3288719403) (lf 3288719403)) (lf 7181492323) (lf 109960223064104) (lf 109959619084352))) (node (node (node (lf 9463472261) (lf 9150611993433217990732) (lf 9463472261) (lf 9463472261)) (node (lf 98531217785703672605851654) (lf 1071947978162110502) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1859795) (lf 9060728928)) (node (node (lf 14295408787) (lf 137998105034764) (lf 14295408787) (lf 14295408787)) (lf 5436465223) (lf 3211535) (lf 125351037239336)) (node (node (lf 94569074278532) (lf 138002265882686) (lf 94569074278532) (lf 94569074278532)) (lf 66526963769417) (lf 3440987) (lf 1035922480751755308)) (node (node (lf 2523172) (lf 6125012663782550487052) (lf 2523172) (lf 2523172)) (lf 1892455) (lf 1116987274916986924) (lf 1026940568519524416))) (node (node (node (lf 9740205138888510980100) (lf 1026937270387376212) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 44535120453641) (lf 118759604551742) (lf 44535120453641) (lf 44535120453641)) (lf 2023655) (lf 1035922479140667432)) (node (node (lf 1777815) (lf 1130512368188047382) (lf 1777815) (lf 1777815)) (lf 53331750395977) (lf 3244315) (lf 819749696624312364)) (node (node (lf 57727649128487) (lf 138004682096720) (lf 57727649128487) (lf 57727649128487)) (lf 9224371956933029675210) (lf 3285391) (lf 9150485880549023481910)) (node (node (lf 16644513974) (lf 765694407004733462) (lf 16644513974) (lf 16644513974)) (lf 9076870067985174806694) (lf 116557292929088) (lf 8456585280)))) (node (node (node (node (lf 548883) (lf 109959619280968) (lf 548883) (lf 548883)) (node (lf 13356277955) (lf 8781397866791225835556) (lf 13356277955) (lf 13356277955)) (lf 7315742797) (lf 1035937874786959432)) (node (node (lf 11610988677) (lf 125352782102624) (lf 11610988677) (lf 11610988677)) (node (lf 58829979623499) (lf 999907975907491910) (lf 58829979623499) (lf 58829979623499)) (lf 2105533) (lf 8456241192)) (node (node (lf 1220749) (lf 138001058660388) (lf 1220749) (lf 1220749)) (lf 12544200349672429731908) (lf 3350935) (lf 900814491930394668)) (node (node (lf 26941055082509) (lf 738665109840494600) (lf 26941055082509) (lf 26941055082509)) (lf 105785658228184424664121374) (lf 3473789) (lf 100064014630966))) (node (node (node (lf 1597603) (lf 954875279644983372) (lf 1597603) (lf 1597603)) (node (lf 117111747322053) (lf 101166210482214) (lf 117111747322053) (lf 117111747322053)) (lf 811091) (lf 116557293273172)) (node (node (lf 1812111379) (lf 1130488177992351752) (lf 1812111379) (lf 1812111379)) (lf 59928551710733) (lf 3547567) (lf 981901273039798312)) (node (node (lf 12013854883) (lf 138000118300714) (lf 12013854883) (lf 12013854883)) (lf 14161600663) (lf 3211601) (lf 981879283881033772)) (node (node (lf 4228243499) (lf 909801896486092808) (lf 4228243499) (lf 4228243499)) (lf 15504007363) (lf 119856096297000) (lf 1026932871938015296))) (node (node (node (lf 13221601413) (lf 1117004865827848268) (lf 13221601413) (lf 13221601413)) (node (lf 13893181639) (lf 972878685991010346) (lf 13893181639) (lf 13893181639)) (lf 2040053) (lf 1117019160754192486)) (node (node (lf 10256632915856606773254) (lf 1130525561656688652) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 6375989323) (lf 3326223) (lf 8456503336)) (node (node (lf 125355869642884) (lf 138004682096702) (lf 125355869642884) (lf 125355869642884)) (lf 1777877) (lf 3408225) (lf 900819985864589366)) (node (node (lf 1396180759832092710) (lf 972878683977744396) (lf 1396180759832092710) (lf 1396180759832092710)) (lf 65428391780423) (lf 954863185621057590) (lf 119855223881792))) (node (node (node (lf 109960357789828) (lf 1117009263874359380) (lf 109960357789828) (lf 109960357789828)) (node (lf 48933703852101) (lf 108863999836230) (lf 48933703852101) (lf 48933703852101)) (lf 1693419988264484952) (lf 954863182198259752)) (node (node (lf 1220745) (lf 137998776467478) (lf 1220745) (lf 1220745)) (lf 6107603027) (lf 3457325) (lf 900814488306450476)) (node (node (lf 57727112224777) (lf 5682227753418909384712) (lf 57727112224777) (lf 57727112224777)) (lf 1810525) (lf 3424627) (lf 8412634131997808754742)) (node (node (lf 21072527386) (lf 999881586957074454) (lf 21072527386) (lf 21072527386)) (lf 66527500754985) (lf 9328918592) (lf 9150503904843137646664)))) (node (node (node (node (lf 1204357) (lf 1026930674659786824) (lf 1204357) (lf 1204357)) (node (lf 13624729795) (lf 101166076461092) (lf 13624729795) (lf 13624729795)) (lf 7315497005) (lf 1117002668079775816)) (node (node (lf 253969) (lf 8456585312) (lf 253969) (lf 253969)) (node (lf 99740291233317385788735498) (lf 118754235842640) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1720444884563640382) (lf 1026930672914726952)) (node (node (lf 6375596059) (lf 1130525563267301412) (lf 6375596059) (lf 6375596059)) (lf 9003002018649834406036) (lf 3522881) (lf 8412634126500250615852)) (node (node (lf 97318390292621) (lf 747672309095251976) (lf 97318390292621) (lf 97318390292621)) (lf 53332690051161) (lf 3383707) (lf 1116992771199942710))) (node (node (node (lf 2483101701) (lf 9150566957436944203852) (lf 2483101701) (lf 2483101701)) (node (lf 125908377247941) (lf 1071957877524906022) (lf 125908377247941) (lf 125908377247941)) (lf 2007251) (lf 119856096428122)) (node (node (lf 12013707411) (lf 138001058430984) (lf 12013707411) (lf 12013707411)) (lf 112713566560397) (lf 3227913) (lf 116555346772008)) (node (node (lf 3020202019) (lf 138000118448170) (lf 3020202019) (lf 3020202019)) (lf 1108007568621060246) (lf 3342675) (lf 94565114314796)) (node (node (lf 7449600047) (lf 891787498379329544) (lf 7449600047) (lf 7449600047)) (lf 13134568226422340206660) (lf 9329000488) (lf 981901273039798336))) (node (node (node (lf 188423) (lf 9150566961834990714964) (lf 188423) (lf 188423)) (node (lf 15503843527) (lf 972870984980430890) (lf 15503843527) (lf 15503843527)) (lf 8523817079) (lf 136348502573176)) (node (node (lf 12282159251) (lf 137998641905684) (lf 12282159251) (lf 12282159251)) (lf 7449862223) (lf 3326229) (lf 126450951569448)) (node (node (lf 100066766635142) (lf 138001997692998) (lf 100066766635142) (lf 100066766635142)) (lf 16711885001) (lf 3424613) (lf 100062001102902)) (node (node (lf 135802102669479) (lf 675621314945531924) (lf 135802102669479) (lf 135802102669479)) (lf 127008828350631) (lf 100064887046198) (lf 8456503360))) (node (node (node (lf 352267) (lf 1117012562409160794) (lf 352267) (lf 352267)) (node (lf 48933703852041) (lf 111063023288394) (lf 48933703852041) (lf 48933703852041)) (lf 1153058410315284696) (lf 100062672109608)) (node (node (lf 1777801) (lf 1130496975293464602) (lf 1777801) (lf 1777801)) (lf 14295916739) (lf 3391797) (lf 94564442964012)) (node (node (lf 58826892337187) (lf 7453160220494521352200) (lf 58826892337187) (lf 58826892337187)) (lf 6510321749) (lf 3408249) (lf 918834387998048310)) (node (node (lf 69823350956087) (lf 6272640667264605274138) (lf 69823350956087) (lf 69823350956087)) (lf 57731139051561) (lf 136348502523968) (lf 8412670170690432434248)))) (node (node (node (node (lf 1204359) (lf 109959619362888) (lf 1204359) (lf 1204359)) (node (lf 55530505183301) (lf 765703200279183398) (lf 55530505183301) (lf 55530505183301)) (lf 16040911055) (lf 112159514951756)) (node (node (lf 13825556614) (lf 1117018059967381604) (lf 13825556614) (lf 13825556614)) (lf 927853687049044106) (lf 3187075) (lf 109959619084328)) (node (node (lf 1335331) (lf 138001058676774) (lf 1335331) (lf 1335331)) (lf 14564352199) (lf 3162439) (lf 918828890439909420)) (node (node (lf 792728653582860428) (lf 8191120055436793167880) (lf 792728653582860428) (lf 792728653582860428)) (lf 12986944728738600517712) (lf 3539327) (lf 981894675969933376))) (node (node (node (lf 4630618117) (lf 112157300359244) (lf 4630618117) (lf 4630618117)) (node (lf 8412634141899923931268) (lf 7453376409769309945894) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2023603) (lf 125353386082400)) (node (node (lf 7748434236364146507923) (lf 1130488178260787212) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 990904631520952460) (lf 3195149) (lf 1035947767908483112)) (node (node (lf 6778331173) (lf 1130534359763107882) (lf 6778331173) (lf 6778331173)) (lf 1777753) (lf 3490133) (lf 9150611975841031946284)) (node (node (lf 1450156) (lf 74773770665992) (lf 1450156) (lf 1450156)) (lf 134155788370116) (lf 900814492802809900) (lf 116555346772032))) (node (node (node (lf 1237127) (lf 116555346870356) (lf 1237127) (lf 1237127)) (node (lf 48933166964805) (lf 972874283515314224) (lf 48933166964805) (lf 48933166964805)) (lf 8523800631) (lf 900814488306286632)) (node (node (lf 1237141) (lf 1130494776001740822) (lf 1237141) (lf 1237141)) (lf 14966972615) (lf 3277079) (lf 136347898544168)) (node (node (lf 26940786663461) (lf 138002266128458) (lf 26940786663461) (lf 26940786663461)) (lf 52232909840411) (lf 3359083) (lf 1116992771199598646)) (node (node (lf 9076626847213796245654) (lf 81370840432660) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1108016365720846502) (lf 100064618856502) (lf 125352782102592))) (node (node (node (lf 1400971) (lf 1026940570264436826) (lf 1400971) (lf 1400971)) (node (lf 110514274869385) (lf 130854232637544) (lf 110514274869385) (lf 110514274869385)) (lf 1153058410180837560) (lf 112155286831144)) (node (node (lf 6107160603) (lf 1130512368456482842) (lf 6107160603) (lf 6107160603)) (lf 1728659) (lf 3359031) (lf 1116987273641459756)) (node (node (lf 94569476931722) (lf 6272586614173472079880) (lf 94569476931722) (lf 94569476931722)) (lf 14832853197) (lf 3506553) (lf 9150539923744552026166)) (node (node (lf 175926223028272) (lf 7453232287984164061210) (lf 175926223028272) (lf 175926223028272)) (lf 59930565173291) (lf 918844284475113544) (lf 8412697192288196706376))))) (node (node (node (node (node (lf 155653) (lf 1035937872303882312) (lf 155653) (lf 155653)) (node (lf 5033730115) (lf 999883785980330010) (lf 5033730115) (lf 5033730115)) (lf 13355929156955920744490) (lf 109960491696200)) (node (node (lf 81000834017446539126980612) (lf 1035953265466703968) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 118760746303624) (lf 972886377069412422) (lf 118760746303624) (lf 118760746303624)) (lf 2056413) (lf 126450682822696)) (node (node (lf 1269909) (lf 137999044902938) (lf 1269909) (lf 1269909)) (lf 51133264076869) (lf 3440955) (lf 8412616112101741101100)) (node (node (lf 24741897609229) (lf 8191047997842755108872) (lf 24741897609229) (lf 24741897609229)) (lf 1826911) (lf 3391869) (lf 1026920777310273590))) (node (node (node (lf 1597579) (lf 8486457149184428113996) (lf 1597579) (lf 1597579)) (node (lf 125907571876035) (lf 882806693175001126) (lf 125907571876035) (lf 125907571876035)) (lf 2097328) (lf 981901276328181844)) (node (node (lf 5436219409) (lf 136347898544234) (lf 5436219409) (lf 5436219409)) (lf 44535388921925) (lf 3326211) (lf 112157300195368)) (node (node (lf 12013838499) (lf 1130525563401519142) (lf 12013838499) (lf 12013838499)) (lf 14564253847) (lf 3195211) (lf 9150539918246993887276)) (node (node (lf 3288719399) (lf 972878683709308936) (lf 3288719399) (lf 3288719399)) (lf 15504023779) (lf 109960491499560) (lf 954875276826345536))) (node (node (node (lf 11074084997) (lf 1026932873683042380) (lf 11074084997) (lf 11074084997)) (node (lf 12027736546106405347334) (lf 7453277332776530870314) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1859763) (lf 1117018061242564708)) (node (node (lf 1745045) (lf 1130512367516958732) (lf 1745045) (lf 1745045)) (lf 6376005711) (lf 3244303) (lf 126450683084840)) (node (node (lf 125355869642914) (lf 16844980286) (lf 125355869642914) (lf 125355869642914)) (lf 1549304248486494280) (lf 3490139) (lf 1116987273641803820)) (node (node (lf 2523156) (lf 738667308863750156) (lf 2523156) (lf 2523156)) (lf 61029942616135) (lf 100064618348598) (lf 1035947767908483136))) (node (node (node (lf 79791760605864921497911300) (lf 9150611997831264501844) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57730333745223) (lf 122058139484222) (lf 57730333745223) (lf 57730333745223)) (lf 16577781943) (lf 94565113888808)) (node (node (lf 12416376969) (lf 1130514567211335702) (lf 12416376969) (lf 12416376969)) (lf 12396576851988690042896) (lf 3309863) (lf 8412535047308448284716)) (node (node (lf 57727112241161) (lf 1130525566756962392) (lf 57727112241161) (lf 57727112241161)) (lf 9224371956933029675162) (lf 3482023) (lf 900819989488533558)) (node (node (lf 4228210715) (lf 792716004769005590) (lf 4228210715) (lf 4228210715)) (lf 66527500755045) (lf 116557561364544) (lf 136347898544192)))) (node (node (node (node (lf 548899) (lf 8486529204579442917448) (lf 548899) (lf 548899)) (node (lf 13624713411) (lf 6494019616045590200356) (lf 13624713411) (lf 13624713411)) (lf 7315742765) (lf 109960223342664)) (node (node (lf 13758472325) (lf 1117019159478976608) (lf 13758472325) (lf 13758472325)) (node (lf 58829979607107) (lf 111057654382666) (lf 58829979607107) (lf 58829979607107)) (lf 1153058959936684220) (lf 918844280247222312)) (node (node (lf 990895282450497676) (lf 137999715647524) (lf 990895282450497676) (lf 990895282450497676)) (lf 12544200349672429731860) (lf 3375425) (lf 7822338316140471222316)) (node (node (lf 11068532859376786292772) (lf 8781388844198808289288) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 12913288357382577569822) (lf 3506557) (lf 1026920777712959542))) (node (node (node (lf 7158066364012550996100) (lf 981896875395989580) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125907840344261) (lf 972878685722574886) (lf 125907840344261) (lf 125907840344261)) (lf 203417570787410) (lf 119856096346202)) (node (node (lf 5570207763) (lf 1130493675550572552) (lf 5570207763) (lf 5570207763)) (lf 44535388872717) (lf 3383707) (lf 116554675683368)) (node (node (lf 15235080355) (lf 1130511270018580522) (lf 15235080355) (lf 15235080355)) (lf 14966907031) (lf 3244369) (lf 9150566939844758159404)) (node (node (lf 7449468971) (lf 74772159905800) (lf 7449468971) (lf 7449468971)) (lf 15504007331) (lf 9060483112) (lf 1035940071326974016))) (node (node (node (lf 11074183301) (lf 112158642618444) (lf 11074183301) (lf 11074183301)) (node (lf 127007486189767) (lf 101166479114282) (lf 127007486189767) (lf 127007486189767)) (lf 2007269) (lf 126453166358630)) (node (node (lf 1252017190627065862) (lf 137998105378828) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 7449731147) (lf 3178773) (lf 1035953265466703912)) (node (node (lf 1368103) (lf 1130514570432561222) (lf 1368103) (lf 1368103)) (lf 16711885001) (lf 3490145) (lf 918834384642506806)) (node (node (lf 1396180759832092694) (lf 101164465848332) (lf 1396180759832092694) (lf 1396180759832092694)) (lf 61029808136231) (lf 954863185889493046) (lf 125351037239360))) (node (node (node (lf 1138699) (lf 116556689129556) (lf 1138699) (lf 1138699)) (node (lf 44535120437257) (lf 972886383511928902) (lf 44535120437257) (lf 44535120437257)) (lf 206716307161192) (lf 100062001020968)) (node (node (lf 1515669) (lf 1130534358420930582) (lf 1515669) (lf 1515669)) (lf 12470404363979179180050) (lf 3522861) (lf 918828887084367916)) (node (node (lf 57727649128457) (lf 630578718783406088) (lf 57727649128457) (lf 57727649128457)) (lf 6510321755) (lf 3506547) (lf 8486421108292781178934)) (node (node (lf 1548461) (lf 891795196571336726) (lf 1548461) (lf 1548461)) (lf 57731273269289) (lf 125353654517824) (lf 918844283602698312)))) (node (node (node (node (lf 1335429) (lf 9150620998433449492552) (lf 1335429) (lf 1335429)) (node (lf 15235375299) (lf 972867686445547556) (lf 15235375299) (lf 15235375299)) (lf 1957999) (lf 109960223506504)) (node (node (lf 81605370723245044590002182) (lf 136347898544224) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 120410416455883) (lf 1720444884563509310) (lf 1035937872303685672)) (node (node (lf 4228112407) (lf 137999715991588) (lf 4228112407) (lf 4228112407)) (lf 9002984002601856041108) (lf 3547567) (lf 8486421102795223040044)) (node (node (lf 95119232770189) (lf 8781397851398063046664) (lf 95119232770189) (lf 95119232770189)) (lf 53332690051153) (lf 3408255) (lf 100064014712886))) (node (node (node (lf 4630585349) (lf 981896877409255500) (lf 4630585349) (lf 4630585349)) (node (lf 125907840311429) (lf 891803990382592038) (lf 125907840311429) (lf 125907840311429)) (lf 2056439) (lf 1117012563684425818)) (node (node (lf 10403111059) (lf 137997836599304) (lf 10403111059) (lf 10403111059)) (lf 120960038027460) (lf 3260681) (lf 1117009263874179112)) (node (node (lf 6778298403) (lf 1130522265135022122) (lf 6778298403) (lf 6778298403)) (lf 1108004269683425430) (lf 3391829) (lf 1116987273641721900)) (node (node (lf 1450033) (lf 7969885227341442498568) (lf 1450033) (lf 1450033)) (lf 13134568226422340206628) (lf 136348770959400) (lf 116554675683392))) (node (node (node (lf 319495) (lf 981901275455766612) (lf 319495) (lf 319495)) (node (lf 8486430125394151096454) (lf 101166881423408) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8121147495) (lf 136348771008632)) (node (node (lf 1237139) (lf 1130512368053829652) (lf 1237139) (lf 1237139)) (lf 13893198023) (lf 3162391) (lf 126452293746728)) (node (node (lf 126455045701766) (lf 1130534361642156102) (lf 126455045701766) (lf 126455045701766)) (lf 1794139) (lf 3457381) (lf 1026920777310011446)) (node (node (lf 100617327796375) (lf 693635713455046676) (lf 100617327796375) (lf 100617327796375)) (lf 135805726941351) (lf 100064887128118) (lf 1035953265466703936))) (node (node (node (lf 614411) (lf 119855223930970) (lf 614411) (lf 614411)) (node (lf 57729796874249) (lf 12348883024) (lf 57729796874249) (lf 57729796874249)) (lf 1153058410315284664) (lf 1116992771199516712)) (node (node (lf 1777849) (lf 1130500273828397082) (lf 1777849) (lf 1777849)) (lf 14295916691) (lf 3424565) (lf 1026915279751872556)) (node (node (lf 7181017131) (lf 675614716265152520) (lf 7181017131) (lf 7181017131)) (lf 6510321741) (lf 3424633) (lf 954863183003811894)) (node (node (lf 8523341879) (lf 828753601236353050) (lf 8523341879) (lf 8523341879)) (lf 66527500509225) (lf 136348770959424) (lf 8486457146985404858440)))) (node (node (node (node (lf 1335431) (lf 1117002667207360584) (lf 1335431) (lf 1335431)) (node (lf 55531042054213) (lf 7453250308979743342630) (lf 55531042054213) (lf 55531042054213)) (lf 16040902862) (lf 1035940073810214988)) (node (node (lf 1140957193) (lf 125352782151780) (lf 1140957193) (lf 1140957193)) (lf 981897982156300426) (lf 3195139) (lf 954875276826345512)) (node (node (lf 2885984291) (lf 137999849865254) (lf 2885984291) (lf 2885984291)) (lf 14967054535) (lf 3211591) (lf 8043735273822407524396)) (node (node (lf 846773498580123788) (lf 828759097586614280) (lf 846773498580123788) (lf 846773498580123788)) (lf 1585320401457348696) (lf 94567328481320) (lf 109957605818432))) (node (node (node (lf 2483200005) (lf 1117004865827766348) (lf 2483200005) (lf 2483200005)) (node (lf 8412670172895966150788) (lf 909818391173873702) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2056419) (lf 126452897726560)) (node (node (lf 1220629) (lf 1130493675819008012) (lf 1220629) (lf 1220629)) (lf 120960037978252) (lf 3244301) (lf 119853881704488)) (node (node (lf 6778363941) (lf 138000521101360) (lf 6778363941) (lf 6778363941)) (lf 53332287332425) (lf 3539285) (lf 1026915281496997932)) (node (node (lf 12282388643) (lf 972852293282758664) (lf 12282388643) (lf 12282388643)) (lf 134155788370084) (lf 981879286095626284) (lf 1117009263874179136))) (node (node (node (lf 1368199) (lf 1117009263874277460) (lf 1368199) (lf 1368199)) (node (lf 57729259987013) (lf 108863999754302) (lf 57729259987013) (lf 57729259987013)) (lf 16712130791) (lf 918828887084204072)) (node (node (lf 10134659209) (lf 1130496975025029142) (lf 10134659209) (lf 10134659209)) (lf 16040714439) (lf 3326231) (lf 819749694476828716)) (node (node (lf 22542605918217) (lf 1130534361910591562) (lf 22542605918217) (lf 22542605918217)) (lf 50033349713947) (lf 3391851) (lf 7822320307239519846454)) (node (node (lf 1107986675685179542) (lf 693636810148102166) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1071983720075411622) (lf 109960223064128) (lf 1117019159478976576))) (node (node (node (lf 1663115) (lf 1035947769519194202) (lf 1663115) (lf 1663115)) (node (lf 119310502109321) (lf 108858631045182) (lf 119310502109321) (lf 119310502109321)) (lf 2056411) (lf 116553870213160)) (node (node (lf 6107127827) (lf 1130514567479771162) (lf 6107127827) (lf 6107127827)) (lf 14698569923) (lf 3424567) (lf 94566456229932)) (node (node (lf 11476942986) (lf 693629113566707720) (lf 11476942986) (lf 11476942986)) (lf 1810651) (lf 3539321) (lf 954863185017077814)) (node (node (lf 21475369022) (lf 8191102050933888303130) (lf 21475369022) (lf 21475369022)) (lf 61030076604459) (lf 954873081225707592) (lf 981894677043822664))))) (node (node (node (node (node (lf 286725) (lf 109958277103688) (lf 286725) (lf 286725)) (node (lf 5570601027) (lf 891797395594592282) (lf 5570601027) (lf 5570601027)) (lf 13355938164155175485482) (lf 1026930675263766600)) (node (node (lf 9887797121270329483274) (lf 125351439925344) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 118760746287240) (lf 108858631127110) (lf 118760746287240) (lf 118760746287240)) (lf 2056381) (lf 7114063912)) (node (node (lf 1269901) (lf 1130496975964553252) (lf 1269901) (lf 1269901)) (lf 51133264076821) (lf 3473723) (lf 900814490588217388)) (node (node (lf 59926403964965) (lf 6272631650169745866760) (lf 59926403964965) (lf 59926403964965)) (lf 69825498701915) (lf 3416479) (lf 100062672453686))) (node (node (node (lf 1335443) (lf 954875278302806092) (lf 1335443) (lf 1335443)) (node (lf 125907840311491) (lf 891813892429758502) (lf 125907840311491) (lf 125907840311491)) (lf 974947) (lf 116557561462868)) (node (node (lf 1204243) (lf 1130480481410842632) (lf 1204243) (lf 1204243)) (lf 59928820162635) (lf 3350935) (lf 1117004865827602472)) (node (node (lf 15235063971) (lf 1130534359494672422) (lf 15235063971) (lf 15235063971)) (lf 16577667223) (lf 3457357) (lf 954857687458938924)) (node (node (lf 7449485359) (lf 101164197412872) (lf 7449485359) (lf 7449485359)) (lf 15369789635) (lf 112159514787880) (lf 981896874993221696))) (node (node (node (lf 13221568645) (lf 9150621000632472748108) (lf 13221568645) (lf 13221568645)) (node (lf 12027736546106338197510) (lf 101166478770218) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1728691) (lf 125353654730852)) (node (node (lf 14295408773) (lf 1130514566540247052) (lf 14295408773) (lf 14295408773)) (lf 7449747535) (lf 3260687) (lf 7114326056)) (node (node (lf 125355399856260) (lf 138003608223806) (lf 125355399856260) (lf 125355399856260)) (lf 14564368585) (lf 3277151) (lf 94566456573996)) (node (node (lf 1499191) (lf 828753600296828940) (lf 1499191) (lf 1499191)) (lf 61029942616103) (lf 900819990092513334) (lf 119853881704512))) (node (node (node (lf 9740205152083120300038) (lf 1026937271729553492) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 48933166964745) (lf 12348883006) (lf 48933166964745) (lf 48933166964745)) (lf 2023607) (lf 1116987273641295912)) (node (node (lf 14563860617) (lf 137998776270870) (lf 14563860617) (lf 14563860617)) (lf 12396644407632502259728) (lf 3408169) (lf 819749697295401004)) (node (node (lf 26940786647049) (lf 1130534363252768862) (lf 26940786647049) (lf 26940786647049)) (lf 9224371956933029609626) (lf 3359091) (lf 7822338321638029361206)) (node (node (lf 21072691242) (lf 101165136592918) (lf 21072691242) (lf 21072691242)) (lf 57731273498665) (lf 119856096297024) (lf 8412634141893413404744)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026930673317609544) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 14161584323) (lf 828759099465662500) (lf 14161584323) (lf 14161584323)) (lf 7315693645) (lf 109960491778120)) (node (node (lf 13758734477) (lf 126452293746784) (lf 13758734477) (lf 13758734477)) (node (lf 99739700883462732043010058) (lf 972888577166475338) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 69826438225983) (lf 954873077803057192)) (node (node (lf 2080595991) (lf 1130512369127571492) (lf 2080595991) (lf 2080595991)) (lf 12544200349672429617172) (lf 3408193) (lf 8043699245025388494892)) (node (node (lf 11068532859376786243596) (lf 6272640657369000624136) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 14967070927) (lf 3539325) (lf 1026920779055136822))) (node (node (node (lf 872488965) (lf 8412697194487219961932) (lf 872488965) (lf 872488965)) (node (lf 125908377215173) (lf 999900283486847014) (lf 125908377215173) (lf 125908377215173)) (lf 2023669) (lf 1026940571136852058)) (node (node (lf 1812127763) (lf 1130494775062216712) (lf 1812127763) (lf 1812127763)) (lf 100344827939109294114947140) (lf 3178761) (lf 1026937269984591912)) (node (node (lf 15235113123) (lf 1130512369530224682) (lf 15235113123) (lf 15235113123)) (lf 1108007568621060294) (lf 3342673) (lf 981879285223211052)) (node (node (lf 4228243495) (lf 999873890375680008) (lf 4228243495) (lf 4228243495)) (lf 1876069) (lf 125353654517800) (lf 112157300195392))) (node (node (node (lf 13221798021) (lf 1117004866230616140) (lf 13221798021) (lf 13221798021)) (node (lf 15503794375) (lf 909820588183765034) (lf 15503794375) (lf 15503794375)) (lf 2007253) (lf 136348770959466)) (node (node (lf 1252030384766599174) (lf 1130488178797658132) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 6375989319) (lf 3195157) (lf 1117018059967332392)) (node (node (lf 56628540153895) (lf 138001997496390) (lf 56628540153895) (lf 56628540153895)) (lf 1777865) (lf 3514795) (lf 954863182198341686)) (node (node (lf 1396180759362191382) (lf 891789699013197836) (lf 1396180759362191382) (lf 1396180759362191382)) (lf 108203214782563847118798886) (lf 981884783653765174) (lf 7114326080))) (node (node (node (lf 106507) (lf 1117009264277127252) (lf 106507) (lf 106507)) (node (lf 48933166948361) (lf 108864000032838) (lf 48933166948361) (lf 48933166948361)) (lf 206716307161176) (lf 1026920777309929512)) (node (node (lf 1777813) (lf 1130493676758532122) (lf 1777813) (lf 1777813)) (lf 1745107) (lf 3178801) (lf 954857684640202796)) (node (node (lf 10920688686960707141640) (lf 6272568599774962565128) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 6241869909) (lf 3252619) (lf 918834386655871030)) (node (node (lf 4362592311) (lf 909809595080851478) (lf 4362592311) (lf 4362592311)) (lf 66527500738633) (lf 126453166161984) (lf 8043735289215570313288)))) (node (node (node (node (lf 1597573) (lf 1035937873914544200) (lf 1597573) (lf 1597573)) (node (lf 1613893) (lf 1071946878650482724) (lf 1613893) (lf 1613893)) (lf 69826438324327) (lf 954875280517398604)) (node (node (lf 1695883) (lf 9150621013826612281444) (lf 1695883) (lf 1695883)) (lf 120410282221763) (lf 1720444884026638398) (lf 109958276907048)) (node (node (lf 6375596055) (lf 1130534359360454692) (lf 6375596055) (lf 6375596055)) (lf 9003002017000365523092) (lf 3260741) (lf 918828889097732140)) (node (node (lf 97318390243469) (lf 7305676339897124077576) (lf 97318390243469) (lf 97318390243469)) (lf 53332690018385) (lf 3441023) (lf 1116992771602710582))) (node (node (node (lf 1409392645) (lf 1026932871938179148) (lf 1409392645) (lf 1409392645)) (node (lf 125908377182341) (lf 909818389160509478) (lf 125908377182341) (lf 125908377182341)) (lf 2023651) (lf 119855828156506)) (node (node (lf 14161207443) (lf 1130514566271811592) (lf 14161207443) (lf 14161207443)) (lf 112713499443340) (lf 3326217) (lf 116556688949288)) (node (node (lf 3020234789) (lf 1130525563669954602) (lf 3020234789) (lf 3020234789)) (lf 1108007568620961942) (lf 3424597) (lf 94566456492076)) (node (node (lf 35737416605737) (lf 891787499989942280) (lf 35737416605737) (lf 35737416605737)) (lf 13134568224772871192612) (lf 9329164328) (lf 1026937269984591936))) (node (node (node (lf 581639) (lf 1026937269984690260) (lf 581639) (lf 581639)) (node (lf 1646665) (lf 972878686393663536) (lf 1646665) (lf 1646665)) (lf 8121147447) (lf 819749693805658152)) (node (node (lf 1499287) (lf 137998642249748) (lf 1499287) (lf 1499287)) (lf 14966972619) (lf 3211543) (lf 136347495776296)) (node (node (lf 1035927981061849222) (lf 138002265931850) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 51133398278171) (lf 3506533) (lf 1035927976698970166)) (node (node (lf 828762948696850582) (lf 828753600833699860) (lf 828762948696850582) (lf 828762948696850582)) (lf 131407143297191) (lf 1116992772206690358) (lf 125351439925312))) (node (node (node (lf 1155211) (lf 1026940568922259546) (lf 1155211) (lf 1155211)) (node (lf 57730333745161) (lf 118759604682840) (lf 57730333745161) (lf 57730333745161)) (lf 9445854497302812229816) (lf 100064014286888)) (node (node (lf 972878684649324680) (lf 138001058578458) (lf 972878684649324680) (lf 972878684649324680)) (lf 1794259) (lf 3473717) (lf 1035922479140831276)) (node (node (lf 94569476931722) (lf 8191029983444245594120) (lf 94569476931722) (lf 94569476931722)) (lf 6241820749) (lf 3449251) (lf 8412670160794827784246)) (node (node (lf 8523341871) (lf 747682204699901978) (lf 8523341871) (lf 8523341871)) (lf 61030211084363) (lf 9060728896) (lf 9150539933640156676168)))) (node (node (node (node (lf 1597575) (lf 8043735291414593568844) (lf 1597575) (lf 1597575)) (node (lf 55531042086981) (lf 8191120071929467584550) (lf 55531042086981) (lf 55531042086981)) (lf 17248936113) (lf 112159515033676)) (node (node (lf 5435957261) (lf 1117018060370149476) (lf 5435957261) (lf 5435957261)) (lf 981896882577490058) (lf 3252619) (lf 112156629106728)) (node (node (lf 2886000675) (lf 1130512369261789222) (lf 2886000675) (lf 2886000675)) (lf 16577716441) (lf 3227975) (lf 954857685445673004)) (node (node (lf 846771849111306380) (lf 101164197068808) (lf 846771849111306380) (lf 846771849111306380)) (lf 1859683) (lf 100064886702120) (lf 1026930672914726976))) (node (node (node (lf 4630683653) (lf 112158642536524) (lf 4630683653) (lf 4630683653)) (node (lf 1630279) (lf 8781559997477323096102) (lf 1630279) (lf 1630279)) (lf 2056403) (lf 136348502524000)) (node (node (lf 1243039678052057092) (lf 1130494775330652172) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 1695823) (lf 3326221) (lf 1117012562409111592)) (node (node (lf 125905692565667) (lf 16845832254) (lf 125905692565667) (lf 125905692565667)) (lf 66526963769429) (lf 3277145) (lf 1035922479409578028)) (node (node (lf 12282388627) (lf 1071931485487693832) (lf 12282388627) (lf 12282388627)) (lf 1099004218327990436) (lf 1026915282369413164) (lf 116556688949312))) (node (node (node (lf 1630343) (lf 116556689047636) (lf 1630343) (lf 1630343)) (node (lf 48933703852103) (lf 111063023042622) (lf 48933703852103) (lf 48933703852103)) (lf 2040055) (lf 954857684640038952)) (node (node (lf 1237129) (lf 138001058545686) (lf 1237129) (lf 1237129)) (lf 16040845519) (lf 3162395) (lf 7527091331768779194412)) (node (node (lf 57727112241189) (lf 138003608223824) (lf 57727112241189) (lf 57727112241189)) (lf 12765570287955625001034) (lf 3441003) (lf 900819987475267638)) (node (node (lf 1107986125593821334) (lf 8191048005539336503318) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1108012517094375590) (lf 109960491499584) (lf 126452293746752))) (node (node (node (lf 1155085) (lf 1117012562409242714) (lf 1155085) (lf 1155085)) (node (lf 118760746303684) (lf 972885277557784644) (lf 118760746303684) (lf 118760746303684)) (lf 893021) (lf 119852807749672)) (node (node (lf 10404368998033136959498) (lf 137999044706330) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 14698569875) (lf 3522871) (lf 7527172396562072010796)) (node (node (lf 1417261) (lf 7305604282303086018568) (lf 1417261) (lf 1417261)) (lf 14832804045) (lf 3187075) (lf 981884781439172662)) (node (node (lf 21475369008) (lf 765696603209416730) (lf 21475369008) (lf 21475369008)) (lf 13355938164705535475786) (lf 981894678989979720) (lf 9150566955237920948296))))) (node (node (node (node (node (lf 548869) (lf 1117002666804510792) (lf 548869) (lf 548869)) (node (lf 5033746499) (lf 828753601907441700) (lf 5033746499) (lf 5033746499)) (lf 7315742821) (lf 1035937874518523976)) (node (node (lf 9887797121270128132100) (lf 1117018059967332448) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1663051) (lf 972886378143219782) (lf 1663051) (lf 1663051)) (lf 2105565) (lf 136347495432232)) (node (node (lf 10403094669) (lf 1130500274499485732) (lf 10403094669) (lf 10403094669)) (lf 48933972254741) (lf 3522875) (lf 9150485875051465343020)) (node (node (lf 59926403964941) (lf 828752500516749320) (lf 59926403964941) (lf 59926403964941)) (lf 12913153249393756454942) (lf 3441021) (lf 1116992771199860790))) (node (node (node (lf 1597587) (lf 9150539935839179931724) (lf 1597587) (lf 1597587)) (node (lf 125908377182403) (lf 909828290939273254) (lf 125908377182403) (lf 125908377182403)) (lf 974931) (lf 1117009265149542484)) (node (node (lf 1543675923) (lf 1130485978969063432) (lf 1543675923) (lf 1543675923)) (lf 44535388921869) (lf 3449251) (lf 112158642372648)) (node (node (lf 11476983971) (lf 138001058709546) (lf 11476983971) (lf 11476983971)) (lf 14967005383) (lf 3178833) (lf 981879283209945132)) (node (node (lf 3154468903) (lf 891787497708175368) (lf 3154468903) (lf 3154468903)) (lf 15369789603) (lf 116557561364520) (lf 112156629106752))) (node (node (node (lf 11074117765) (lf 1035940072937799756) (lf 11074117765) (lf 11074117765)) (node (lf 13490512067) (lf 891813892698193962) (lf 13490512067) (lf 13490512067)) (lf 9224480056518695862450) (lf 126453166194790)) (node (node (lf 1237015) (lf 137998105182220) (lf 1237015) (lf 1237015)) (lf 5302214727) (lf 3293455) (lf 136347495694376)) (node (node (lf 1026915284114751620) (lf 16845176894) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 16711885013) (lf 3342687) (lf 1116987274044571692)) (node (node (lf 34638307581975) (lf 101164465504268) (lf 34638307581975) (lf 34638307581975)) (lf 57731273252903) (lf 918834388870463542) (lf 1117012562409111616))) (node (node (node (lf 13490004101) (lf 1035944470984310868) (lf 13490004101) (lf 13490004101)) (node (lf 57729259986953) (lf 130854232637502) (lf 57729259986953) (lf 57729259986953)) (lf 2039929) (lf 100059853537320)) (node (node (lf 14564139159) (lf 1130525562327777302) (lf 14564139159) (lf 14564139159)) (lf 1728595) (lf 3391789) (lf 819749698637578284)) (node (node (lf 57727649128485) (lf 5534653800828964536328) (lf 57727649128485) (lf 57727649128485)) (lf 9224362949183415074970) (lf 3391859) (lf 918834385984782390)) (node (node (lf 21072691226) (lf 101165136936982) (lf 21072691226) (lf 21072691226)) (lf 66527500755017) (lf 9060483136) (lf 918844282260521032)))) (node (node (node (node (lf 1138821) (lf 9150611991234194735176) (lf 1138821) (lf 1138821)) (node (lf 15235326147) (lf 101166076117028) (lf 15235326147) (lf 15235326147)) (lf 7315693613) (lf 1117002667811340360)) (node (node (lf 918828891447050372) (lf 136347495776352) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 99740291179273090748661770) (lf 1071967769371410506) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1720444884563640414) (lf 109957605818408)) (node (node (lf 4228112411) (lf 1130514568150859812) (lf 4228112411) (lf 4228112411)) (lf 9003002018649834406084) (lf 3440961) (lf 918828888426643500)) (node (node (lf 97318390292645) (lf 828753600028393480) (lf 97318390292645) (lf 97318390292645)) (lf 14967062734) (lf 3359103) (lf 1035927978309894198))) (node (node (node (lf 1409359877) (lf 981896876067078220) (lf 1409359877) (lf 1409359877)) (node (lf 125907571875973) (lf 101166210678822) (lf 125907571875973) (lf 125907571875973)) (lf 2056437) (lf 1035947770391609434)) (node (node (lf 10403094675) (lf 1130496974085505032) (lf 10403094675) (lf 10403094675)) (lf 100344827939109294114897932) (lf 3211529) (lf 1035944469373550632)) (node (node (lf 1351717) (lf 1130514568553513002) (lf 1351717) (lf 1351717)) (lf 999917878626533526) (lf 3277139) (lf 1026915279752134700)) (node (node (lf 7449468967) (lf 882780299124572168) (lf 7449468967) (lf 7449468967)) (lf 57731139018789) (lf 126453166161960) (lf 1117004865827602496))) (node (node (node (lf 73735) (lf 981901273442500692) (lf 73735) (lf 73735)) (node (lf 15503777987) (lf 891806191687614506) (lf 15503777987) (lf 15503777987)) (lf 2023543) (lf 9329164394)) (node (node (lf 10256632915856606773254) (lf 1130496974890811412) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 7449731143) (lf 3227925) (lf 125352782102568)) (node (node (lf 88859811084653856798556166) (lf 1130525565549002822) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 2040025) (lf 3391845) (lf 981884780365217846)) (node (node (lf 101717107859607) (lf 972854492306014220) (lf 101717107859607) (lf 101717107859607)) (lf 131407143526567) (lf 100064618610742) (lf 136347495694400))) (node (node (node (lf 221195) (lf 1026940568519573594) (lf 221195) (lf 221195)) (node (lf 57730333810761) (lf 1071965575314260038) (lf 57730333810761) (lf 57730333810761)) (lf 206716307046488) (lf 1035927976698888232)) (node (node (lf 1515657) (lf 1130494776270176282) (lf 1515657) (lf 1515657)) (lf 14698586323) (lf 3375413) (lf 981879282807078956)) (node (node (lf 1400875) (lf 675614715057192968) (lf 1400875) (lf 1400875)) (lf 6241869901) (lf 3375481) (lf 9150503894947532996662)) (node (node (lf 8523358271) (lf 82470352060438) (lf 8523358271) (lf 8523358271)) (lf 66527500738601) (lf 9329000512) (lf 954873078608461896)))) (node (node (node (node (lf 1138823) (lf 1117002666804592712) (lf 1138823) (lf 1138823)) (node (lf 46734412161093) (lf 828755801064947750) (lf 46734412161093) (lf 46734412161093)) (lf 69826438324303) (lf 981896878281670732)) (node (node (lf 1695879) (lf 1035953267077333092) (lf 1695879) (lf 1695879)) (lf 8043708269824413548682) (lf 2105593) (lf 1117002666804314152)) (node (node (lf 6375858207) (lf 1130496976098770982) (lf 6375858207) (lf 6375858207)) (lf 14967054547) (lf 3342661) (lf 9150503889449974857772)) (node (node (lf 846773498580123812) (lf 7453250292487068925960) (lf 846773498580123812) (lf 846773498580123812)) (lf 53332555800657) (lf 3506559) (lf 954873077803057216))) (node (node (node (lf 2483134469) (lf 1035940071327137868) (lf 2483134469) (lf 2483134469)) (node (lf 7822338331541218279556) (lf 999890383050096678) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2023635) (lf 119856096591962)) (node (node (lf 14161240211) (lf 137997836746760) (lf 14161240211) (lf 14161240211)) (lf 120960038027404) (lf 3178765) (lf 119853210615848)) (node (node (lf 55528357437477) (lf 138000118644778) (lf 55528357437477) (lf 55528357437477)) (lf 1108007568218308758) (lf 3473749) (lf 1026915280154820652)) (node (node (lf 11215841098488869093392) (lf 972852292208951304) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 125909316706469) (lf 900814492534374444) (lf 1035944469373550656))) (node (node (node (lf 1122439) (lf 1035944469373648980) (lf 1122439) (lf 1122439)) (node (lf 44535120453701) (lf 101166881767472) (lf 44535120453701) (lf 44535120453701)) (lf 8523800679) (lf 94562295316520)) (node (node (lf 12282159251) (lf 1130488178931875862) (lf 12282159251) (lf 12282159251)) (lf 16040714443) (lf 3227927) (lf 8456585256)) (node (node (lf 126456052375686) (lf 1130525565817438282) (lf 126456052375686) (lf 126456052375686)) (lf 51133398212635) (lf 3424615) (lf 100062672191542)) (node (node (lf 1107986675685277846) (lf 891794097059708948) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 1108016365720846534) (lf 1116992772475125814) (lf 1117018059967332416))) (node (node (node (lf 1269899) (lf 9150612001129799385178) (lf 1269899) (lf 1269899)) (node (lf 119310502125765) (lf 122058139566174) (lf 119310502125765) (lf 119310502125765)) (lf 1121531563521802424) (lf 109955995140136)) (node (node (lf 1269787) (lf 137999044558874) (lf 1269787) (lf 1269787)) (lf 1728707) (lf 3522869) (lf 94565114052652)) (node (node (lf 11544125578) (lf 6051225685288554807304) (lf 11544125578) (lf 11544125578)) (lf 14832853205) (lf 3473785) (lf 954863183674900534)) (node (node (lf 8523341855) (lf 7305658335394219212826) (lf 8523341855) (lf 8523341855)) (lf 61030211084331) (lf 918844284206678088) (lf 954873080621727816)))) (node (node (node (node (lf 1204363) (lf 954875277631717452) (lf 1204363) (lf 1204363)) (node (lf 97926090784102505085681668) (lf 828759099599880230) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 2097390) (lf 1117004867103031372)) (node (node (lf 3288473609) (lf 1117019159479009382) (lf 3288473609) (lf 3288473609)) (lf 981897982089117834) (lf 3260675) (lf 1026932871938015272)) (node (node (lf 11208532131) (lf 1130514568285077542) (lf 11208532131) (lf 11208532131)) (lf 14967054487) (lf 3260743) (lf 8412670155297269645356)) (node (node (lf 846773498580074636) (lf 891813890416492552) (lf 846773498580074636) (lf 846773498580074636)) (lf 7181475939) (lf 9328656424) (lf 1117002666804314176))) (node (node (node (lf 4630814725) (lf 1026932872340865100) (lf 4630814725) (lf 4630814725)) (node (lf 12027628456416746422278) (lf 972868785957175334) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 2056371) (lf 136348770959456)) (node (node (lf 1220755) (lf 1130496974353940492) (lf 1220755) (lf 1220755)) (lf 5436465227) (lf 3162383) (lf 119855223881768)) (node (node (lf 125905692565637) (lf 138001997414462) (lf 125905692565637) (lf 125905692565637)) (lf 66526426865737) (lf 3359067) (lf 9150620983040286703660)) (node (node (lf 100067571941522) (lf 675616916899020812) (lf 100067571941522) (lf 100067571941522)) (lf 134155788124324) (lf 94567328989228) (lf 119853210615872))) (node (node (node (lf 9740061023700435124228) (lf 8486529211176512684116) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57729796874311) (lf 12348686398) (lf 57729796874311) (lf 57729796874311)) (lf 16712130743) (lf 94564442800168)) (node (node (lf 1515671) (lf 137998776123414) (lf 1515671) (lf 1515671)) (lf 1071978770998051014) (lf 3195163) (lf 7822239236948668891180)) (node (node (lf 26940786663433) (lf 16845176912) (lf 26940786663433) (lf 26940786663433)) (lf 122610245001371) (lf 3457387) (lf 8412616117599299239990)) (node (node (lf 16711622839) (lf 828753600967917590) (lf 16711622839) (lf 16711622839)) (lf 1108016365720617126) (lf 112159514787904) (lf 136347495776320))) (node (node (node (lf 9887652990688889487364) (lf 119855224012890) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 972888033719779464) (lf 909835983359918150) (lf 972888033719779464) (lf 972888033719779464)) (lf 25502253148) (lf 6442975272)) (node (node (lf 14698111123) (lf 1130522264061280282) (lf 14698111123) (lf 14698111123)) (lf 51132995625029) (lf 3359035) (lf 7822320301741961707564)) (node (node (lf 26941055131685) (lf 7453178234893030866952) (lf 26941055131685) (lf 26941055131685)) (lf 1810645) (lf 3219847) (lf 9150566945342316298294)) (node (node (lf 1597507) (lf 891813891624452122) (lf 1597507) (lf 1597507)) (lf 13355938164705535475754) (lf 981894679258415176) (lf 981894678385999944))))))
set_option maxRecDepth 524288 in
private def p18027 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4844878b5d80f205ec014847b05ae0a7a487c04f1296255448f890f05b6028416181ad02b6106c1e0814896b7078c07c82cd06b201bc5ab807b05ae02625abc04f125e255403c812701422d5a5acc3dd08352d5e0bd8261123e04840d6890f16ab024c0ad8031098612c40314b5391d60b2c4714b51925a078c49f4b4f88f624fc4a289b7169b0d644a04b4b96360d6449a4b49891a0e2a148c3fb05212d1e0e28150968b0a7c497449982d6099c0278498968726dc4ab4afd95fa23c408e814892930b244aa41b183c624da0d7c949035e06c448d4949924a06b44a44b05960a255a0a7c3cb124105260a4814e9683002407e4909924e063c48445678b0a159c2154b3983da2ce23e4c47b0e9e07cc3e44b3f815a032a59ec04f02b600c402f491582ee05f4016807e91e724e40c78914919b233447943d587aa106a59dc41b07aa2532578c08d03390b461688af0967311ec0f7878089c32c0c270418f8242063a59bc5090a412cd603a819102ed13262648092964f04840a04b2580f2049a0c7c079031e05e2577c04f013601fc0308ae3896212ea483c05b15dd22ee5718019004a02cc03b8906890b10bc2698485166e02cc03b843f08662b8c00c88ba8a17106456f44858a16134c03b8ae3020a0094242490b965e1b5e2b884f18b0a13c2285c4d30a162cd4592810512161b5c5934b3589a610bc59a8141166f02cc21f8433023e077259ac07708f600440804907887e10cc45dc48103ba02640a98419083d1b5e45d81b9120d142e36b812f09a601dc5718105004a04d424287450a161bda242c48502f60672285c1ef0a152c560f781f88a172c540f381650a1514062c28500965b14b447fc509097923b601680311172233647688bf832a06e2269c4d3119a03ac47a44d3885e071436b80bb11ea037c07780f311ae22a447f8051005e23dc08988bf09a615f42568b2d11e606e459a8061013622e40ca88ed02d2240a59ac27512052cce2b9850e966311ac3f0c47f0ae216142c1442f8fc210ba596c16b120513fe1268336885f2cb436b842f0876079c27f859109de0704097813907761e2a597c45108d52cb6596812f16292cb659686d703ce13fc28385910a2613bc2cc81c102722b4c217843b077611ec43a838511092cb636b81e709fe1644277842f0876070409781390776226a595c87d070a223a568cad109fd1b5e34286d703de2ca60fd8b290a1915ce2ba85728a6716142994b298b0a14040f34b278e8a07bc37b47e1964e07b40f987e0964f1e4c0f787568a1707e428584fe964b01dc0bb48d1805a00bc460810711a12c8e0f981e68b1f16442c78ada899b13342bf84ae96430b741c74b1f840e003258ec11f028124162408422917f032405680a7119922ee48288bb117d2c6e23d892f136e24b2482c18903022412258c56d09612c6602880ca962f11ec16582cf123e26dc48e40cf80a2033a58ac1c1158e079a589c59109fd2b660e08ad908d522ee0bf88ba89e313c40e044ed923e0f2c4a544b98afe12e20dbc4ed036d2a8e215847f15461592255c4ab09252c462558ada95ff2534195895c899312fc2be84b6894b148404984a50991127626180928933024c25f84c309321274256851d15fe018a587c0930482130c586c56d0a392c2e029805512392c261038244960f00940bd40b380ee02ca582c9b7129d2c065808092960715b426b4b0189ae15b426140cf8126130c24e84d7019d2bfe003824095fb01bc03888f095f715f42694127824e05ea57cc10d01912bde2bf84de95eb066c0cf8079024205ea579c57d0a31156e04984c3093a147411f44e38afe1332263c593094316142ad414989c6024c25084c6816711ec05941438286004c0a440b381660402276c09309da15f425f4af188f60b341648953136e256a577c11f02a12bb6228849115d72a642344ae980520502573c45715cb1244255c58f095616062c0847e95c711ec570c07702012a762288a9c95bf120420f44fd889a08a41be830e895312a427e4ac7958e13fa094c1290256111a0ecc0d503b12b7610a82ba95b711442494ac3958613fa56cc57115af161427844a78ae6129c28781f888e3112424b847088eb11240ef849708e92b56092802a8a1712ac2854ad388b2124a568c4ab0a1607ea567c1fb0396142c27cc59109f12b361cc85330b0a1522565c44d05da0d241bf80c3062113ce27981fb094e143a564c58f158f16442774ac583862ace23f8ab309e515a62b4842a8a6b15d429a453f8b2214fa561c5910add2b062248470957f15d427943b988960ee255ec45903e2072255dc011004e08da0bac079024205d219ac211066926de03d82d304220a7a131c263136e097c4d94263800626e413189b0936b117423b400384de09744da4001800e000c00082c104ba08fc0658ab98a3e2ade2b084d8956b025404b802a8aa311fc2a88ab38aea161a092c123024a111a558c45d08e12abe20f8aad85ba0262555c43508820cc223cc44908f12aa602b8068866b01ec1698296865f0cd421b832e954f11fc0fc85830b0a1432552c36f051210241ae847f0a7e2a8e2c88580954315c42a7c5850a9d2a7e1b78411031611fc27485630b112a762358a9b89222a662b78a978b22163a54ac441086e05441ee42f388aa11b2178c2f105e600aa549c1ed03c9) (ReplayFast.packedGroup 6 0x23ec49782cf960e0402165c00b090a0a2413b42918226045c47380b3120109de0398261009e03ee04980fb097d07fe0278073094a2442005c00b0142026c04f893b16d6250a0a7cb390f91002e0058904806312b42be8519047d002e0058031057a06bc0a781af057a0b3423d838f12b906be15e847b05820e3c073414f96762b7a018c03100162c944a181e3126100c6005805b00de06bc018810f021a073c46f8099065601d403d893f11822cfc4a0403180622b7c0d7800b164a0f545a8403195be06bc005805b0062120c23d814f013201d403d88c1056e25040fac2a70c2d053e00581af08360f0402d803100de013c23d809900f618dc0a781f5012506be56f800b164a0b7416d81cf035e2d420e7c10f022225120d7c06f009e073c04981af03fe06a449e41ff80162c940d78926839f06bc16b826116ea24f20d7c2db05ba002c02d8433087a10640ab81cf066d053e261856d0a3a244458f8b6f1281002e0058943001600c423d843f0866053c0d78b5d03fe25344db832b03ba2d4c4b08b17038e1e0420b877c83ff0b3c4b041af857a11ec0d782d112ca0b3c1658b430c6906be15e847b16b226dc4a4895c829f043c005806f009e07fc13b8b5d035e024c261856d0a3a135c4b0814f167a07fc0058277021e01bc0278b5d035e024c261856d0a3a25840a7838316b62bfa13bc03108f610ec21982d905ba2d845b4892107c20f2c43d81ef0f8507fe087806f009e002c0ff8291035e024c26285610a8a09dc4ae810f00622d22148cb5900ba23244908931035a04745a241ff821e002c037804f012a07fc0d78093097e15f425b81e3126224545b24277821e01bc02788c3012507fe087800b00de013c16b82db12aa24844a68207035a024c261856d0a3a09140d8c3c712bd002e005847b16da0e3a0a4c57f0a45049e03d829a801701bc23d84ed0522039c0058945123624fc088805d136e2b7c20d88c90782251c4948273034e0012073c47b05860afc582400b852213b4018847b036206bc31a805d0016248c492848d0c6e0262005c47b136e01bc087804f012609dc138800b03c613142b08545098215fc291810f006201bc45e81268017095402e806f021e013c04984c50ac2151401881ff0016094c1e081e302922d6c093815b169224244b180e711cd09de26f81e308f626dc02e84c50ac21514260857f0a46043c018806f024e148424683890ffe0e544648b1b12660a3413b82a3125518d623d894f12a6123431a81e3119224b20d8c47b16b2106c02e89b7078223240d881e3122d06c6087806f035a001413981b0800b013c04984bf0afa149c171800502c6056c4ac8913054e22fc4654005809e024c25f857d095a018c0028148919301e404c429189da0a4449f82db15bd22f6241847b0a4212341c482e1051a20cc58d8b35056d14864ab8935051a2cd415388c8852313b402780310a420af4037810f035e024c46188bd098a15842a288ff052209c408782bd16b62d24473832312c523fe08782bd12462d24492429189be11ec4db84c50ac21514260857f0a460a44461c1e3024d0a4608782bd012a00c40378b49121e255c148893489bf13042bf84df021e00c40378b40917b00c423d894f123a254c24681e3125a063c486815b0d7d148608782bd012a01bc16b82db129624740d68093097e13042be857f096e148c290828d000e078c4968b3502ee230c0be80828a430a9c4618b3503c624b2276c06f009e08f416082610a422d640d788bd128a044427648bd847a14845ac81af04c20b04037804f021e13b604984c30ada147411e823f048607fc1038b7309da256a290c521128a246c0888adf058200c4037804f05ae250410388bd12220f1c4a348bd8a3614742bf856d0a46130c1468093054e069c4608b3512511486160806f009e043c29081af0126130c2b6851d098215fc26f810f04c20b04018806f009e2d0411f452185ae043c04a8261058201bc0278b75012606a40d68b57122e081c59a8177047e22f40be8521054e23fc5a54b75809e130c2b6851d047e2dbe087806f040e078c5ab4b6388f60e3a018c47b00622dbc1c7414f859e08f4027814f03fe081c5b984ed16c6090a5b9c47b053f01ec14f414f859e013c0a7824496e3149c1724b6f80622db616e8ade967f00b410382a7010212ec2b6851d167d2dae0f18b6496d30b644a64b6780b602625b2c8c7166a24c25acc43b08662d6257fcaff11c92d6e087806f16b52d16027841b07822d144af4b6384c225525b0c2dd12c12cfe0278261047d2cf6027891d06562cfc46c493988f623ce16c838e824f12fc2be84ad127201e40938925167a23ca5afcb5f12960afc4a64b5f858e0b044aa4b5d88f62c825adc0ad16ab071c0674b4d85420b8a5a5c02d010500c60188ade968b058c0a44911857e013c1038910963f013c488c2610481243e027812702f6248c09081ad16aa244224cc09f059a0f1c24c40fb8afa149c17140f98586013c1308242806303e407d8031121e01ec23d82d7053e007404c490f969a0d6423d81e3121e006c00b801d012e05ec5a24031928a01bc0f1893500f2049c5ae817b1246255c08c8121035a24440ad803112ba013c05082bf0292024c1e084c1083615fc16d849b163e253a487c35901f201bc0f18b5b169601e4093817b0232)) (q (ReplayFast.packedGroup 6 0xb462c4847e859f161c23f42cb8ad610aa14ec56508550a6e29882ea853314bc175400d8946003214bc49f00190a4624d800c851702b40288af884ef01ec14b408f80ea023a129c44b0775054602d8150847b01ec14c41ff80f60a720aac05b02a9054e02d815282af016c0ab417b80f205ea0bcc07902f107de226831083eb11ec1b141cf88f60d920d8c47b06cd06be23d8360831f0174129417788960efa0a7c44b0779047622683128203113418740f9889a0c52064c44908e502ce2248476815f0a1c0054005800a22d2049c4f50ac613a2041c34b156100de1c782f506cd00662be84dc8017002c02d803700ee11ec080802511760542005c03700ee11ec080802502f600dc059843f0866077400280af001603e4459400b88f601dc08080a5020a03dc21780b3012605dc00c811d09060adc005892f12b6238c4aa88c500e2044c06482c5013a2c0200cc47b00ee0404052801901ee10bc059848301320adc15e82dd0522053c49788e312aa23140388082829f063c0a7417782ee23720d3c0051161024e077814f000a120c45688b5114e071c14482b70125002e0a7800b0512024c0e3891707f624920c7c289012505de0e389188127024c3a5411d80a2014c46c4037806e001445480ef11e900de01b893d006e001407788b281f303bc49e403783c600dc0028b25115e03bc49340e7823e0512072c24d0665032e12f8b0e80d3015c0218068812707bc3b8406386b60d5c5514037920a2b7c0498005086610f403182dd05b600dc06588a8806f024c03182db05ba0014219843d006e22cc065c0e5066d018e03c817b0036232201bc06f0196024c03c817702fa2cd40c78b0b00c62d7c01b80e501cd020e04e80ce806f001445a8005115a22dc45588a5035a00dc153809d0992020a065c0f911ee044c14880cb11ad03e6087810d039e237c065c32b00c5024e56f843f0866032c0ee80050906047426988f711f622a447788d711fa015c0e380e705b6026403a80f901250476065811d01ce017411e82db1272120c23d809900ea0adc0f18941169e250c0fa88c0823b10fc21981dd000a120c23d88af125224bc48b88db00ae071c07382db013201d42e985cd01f30adc14485c681cf10cc21e8063066d032e00280cb01ba22a2065c0cb01ba00140f188b281cb10cc21e80e50659032e00280dd115d02be05781a9034e246a057c1f71251018e16e8b588017002c4754005800a2412018c2070ab500160028ade80170fec46d4005801611ec08e800511ee250c03b81010032026400588f711a2013c15e82d705b6250449f820700610016005847b00c603e403180050016024c0578b6716b2032c49c80e68197018c20d83c1000a0474005804f087e10cc5ac805d12722324148814f03ba02cc4778903035a058c57e40af847a2d9c5ac4093890611ec03b807500f622e415b81f511f5018e0058433087a0b7416d809300c602bc47e409380160b7414882db057a025c04a811d009e11ec16788f900e206a405981010126238405284c30ada135c064828b038e2472031c00b05ba0b6c16b8433087a018c47d80af81660cda031c0af164a002c16e8291057a025c04a811d009e11ec03180b3020200940528153078224440ff851f0352158446d84d90195018e03980af164a098400582dd05220af408e81b3009e23c40d4827701260a9c25f88b90afa12b448188ed119a05a403140af80160b7414882d7057a025408e847b015e247c16888fb035a01c40d740af80160b7414882bd012a11ec0578101004a05ec0d881a903ef06b448b41b1840e01cc130811d009e156a057c00b05ba0a4415e811d11de06b40ff83c71205001608e800b08f6001447b894300ee040400c8099001623dc4688485009e0af416b82db12820e2449f4005823a002c23d80af000a03e647e80770202006404c4005823a02bc00580f9000a0f5447c807716cd001608e80af08360f0400281a902de002c242804f090611ec5ac89b7036201dc03a88ef11f6240c15b82bf0512058c31081f715f906c608e80af16b2017404c40f9823a02bc20d83c1000a06a4038800b009e11ec160826116c60a4404982cb097e130c2be856d0a4e147407c82e31202255c150807705350476005809b0142231c08288fc815f002c16e829105b60b5c15e8097012a00140d48071009e11ec04984c30ada135c057828b036223f40598101023a2392145c00b009e11ec47c80b30202238401280a5168e03220d8c00b009e11ec16588fb01660404471811d814a032a057c00500e206a400582dd05220af40278093098215fc24d82db05ae025405783e1124206c44aa40af80e2002c242804f08f623e448e894b0202047414580a5015e003401788d287c3002c16e829105ae0af404a847b059623ec48f81af8166040447180a516a9001600583e1000a2c9449888f1035e01dc5b3800b11e211ec03b8101015e233c0178485009e0b5c16d82d1059e0e26145803184c200c4030400587c2002c23d838916b2106c02e823d136e0f044648b1b1262245c49b8073057e06b41398939052200121c4c3e10016025416b82dd05b60e2416782d1052206b40d843e1813602845b241b180e60af40278093098615b428e82cb03622c22167c00b08f623e4167892c8713002c23d88ef059e245a168c00b08f6) (ReplayFast.packedGroup 6 0x5040a748fb87020ae2477c8fb01e623ba487c533061123ee48788fa923b029c58c4911822a2c6247dc8fb00ba2444536827314d12446079891111f5246e2a68236923307bc05748fb80ba015c4cf805d00ae23ec02e8057000626c22a3c37f0a8d245e02e805b122b11841ee425b84be096a2bbc57708dd244e1c3836309b5240e0b98a929203017402c8441086a0cda477c057120223bc48189a091df240413088ee92030174534805700ba24044cf490f80ba015c1328263122609744dc426584ca243a489c05d00ae098c4dd491180ba09c2057c56b165d00160578004920301741308900921f09841338a9091ff22a4597427191fe09c41398a8691ff2a0c13a8a84861b15c4299830c8c7323fc31c425b84b626ba486c39f080e0eca484c3a304a50f7e220843506650f6e1ef843507b5240e1338a72920309cc53648ff88c2237247ec451091d23ee07989b291f3023415d48f783de2b6a47acaf700dd0a36103828c91e304e40e048ef80ba015c4cf825f134923ae1b584aa8f871f0c0e04097812e017402c88eb071d23b61a7847188ba11c2475c2f50665239e02d805903a923960f88ad303f2238e215859891c30dec24548df82be056c50648dd80ba016c12cc3a307b9001e259851f04c208fc00380608403080412c823e91b72ad40c748d985b6063a46bc2b111a7082c13b44ed86f20a4c27644a5821a02b425248d18a4611ba467c0f703cd2336232844691970e7c1d848c981aa119445588c88617109c18548c985ea06bc2af8336918f0ff4263848e918b114423448c387460ee22abc253077201342ab42af85a20e2415748c188ca0cb21aec36b070a0d7245ec1eb011a066a45dc223045e00aa45cc3a3049a0f7245bc07b00ea22b245ac37103e615fa459c07b00ee073e1bd81ce916300840a848af86f60382165c2cb077b0ef418448ad87020ada2e5c4110b9522ae1a68330915315c456b81c2914f070c1fd857b08d9229620485be8f9301d40078079004205140ce47c386ce13d23c0c07500ee0dfc061810a8efb02ec085477188c203923a5c1f3153918d609a861d956607022e9c07b00ea0ada2e8c39f0765172e205861c880305cc200437780f601dc1bb85ca86170c2c0e183fb0a75172e17781b08b8f003c01081408a0b0eec282459185a20d9c1d8451d8746111a254c00f0042051223cc51d07fd0aa622a81cb08da12a42bd40e180f601dc17a81b081bf031c07080df08f20aa22c7c619067a18522c5c623067a18aa2c4c4f10a1911e62c48acb0b1611e42f1833d0bd1163605d81c28b172b2c2e5833d0ba1162603c8077140229240f18a6088f311540f68ace8553037c07082a9091207ac03c84790bae17cc2e081ed148a05cc32642a981c201ec03a807701b2037c085848706d20e0423c861f0bae17cc0f689c714ba07ec154849e8b0f11cc2ca430f861e0c222c2c049011d0866356869b04321a322c1c40b082a2b9a2bfc40b02e6160458981e48afb047c0a94575847a0a7c1bc85248adb115c248456b8b1e15ba2b4caa108d5133602c84cc876b0e7c1da45658fc20bca266c05d065d12fe01682a7010110be01e84be817b10bc05e426d84da0c1c03084cd017912be24184ae8abf0b4c2af4563957e143a2b0c1f305e62a64249455b8892156a2afc211031d067e046819e8ab7125c245455980920ac42abc20b046d154e1fd81c0861f0ef4187454d86ee0bbc0fb4509880e1422214c5330a9e0ec421483088a9703542328336823b08b4176811c841b110412983b9009a083411b454785da07da2a2c0d31555150e11683b88a7b0e9c015453988a211b2298c57108d914be1d383a5005514b619e8add0611149617a81f48a472ccc0fd4521818607da28ec3bb05a114663f084688a1301cc03885088a2f1f8423645138a8214462b9846c8a130e7c201450780ea026227ec011028113ee1bc81b089ef13ec08684f689f713ec4ed8115140513ee089810f022e277227bc111021e27a2276c38d05ea06ba0a3c447024a00ac1d2814689d7083c11b44e985da0402273c02d04d60aac03084e195c6020226fc27100c212d41b082e489bb0d1417684fc89b3080411f44d783d60672269cac703c9133e155808089932bec25144c583822b5c28681f889872c6455b8296898300a411c44bf860e02f225bc4890845129658c84e100dd128e08680ad1631127e2158310893708ac1dc449983d6066a242c311085607ea107c20f041a111a241c4b900fd076e23281dc83ab075421c81da8347068c24c447f85922c22036c06d15dd11de2248ab081fb11244da400384e2000a02fc04f00bd0186027806080cb013c032408780da021a037c06f01f9090602a824080ff01b403f428f80e60a3a11fc055047d091602a82448487015412140cd80a20332146c073051902060368080810b01b404240838892020a239c5750ad111362ba8556887f15d427d42eb8b0a0baa219c58509cd10be2b684ce8857144c28844178a26141a1fdc51309ed0f8628984ea87ab15342a543bf8a9a150a1dec54d0a710eee2b1855e8713158c29243678ac6154a14ec59105390d962c885588537142414d43638a12151a1b0c5090a590d6e28485168533158414c43158ac21512189c5610a790a462bf82908623163423f430f8b1611fa175c58308fd))) (q (q (ReplayFast.packedGroup 6 0x7cc3a6477f8e961d323bcc7c7070a1f3a3b7c77f0ede1de43b08acd0f0d29f653e8a1f02c6266a5cfc0ed021506be1bd81ae973b1d8c33a83eb0f1d01b653689a514e6272c130806c89a707040f784d28c7716ac1f4863a97371ebc3e387bb159a1e7a5ccc955112525261708948972f0cf44aa4b9585fa07d2585c1ed098929f60b0816b131d252610b833b14f923f64a488fc95ff2bfc5854b9388c20f625c8c13b121516de47785b6880705bc1438402971f0e7c1fe4b8d83e207e257cc4b901092b1647184908f870bac57c45658aca0ce40fb80bb15890ece3e183b29257118422383a9125508a611482b297170fbc364456b88a215aa1b3c36707651aa61b886a89713093413e4b87886614322bbc40f080e1d0a1b3c3670aed2e161f183ef0d8514c622a85309707103c20387209593125c5644aeb95d621725c0c37106d6214a54fc135036a2a7a5bfc34f08e92df624b8b7b88b62de60ef80c8959311741a38ac086970d2c05948f386e22c1a38acac903811bd620a86f48ba304ec2b1c7c30ba115462b181c2829f053c38a42718aa209c2198c33111e60cca5bbc3b916eb01340a04a9b953611b25b7c4970105138e271851a959b085c170833b159a247a2a0c5410a6a247a5b6c37b0ab52ba645d83b8905701345748236903b0b5411e470d849a0a0a29bc70d12710e26415881c855b0ba4144833b042e0b8418482ad071214da36ec6dd0822102437246dd8eda102c36e490f921e10442048720921f2094205870a83b703540ed47098e120f9c3a0484f842e205240ec84f06e60dac40e484f903e0dbc427482f921e1c3228ec44b0a39144e14485128e1b20bc204840b0e192dae5b5840908161c3a5b5c83908221cc23f9c7f307ce0fa43464b69870a1bba2a9c5530a751fce3f983f30d5d2d9e1d38140928b012c085408b8702022c4a24b6590ba0d043fb41c988aa07225b1c37106da21c23cbc7970f652d860da81f896bf21c4174885a8f2f0d043cb47bf86e20db43df4b5d88a21154229878e96b70dfc0618585021524061c7890096b301dc03a810a96af0fec1b9831096ab08c4105823c8e332d54204840b0e312d563a2841110952d4e5a9840908161c5a5a9c74308222122417c729082220ba2c6c2e70b1a03e25a8c12f15b12d3e0928140969704d40e04b49841607fa5a3c45108aa1e4a5a2c4530a312d0e1b9836b10592d0609d81390cbd2cfe59f836f06d620ea59fc87106e620c259ec77f0f8e07c44404b3b8276187259cc13b0272199259acb350f4e0dbc3df4b3586d60dcc3d2486f906a0dbc437467787da19da58fc735026a1b22423c45108a6211a58dc1350d8124b6230892c95c7101c5714b1785ae1082569c1f1135e0e440fd88e315a52c3e44483731085131e20a883f098e15b2585c85306de20a2584c409080e2082583c71b06d61c72582c1350315129e253846a8ad3101c2b488ca960306cc0fe4555881e0baa1dec3bd0aa9195e09d81390cad2be62c98af895ff0db41ba883295fb114c28b4af9882a115c24745318ace14c2577c21d085120ae1b6837506e220aa575c36d06e221ca573c33d0f052b8e20586f28abb04d4356447387b60eac0a842d187fa15741dd8abf08e60b4418081c28a7b05dc12982330a792b7e1ce812f04a511de1a784768a3b119428e4add8dae0bca56dc46501aa22aa567c413083d29162298a44956304ec0e04aa3892e107a550c90907b609944834a99825e24220a7c407153100560148015029d20fe1d0841507f91c5641f840f081a1c5241fc737082220fa54cc40b08121c420a7c2130416053a453c1b3032d0c2e19e830b114d2a0e0ac81f894d310242038840948b0f8c235421184220b4c11e4a03880e0baa500c8ef0c0127a61cf84070aa20eca4eec3a308c2111a4edc3f307ce1b2a4dcc027053d252e0f6894a936b23bc30949b391de183a4d8c8ef0bb526be0f8894a8c1723bc305477d95c21df24d0c0f703d1267e19e852d08dd259611588f892c70cb4220892692c30354497495d88b207c4248495b817603dc085452d870215c4299852c92470e842298922928f0e8422b8946825b07bc5978ac303c90486096812104a5144e228833d0a26254a4a4c9490b29256606a832e900b0cf419f880492af08ac46149558dae11ba4a9c2e906b9253e17c844684c7034c19b400384c6000a4a6c5971269251e4a384048ad715ac23644058742105420245118a22143a454c8a905e5252e29182f2850308ac14049498ae62cba4a3c4730ab9251611982ba92870bac2b88b2e92830bac2b888c4927f0cec19e880e927b0cec19e8816927715c423445fb91de17ea49cc4510a2d24de3f0846e8ac311642b040078142001a464c2f5119109c6203827084b7099c12d44cf813a133a273c09d09cd11fe02a847e80db00b403648f9870223e249ac1f115a5229620888a4926701045544931868a13a2497c34d065d0ed608f815484e308741da426588c60e8c1eb426384ca098a001c2651372000c4dd426584ca09c210dc21d04361a2a02fc02d00bd24b6223820f12570eac01544af88a22bac247405f813612bc02f492985aa0d7c1c7492788c20f5a492c40d0761248e23585670ae124861bf80f8923f0db41748308921f0db4174890e8863123c54c846c885b10c42168336829f) (ReplayFast.packedGroup 6 0x108420c8423090e074c11382f116aa017446e860b020e000c21b84630bfa17dc300860f0b8a0dac204856483a701f44848195011a04f421184810746012403a844b046e2aec106801d04121184496833307ba074c0df41479596051a0dbc4630346111a0d6c1ef1769051e03e8909117e01f423083a3122e24240248075089606b40a08423004a048c08f8481028e0c641ee41ad80fa11841d18917009201d4046823704120f5c0c6c4190131057e228846d086215c42b783830a662a5c24a84910e9e2e8448f879907e619f208bc45108da03ee2b78a9715d901f60af817d00fa08c42c2409f805e018203ec15f02fa06e403e408f83de131203ec15f02fa1084024808f044a236449985db0dfe1c54097807d0672000c04f88070fea231c1b88958813f1e5c29d87f309a605cc402407d82fa01240a0811f025e023c11288d90542104c2ac8215126606dc001807d100e205c3fa879f0e12204a03ec93300fa1144218846d070615c42b784330a662a5c2488117013e1fcc48f80fb05d60c2420582e7035e1fea07dc47d06e206343cd81b50d1d027e54689bb152228fc52c8073057e013c04f81ad01f506de0be80490282047c09185590016104c10a8933089606dc1cc81db03c2123453e8792891b07842468a648733156410a893308a211b42b8856f0a662a5c24881db0732078457687f314fa247c33e46ff82fa01242ac808f044a236400582151266112c4628715025e050437f81b700061fae3fb8819102a20241b8840b15fa206a0dbc1b709291bfe462887b0dfd1c5646c80750e290e6610a839909191bfe46288c10dfe109c3f5886d05d222023f5c46f0a2e15c4205853310d6247c43f47938d661b1c33988b50da91d660f681730f25199e0f981ef0ccd123624681ef0fd61d643e788b50fbd123629d877f0706123424a874e8eff24645d7453b8a761e5a3a7c77f0e9d05960b2898711be281a4cdc2e1109a1f8c36c8a9f1101256619d893d0b06204a463c1ef0f2d14ee2288b2f0ae22b5c0f7812d038205fc253430f861e0c24205853b0daa0fec5a547eb83de1eea37fc8c10fd6228c37f886c8fd711bc3f5857091832e0457547eb8a660c24175840b10d51c6e35e891f0d65176e2fd89b511de176c30386010c161c261b881ef0b051bfe205830e873303cc0ea42e182e6228a0c9c17d08de15e41ea8b1f026a20a41cc82e10d4d057e0c981b902bd0c5e37f83f30e1106de18b831d0249057e0db815e8e130f9c33047018e0e1bfe39f83eb0cc90b2e384874682bf064c2db842309021084024893300ea023c11882250596236438d812f164e0ed4157815f067212bc0018701067a1bfa0afc1e102be29f432a8add0cc91c6e21088d90e2b094c29e8441086a0abc13142cb8826012410a844b1182094c09781410052048c46c82af092a119422382e70fd61c6c43d82cb08a21fcc23684310ae214cc38a891f0e4d1c6e38d8596918311041d288d9055e152a37acb5d0a2d068e0dd81a2895f1c1c399833b0e45123e23280d506610a963a082a5091e24643a184150e7d123e37a86f6854b12bc3a187170e7e123c3998b530742115c15288c68e831cd43a387410e3220a45a247eb8672256238dc2cb08a210c42348a9d0ae214cc38a81ef0de11c56479838506121c6a165c7430e7e1ccc39183a108ae23cc16545978e8e1d144918740892b0bd40d7432d8e660e14395416582ca266a0c9cbb1032a064c2ac8b1716a9068e0de802a83272b2c0c941a1883610820afca77134a29c45258a5714ca28bc027809f00e60b240d0811702bd064e2258bb1032a064c09e808d041a068a107c4511535068e0248237041204bc49984210846104c240820f0006068c3cb88c5055e0cb422783258e2a2bb2157c2dd0835068e0978933055e12541c188c1076a07845158a49134629d452a8a6b14c201c408b81a2855f1fdc40488190b2e1faa107c413009208dc1048abb025e24cc19c82af174a06bc2a583b503c206fc107844f064a298c36b846d0ef207bc5328a53144229744ce89e514b601cc08a81a294c7298c21881ef0ef12e9619c8413070612562188715091f123c24a845703de1f6a218c4510861165e1b885538382102455942a58b2e0f5454b837307320a942c042af80fa0abc19c821500fa154c404888d07d61b222a9c829175620a43f985530612109c5ccc6d708d90abe19c821517322e94414895511460abc40d42ef874e094a083c37f05de06c4083854c976b07cc3ac4bb195962ec25d9c4090f4d2ec6024808d046e0e941294baf895e02bc0f98bad8eae10543aa4bab9146206c42682af88120b84157482986e20dcc41442ad88120ab20b2c16502b2263a0dbcacb0ab10486090817a82bf057c0db4ba983c229d25d3c9a514ae057c51746298c52194419e864096cb119417c81bd088d2bb60f7849085e30dfc178802b018207da3bcc3890ef21f3a43dc87b0db2206c1f588a090f71fcc2a9891f0d7e0fa443d430d88da0c343f948c595da23145b241d988ca07625d2c95510992e6e04688ac83ab03540ea49c99346017c4e447978f2e1e7c3dd833b0f9d1e5e3cb833f067a1e6a576c81b10da0cec44948c5867e0cf4404477f83de2bb23bcc77917351d3e3bf88c50ae214cc48f874b0e9d2e8e0f781e49337287c46f899a9743)) (q (ReplayFast.packedGroup 6 0xc3c2208520861f094c27e8ae083ef10f40fb831901d6069a131c79707120cb4131839a86030bb449642e18372108a168c1ef055e1acc352837505a10b2e3cf87db07d61a1a157c135055d0a960bf81f884c72d4c59f8262834306841654263893e07bc5b082d0802b2b2c00a423d82fe0792119c41108161eb20c3c6f90f9e1ebc11e81c108222d5a0afc16f03c901f6230894e802b01f400a88a30e8e21b444986d908160dc431a4015802a01f44d9844b030e230c4848215046604bc27e812302820084152826302bd0a9637c81af83de10da0c3c01500fa26cc2db80030736061c0bb82b9025e0a1c1524187830e068411e831706e20b820c3c22504660854225814702be0a9418082870596061c1b883b702820c3c01082e7035e0b441c181b511ca162430e840b0f210e6e380839a854b051c15282cb06e20f34205861c879b1b540f782ae87371be4332873f0e8607bc22b83a1082a12442c985950b322b5c226842b03822a0c1e64317826a1aca0c3c14706020b2c1b8818703810c063ef87cf081607041b88ab285c304d4168c6d503de15fa0c3c3fb030e0c42165c107111d061e26981ef030e270a152c7df0fb6102c22b83a1082a0b4211ec1350d0d057e0a38b63061e0ba429987c6802b01f45a9819306220f8400a87e30e8e1b6417081b51609005603e8b5303260b3c55f80150cfa05da00ac20d002a01f42ed821502be06bc1c18b5303260bac2a4861d073606820afcb5303260b3c29a82eb0a1a057c3bc871b0e0207a60f78b608327064c42d8373104d064e1b883751075005600a81ff103a06e411e4189905221741ba883c82eb01ec246407d837216dc001807d02ea176c15b89090bb6230c11981410042048c27e89b5062d05d603e85b700060b2c0ba82b7059608341528741035e1fac1c1819282eb06e438a855f00fa16dc001846f0ae215e456b850107aa0c040ba8189125212dc5cf41898ae22b5c2cb850103d204bc36b407d8372112c0c488c312120e8c2ed823309fa048c0a0801b0042047c2008b930826002c10a8461125a0f74194807c880324242ed88c304660504010801b024613f418bc44b0e2a098e23d8404831306e42188189092a06e413185390ae2128456b8287062e100408b423d841a06bc58b823c84c706e41318431870610c4200c4130841098e0c484950b6e06242fd840111660054131853d025e0c3636b853884c70054131818988a206e42db80030e2a0adc186417594b2273c0c48181142605d4528430d837216dc0018423071212240af830d02ee0ee427e83a715c225140a0430d842a2aec3be830c8e2b005458b829e8bfb0dc435a458988f617f20f4c2f50a4a152c07b81e103d21d642c4459796961a22180c7250e6a1bec2cb81c306021c541c1839a8e2b149446480f70dce1c260f681e68dff07bc0f3419388de15c456b81928de31bb41b886f084c72074131846f0acb15ec215830884c7159413146e981d6042a36ec37106e61e8a27dc0ff09f519f609781c0880b0bd44964317862e070409a86850d0605cc20242cb85961fac1f983e70da519e629c84510ade2a5c0f784928327064c0e045fd834617da2fdc0ff172917de17a88cc847b005411e456585ea06bc108854a84c70bd4131432d918a14ec2b2832c8bb7230c415890886330114554415f854a0c640af45b7837216da18cc1ef063116de24384228b13294c4e38189141d14ee3f9833d067e200c1f4868e899f00e426741238886048c5bb453782f6066a27ec02509f91236105802a865b2dac4a1431986322dac4a0888f091a1cca18cc53706320cb429d448d96be20ec445887102e612322b2c33d121e250a156c86d055a224a29bc0af070a14da29dc57f10f90ab6451881b109a0ab4440448d8512251a196cb5306320e1425584570afe227a18cc7170e561c8c196848c83431ccc09a86c681132dcc0054003800605dc18c8195027a011c044837f0006230c1dc8441074a03e406081a08633011c18c45338e56041c43e44f38ef20e2459e81f10f0e0e143b7448d959a1c1a21bc4f3038110ce0a981d88803176c2db418f85b2063a18bc3170dd10b861708746811310dc02380890633000c0a083a70771051e0a3872285e307b43ca42a5918a0c620afc79707121de4178845102be0a9409a8519082219e20afc15f026a2da4378431991821d0438c893713350c260f781fa855f16245b0426386f62cbc3bf8571070614040d781f5050e03dc1318b231759098e597857109421d2c36e875708021b6a07dc45101f62cba044c433074e10d42208309011202340018075055e0ce413183990632025c0154263874e0224461807504c50abe21983a7061202240468075055e0e6401589b50c1617ec47789b30bee280420483711271098e131817683432ad40d042af88660c241d380890006230c03a843704c706542468435088214cc13182af084114ce55a89010055123646c8420886f000c0bb439986f60e62219c00307710e6617e80ff063220740d8431986f606bc0fa823d01fe2ad2184c003074a0ee2178c90b0ef1059647781650b41074e3ad875d067a1d820afc67f070a19f20a3c7bb10d2041e0b984d280fb077408b815e8007051c001807d121206e40248141003601d40c68420800701f44848049126601d4046813d032a) (q (ReplayFast.packedGroup 6 0x44c02a806b00ee06a4056849d013a2602041c3c100f601dc4d4897b010625bc05689ac810701ec4d4807512d602540118089001e01dc01b838f090e0de41bb8083047626ac12d82a70bf102b608680ad06b211fc47a851a893f003c010814500f201dc0f785eb0b3e04e424f44af8c86003c03c802100ee16cc0a281391312127e4bb81e31309125603c899500ee25f40f189a6891f0f942d9448d88fa08c61f78230891707bc5628308844f0a1c113444f84920cca066c0a7019909fe195827e889b0b04121443788aa2b62202cb4116361cba14dc40f08090036102829b001910ce089891c806702840194431900224fc3f844298272242a0e3ca2f13ce071c532442383da2a4c0fc816f114d101609d834a86fb10a449d401380261302118c139069504061be82310201100617683dd88ca035419943d583e607921e9ca5b078e28821e6c7dd03e61d520b3c1671422295c0ac8a2e82cf0f340b3815d143d0f365068161140d0f2e1e68a3b14fe0f2c54743cd879a28e41e18a3c879b0f1c1e28a80876704e409a86e283a3010c5a7415791620262094c15702a60744094402d805a018211cc011004e08e21d4c35b09790e6e02183b902890736441885f067a2252029c20b10390146028805303990d2e56c842507650cb632d832d0e2e0fa41f783f30e261c4437e833b849a11841d188c306762422196c65b15922dbc196433b845e2c741ee432d8dfa0fac1f887130bb61c42127c45d0695084e1d4824f07b907d622081f50362084c40e43218b0e124a18ec47b16d90c5e16a8276861f0be4199430187960f1453642df94d2226420688488597045448e4201859a0802156c2c7040e08fa136c02f04d9098e22e826305960ab419e82df1596178216fc26305960ab419e833908ca13341c182df05e22b2c2e442df959618a2156c2df0ca20ab41c184650baa0bc649a88e306110b2e16582df11da0ab418e84650baa19440f881e114c10ab615684cc85bf11742f842cb85960b7c1c1805d00b224bc4d842df88ca0b2c2e185610be90b2e232844f059607b40f785d88597148c23642ad869a26ca135cad7053a0bac1b4858c84c716ac131863d11de2dbc300426384c618ec320826b070602bc0f785e684d723bc300805d00b224ba131c26307de18e2131c05d00b60f6c209864104c61d2c2e7426380ba016c02c8463002a110c0ee4251845a230a003c2c1000d08a604688fa844f101c5c7420d86fa08a20fbc4970845076620388ca83ab0dec2fd403384d600cc03041bf8aa20c220d3c41b083d068603b807b0361066e128818d8832249a0c3c3a5044e0ee20bdc2630f4a0dd43d840fb86da0dd430b406d86f6061a02fc3d3088d00762b8882f121d005623183dc80072b2c0014005874e04f41294003802a07ac0018005121204f429b8005118600741128381002a000c456890900d207ac225807b00da069c245805f01e70174128809880db242409e813f03d60784374846311ba00ac0d180b70132142c28e405f883a2a8200ec0050746230c00a8909027e08dc104801d00462454483818d04c90016001801501f604f40f585370006017c1c082bb00be000c00a80fb0afa01a409e813f025e00140d989b302fa2e6c2af817505f201b202fc003002a07ac57a8005002a05f400180f302f605dc09f813d00d215f41dc8443074a26cc0cd81d900be061e07083990055017e0c9805f055905ee0798005002a05f4001836906f6061c034857d055a0ee402f8443027a05ec219418782ee03ce0d98005002a05f400182df025e04fc034857d046e0834104806d81e601b416581c115ae14340fc81ef03da07545ce405f83c213cc02f414785e21f8a07dc1eb03ed0016002838100060aec0018015000a0b7c09f82250afa01a4097838103d605f407d8b9b0abe01b429d81d516ba2e6207dc1e10dd2066c07d807700ba068a07dc19b088a03ca002c003002a03ec0f581f7027a04fc097817d000a0ee422183a500d215f40cd805f028e03841cc802b136a07bc4d84147830e07bc0a3419b83b60782002c003002a03ec10681eb03ee04f409f817d08962aec1db82370aae008c00e82090242066c034857d000a122c20e80f300da14ec18081d5037e13ac18e81a081e7078423280d501e60cca180c0690afa29d44d189c902c628aa07dc37b090e0b7c0978187028e2b3c08b853b01f5017e02f8a6485bf00540f5800303ef0bbc026405f938e28844ce816300bd068619082df0131061e46284f10ae211b4237884708a621ec42787f282f70dec22080f3091d051e3cb830c809b05ec0ce401b8a82254a00ac1871186051c484804d002a16dc22584fd0282048c00d8021067207dc1804147830e230c48483a3002a01340978141023e1e5c4628317118e051c257830f0676068218bc797118a2e4c228841306490b460b9818a830728444e581831495098e1b6836f0f45061e00a83390b6e061c168826311890b460c38015067216dc13185b7002a061c1688797118e12bc18781a106760c5c0a3430f855e1a5a168c339061e098e11884e8830f00540c38acb1189061e131801506720f340c3839b065a0b421e6c263002a0ce4187832d81861532187c7970a760b862b28b2e84c7005419c85b705c213a413142e1861e1224170430f802a16dc131833916b6) (ReplayFast.packedGroup 6 0x86616a829e842f086c34f82190436085c348421b843608621f0c1ed03e61e821eac3ff0a0a07921e6c40d0812226a1c5c69907de2042072c34d01c90d9641884110e5505a616b88d682b70cf428c40b38166290450a815b137902ce059899302d2282214fc20b053d0d5e03d82d501310bb607b81e303620a1c263410185da04021a7c17307a90c5610a88f885932e2c44442b585622d22140c11f0afa050c5ba88c284cf0ad44db83790575096e024817480bf0f3c02f425784ae1362120c2070481096613c8318846f0d7c4db420d83de1f5a0e7c3cd03da1e3a0d7c78d03da1f620d6c1ef03e61d4a0d4c1ef079906760ce86db03e61bea0cec1ef03da1b9a0a3c1ad028d06660f78ba1067a07cc3a8418d872a00bc161816280ff027415382bf02ba01fa0b6c24b031901c622580e6802f01c400b41678d1a0cf434741638142137a0aecb2d05c5055e004823e8297052c5088a2f02b626920a5c14b02c605744c3414b940e05a44c7412394fa2e9a089c123028503ae370813b0f0502ce0ae81631315020e32b868080d7117c5bc4015829605f40898167001e008400a80b30bd900560a5817d03720054089816700d6055c1f981b501d605b430680310106193c0f78aa682db01ec03c840b02e60c4452183e105120b4454c819c82af01ec03c80770b62102c0b985b503de29344fe835706b22c420a5c0150226059c035835308ce052c2d885af0b3e242409785b508a207bc26981c109de2a5c00184910062033c1fb861c829700541f981670226055c0b68409033a06640a5419d8c1200c430d4199921204bc0e083fb0af6119c00181eb0f0200c42c785390c4105b62f78647121204bc0d7864e82af044c035801507e603ac0b3815702d6191a0abc06b002a0fcc07581670226055c325816b82da24220abc06b002a0fcc07585810a7e059c089816b05d206640ab828906ba17a20ccc01500d60fcc07582eb0a1a0c220b5c2eb0a1a0c242f685dd04a2178a0b3c01507d2044c2d8806b07ce168c01885a505121024075858106ca20fc2da4113802a044c1f781670b360fb403580eb02d62cea075c35300f60db41b580eb0c4a0834067416b880e103c2df4167801e00840a280ca822717ac2d6800f0042051408982af019616f20abc5df0bda255c2ee414b865a255c2dc4113802a07bc2da83ef0c8901ae457801500d6044c31680310bfe0fcc2d4411382260052035cacb00d6185c0a580cb025e18742048630829700542c5806b0b76020c59d861d0c5a04bc4848afd0c5d044e1f785a881f70bcc5618a9281d70dac30140cf819e18641b58616819f0dbc1b9862a819701d403c84d68167050448440838b962294196406b81f6188c1b78614809f08b4498401595960052018c07b00ea08ac15a4015806201ec03b804f002a0e0c0e740158062193400a804f01c20de431f86530c4e0dc430f840911660c6c035824d0f861922035c61f0c4e18fc011800f0c2208dc4a4404f8c9a18fc32986270c660e1417488b7154a187a018c0150046007c007802100622dbc46d403188b60d3c56080b3090e12240758b58802f06a40674015802a020c0ce80310b3a167c00b809502ae16d422c81f303f6122c2878413087e0f6c55e83c50b5d00c6044807b00ee073c00b809502ae058c065807b00f201dc01889f1143628641ac85e503da1732018c017012a055c0b180cb01be01dc27b804f00f601d4035811313f227dc4e089f50592099c04d81a90061044e0b18017012a055c03d81e3146a28cc1ac826716de17fa065c07900ee287451b81e313f5020e00a85b302d205ac2f981c115ae143458a8652802b008400a80cb02a607dc2d9808301de059c03a800f00f2008424c81408107020c00a80cb03ee19242d983eb0c221934010815300f2044c14081730c3e06642e040cb8196052c0cec45f16fd052e0ce85b3036600542f9814b0c9200840a9807704b228944ff815d03c6131212cc09507860f1c20d8a30833b16cc00a8083037219241f586110c9a03bc140861f0333102403a807903d61e040ce819302db04bc30e414b802a1924010815300f2044c0778a17078e291a00ac083121204bc06583a3002a06640d9814b04b216cc0b684f109c90966132841d16f5066603a8079121212642e340cb8106032c04a801702ae09641ed845b0331044e4ca83c71319032e04a80cb092e069a065c1e1004205542eb85f30c9207b41e940838106032c0898643091e192404a801702ae0f6c0ccc4130bae194c22c848b0be5044e0078b6f1551032e04180cb08be003c554835108e9032e32685b30c8601d403c85f30952032c0cc85c1036a04dc0b98a0a819701d401081b903d60132041c0830196192c2f681ef001e00840a985af028a26440ae89888197020c24a83c701960f9401081530b6a127c4c840cb804219142f581ef02a62642056c0950835020e1e0849500f601d4035807900ee12bc5be80df0106022427b80ad12ce25b44ba897103520b34103897300aa02740654089812a008c044807700f6044c04a837b006d044e04a838e815b2df406f808300f201dc056898303c62662056c07b00f201dc056897f03c6265a056c3c100ea01dc08980ad03c625a2089c47f0a3e0c5455b82cd022601e403b897906b20a2c0f9838a815b0f0423f8b0d059a))))) (q (q (q (ReplayFast.packedGroup 6 0x3544b080e505ea2c8408b41818d120fbc3ec416785e2060440640f38572059c07983830cf2131a08bc441064e0f5a079c2b902ce03cc209811685730e2c1f982fa822f045c26340f388c6005406a82b905ee03cc1eb42fb87da1b3a17bc44107a20cda178c18108121f920b3c0f9002a03cc20040f988ce03e421883ef02cd0ae61ec81da81f30fcc1f6833f0d59012e02580f88497106412583da853f03fc285424186e60dc441041f38826083a0e9c2f7048105163f4840d053e187204bc0af100e206c3cf8761101e025c56587f4812f0dc40a281f308b20bc42c084ab0ffa2c4c1c1837b012e14920a2c407102d02be56581d308aa0ae417d8145015e1e5c3cd856108da0e0c1c285710f3214041bd88cf0a4902be17e87ef066602bc1f7868c86670e0c1c284d90fda03dc1bd852485fb0fac19e84290d1d05163f8879d028a0faa17dc7a1118a252a0e9c76315961d240e983ea85e30e1447542b985720f843a442b983da07bc3b142a587d2202a14fc1390d2d067e0e0812f1602067a145c1eb15e1015e02b850480bf015c02f407180ae01c2025c05700950a0602b84c484ef015c260426580ae2aba12dc057053d093e02b83568483015c49541fd80ae096a0f8c0570a5d077e02b8aac80db015c03641d780ae16220e3c0570a7906f602b88ba836f015c283409980ae0262015c0570055068e34882af0e05060620684070fcd05d60fc816f036622f202ec375043a01742128427077a24920b2c2b91275051649f8800823f103c203870481cf0fbc1f18692819b015c04683810216017c5cd8293009a0094570409781ee1c2202dc1ed054a2a4a02cc4091661015e04b805711de168406688ef02721814097805b00b2094c221843503b90336066805703be26cc47785a101ce181c36b84d281cf23bc23188dd0c0a182c1f7848d13d1015e477805701ce23b430740ef8122018202ec40d06f9015e066805d00ae07841a8828281cf12bc066c0cd012f0d3404b84cc819b239c07389b311de03342e280ef0672047a077c2f30af610ac56e81fd025e06cc077411f899a0e0c17840e791ce039a077c05b00ae0592073c24f019a017402d88ef0b8a184c0f8849701ce032422d83d30c0d039e02d8059038d0336066834d1361033602b84a8816f0e9c08f8252816b2b5c0e08adf0acd01fe0f5819680bf01dc04c400b80d2002c08f805f0af901c623d844705fa0bec015405f808605141d1839a802f2be4294400b823e054c021811f00ae09ec005801500be005c13c807f01ce22ec1e7807116ca10f4199407f823e09940a2401784f2017c13d811f00ae005a02fc00b002a047c021805702a2051406888ba802f2a54199400b802e002c4f780e314e5002e021811f028a2c9408f8153078201fc02f825504f203a400b80b70582002c03a80b513a227b44f189e1137e090405180350302120c28d40b581aa241a005c223019a241c08f8153079e01fc02f8017008601c402b88bb01de02d400581b681df22ec0a983cf11d22d92066c11f019a047c1da8279008605141db892680bf047c02f8151023e033628e815280bf082c0218057023e05d403d8071120e24140d1805f0456039a03fc11f0086015c2be8907028a1474111822b00fe09dc16b8b7280ff005c074828102fa065412a80dd13a226fc4f6803500fd02de4f580e314d9005e08f815101d209e412a804300e2047c02b81c5002e2764542895f019a051426d822b166e0ab4545807b02ea06f402f826502a5005e08f815304aa0f0400b80b709b62cdc22640b78a3a0f3c0e280e9008601c408f80570516051406688d5016e274a00bc51d079e0f040e280e904f609e412a804300e2047c02b895113ae03bc0a282230456075c05b8a0504ee043414584db166e29fc15f801684ef01ec16b8277037a143a00bc0a7150e015c53f848915120b742838017013a273205bc22300ee22ec05b81b683af118c0638079037a075a244c359072a122200bc44d149e29ec53f82bf002d147628e80e78086039a28ec26504f2230a287c05b0056054c0a882fd0a39017e16b815311a60bf402f450b85fa02e2282c079155913de022823a89e72ae425144eb8cd619cc19e8668898b131400288ba87b310e422183d889d315dc39c840b1131139607b8b2889bf115c1c2849289b307b4568870889a7114c1f4846a85e323bc2e282f10c2507ee0fd8b33165d131626283b8898f131c1f783f30f39131e33b8680898b14bc09f81768983001457444af88ce0782254c05d050626c224fc67b02721ed20dec443037a2ba2131c855080e21620d7c7b7082a1ee20d6c1ad035d025e13180968573103415c40e588c20392168c40b05a110a61f78428873300941cc428d858e0a3212bc2c104ad00b604d802c88030d24200421388c2084a08ec345023909c62068270873300441cc44998816174224ac4070ac5123e23d85f689170fb44ed448992262472025c04b15a911fe20c824b15410ace11582b286fb0dcc10e833d06f911de0f5855a833f07ac0cf447588c209344b142b986ea2bba14ac379052a089415c433388c20cca22fc407081e1bda21fc47b11c1107622a8b3087ff04e430e43a9815e0e4446840398072087c1d4808087d7159429c43e781a207721f2c47703c10a7e22181bd03762ba210dc22b02ed) (ReplayFast.packedGroup 6 0x1baa114c40705e615bc22a816d0a2d02162808084840b00fc284839f08aa070c099853100a20814055829705320d54384420f8eea0a6c36f419d825e08540ce41ff86e6107208bc461022d017619e805c819b07ac06641f3804e0e620e8c371133d073e1b8852c82b70dc40ad41ad86ea09c20d4c0170f160a6c372419d8516100c1144199968621ba0c0c017071224da0b6c39f0ad20bfc14e416191220dc4435415190ca0dc444441218eea0dc43c140f98e5e0dc438f40f381e61aac1b9869a815f21ac3de89030e49021615c87bc809700140a840179596005c02580af12ca021417d818103660e6c1da4085802e02bc0258965011a0a84033840102fa095423381e114be271c04e8085097a0d8417182c1049a296a00bc04b02fa02bc12a806708ce00540f0816d03520a04013839903fe0cec15e812102c204bc45f8017033a03e41f481f30659005e52f8a5d138e0a9c04e801705c505861298441086a034c1a84121809605b40d480af002a0a04013839900ce0cec002812116ba055423381e103d610840b0819708260b6c11a812f07a606b40cc81f282c3019c1f480f91442058452941a982da06040d982fb08020df41da41818842060420981a905f505b603380af02da0cea0d6c46d0ade2a5c186832c82a305441eb416d849605441d5816c835306b4107419d80ce03e41f4866681f306a40e740e785120f2a05bc7cb06e21ed2025c0af033a012c07382a50e32062405b806703e61bd2025c01506fe150c116804b088207440f840e7854a03e4133819d00ce066419c80b7015e039c1938b11025e0e0c1298545071503e615280b701ce03e2193c0e704ce1872152c19d015e09f610d808b16ce126a0cecacb016e067417d423384820ccc41a41ad80ce06b41f181a8833b019c05b8b5d03020f841c9819c8447219c19e888c81f302dc0338939046626bc07c83e907821daa07cc0f90cce19c42c1865483e70ef419e827c83030d5c2338327170a0a9205bcacb03e602bc461822312ae060400a8389073202dc0de41f383e606040a1806708ce07842008a5f141e0e5c20242f185e21d9c1ba877287671e141b8877685e30dcc1b8876485931f441b887bc83e706041648401015e019c12681f307650b26164837105e10ece23989268727019c233814303c2297c507840506e20e4c2b582f08677005404c42138f120cf43bd4181815e0cec0c040b7816e0f5a0c0c181029e02bc03383b306722e2438684f700520544109419d8a2e109c20c418180ce02bc4ab8401079e0f440c0819d05910f4603380af12ae0fb420c83d9084e0cf41ed840b081e22121e7c3cf0afe0f420cec2f1067a0672213c9af086224e215cc4270dd9067622a851705e615c42b78a97033a06cc210841312ba0ae42aa84070e890676179857b085615c45c681f9057215540ce443188621b8c20386e48863102c207878a884f0d3c3dc43ed88020fb449c8b1108260ce41c184748833117c57187d48803019c0d683e107de06040f6867487db114457283e180ce199c1f781ac87b7197c1f7872e87b32e0c38f840b10c10f5e23088b887a3019c37183ef0ca90ece03389390a2e115433a8067076618721e7c0670f160fbc33843c18822102439e40f98da219bc33080f90d050ede1b787f8815f2b2c057434988da15c456b867d12110cb656e8674861b199c24840af85fa02ba15cc7d911361cec07cc17301f502be15c80f9015e131c4d780670cda0fcc3af40af88ce019c1f680ae853f23cc583836d0e4d08ce119832d08121bda027c37f009d0a1605f829e847b10d41f342358da61b4435086b90d86144c35741878d860dc4357404b802208d41868187089600541dc8441087610d402541d181822482072c1bd03e20ee2033c0e5047a074400a846501aa0d3414280e5047a005412d83b7069a13f403340e78692039c1b8837307d21a6a142c281004e0e6417c833080cf019c0de80b703b5019e00a83b9050a019c0f84349869203cc1ba83e9106d0ef644683e90d910ede072823d02ee088c0e8838b0732094c21a844101ae2b6c1a8838e871700540bb82ef03790d461a6844e8693215c1f486aa84fb219c1f486b484cf2dac19e890e83a3126c21a843b088208ac10d895708960d34142827d03a2099c0ca842105b6106a186c01502ee094c11a81f0838f05dc11281c682030d2408042fd88ce000a11ec467000603920e6c5390af610ac2b8850103de0c3411e8b1481cf0dc41b9882281cb039417d83b70826039423380e705fa0fa43e981ef041e2b2c0e642fd81ca039c15283b708261a0436581ef0ada16542b98539067a2b2c35640e788a20edc20980e501ce0f8c1f7868303de12442ca8a970ae60bf41c5853885fb0bf41a88580876f10840d980e501ce0bec1cd8acb076b0a942288467076a0fa43e981cd0a222c521dac4510d021ab458a833d0a210e6e1f183ef0d0607bc1be83eb071713741ab437d87c60fbc17e8351090a1a0a193c33d064e07321abc3e307de2e1419e86ae86a30f8c1f7840d0d410c9e1f486ac85f70bec19342a5854a1b02199c37510a90c9e36783e9112d0bf61f183ef170a0dcc35042fb87c60fbc36942a587d2220a073c48b01ce122c152869081e70dc41ba869c81cb039407942f7879a210a178c6b507de2192072c463049a)) (q (ReplayFast.packedGroup 6 0xe040f5808b115a174c065810b019a04f402c82d715460562065c8f9044a0e042e980bf02390166065829500b1023e04788a0830b0c4420b861d025e2a9c0f281b302de01fa0bac1850176070c2778ad7162614340ba81e4830b0e0404681eb09ca042a047c08f03822b5c0c2408f8fb607bc04781e50a020616286822c811f04bc04781b302de05fc03f873e811f1f6c0f781f908561f6c0f781f9011e1434097850103ca05bc0e58311030a1cfc145822a839705bc09781cb05161cfc0b9889e845708ac422422d86121f6a0f3c1ef011a0c242868ad70a02070c4ad81e68457102444f41b586be0c5a09acb390d9a04d439c4093836a024a114c0671721024e09a82d101262d2a09fc13f027a00aa10ec68703de1b62109c05500e60b1c24e40838cae020c09a86f2841f157438f420d802e250a0b2c22b0005055e57d8af3059a055c4884023836a0592010c0671539003e06a84651156008c00f800f0042236c2a5411d800a00ac09f81c68183150c060811c840b21a41b8888e83ff1b1c1b886b2803723e45cd8215050e006a0ecc1d90d560db435b41d986d61aa20e9c67b06e219fa0e8c13b0272062a0e7c89306e221b20e5c88b06e621120e4c7bb06e21f3a0adc15b04961c720dec5fd0d9106a639a83710e4903863df80e0833f1ee41b887cc809f013c079418186ea1eca070c7b106d61eca065c9b915c1004e009823903f901c6206821d166210942c8405d880a0702027c48d0465007648482fd003a032c14082ef04a6003421a844302a60f9a00ec2fd009e05dc17e822f042a005c12982ef088610d4038838900ba0072038c44b03e60dec0708070803b11bc00e818080bb01741338b30815710541d080aa833b1974208869a8317197c1b8865c825704ac0a9407183e201c20b2c18b170e2d820adc37306e21c2a090c20d113903fe21c844509fd01f603e81d3005503ae075898e81f703ec1e283c714dd03ee51283c3146103ae5128261145102ae0b98478810b29bc51883c714f1017622984510445016607f802a801b003402c878508ce2b2c1d9805d0eda0214001800d00b22b2c3bb801703520c2c05d8b4716a2033202ec00d00b21e145658777002e119c02e878b00060216565800d00b21e143bb833d01550166042805880b71b7c1b886e080b3016c23e800d002e01645658121041e03ac1a5405980b611f402c800d002e119c07d8acb024208c427540fb959611bc2b884a10a9e11f4090839f06ce06740ec405b80b60216062805880b72b2c006846700b603ec20383ff09d5016e02c800d002e11bc2b8857b15ae0bac21584070862067c3a94059801a05940068acb00b2056c204800d002e021202cc01700b6119c02c405b801a016c0b2cacb05e1056e3b2833d0ecd03ee573877480b7003402d8017159624dc042c9430425016e20384090ed10036006808508aa005c235857115ae15ec215856f09f2140402d86f716961a12057c23506ea0dc441c4085810a115400b81c8810b003456587b90bde115400b87cd067a11a404287ad011a073c17480510f89021622a800d08ce005c56587b90f9a0cf40b287d500b30164001400d801a03145658085037a115400b846b0ade13e42b88501015e101c20583d90e5e0cf40f6870901f608a40e540af810a06f422a801708d615c4280841d015e056c0e889030e5d074622a801703a20812057cacb010a06f422a801708d615c4280822d15a602ba0dec00d010a005c22a846b0af610ac2b88ad7033d05061cf8569033a2432042c00d010a03162338140810b031420c8455002e2b2c2358b310ae215bc05b816d0109031623380c502b200320a0c14100050316006801708aa2b2c0de846b0ae207fc3e587c10f6a0ba406241ff8a9e0c540ec41bd83d61f24028c4ed013100360ff800d08aa005c565805108d615c428081bd045a09c4481870e845b240c38e41bd88aa11ac2b88501067a06f4481870a83ff005c0288455039308b423541bd881207fa099c30510a901460068acb08aa005c23580510ae20cf45d98132801b2b2c144800d002e119c0e48437025e0a5c20e818106d20bbc0de8002852f0bcc2b88501121e07b438480fb055208a617484a48393005c0a78229039108b62bd842b0ae214040f5822c851307ac00682f30af610ac2b88501002e08b621b812f084508a6138845502b6081441a41c9961210741028228801b2b2c006822d08aa005c23480510ae204ce175815b06ea1e9a055c01708ce01661a68ba880a31ecc3d1840906e62cc2006c455002e2b2c006846700a22cd428c84090f461e9417481c880a307cc1bd80e1007f0a04001400d802e2b2c22a800d016e01643d4400d88aa11a42b8854f121a0e7c20383b1007e1284284856f09f2146459a8353115204cc298805102da02ac00641d1880e07442b440fb88aa03ec1fc8566819f0ddc067427188120dd420e424b86ea1c3a120c0a100c1050624d821b074e022c0ac8140837b07cc1298177088206840de41d186062cc20e4c4550692248c3d540c5811a074202dc1c1002e016c0f680c480b7016c331415992ca000a062c4550382129c0ac81c88183031406081f08453090442a420588aa11a42b8854f121a076425084070ade13e42808ad70a2e08a410240eb86e203aa11ac82506e62162116c40b0812) (ReplayFast.packedGroup 6 0xd6451681b705ba28c40d281ab143e064450b4009821a030c48e89d4800f28a40248a23000e0024256803300d500260248a23000e2bcc57d825700262892003c0c30012271401c8041000e006451182b104f200b200cc039008a27cc00c8a2d018627540548a2b085e132c57d82cb00bd001e00c8a2d1456289406189d5008a27cc0548009138a036c0038a228073006401c8a2c803300244e28019011a030c4ea8a2b0012271400c82b114460c1c01e8a2904d20a8402289f3015210bc268835b04420eb40a180c30012271400c82b11446275402289f301520a845148a2b085e00f4134830709a20d6c1108a07075e28ba00cc04914460b5406189d5008a27cc0548a2b085e132c00c812706a601bc048810d04da277c027c0dd131d01260048007138901160048105138900e64c78a2b1452030c0c689d4805b082c48d833480270c6c0098a2c801328a404e80c313aa00d40248a2b005a288c1348307099e00e425d8009017900b60248a2b1452030c4ea8035005a289c15382bf016e0202016c065041201245158a290186275401a804f005a28b41ca82c30102058c150898f066a011413c891a805b01940278209018e030c4ea8035005a026c1508335036a0d4c07089f280cb01245158a29013a030c4ea8035144a0974160808105420a9c513820b103a28a451282c114560974516839502c60b944c7852702ae017e06e89de809303c451480c313aa00d44c784e71446012404d82a700be289a024ca29131e139c511809d01d6013c18d8a27145a12fc25d8b030027030c4ea832301b1001e15880130422001a009c0c30a8e0124158820b047601ec2c28013056a075409f81f104a5004e1588052800f0ac4003855900260d1c0014007944a012415885850416030c4ea825504f60d144c78a29145e08ec01780a105820014030806503fa12b429580a515e6001c07989df063e075202fc0c313aa017c027831b064628b44ef8115123a2adc259802d00d703c44c7405f945201ac02f898e80d701ac03d80ed05ae0262076ca250582030c4ea8035013a01842568af3048603ec5174007800e2adc16084a3122227cc5168b4d0369017e07880dd049e0cba027c25500be0c64027405f85a6017a027c98f009e082c1698574809f0c6c0278a2a81c3030c4ea80a9095a0064037810f1441036e10084e3085d036616589de818f09644c7409b805a026c27040c3945203644ef80c3057e289c03d80e08187031c51280c3021a03da063c0c7145a0b6419d8a2e8187041c5158a290186095400080db095a03a4120898e81b72bcc57d823f00122c62063c0c701b2277a063ca29020e28ac06180c7131e03e407e40c7820e031c1c180db144603b406140fd84aa0284161839516e103b613c832e81b703dc0818a2d020e28ac51480db13be0b0c1ca8111094603f426d8a2506c60e1c1a98359136e289a06dc0db01da263a081c0e90186041c10a810913be28a44c78103006503e657d80f88213036c13f4107869a030a032c98f096200b403289c5024622fc0a540fd89e6095a076c10909ce2712061c0ed018603f45158797118a02ec0df4103820612b426489f281f3128c07bc10313e503ce51282ad0486289c0b480fa810302740ae808081c30b141618a3103be28b201cc2ab007102de1378a2e815f28a4035ca2504be28ba027c275145d008e0578023009e01ac164819f016e0d3c5638ab080d7008c02781ed055e01ac0578023009e240c2818abf023a0702057c04f004602bc164819f069e140c55f8b4b03a502be027802303da0abc0ec806b015e044c0838a99030d008e0708023009e0ecc04980f681c3008c07c40af809e058416480930379008e01181f7009e05f40dc4023815e013c0be80f300ce073c070813703fe008c0b9820481e702bc027817d026e04cc079413784fa000a099c133009e04dc24c8204826f0a6c0274133809e02dc0ad81ef11fe0ea409981cc81e7013c0e7829b02a103860f781c88047013c23e81c902b604dc01140af809e03840798093015d0476027817d03a210141b8820e80d71b141b886b080b7019c14d404f80d6016c09e811d0302013c2b8418183262cbc0c4410b821605bc4d0404f95ae064c0e0812f003a013a08ec06b0302016c08e81c88303016c0c0808d00b207ac1b487c9034211f40c541a1856e0a4c04c418b846207620c0c059016e01640f5836903ce05420adc86306e2221a09ec0170392064c08ec1eb06d2079c0e7405b80d6047437881a903de04f402d806703f505664ab8002827b0714006411d8e460dc4399411383de0da423e8457082a0e842b683d50b2614042b386ff05ce0bb207cc74d06e21d4207bc66906e219aa070c6dd03021e9a035c449092e01ac07b836908ee11ec46080e103de05d41c440f7887e0a7a035c1eb022603e45518413053e062c47884f5077601ac07b82f5023901ae0f586f1022603e40c588f109de2c4c24b870900d6016a08ec29f06d206c4113811c82272a8c0f5815b053e1bc424b8369022604bc4848253088206840e381d505ba069a089c1eb053e056c08e841306d211f40e084f50776044c1298441073a06841fe81c7050e13ea089c1eb02b60a7c224836909fa044c2e9808b096e07c40d98b0b091e016a08ec73106e21c82065c38103d6156c0ac4059811a))) (q (q (ReplayFast.packedGroup 6 0xb6c04c40278096000a00fc063003e0e8c0cd838f08f6009a00fc063000a019400f8253074a0014030800d0012054c0f0818f00310186002806302a6076a00fc063000a04bc032801f00c2054c0ed800c803f018c0028065003e01541c7401f85b215f400f4065892e117423880c902a60c7c0ee83e480c70224476806303c2096c001406391da000c1a68281000e034c05880f480c3023c329864d0be600d622b803480ab11ec06580548017002c37688ed0f761ef4011802b0f71002e47687bb0f7a01843db800b025e19ec1f4890a8017002c3de8063070a1ec423d88ed0f7601943da80cb0039019603087b911da1eec01187b7148a280c2b8406391da1eec3de80610f6e19ec1f481af11f901863dc802300c21bb4031861d0812101c3d180590f69018e0978909093d0186205861d025e04ec48487b480bf1f84024cacb00ce11bc19c804908a62cbc23388c504460354126877112c20bd45908116804f0bd4013402f80be22040178b6f0ffd017e00b806110f2017c39684670c6e00cc439802310a60cf449b840b10fd018602f80290e59017e02f887900b2017c43c801d025e2b2c57f88330aa621fa02fc05f00c100be01786bf11da22041f9846f0ae2153c03288790272018a032c8ed04aa000a031c90d10fd00be0178881067e0186565885280bf1afc02f813911020fbc5cb887280bf2dbc3ff86bf07e204e424a887e80b707bc0c2405783d21e7a02ac1f3007d014e5658022807b0fac1c888f68053016c00640218b6600842eb4015807a005400e812f1662114c014404f838602ec33e80cc8093019c2354045954e187418881b3025e105c0af8196808707bc0ba403d819e008a01cc039025e00f434586950812010c30e4039807a1a2c34a84090d2e005c006801d006e1a641cf8451007215a42b8856f042a09ac10b404386e61a3a01ec697002e1a6401e8041800600da01ec697165e15c4250854f08a20a6c32c86950077101c0a0403980ce2cba01bc79d0d2200dc40881ef055e1c0c0ba8167030900de408879d03de00dc407809708a2019c485812d094e04bc0b781b302fe01fc381403790221e740f781a310221e740f7817503d61f9418e83b6806b105419240338182000a017c33908e100b609c86bc8057102c10640298c5e186c1b7861c804f112c4ee4025849a118419b842d01fe10f4220807c804305340004013870207ac046810b0515002e476885b00160032007c3f703de0082005c85b00ce008c42e894300161c7442c82630812016440f400b8f66216404986aa8013001c12989090012002c095814a8017002c0048b6f04360074484808f04a610ec2208007089604a400780950c9a106c20a80b2801f242412984410876112c094800f02ee08bc21a844307ce07c2007c0070012094c1d3890902aa052c5b781e08017001c4848b6f0012094c1d3800b02aa07840a5400b82ee08bc129821b003a2dbc32981f1109a228c484808f074e10d422080d7001609240a9833700a60b741c68012801705dc129822f043600745b7865303e2110456d81f3071d00261a68b6f0436007400385b30506092404c4007800e05dc1298279045e09ec1ef800901a607c2004c00702ee09ec129827907be086c00e8b6f00f201d400a84d70b82038c0c1400780160f5c00380ad0012010c0f883b904f20394014800700160f5c5b7844b001e075c5908960800f0024021800703e209dc0dc8420803f076c007c00d03c20062003c00b07ae010c03b807b012a00c41a6801f04f20ee420f8441087610d424381f5006e0cc40078006803f107c1a6809500f601dc2408487006e0cbc4b080de8033023c0a3801e8013006413d827905f2002c1eb8b6f01a60f74497830f0872002200fc3d314c90026069800d011e07840058009060202141428b2080330be4021834d01a60ee4221843507be2aac1a882f9004e007c01280e904ca02e42438237056601b41c7401381ce2202003c24708960ca406f80d3005604941774001945228bc06189d50012263c0178001000e289c15f80a104e6018425a83610026277c195832305ca28b41ca8a2a802700244c78a2f04e6030c4ea802f014201842568afb00250026000825901e228ac5148007144e030c4ea8a23007a080c13482a3060e087c28a8313145e005c1a14001815e28a400080090142013a004c007144e28941568b37096a000406189d5013e013a000c001018627544ef80a7000e289c5128207058e0154039802d09aa052425c828d051e0024516835913e604144e28035010e0a440be811902e205e450b4009801200cc00c89f2806701dc0ef401980ae285c0f18a20801328940038a27040e0b1c4ef80010032091401684d502920a3c1d0828d055a09540048a3107920fd40348a070066018c4f9403380aa001c513807301862754053820700760a4406189d5007612e408289c50262021a016c9df0186004c4ea40198186275428f8ab7002710cc510400993be28940038a27018627544c7802f01d60024156400193be000451440098a3e2cdc55b84b501de2472000c2a1018627540538007144e2894103805500e60a9c15189c51446161408289f3021a002405080a3131e287c0788191032a28ac50b8a070002046c2614009821a030c4ea80a7144a001c513800909aa2c0c57b821300de) (ReplayFast.packedGroup 5 0x34024856f152e15c4005802d004200aa016c00d000e07ac046828b009a2c940dd81da805700ac3ea80410f5100ae024857100160bac17b801705c10086005802a801f005c4858038800f001c0108023001a01242b8800f05d5008600680490ae22b5c02e856f152e00b426e8021068200ba007c419009215c42808ad700162d2c39d8737001e2e8a017c00b002e001c01787d90106242a017c00b07d6226c049873a805b002c0a782eb00570dcc587803d0f51001e003800b15961b3c01586ad067a14e42b28680800f0314003401d893613f404581f0800f119c001801d025e00ac565802308ce00b419c833d0d6a1874485819d00ce001c0f0802f0b4e0a02017c0bf01a603d2016c01d025e005c4aa402b801a012433f85650d9100a6025800c803319f400e400b959600340118067001600644a182310d6a01c43534019880e1034005884b08521a8a005c0370032003403380490ade2b2c014800b0056101c2b2874480572b2c00c802305d5002e22f86fb0dee002c175845102d900662b88049001900563eb801500322104090848515960dd443140198fae227409081750e721f5c0f782af0d99005627487d7113a07bc0f58acb0046010c16f8044802723b4017802d001a00b400982290032004c205802d005600ec00180230066094408080148077004c00c8173005a019c09687c0802700ec028802d009215c456b81c1038604bc05d80cd003a004a01dc019080e00b422880490ae212842a7806700a200ec02f804f16690146377804f80a200b200cc019005a01242bd842b0f8a1ca40f486ba80332b2c027802d009215c456b80670382070c09780bb019a014c170801880a700b402887c1081a1e92028c06705c1013e016804b809215c402c801d025e13c2009c02d002e21d459788ff121615c405d812f0a02004c416819900831024175402d809621dc016887d009621dc0208831035a2b2c428404b808220c4025840910f9012e0258041167e1f1c0c281ef005d012e0208b3f06ca012c0b5808e80971cac0208b3f06ca00bc055887c808300bc3e381ef008205d43954041805e1f1c0f782af0d7900e61e68843121a212a013c38505d20c82010c8ed0082008400680490ae6009c02982cf023e00de00680490ae22b5c0274027804200340248571075a059c02982ea8043000c01087fd006e201c1b58145004e1c1c40d81eb0702079c3cf4027800600dc09d881b03822b5c28680570071008601387e90006012c01b840d00421872025c7e906e6201a013c61100a1008609c8038803305ec1754001800a009c0f08155000200340478021028e006453283c514ce)) (q (ReplayFast.packedGroup 4 0x84027804906f207bc001815902ca126c10d805d05760e9c023845701ca07541c184930b3210ac0064015802200040098033002e00ac1bd81eb00aa079c028400d83d20032008c011004200cc00b81ef00660abc00640118062005c01981ef02ea00ec1ba8184800300c4000801706da00cc0f784850065000600b8353009600b401882e9006600040278051003624f45cd88f9050e26dc10c835d12c20efc4a6802e800300540028017005a00c417480330056000400f81ef00060a040688011004e009402e402788ae137c05a8592802b005c0168031006601240018159093601740f7839d08ae009a003c00700290176003808e80af001c09a4053800e0872028c00705bd013e00384e8809b001c0a3404b800e2caa024c00716a5010e003861e8083001c329403d800e209a01dc007109100e600387ae806f001c41d4033800e1f7a018c00710d100be0038790805b001c447402b800e1932014c0070df100860038742803b001c3a34019800e213200bc0071145003e0038686801b001c36a400b83aa004a003c00708ce000c00680490ae22b5c005800f0032007410d400f8052001a005c46700060034024857115ae00c400c4007802e002c003888905c21f2a003c00d009215bc54b8571000e00ac09780370a9e003c01082ea8057) (q (ReplayFast.packedGroup 3 0x15a001c001000e008c0f5805b00821874022812f009a014c00880050006094c484825b02a608f414040078002008c18883fb0016001c00681c08017000401180128003003c024800f002a000402884090086007c005803e802b003c00b80150031005e00b800f002a00f200bc00f002e005401b401780a2005c0f780150071005e174802700ba00042048003008611fc04c400f801e001c2038000801f006c00b8059001e007200dc059001e00a200bc16502b200040bb805d025e00d200ac4090001004e30e812f0013002400140118272001a007c40b0001003609c800e80032b2c0198017005600040098011002a) (ReplayFast.packedGroup 0 0x23b456580030046000430e812f0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18027 : (runProg 6 (evenMask 217) (s18027,get4 s18027 0) p18027).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h26 h28 h29 h30 h64 h76 h78 h80 h84 h87 h90 h93 h104 h107 h116 h117 h118 h120 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u79 := (R u80 (R u78 (R u76 Z785 76) 78) 80)
  have u72 := (R u80 (R u78 (R u76 Z795 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z796 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z797 76) 78) 80)
  have u95 := (R (R (R (R (R Z1603 u79 79) u87 87) u93 93) u96 96) u127 127)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s18027 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5687 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z1663 1),(R Z7358 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2743 u61 61),(R Z4486 u112 112)⟩,⟨⟨(R Z269 u14 14),(R Z5837 u127 127),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1867 u104 104) u116 116),Z7822,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u126 Z3195 126),(R (R Z5121 u84 84) u96 96)⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z6284,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,Z2143,Z3591,(R Z5251 u112 112)⟩,⟨⟨Z1079,(R Z6774 u104 104),Z1079,Z1079⟩,(R u126 (R u78 Z2394 78) 126),Z3873,(R Z5487 u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5711,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1738,(R (R Z7588 u28 28) u95 95),Z1738,Z1738⟩,(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R Z4552 u127 127)⟩,⟨⟨(R u7 Z341 7),(R Z5868 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1924,Z3326,(R Z5143 u84 84)⟩,⟨⟨(R u65 Z843 65),(R Z6432 u104 104),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u107 Z2223 107),Z3651,(R Z5273 u117 117)⟩,⟨⟨(R u7 Z1132 7),(R (R Z6843 u28 28) u104 104),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u57 Z2518 57),(R Z4142 u84 84),(R (R Z5597 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5741,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1788,(R Z7632 u116 116),Z1788,Z1788⟩,(R u121 Z2961 121),(R (R Z4670 u112 112) u127 127)⟩,⟨⟨(R u78 Z473 78),(R Z6068 u95 95),(R u78 Z473 78),(R u78 Z473 78)⟩,(R u7 Z1984 7),Z3384,(R (R Z5172 u84 84) u112 112)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6580 u95 95),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2259,Z3737,(R Z5306 u127 127)⟩,⟨⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z6919,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,Z2613,Z4248,(R Z5626 u96 96)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5775 u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1825,(R (R Z7737 u28 28) u95 95),Z1825,Z1825⟩,(R u121 (R u107 Z3058 107) 121),(R Z5068 u84 84)⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z6208,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,Z2041,Z3445,(R Z5215 u112 112)⟩,⟨⟨Z977,(R Z6688 u104 104),Z977,Z977⟩,Z2342,Z3823,Z5452⟩,⟨⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z7236 u116 116),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,Z2665,(R Z4430 u96 96),(R (R (R Z5649 u96 96) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5692 u112 112) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z1689 65),Z7500,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u62 Z2780 62),Z4496⟩,⟨⟨(R u78 Z290 78),(R (R Z5842 u112 112) u127 127),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1879,(R Z7830 u116 116),Z1879,Z1879⟩,(R u126 Z3203 126),(R (R (R Z5126 u84 84) u96 96) u127 127)⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R Z6364 u28 28),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,(R Z2157 u58 58),Z3613,(R Z5257 u127 127)⟩,⟨⟨Z1088,(R Z6797 u95 95),Z1088,Z1088⟩,Z2425,Z3877,(R (R Z5493 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5716 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1749,(R (R Z7592 u28 28) u104 104),Z1749,Z1749⟩,(R u57 Z2945 57),(R Z4586 u127 127)⟩,⟨⟨(R u1 Z392 1),Z5968,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1934,Z3339,(R Z5149 u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z6460 u95 95),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u107 Z2230 107),Z3690,(R Z5288 u117 117)⟩,⟨⟨(R u7 Z1143 7),(R Z6850 u95 95),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 Z2547 121),(R Z4160 u84 84),(R Z5602 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5748 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u107 Z1796 107),(R Z7648 u28 28),(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u126 (R u121 Z2992 121) 126),Z4704⟩,⟨⟨(R Z514 u12 12),Z6092,(R Z514 u12 12),(R Z514 u12 12)⟩,(R u7 Z1992 7),Z3390,(R (R (R Z5177 u84 84) u112 112) u127 127)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6600 u95 95),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u107 (R u76 Z2272 76) 107),Z3759,(R Z5431 u96 96)⟩,⟨⟨(R (R Z1363 u25 25) u28 28),(R Z6997 u28 28),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,Z2630,Z4330,(R (R Z5631 u96 96) u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z5784 u117 117),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1829,(R (R Z7749 u28 28) u104 104),Z1829,Z1829⟩,(R (R Z3092 u58 58) u64 64),(R Z5092 u84 84)⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z6228 u116 116),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,(R u57 Z2089 57),Z3531,(R Z5235 u96 96)⟩,⟨⟨Z986,Z6715,Z986,Z986⟩,Z2348,Z3837,Z5458⟩,⟨⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R Z7262 u95 95),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,Z2675,(R (R Z4444 u96 96) u112 112),Z5661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5697 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z1698 65),(R (R Z7529 u28 28) u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u62 Z2792 62),Z4508⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5849 u112 112) u117 117) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1897,(R (R Z7844 u104 104) u116 116),Z1897,Z1897⟩,(R (R Z3233 u61 61) u64 64),(R Z5132 u84 84)⟩,⟨⟨(R u7 Z720 7),Z6392,(R u7 Z720 7),(R u7 Z720 7)⟩,Z2185,Z3619,Z5262⟩,⟨⟨Z1105,(R Z6809 u95 95),Z1105,Z1105⟩,Z2455,Z3881,(R Z5504 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5730,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1755,(R Z7596 u28 28),Z1755,Z1755⟩,(R u121 Z2952 121),(R Z4636 u117 117)⟩,⟨⟨(R u65 Z421 65),(R Z5992 u28 28),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1957,Z3353,(R (R Z5153 u84 84) u117 117)⟩,⟨⟨(R u26 Z869 26),(R Z6476 u104 104),(R u26 Z869 26),(R u26 Z869 26)⟩,(R u107 Z2238 107),Z3706,(R (R Z5294 u112 112) u117 117)⟩,⟨⟨(R u7 Z1149 7),(R Z6864 u104 104),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2581 u58 58),(R (R Z4176 u84 84) u117 117),(R Z5609 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5766,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u107 Z1808 107),(R Z7683 u116 116),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u57 Z3019 57),(R Z4730 u127 127)⟩,⟨⟨(R u76 Z522 76),(R Z6136 u95 95),(R u76 Z522 76),(R u76 Z522 76)⟩,(R u7 Z1997 7),Z3420,(R (R Z5183 u84 84) u117 117)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z6648 u116 116),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,(R u76 Z2288 76),Z3778,(R (R Z5436 u96 96) u112 112)⟩,⟨⟨Z1376,(R Z7051 u116 116),Z1376,Z1376⟩,Z2655,(R Z4344 u112 112),(R (R (R Z5637 u96 96) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5821 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1836,(R (R Z7757 u28 28) u116 116),Z1836,Z1836⟩,(R Z3118 u116 116),(R (R Z5098 u84 84) u117 117)⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z6248,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,(R u121 Z2117 121),Z3564,(R (R Z5240 u96 96) u112 112)⟩,⟨⟨Z1030,Z6758,Z1030,Z1030⟩,(R u62 Z2360 62),Z3859,(R Z5463 u127 127)⟩,⟨⟨Z1560,Z7320,Z1560,Z1560⟩,Z2682,(R Z4462 u96 96),Z5666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5704 u117 117) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1724,(R Z7569 u95 95),Z1724,Z1724⟩,(R u120 Z2857 120),(R Z4528 u112 112)⟩,⟨⟨(R (R (R (R u71 Z333 71) u72 72) u79 79) u87 87),(R Z5858 u117 117),(R (R (R (R u71 Z333 71) u72 72) u79 79) u87 87),(R (R (R (R u71 Z333 71) u72 72) u79 79) u87 87)⟩,(R Z1920 u117 117),Z3318,(R (R Z5137 u84 84) u127 127)⟩,⟨⟨Z811,(R Z6412 u28 28),Z811,Z811⟩,(R u107 Z2217 107),Z3642,(R Z5267 u127 127)⟩,⟨⟨(R Z1125 u118 118),Z6826,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R Z2475 u64 64),Z3886,(R Z5590 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5734 u112 112) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1761,Z7612,Z1761,Z1761⟩,(R u121 Z2957 121),(R Z4650 u112 112)⟩,⟨⟨Z436,Z6040,Z436,Z436⟩,(R Z1975 u118 118),Z3373,(R Z5167 u84 84)⟩,⟨⟨(R u26 Z879 26),Z6492,(R u26 Z879 26),(R u26 Z879 26)⟩,Z2242,Z3713,Z5301⟩,⟨⟨(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R Z6876 u104 104) u116 116),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96)⟩,(R (R Z2607 u116 116) u118 118),Z4208,(R (R Z5613 u96 96) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5770 u112 112) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1820,(R Z7728 u116 116),Z1820,Z1820⟩,(R u57 Z3031 57),(R Z5061 u84 84)⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z6184,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,(R u71 Z2021 71),Z3427,(R (R Z5192 u84 84) u127 127)⟩,⟨⟨Z971,(R Z6668 u116 116),Z971,Z971⟩,Z2310,Z3801,(R Z5441 u96 96)⟩,⟨⟨Z1391,(R (R Z7165 u104 104) u116 116),Z1391,Z1391⟩,(R Z2661 u116 116),(R Z4366 u127 127),(R (R Z5642 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5827 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1848,(R (R Z7768 u28 28) u116 116),Z1848,Z1848⟩,(R Z3123 u116 116),(R (R Z5116 u84 84) u96 96)⟩,⟨⟨(R u29 Z615 29),Z6268,(R u29 Z615 29),(R u29 Z615 29)⟩,(R u121 (R u107 Z2125 107) 121),Z3572,(R Z5245 u96 96)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z6767,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,(R u126 Z2382 126),Z3863,Z5471⟩,⟨⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7326,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2726,Z4472,Z5681⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5688 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z1666 1),(R Z7367 u95 95),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2744 u61 61),(R Z4488 u112 112)⟩,⟨⟨Z270,(R Z5838 u112 112),Z270,Z270⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z7823 u104 104),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R u126 Z3198 126),(R (R Z5122 u84 84) u96 96)⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R Z6288 u116 116),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,Z2147,Z3593,Z5252⟩,⟨⟨Z1082,Z6776,Z1082,Z1082⟩,Z2401,Z3874,(R Z5488 u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5712,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1741,(R Z7589 u28 28),Z1741,Z1741⟩,(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),Z4560⟩,⟨⟨(R u7 Z344 7),(R (R Z5871 u117 117) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1925,Z3327,(R (R Z5144 u84 84) u117 117)⟩,⟨⟨(R u65 Z845 65),Z6440,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u107 Z2224 107),Z3663,Z5275⟩,⟨⟨(R u7 Z1135 7),(R Z6844 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u121 Z2535 121),(R Z4144 u84 84),(R Z5598 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5742 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1790 u43 43),Z7637,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u121 Z2962 121),Z4688⟩,⟨⟨(R u78 (R u76 Z479 76) 78),Z6076,(R u78 (R u76 Z479 76) 78),(R u78 (R u76 Z479 76) 78)⟩,(R u7 Z1986 7),Z3385,(R (R Z5173 u84 84) u112 112)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z6584 u95 95) u104 104),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R (R Z2266 u12 12) u43 43),Z3739,(R Z5308 u117 117)⟩,⟨⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z6950 u95 95),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,Z2619,(R Z4318 u96 96),(R Z5627 u96 96)⟩⟩,⟨⟨⟨Z164,Z5777,Z164,Z164⟩,⟨Z1826,(R (R Z7738 u28 28) u95 95),Z1826,Z1826⟩,(R u121 Z3059 121),(R (R Z5069 u84 84) u117 117)⟩,⟨⟨(R u76 Z580 76),Z6212,(R u76 Z580 76),(R u76 Z580 76)⟩,(R Z2053 u56 56),Z3505,Z5216⟩,⟨⟨Z980,Z6692,Z980,Z980⟩,Z2344,Z3830,(R Z5453 u127 127)⟩,⟨⟨(R u29 Z1461 29),(R Z7246 u116 116),(R u29 Z1461 29),(R u29 Z1461 29)⟩,Z2668,(R Z4432 u96 96),(R (R Z5652 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5693,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z1692 65),Z7501,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u62 Z2781 62),(R Z4498 u117 117)⟩,⟨⟨(R u78 Z291 78),(R Z5845 u112 112),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1888,(R (R Z7835 u104 104) u116 116),Z1888,Z1888⟩,(R u126 (R Z3210 u118 118) 126),(R Z5127 u84 84)⟩,⟨⟨(R u78 Z703 78),(R Z6368 u95 95),(R u78 Z703 78),(R u78 Z703 78)⟩,(R Z2159 u58 58),Z3614,Z5258⟩,⟨⟨(R Z1098 u30 30),Z6805,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R Z2427 u43 43),Z3878,(R Z5495 u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5725 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1750,(R Z7593 u28 28),Z1750,Z1750⟩,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z4624 u112 112)⟩,⟨⟨(R u1 Z396 1),Z5976,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1937,Z3341,(R (R Z5150 u84 84) u112 112)⟩,⟨⟨(R u65 Z853 65),Z6464,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u107 Z2233 107),Z3691,Z5290⟩,⟨⟨(R u7 Z1145 7),(R (R Z6851 u95 95) u104 104),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2548 121),(R (R Z4162 u84 84) u112 112),(R Z5603 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5749 u117 117) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1797,(R (R Z7650 u28 28) u116 116),Z1797,Z1797⟩,(R u126 (R u121 Z2996 121) 126),(R Z4708 u127 127)⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z6096 u116 116),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,(R u7 Z1993 7),Z3412,(R Z5178 u84 84)⟩,⟨⟨Z917,Z6632,Z917,Z917⟩,(R u107 Z2276 107),Z3762,(R Z5432 u96 96)⟩,⟨⟨(R (R Z1364 u25 25) u28 28),(R (R Z6999 u28 28) u116 116),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,Z2632,Z4332,(R (R Z5632 u96 96) u112 112)⟩⟩,⟨⟨⟨Z194,(R (R Z5785 u117 117) u127 127),Z194,Z194⟩,⟨Z1831,(R Z7750 u28 28),Z1831,Z1831⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z5095 u84 84) u112 112)⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z6232,(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,(R Z2105 u43 43),Z3534,(R Z5236 u96 96)⟩,⟨⟨Z989,(R Z6722 u95 95),Z989,Z989⟩,(R u62 Z2351 62),Z3840,Z5459⟩,⟨⟨(R u126 (R u78 Z1546 78) 126),(R Z7276 u116 116),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,Z2676,(R Z4448 u96 96),(R Z5662 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5700,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z1704 65),(R Z7562 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2825,(R Z4510 u127 127)⟩,⟨⟨(R u7 Z317 7),(R (R Z5852 u112 112) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1899,(R (R Z3234 u61 61) u64 64),(R Z5133 u84 84)⟩,⟨⟨(R u7 Z722 7),(R Z6396 u116 116),(R u7 Z722 7),(R u7 Z722 7)⟩,Z2186,Z3620,Z5263⟩,⟨⟨Z1108,Z6817,Z1108,Z1108⟩,Z2456,Z3882,(R (R Z5505 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5731 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1757,(R Z7598 u95 95),Z1757,Z1757⟩,(R u121 Z2954 121),Z4644⟩,⟨⟨(R u65 Z424 65),(R Z5996 u95 95),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1971 u104 104) u118 118),Z3355,(R Z5155 u84 84)⟩,⟨⟨(R u26 Z873 26),Z6480,(R u26 Z873 26),(R u26 Z873 26)⟩,(R u107 Z2239 107),Z3708,(R Z5296 u112 112)⟩,⟨⟨Z1182,Z6865,Z1182,Z1182⟩,(R Z2582 u58 58),(R Z4184 u84 84),(R (R Z5610 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5767 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1814,(R (R Z7688 u28 28) u95 95),Z1814,Z1814⟩,(R u57 Z3020 57),(R Z4732 u127 127)⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z6144,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,(R u71 Z2016 71),Z3422,(R (R Z5186 u84 84) u127 127)⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z6652,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,Z2295,Z3780,(R Z5437 u96 96)⟩,⟨⟨Z1381,(R Z7066 u116 116),Z1381,Z1381⟩,Z2657,(R Z4356 u117 117),(R Z5638 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5822 u112 112) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1837,(R (R (R Z7761 u28 28) u104 104) u116 116),Z1837,Z1837⟩,(R Z3119 u116 116),(R Z5100 u84 84)⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z6252,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,(R u121 Z2119 121),Z3566,(R Z5241 u96 96)⟩,⟨⟨(R u29 Z1032 29),(R Z6759 u104 104),(R u29 Z1032 29),(R u29 Z1032 29)⟩,(R u62 Z2362 62),Z3860,(R Z5466 u112 112)⟩,⟨⟨(R u29 Z1566 29),(R Z7322 u28 28),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2686,(R Z4464 u96 96),Z5667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5707 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1726,Z7572,Z1726,Z1726⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),Z4536⟩,⟨⟨(R u7 Z335 7),(R (R Z5859 u117 117) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1921 u117 117),Z3319,(R Z5138 u84 84)⟩,⟨⟨(R u1 Z817 1),(R Z6416 u95 95),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u107 Z2220 107),Z3644,Z5269⟩,⟨⟨(R Z1126 u118 118),(R Z6829 u28 28),(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R (R Z2477 u16 16) u64 64),(R Z4124 u84 84),(R (R Z5591 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5736 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1763,(R Z7621 u116 116),Z1763,Z1763⟩,(R u121 Z2958 121),(R Z4654 u112 112)⟩,⟨⟨Z440,Z6048,Z440,Z440⟩,(R (R Z1976 u104 104) u118 118),Z3375,(R (R Z5168 u84 84) u117 117)⟩,⟨⟨(R u26 Z882 26),(R Z6516 u104 104),(R u26 Z882 26),(R u26 Z882 26)⟩,Z2253,Z3715,(R Z5302 u127 127)⟩,⟨⟨(R u121 Z1276 121),(R Z6879 u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2608 u116 116) u118 118),Z4224,(R Z5615 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5772 u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1821,(R (R Z7734 u28 28) u95 95),Z1821,Z1821⟩,(R u121 Z3046 121),(R Z5062 u84 84)⟩,⟨⟨(R u76 Z574 76),Z6188,(R u76 Z574 76),(R u76 Z574 76)⟩,(R u71 Z2022 71),Z3430,(R Z5209 u96 96)⟩,⟨⟨Z973,Z6672,Z973,Z973⟩,Z2313,Z3803,Z5444⟩,⟨⟨(R Z1392 u95 95),(R Z7179 u95 95),(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R Z2662 u116 116),(R Z4422 u96 96),(R Z5645 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5831 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1859,(R (R Z7780 u95 95) u116 116),Z1859,Z1859⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z5117 u84 84) u96 96)⟩,⟨⟨(R u29 Z618 29),Z6272,(R u29 Z618 29),(R u29 Z618 29)⟩,(R u121 Z2126 121),Z3575,(R (R Z5246 u96 96) u127 127)⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z6770 u95 95),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,(R u126 (R u78 Z2384 78) 126),Z3864,(R Z5472 u127 127)⟩,⟨⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z7329,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,Z2735,Z4474,(R Z5683 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5689 u112 112) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z1668 1),(R Z7381 u116 116),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R Z2745 u61 61),Z4490⟩,⟨⟨(R Z271 u14 14),(R (R Z5839 u112 112) u117 117),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z7825 u104 104) u116 116),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R u126 Z3199 126),(R (R (R Z5123 u84 84) u96 96) u117 117)⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z6356,(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,Z2149,Z3594,(R Z5254 u117 117)⟩,⟨⟨Z1083,Z6794,Z1083,Z1083⟩,Z2404,Z3875,(R (R Z5490 u112 112) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5713 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1744,(R Z7590 u28 28),Z1744,Z1744⟩,(R u57 Z2939 57),(R Z4564 u112 112)⟩,⟨⟨Z387,Z5956,Z387,Z387⟩,Z1927,Z3328,(R Z5146 u84 84)⟩,⟨⟨(R u65 Z847 65),Z6448,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u107 Z2225 107),Z3675,(R Z5276 u127 127)⟩,⟨⟨(R u7 Z1139 7),(R (R Z6846 u28 28) u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u121 Z2541 121),(R Z4148 u84 84),(R Z5600 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5745,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1791 u43 43),(R (R Z7643 u28 28) u95 95),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u121 Z2963 121),(R Z4692 u127 127)⟩,⟨⟨(R u78 Z484 78),Z6080,(R u78 Z484 78),(R u78 Z484 78)⟩,(R u7 Z1987 7),Z3386,(R (R (R Z5174 u84 84) u112 112) u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6592 u95 95),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u107 Z2270 107),Z3754,(R (R Z5309 u117 117) u127 127)⟩,⟨⟨Z1341,(R Z6961 u28 28),Z1341,Z1341⟩,Z2620,Z4322,(R (R Z5628 u96 96) u117 117)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5778 u127 127),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1827,(R (R (R Z7739 u28 28) u95 95) u116 116),Z1827,Z1827⟩,(R u121 (R u107 Z3060 107) 121),(R Z5071 u84 84)⟩,⟨⟨(R u76 Z581 76),(R Z6216 u104 104),(R u76 Z581 76),(R u76 Z581 76)⟩,(R Z2055 u56 56),Z3509,(R Z5218 u117 117)⟩,⟨⟨Z982,Z6708,Z982,Z982⟩,Z2345,Z3833,Z5454⟩,⟨⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R Z7248 u28 28) u95 95),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,Z2670,(R Z4440 u96 96),Z5657⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5694 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z1694 65),(R Z7512 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u62 Z2789 62),(R Z4500 u117 117)⟩,⟨⟨(R u78 Z293 78),(R (R Z5846 u112 112) u127 127),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1893,(R Z7838 u116 116),Z1893,Z1893⟩,Z3231,(R Z5128 u84 84)⟩,⟨⟨(R u7 Z716 7),Z6376,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z2162 u58 58),Z3615,Z5260⟩,⟨⟨(R Z1102 u30 30),Z6806,(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u107 Z2438 107),Z3879,(R Z5498 u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5726,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1752,(R Z7594 u28 28),Z1752,Z1752⟩,(R u121 Z2949 121),Z4628⟩,⟨⟨(R u1 Z398 1),Z5980,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1945,Z3351,(R Z5151 u84 84)⟩,⟨⟨(R u65 Z856 65),Z6468,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u107 Z2236 107),Z3696,(R Z5291 u127 127)⟩,⟨⟨(R u7 Z1146 7),(R Z6853 u95 95),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2560,(R Z4168 u84 84),(R (R Z5604 u96 96) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5752 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u107 Z1799 107),(R Z7654 u95 95),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4716 u117 117)⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z6108,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,(R u7 Z1995 7),Z3413,(R Z5181 u84 84)⟩,⟨⟨Z926,(R Z6636 u104 104),Z926,Z926⟩,(R u107 (R u76 Z2277 76) 107),Z3763,(R Z5433 u96 96)⟩,⟨⟨(R (R Z1365 u25 25) u28 28),(R Z7020 u116 116),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,Z2635,Z4340,(R (R (R Z5634 u96 96) u112 112) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5788 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1833,(R (R Z7752 u28 28) u116 116),Z1833,Z1833⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z5096 u84 84)⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z6240,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,(R u121 (R u107 Z2112 107) 121),Z3545,(R Z5237 u96 96)⟩,⟨⟨(R Z991 u28 28),Z6752,(R Z991 u28 28),(R Z991 u28 28)⟩,(R u62 Z2354 62),Z3854,(R Z5460 u117 117)⟩,⟨⟨(R u29 Z1554 29),(R Z7281 u116 116),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2680,(R Z4452 u96 96),Z5664⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5701 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1712,(R Z7566 u116 116),Z1712,Z1712⟩,Z2836,Z4516⟩,⟨⟨(R u71 Z326 71),Z5855,(R u71 Z326 71),(R u71 Z326 71)⟩,Z1902,(R (R Z3235 u61 61) u64 64),(R (R Z5134 u84 84) u117 117)⟩,⟨⟨(R u7 Z723 7),Z6400,(R u7 Z723 7),(R u7 Z723 7)⟩,Z2187,Z3637,(R Z5264 u117 117)⟩,⟨⟨Z1114,Z6822,Z1114,Z1114⟩,Z2459,Z3883,(R Z5508 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5732 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1758,(R Z7599 u95 95),Z1758,Z1758⟩,(R u121 Z2955 121),(R Z4646 u127 127)⟩,⟨⟨(R u65 Z428 65),Z6008,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1973 u104 104) u118 118),Z3359,(R (R Z5156 u84 84) u127 127)⟩,⟨⟨(R u26 Z875 26),Z6484,(R u26 Z875 26),(R u26 Z875 26)⟩,(R u107 Z2240 107),Z3710,(R (R Z5297 u112 112) u127 127)⟩,⟨⟨Z1193,(R Z6867 u116 116),Z1193,Z1193⟩,(R Z2585 u58 58),(R (R Z4188 u84 84) u127 127),(R Z5611 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5768 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1818,(R Z7693 u28 28),Z1818,Z1818⟩,(R u57 Z3022 57),(R Z5058 u84 84)⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z6164 u116 116),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,(R u71 Z2018 71),Z3424,(R (R Z5188 u84 84) u117 117)⟩,⟨⟨(R Z967 u84 84),(R Z6656 u104 104),(R Z967 u84 84),(R Z967 u84 84)⟩,Z2302,Z3782,(R Z5438 u96 96)⟩,⟨⟨(R Z1388 u95 95),(R Z7097 u28 28),(R Z1388 u95 95),(R Z1388 u95 95)⟩,Z2658,Z4362,(R (R Z5639 u96 96) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5824 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1838,(R (R Z7764 u28 28) u116 116),Z1838,Z1838⟩,Z3120,(R (R Z5101 u84 84) u127 127)⟩,⟨⟨(R u76 Z596 76),(R Z6256 u28 28),(R u76 Z596 76),(R u76 Z596 76)⟩,(R u121 (R u107 Z2121 107) 121),Z3568,(R Z5242 u96 96)⟩,⟨⟨(R (R Z1072 u87 87) u117 117),Z6761,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,(R u62 Z2365 62),Z3861,Z5467⟩,⟨⟨(R u29 Z1568 29),(R Z7323 u95 95),(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2722,(R (R Z4466 u96 96) u127 127),Z5670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5709,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1729,Z7575,Z1729,Z1729⟩,(R u120 Z2913 120),(R Z4540 u117 117)⟩,⟨⟨(R u7 Z338 7),(R Z5862 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1922 u117 117),Z3322,(R (R Z5141 u84 84) u112 112)⟩,⟨⟨(R u1 Z823 1),Z6424,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u107 Z2221 107),Z3645,(R Z5270 u112 112)⟩,⟨⟨(R Z1127 u118 118),(R (R Z6839 u28 28) u95 95),(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2507,(R Z4132 u84 84),(R Z5592 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5737 u112 112) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1765,Z7622,Z1765,Z1765⟩,(R u121 Z2959 121),(R Z4666 u112 112)⟩,⟨⟨(R (R Z462 u12 12) u14 14),Z6052,(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,Z1977,Z3380,(R Z5170 u84 84)⟩,⟨⟨Z897,(R (R Z6536 u28 28) u95 95),Z897,Z897⟩,Z2254,Z3729,(R Z5303 u117 117)⟩,⟨⟨(R u121 Z1277 121),(R Z6883 u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2611 u118 118),Z4232,(R (R Z5616 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5773 u112 112) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1823,(R (R Z7735 u28 28) u95 95),Z1823,Z1823⟩,(R u121 (R u107 Z3047 107) 121),(R Z5063 u84 84)⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z6196 u28 28),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,(R u71 Z2023 71),Z3441,Z5211⟩,⟨⟨Z974,(R Z6680 u104 104),Z974,Z974⟩,(R Z2316 u61 61),Z3805,(R Z5447 u112 112)⟩,⟨⟨(R Z1393 u95 95),Z7185,(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R Z2663 u116 116),(R Z4424 u96 96),(R (R Z5646 u96 96) u127 127)⟩⟩,⟨⟨⟨Z247,(R Z5833 u117 117),Z247,Z247⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z7808 u104 104),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R u62 Z3191 62),(R (R Z5119 u84 84) u96 96)⟩,⟨⟨(R Z621 u14 14),(R Z6276 u104 104),(R Z621 u14 14),(R Z621 u14 14)⟩,(R u121 Z2128 121),Z3579,Z5247⟩,⟨⟨Z1076,Z6772,Z1076,Z1076⟩,(R u126 Z2391 126),Z3866,(R Z5484 u117 117)⟩,⟨⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z7334 u95 95),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R Z2740 u61 61),Z4482,Z5685⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5691 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z1672 1),(R Z7491 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u62 Z2777 62),Z4494⟩,⟨⟨(R Z272 u14 14),(R Z5841 u112 112),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1871,(R Z7828 u116 116),Z1871,Z1871⟩,(R u126 Z3202 126),(R (R Z5125 u84 84) u96 96)⟩,⟨⟨(R u78 Z683 78),Z6360,(R u78 Z683 78),(R u78 Z683 78)⟩,Z2151,Z3596,Z5256⟩,⟨⟨Z1086,(R Z6796 u28 28),Z1086,Z1086⟩,(R Z2423 u43 43),Z3876,(R Z5492 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5715,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1746,(R Z7591 u28 28),Z1746,Z1746⟩,(R u57 Z2940 57),Z4584⟩,⟨⟨(R u1 Z389 1),Z5964,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1928,Z3333,(R (R Z5147 u84 84) u127 127)⟩,⟨⟨(R u65 Z849 65),(R Z6456 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u107 Z2226 107),Z3689,(R Z5285 u112 112)⟩,⟨⟨(R u7 Z1141 7),(R Z6849 u95 95),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2542 121),(R Z4152 u84 84),(R (R Z5601 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5746 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u107 Z1793 107),(R Z7645 u28 28),(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R u121 Z2964 121),(R Z4696 u117 117)⟩,⟨⟨Z493,(R Z6084 u104 104),Z493,Z493⟩,(R u7 Z1990 7),Z3388,(R (R Z5176 u84 84) u112 112)⟩,⟨⟨(R Z915 u90 90),(R (R Z6596 u95 95) u116 116),(R Z915 u90 90),(R Z915 u90 90)⟩,(R u107 Z2271 107),Z3757,(R Z5312 u127 127)⟩,⟨⟨Z1358,(R (R Z6992 u28 28) u95 95),Z1358,Z1358⟩,Z2623,Z4328,(R Z5630 u96 96)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z5782 u127 127),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1828,(R (R Z7740 u28 28) u95 95),Z1828,Z1828⟩,Z3071,(R (R Z5089 u84 84) u96 96)⟩,⟨⟨(R u76 Z582 76),Z6224,(R u76 Z582 76),(R u76 Z582 76)⟩,Z2083,Z3528,(R Z5221 u127 127)⟩,⟨⟨Z983,Z6714,Z983,Z983⟩,Z2346,Z3835,(R Z5457 u112 112)⟩,⟨⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R Z7255 u28 28) u116 116),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,Z2674,(R (R Z4442 u96 96) u112 112),(R Z5659 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5696,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z1695 65),(R (R Z7522 u28 28) u95 95),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u62 Z2790 62),Z4506⟩,⟨⟨(R Z296 u72 72),(R (R Z5848 u112 112) u117 117),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1894,(R Z7842 u116 116),Z1894,Z1894⟩,(R (R Z3232 u61 61) u64 64),(R (R Z5131 u84 84) u112 112)⟩,⟨⟨(R u7 Z719 7),Z6380,(R u7 Z719 7),(R u7 Z719 7)⟩,Z2183,Z3616,(R Z5261 u112 112)⟩,⟨⟨Z1103,(R Z6808 u28 28),Z1103,Z1103⟩,(R (R (R Z2451 u79 79) u112 112) u127 127),Z3880,(R Z5502 u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5728 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1754,(R (R Z7595 u28 28) u116 116),Z1754,Z1754⟩,(R u121 Z2950 121),Z4632⟩,⟨⟨(R u65 Z418 65),Z5984,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1950,Z3352,(R Z5152 u84 84)⟩,⟨⟨Z864,Z6472,Z864,Z864⟩,(R u107 Z2237 107),Z3703,(R Z5292 u112 112)⟩,⟨⟨(R u7 Z1148 7),(R Z6858 u104 104),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2576,(R Z4172 u84 84),(R Z5606 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5761 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u107 Z1805 107),(R Z7671 u116 116),(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z3018,(R (R Z4720 u117 117) u127 127)⟩,⟨⟨(R Z519 u43 43),Z6124,(R Z519 u43 43),(R Z519 u43 43)⟩,(R u7 Z1996 7),Z3415,(R (R Z5182 u84 84) u127 127)⟩,⟨⟨Z940,Z6644,Z940,Z940⟩,(R u107 (R u76 Z2278 76) 107),Z3776,(R Z5435 u96 96)⟩,⟨⟨Z1375,(R Z7032 u116 116),Z1375,Z1375⟩,Z2652,(R Z4342 u112 112),(R (R Z5636 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5817 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1835,(R Z7753 u28 28),Z1835,Z1835⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z5097 u84 84)⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z6244,(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,(R u121 Z2115 121),Z3563,(R Z5239 u96 96)⟩,⟨⟨Z1023,(R Z6755 u95 95),Z1023,Z1023⟩,(R u62 Z2356 62),Z3858,Z5462⟩,⟨⟨(R u29 Z1557 29),(R (R Z7285 u104 104) u116 116),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2681,(R (R Z4456 u96 96) u117 117),(R Z5665 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5703 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1723,(R Z7568 u28 28),Z1723,Z1723⟩,Z2839,Z4524⟩,⟨⟨(R u71 Z329 71),(R Z5856 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1919,(R u126 (R u120 Z3301 120) 126),(R Z5136 u84 84)⟩,⟨⟨(R u7 Z725 7),Z6404,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u107 Z2216 107),Z3641,Z5266⟩,⟨⟨(R Z1124 u118 118),Z6823,(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2465,Z3885,(R Z5588 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5733 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1760,(R Z7602 u95 95),Z1760,Z1760⟩,(R u121 Z2956 121),(R Z4648 u127 127)⟩,⟨⟨(R u65 Z431 65),(R Z6012 u104 104),(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1974 u104 104) u118 118),Z3372,(R (R Z5165 u84 84) u112 112)⟩,⟨⟨Z877,(R Z6488 u116 116),Z877,Z877⟩,(R u107 Z2241 107),Z3712,(R Z5299 u117 117)⟩,⟨⟨(R Z1205 u56 56),(R Z6874 u104 104),(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2596,Z4206,(R Z5612 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5769 u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1819,(R (R Z7695 u28 28) u116 116),Z1819,Z1819⟩,(R u57 Z3029 57),(R (R Z5060 u84 84) u96 96)⟩,⟨⟨(R u107 Z535 107),Z6172,(R u107 Z535 107),(R u107 Z535 107)⟩,(R u71 Z2019 71),Z3425,(R (R (R Z5189 u84 84) u117 117) u127 127)⟩,⟨⟨(R (R Z968 u84 84) u87 87),Z6664,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,Z2304,Z3787,(R (R Z5439 u96 96) u117 117)⟩,⟨⟨(R Z1390 u95 95),(R Z7156 u116 116),(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R Z2660 u116 116),Z4364,(R Z5641 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5826,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1846,(R (R Z7766 u28 28) u116 116),Z1846,Z1846⟩,(R Z3121 u116 116),(R (R Z5115 u84 84) u96 96)⟩,⟨⟨Z599,(R Z6260 u95 95),Z599,Z599⟩,(R u121 (R u107 Z2123 107) 121),Z3570,(R (R Z5243 u96 96) u117 117)⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z6765,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,(R u126 Z2380 126),Z3862,(R Z5469 u117 117)⟩,⟨⟨(R u29 Z1569 29),Z7325,(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2723,Z4470,(R Z5671 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5710 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1734,(R Z7578 u28 28),Z1734,Z1734⟩,(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),Z4548⟩,⟨⟨(R u7 Z340 7),(R Z5864 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1923 u117 117),Z3323,(R Z5142 u84 84)⟩,⟨⟨(R u65 Z840 65),Z6428,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u107 Z2222 107),Z3647,Z5271⟩,⟨⟨(R Z1128 u118 118),(R Z6841 u28 28),(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u57 Z2512 57),(R (R Z4140 u84 84) u96 96),(R Z5596 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5739 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1787 u43 43),(R Z7628 u116 116),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u121 Z2960 121),(R Z4668 u112 112)⟩,⟨⟨(R u78 (R u76 Z467 76) 78),Z6056,(R u78 (R u76 Z467 76) 78),(R u78 (R u76 Z467 76) 78)⟩,(R u7 Z1981 7),Z3382,(R (R Z5171 u84 84) u127 127)⟩,⟨⟨Z909,(R Z6576 u95 95),Z909,Z909⟩,Z2256,Z3733,Z5305⟩,⟨⟨(R (R Z1282 u90 90) u93 93),(R Z6915 u116 116),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R (R Z2612 u116 116) u118 118),(R Z4240 u117 117),(R (R Z5625 u96 96) u112 112)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5774,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1824,(R (R (R Z7736 u28 28) u95 95) u104 104),Z1824,Z1824⟩,(R u121 Z3048 121),(R (R Z5066 u84 84) u112 112)⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z6200 u95 95),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,(R Z2024 u104 104),Z3443,Z5212⟩,⟨⟨Z976,(R (R Z6684 u104 104) u116 116),Z976,Z976⟩,Z2336,Z3806,Z5448⟩,⟨⟨(R u76 Z1430 76),(R Z7217 u28 28),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R Z2664 u116 116),(R Z4428 u96 96),(R (R Z5648 u96 96) u117 117)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R Z5834 u117 117) u127 127),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1866 u104 104),(R Z7821 u116 116),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R (R Z5120 u84 84) u96 96) u112 112)⟩,⟨⟨(R u78 Z632 78),Z6280,(R u78 Z632 78),(R u78 Z632 78)⟩,Z2141,Z3589,Z5248⟩,⟨⟨Z1077,Z6773,Z1077,Z1077⟩,(R u126 (R u78 Z2393 78) 126),Z3868,Z5486⟩,⟨⟨Z1659,(R Z7355 u28 28),Z1659,Z1659⟩,(R Z2741 u61 61),Z4484,(R Z5686 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18027 ok18027)
