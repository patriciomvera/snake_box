import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s30235 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 85771235426332) (lf 155653) (lf 155653)) (node (lf 58827831877675) (lf 9150593952646429409308) (lf 58827831877675) (lf 58827831877675)) (node (lf 1513262256589733904) (lf 1026932871938129996) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 2023651) (lf 8781623031379431981064) (lf 2023651) (lf 2023651))) (node (node (lf 614411) (lf 123154631229530) (lf 614411) (lf 614411)) (node (lf 3959873587) (lf 8264961094718503436332) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769417) (lf 137997836664840) (lf 66526963769417) (lf 66526963769417)) (node (lf 3318163) (lf 909808493555925012) (lf 3318163) (lf 3318163))) (node (node (lf 10134659219) (lf 15435874362) (lf 10134659219) (lf 10134659219)) (node (lf 17181450424) (lf 8412580088802280210486) (lf 17181450424) (lf 17181450424)) (node (lf 1843297) (lf 138003608223780) (lf 1843297) (lf 1843297)) (node (lf 3260721) (lf 972868784883023904) (lf 3260721) (lf 3260721))) (node (node (lf 2214846491) (lf 6715389547731715719196) (lf 2214846491) (lf 2214846491)) (node (lf 14564270217) (lf 128649974726714) (lf 14564270217) (lf 14564270217)) (node (lf 2040037) (lf 828744803935240200) (lf 2040037) (lf 2040037)) (node (lf 3211631) (lf 8781559997477323096102) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1597575) (lf 128652189450280) (lf 1597575) (lf 1597575)) (node (lf 33538124898341) (lf 100059450884136) (lf 33538124898341) (lf 33538124898341)) (node (lf 48933972254741) (lf 1008922871206723668) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147479) (lf 7969687071156861091852) (lf 8121147479) (lf 8121147479))) (node (node (lf 112711552835717) (lf 123155772080156) (lf 112711552835717) (lf 112711552835717)) (node (lf 7986405415) (lf 8265006130714777223212) (lf 7986405415) (lf 7986405415)) (node (lf 1117015867454554312) (lf 1130525561656688652) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3211535) (lf 828753600967917590) (lf 3211535) (lf 3211535))) (node (node (lf 14295474325) (lf 125357748158536) (lf 14295474325) (lf 14295474325)) (node (lf 46734412161093) (lf 8486457137089800208438) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859683) (lf 1130525563669954602) (lf 1859683) (lf 1859683)) (node (lf 3227975) (lf 999910174259494944) (lf 3227975) (lf 3227975))) (node (node (lf 53330676293663) (lf 8264961085922410414108) (lf 53330676293663) (lf 53330676293663)) (node (lf 927853687049044106) (lf 9150485886046581620800) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407411765419) (lf 101164196823048) (lf 131407411765419) (lf 131407411765419)) (node (lf 3187075) (lf 8191327243009885143088) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 1026920779927552054) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 918839882200645672) (lf 1433647) (lf 1433647)) (node (lf 972894631594852500) (lf 9150639020528540401750) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 206716307144792) (lf 7969786150348663422988) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1302667) (lf 15704342568) (lf 1302667) (lf 1302667)) (node (lf 16711688377) (lf 954857685043019820) (lf 16711688377) (lf 16711688377)) (node (lf 6241869853) (lf 1130494776001740822) (lf 6241869853) (lf 6241869853)) (node (lf 3277083) (lf 765696601867190298) (lf 3277083) (lf 3277083))) (node (node (lf 50029725442067) (lf 136353669906516) (lf 50029725442067) (lf 50029725442067)) (node (lf 125908377247941) (lf 954868679756480570) (lf 125908377247941) (lf 125908377247941)) (node (lf 59930162274341) (lf 1130534361910591562) (lf 59930162274341) (lf 59930162274341)) (node (lf 3490133) (lf 118759604551716) (lf 3490133) (lf 3490133))) (node (node (lf 15235080355) (lf 7822284264148849655836) (lf 15235080355) (lf 15235080355)) (node (lf 112713566560397) (lf 1026926274868363328) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726061) (lf 7231871349203642138632) (lf 15906726061) (lf 15906726061)) (node (lf 117656804573195) (lf 8191327257303536304202) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 1368199) (lf 1117002667811340360) (lf 1368199) (lf 1368199)) (node (lf 16040452263) (lf 1008922871206674472) (lf 16040452263) (lf 16040452263)) (node (lf 135804250415255) (lf 16845283398) (lf 135804250415255) (lf 135804250415255)) (node (lf 140754267504860) (lf 765693303332274196) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 3288473609) (lf 105565330604086) (lf 3288473609) (lf 3288473609)) (node (lf 532539) (lf 9150638997438796218412) (lf 532539) (lf 532539)) (node (lf 53332690034767) (lf 1130522264061280282) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227943) (lf 8191327230915257237530) (lf 3227943) (lf 3227943))) (node (node (lf 15944730714125) (lf 128658162139236) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768226848774) (lf 1008918473160097850) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 65427854647335) (lf 666607514057605128) (lf 65427854647335) (lf 65427854647335)) (node (lf 3440993) (lf 828759099599880230) (lf 3440993) (lf 3440993))) (node (node (lf 88859811120685952419553286) (lf 954848888949997596) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989323) (lf 9150548940839411433544) (lf 6375989323) (lf 6375989323)) (node (lf 16040943823) (lf 882806691161735176) (lf 16040943823) (lf 16040943823)) (lf 13691314252)))) (node (node (node (node (lf 286739) (lf 1008892087498440732) (lf 286739) (lf 286739)) (node (lf 90068884532267569981440010) (lf 819749693805658152) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839167571) (lf 8412724216084984234060) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 6272559594774731063308) (lf 2056403) (lf 2056403))) (node (node (lf 1663115) (lf 1117015861950873696) (lf 1663115) (lf 1663115)) (node (lf 12282388643) (lf 900814488306401324) (lf 12282388643) (lf 12282388643)) (node (lf 119311441764553) (lf 1130525561388253192) (lf 119311441764553) (lf 119311441764553)) (node (lf 3211529) (lf 8191327227616722354196) (lf 3211529) (lf 3211529))) (node (node (lf 10403111059) (lf 112163071557696) (lf 10403111059) (lf 10403111059)) (node (lf 4765294659) (lf 7527172402059630149686) (lf 4765294659) (lf 4765294659)) (node (lf 53332555800609) (lf 101166210785318) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211583) (lf 96761721258016) (lf 3211583) (lf 3211583))) (node (node (lf 2080595991) (lf 7822194192156302082076) (lf 2080595991) (lf 2080595991)) (node (lf 50032947060803) (lf 1053965465221333050) (lf 50032947060803) (lf 50032947060803)) (node (lf 136354878750920) (lf 7969669054559328321544) (lf 136354878750920) (lf 136354878750920)) (node (lf 3482023) (lf 7969786166841337839658) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 900814492534374444) (lf 1335443) (lf 1335443)) (node (lf 33538393350181) (lf 1026920777309929512) (lf 33538393350181) (lf 33538393350181)) (node (lf 102762974726246480931749908) (lf 8412724220483030745172) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986798679) (lf 76970511826956) (lf 7986798679) (lf 7986798679))) (node (node (lf 7527046280383705464964) (lf 136349911810076) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101717107859607) (lf 9150449846254446313516) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909905995) (lf 137998641659924) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326223) (lf 882787995034877974) (lf 3326223) (lf 3326223))) (node (node (lf 10256632915856606773254) (lf 117661435084876) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 97926090784102505085681668) (lf 1008906378532306998) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504023779) (lf 1130514568956166192) (lf 15504023779) (lf 15504023779)) (node (lf 3457353) (lf 101166210138148) (lf 3457353) (lf 3457353))) (node (node (lf 87046201075363972919820304) (lf 9150404801462079504412) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1053955576127045770) (lf 8412634137495366893632) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9224444023324234301610) (lf 972852292208558088) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3416479) (lf 111063023042630) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000343173) (lf 116557561364538) (lf 10000343173) (lf 10000343173)) (node (lf 7449485359) (lf 918844280247222312) (lf 7449485359) (lf 7449485359)) (node (lf 52232775721031) (lf 1117015860944044122) (lf 52232775721031) (lf 52232775721031)) (node (lf 1153058410315055288) (lf 8781559983183671934988) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1433735) (lf 105564659515436) (lf 1433735) (lf 1433735)) (node (lf 33539064422427) (lf 8634031084182186917932) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241820749) (lf 1130514567211335702) (lf 6241820749) (lf 6241820749)) (node (lf 3178785) (lf 6272640667264605274138) (lf 3178785) (lf 3178785))) (node (node (lf 85231410240267290920763402) (lf 126458199326806) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8412670172896167502018) (lf 1026926274868150330) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 107598678076771388835266596) (lf 5682227753418909384712) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227993) (lf 111055641034788) (lf 3227993) (lf 3227993))) (node (node (lf 24741763391493) (lf 9150449837458353291292) (lf 24741763391493) (lf 24741763391493)) (node (lf 1062970472097464516) (lf 9150593972437638709312) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906676941) (lf 8191102041038283653128) (lf 15906676941) (lf 15906676941)) (lf 1138728))) (node (node (node (lf 79791760605864921497911300) (lf 1026932874287022156) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 35737416572945) (lf 1117010363385823272) (lf 35737416572945) (lf 35737416572945)) (node (lf 1108007568621101206) (lf 666607519493423112) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 210014640652382) (lf 81368558370836) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 401425) (lf 123157516910646) (lf 401425) (lf 401425)) (node (lf 532511) (lf 954863182198292534) (lf 532511) (lf 532511)) (node (lf 52232909938767) (lf 137999849668640) (lf 52232909938767) (lf 52232909938767)) (node (lf 3457321) (lf 96760244764704) (lf 3457321) (lf 3457321))) (node (node (lf 85837127663780156267462668) (lf 774704900767809564) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 48933166964805) (lf 1117004865827602490) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911075) (lf 7231790284410349322248) (lf 16040911075) (lf 16040911075)) (node (lf 3375461) (lf 882806693175001126) (lf 3375461) (lf 3375461))) (node (node (lf 1035923583015338118) (lf 8634031075386093895708) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449862223) (lf 9150620998433449492552) (lf 7449862223) (lf 7449862223)) (node (lf 1958125) (lf 882780298453483528) (lf 1958125) (lf 1958125)) (lf 14362402902)))) (node (node (node (node (lf 1106053) (lf 1116978478823964700) (lf 1106053) (lf 1106053)) (node (lf 1053937981860438154) (lf 918828887084204072) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14430150867) (lf 8634103159368411021388) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 5682272791614206427148) (lf 1728691) (lf 1728691))) (node (node (lf 42334217805837) (lf 94568469331996) (lf 42334217805837) (lf 42334217805837)) (node (lf 12349489300) (lf 1026915279751823404) (lf 12349489300) (lf 12349489300)) (node (lf 123709622493385) (lf 1130488178260787212) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326217) (lf 693636810684973078) (lf 3326217) (lf 3326217))) (node (node (lf 7748434236364146507923) (lf 123158187999296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6644359235) (lf 9150485880549023481910) (lf 6644359235) (lf 6644359235)) (node (lf 123710025212121) (lf 909818392046288934) (lf 123710025212121) (lf 123710025212121)) (node (lf 3522881) (lf 118759604551712) (lf 3522881) (lf 3522881))) (node (node (lf 6375596055) (lf 8486276978811053899804) (lf 6375596055) (lf 6375596055)) (node (lf 58829979607107) (lf 1117018059967332410) (lf 58829979607107) (lf 58829979607107)) (node (lf 59930564976683) (lf 693629114103578632) (lf 59930564976683) (lf 59930564976683)) (node (lf 3252619) (lf 8191264189316566958122) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1089541) (lf 1026915282369413164) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307651596) (lf 109955995090984) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510330785941) (lf 9150621005030519259220) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781975) (lf 909804095509135372) (lf 16577781975) (lf 16577781975))) (node (node (lf 647185) (lf 12885426216) (lf 647185) (lf 647185)) (node (lf 1107986675685277862) (lf 7822338316140471222316) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12765570287955625001034) (lf 1130500273425743892) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3211543) (lf 8781623039076013375510) (lf 3211543) (lf 3211543))) (node (node (lf 118209782145171) (lf 126457528238156) (lf 118209782145171) (lf 118209782145171)) (node (lf 117111747289283) (lf 8412724203990356328502) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772475619) (lf 1130522266879852612) (lf 15772475619) (lf 15772475619)) (node (lf 3178833) (lf 792726996127137828) (lf 3178833) (lf 3178833))) (node (node (lf 2885984291) (lf 85767947239452) (lf 2885984291) (lf 2885984291)) (node (lf 7315497035) (lf 954868680159297600) (lf 7315497035) (lf 7315497035)) (node (lf 7315742797) (lf 101164196855816) (lf 7315742797) (lf 7315742797)) (node (lf 3539325) (lf 1071975470918910040) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13221666949) (lf 126453166161978) (lf 13221666949) (lf 13221666949)) (node (lf 385063) (lf 954875276826345512) (lf 385063) (lf 385063)) (node (lf 52232641372183) (lf 9150639026026098540640) (lf 52232641372183) (lf 52232641372183)) (node (lf 761917) (lf 675621312663830548) (lf 761917) (lf 761917))) (node (node (lf 1695919) (lf 117659287601196) (lf 1695919) (lf 1695919)) (node (lf 11584825526706189451290) (lf 1026915279752085548) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101305037) (lf 137999044345882) (lf 15101305037) (lf 15101305037)) (node (lf 3326241) (lf 6494019610548032061466) (lf 3326241) (lf 3326241))) (node (node (lf 711654513434574986) (lf 15301640282) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 8412670172895966150788) (lf 918844280247222330) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 6272523563778688778248) (lf 15906676933) (lf 15906676933)) (node (lf 3440987) (lf 1071967769371164708) (lf 3440987) (lf 3440987))) (node (node (lf 10773348921001831055364) (lf 9150485866255372320796) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8707854107422429315212) (lf 9150639008433912496192) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960551) (lf 7453250292487068925960) (lf 7449960551) (lf 7449960551)) (lf 475143))) (node (node (node (lf 900799099506311300) (lf 1117004865827602439) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11215908654132681310224) (lf 1117015860944044072) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 48934106603593) (lf 74774642688008) (lf 48934106603593) (lf 48934106603593)) (node (lf 2105569) (lf 7453232284685629177876) (lf 2105569) (lf 2105569))) (node (node (lf 1204243) (lf 12885426234) (lf 1204243) (lf 1204243)) (node (lf 11732417493144888000542) (lf 1035927976698921014) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 123710025162959) (lf 138002265882656) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260715) (lf 122052099211296) (lf 3260715) (lf 3260715))) (node (node (lf 121506572230797) (lf 918820090991149084) (lf 121506572230797) (lf 121506572230797)) (node (lf 48933166964745) (lf 1026937269984591930) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781927) (lf 8191020976244990836744) (lf 16577781927) (lf 16577781927)) (node (lf 3506533) (lf 999900283486847014) (lf 3506533) (lf 3506533))) (node (node (lf 22542605918217) (lf 1008892084881145884) (lf 22542605918217) (lf 22542605918217)) (node (lf 130856783569098) (lf 8412670172889455689804) (lf 130856783569098) (lf 130856783569098)) (node (lf 1941681) (lf 8781532959386884407304) (lf 1941681) (lf 1941681)) (lf 15301927012)))) (node (node (node (node (lf 1597573) (lf 112159514787880) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 1008900880973791272) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134419) (lf 9150639015030982262860) (lf 14430134419) (lf 14430134419)) (node (lf 958549) (lf 6272586616372495335436) (lf 958549) (lf 958549))) (node (node (lf 95118293082253) (lf 112160655638556) (lf 95118293082253) (lf 95118293082253)) (node (lf 3691405351) (lf 7379562415175108132908) (lf 3691405351) (lf 3691405351)) (node (lf 1008925627905638600) (lf 1130496974353940492) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3260685) (lf 765694402843934742) (lf 3260685) (lf 3260685))) (node (node (lf 10537312403) (lf 112163608428616) (lf 10537312403) (lf 10537312403)) (node (lf 14161633475) (lf 8486421108292781178934) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214564942040) (lf 1130500274902138922) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227973) (lf 111055641034784) (lf 3227973) (lf 3227973))) (node (node (lf 14966579351) (lf 7084369465202851627036) (lf 14966579351) (lf 14966579351)) (node (lf 99740291233317385788735498) (lf 900825484630753344) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355938164705535475786) (lf 74769206870024) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3449251) (lf 972878686393663536) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630585349) (lf 100064886734902) (lf 4630585349) (lf 4630585349)) (node (lf 129754184655018) (lf 123151745237032) (lf 129754184655018) (lf 129754184655018)) (node (lf 119311307415701) (lf 1117010363385856086) (lf 119311307415701) (lf 119311307415701)) (node (lf 2039929) (lf 7453232280287582666764) (lf 2039929) (lf 2039929))) (node (node (lf 1187975) (lf 14362001448) (lf 1187975) (lf 1187975)) (node (lf 1107986125593821334) (lf 8412634126500250615852) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810525) (lf 1130534358286712852) (lf 1810525) (lf 1810525)) (node (lf 3326231) (lf 84667093221402) (lf 3326231) (lf 3326231))) (node (node (lf 963870385950048390) (lf 123159530176596) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 125907840344261) (lf 9150611981338590085174) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772442787) (lf 138003205521478) (lf 15772442787) (lf 15772442787)) (node (lf 3375445) (lf 101166881308708) (lf 3375445) (lf 3375445))) (node (node (lf 3422904355) (lf 1053928081825677340) (lf 3422904355) (lf 3422904355)) (node (lf 5167947789) (lf 8634031095177303195712) (lf 5167947789) (lf 5167947789)) (node (lf 7315497005) (lf 1071931485487136776) (lf 7315497005) (lf 7315497005)) (node (lf 3441023) (lf 8191327254005001420868) (lf 3441023) (lf 3441023)))) (node (node (node (lf 319495) (lf 1035933476472012864) (lf 319495) (lf 319495)) (node (lf 11879702695) (lf 1035940071326973992) (lf 11879702695) (lf 11879702695)) (node (lf 122610110882003) (lf 137999045009434) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056413) (lf 7453178241490100633620) (lf 2056413) (lf 2056413))) (node (node (lf 2214731789) (lf 126455380754476) (lf 2214731789) (lf 2214731789)) (node (lf 4362575917) (lf 9150593961442522431532) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 138001058578458) (lf 14832738461) (lf 14832738461)) (node (lf 3260709) (lf 972878684917268506) (lf 3260709) (lf 3260709))) (node (node (lf 1286173) (lf 126458870415456) (lf 1286173) (lf 1286173)) (node (lf 56630687899719) (lf 1035937872303685690) (lf 56630687899719) (lf 56630687899719)) (node (lf 56631493189671) (lf 7969624018563054534664) (lf 56631493189671) (lf 56631493189671)) (node (lf 3318163) (lf 6494019617145101828134) (lf 3318163) (lf 3318163))) (node (node (lf 56628540153895) (lf 8412634117704157593628) (lf 56628540153895) (lf 56628540153895)) (node (lf 647239) (lf 954873078205808712) (lf 647239) (lf 647239)) (node (lf 7449927759) (lf 792708305905909768) (lf 7449927759) (lf 7449927759)) (lf 12886007872))) (node (node (node (lf 1138699) (lf 1008923973335646294) (lf 1138699) (lf 1138699)) (node (lf 11879686289) (lf 7084369473998944649260) (lf 11879686289) (lf 11879686289)) (node (lf 66526426882121) (lf 1130496974085505032) (lf 66526426882121) (lf 66526426882121)) (node (lf 3187075) (lf 7453277320681902964756) (lf 3187075) (lf 3187075))) (node (node (lf 3422740499) (lf 14362001466) (lf 3422740499) (lf 3422740499)) (node (lf 4362477601) (lf 7527136373262611120182) (lf 4362477601) (lf 4362477601)) (node (lf 123160269340830) (lf 138000118136868) (lf 123160269340830) (lf 123160269340830)) (node (lf 3457325) (lf 101166210138144) (lf 3457325) (lf 3457325))) (node (node (lf 120956816408716) (lf 1026906483658653724) (lf 120956816408716) (lf 120956816408716)) (node (lf 12101460469257547055112) (lf 1008923970718318650) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1892581) (lf 675614713312362504) (lf 1892581) (lf 1892581)) (node (lf 3359083) (lf 972868784883286054) (lf 3359083) (lf 3359083))) (node (node (lf 1333091880732508168) (lf 1116978477548650524) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 6510157841) (lf 963882476483821644) (lf 6510157841) (lf 6510157841)) (node (lf 974931) (lf 1071931485487415304) (lf 974931) (lf 974931)) (lf 16643981319))))) (node (node (node (node (node (lf 286725) (lf 819740903416971292) (lf 286725) (lf 286725)) (node (lf 90067113590792198824411146) (lf 9150611967044938924060) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1513262256589701136) (lf 1035940071327088716) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 2023635) (lf 8781650052977196253192) (lf 2023635) (lf 2023635))) (node (node (lf 1155211) (lf 125353654517850) (lf 1155211) (lf 1155211)) (node (lf 1499315) (lf 8412535047308448284716) (lf 1499315) (lf 1499315)) (node (lf 12691792317210438565960) (lf 909801899371872264) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3350935) (lf 972858889278636052) (lf 3350935) (lf 3350935))) (node (node (lf 10403094675) (lf 15704342586) (lf 10403094675) (lf 10403094675)) (node (lf 17181450416) (lf 8486367065097252634678) (lf 17181450416) (lf 17181450416)) (node (lf 6510338137) (lf 138004682096676) (lf 6510338137) (lf 6510338137)) (node (lf 3309873) (lf 999890383049900064) (lf 3309873) (lf 3309873))) (node (node (lf 2214846487) (lf 774704901707366428) (lf 2214846487) (lf 2214846487)) (node (lf 118760746287240) (lf 136347495645242) (lf 118760746287240) (lf 118760746287240)) (node (lf 1876169) (lf 7231799291609604079624) (lf 1876169) (lf 1876169)) (node (lf 3285391) (lf 8191327237512327004198) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204363) (lf 94561892663303) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 864791188308672552) (lf 24741897609229) (lf 24741897609229)) (node (lf 102762974726248130400632900) (lf 1026937269984641108) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147447) (lf 76968230125580) (lf 8121147447) (lf 8121147447))) (node (node (lf 112711552966797) (lf 125354795368476) (lf 112711552966797) (lf 112711552966797)) (node (lf 7986405399) (lf 8412580083304722071596) (lf 7986405399) (lf 7986405399)) (node (lf 52233044189259) (lf 1130534357749841932) (lf 52233044189259) (lf 52233044189259)) (node (lf 3244303) (lf 7453232285785140805654) (lf 3244303) (lf 3244303))) (node (node (lf 14295408773) (lf 128656283091016) (lf 14295408773) (lf 14295408773)) (node (lf 55530505183301) (lf 8412679167994082541622) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913040483) (lf 1130534359763107882) (lf 6913040483) (lf 6913040483)) (node (lf 3260743) (lf 999917870841004064) (lf 3260743) (lf 3260743))) (node (node (lf 53330676293661) (lf 8412535038512355262492) (lf 53330676293661) (lf 53330676293661)) (node (lf 8634004080183119200394) (lf 7822338327135587500096) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 129207851638955) (lf 882780298318970888) (lf 129207851638955) (lf 129207851638955)) (node (lf 3219847) (lf 8781623053369664536624) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 1035927978913873974) (lf 4630683653) (lf 4630683653)) (node (lf 3288719403) (lf 954868679756480552) (lf 3288719403) (lf 3288719403)) (node (lf 990909030104334484) (lf 1026943867054456922) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17249018073) (lf 101164465569804) (lf 17249018073) (lf 17249018073))) (node (node (lf 1433739) (lf 16643981352) (lf 1433739) (lf 1433739)) (node (lf 136352328261814) (lf 8265096202707324796972) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321749) (lf 1130496975025029142) (lf 6510321749) (lf 6510321749)) (node (lf 3293467) (lf 792718200034066458) (lf 3293467) (lf 3293467))) (node (node (lf 50031738724379) (lf 14362034262) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111747289221) (lf 963875879145439290) (lf 117111747289221) (lf 117111747289221)) (node (lf 13134604257418382426180) (lf 1130534363252768862) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3359063) (lf 107756837699620) (lf 3359063) (lf 3359063))) (node (node (lf 12013887651) (lf 864776896402423836) (lf 12013887651) (lf 12013887651)) (node (lf 121509793849485) (lf 1053947873035239488) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941733) (lf 747672309632122888) (lf 1941733) (lf 1941733)) (node (lf 123154362793995) (lf 8781623067663315697738) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 40134926016521) (lf 954875280517398604) (lf 40134926016521) (lf 40134926016521)) (node (lf 1450033) (lf 1026937269984591912) (lf 1450033) (lf 1450033)) (node (lf 1108007568621101266) (lf 138002266234954) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 974959) (lf 81368558338068) (lf 974959) (lf 974959))) (node (node (lf 139273) (lf 109963377180726) (lf 139273) (lf 139273)) (node (lf 4362526767) (lf 864791188308705334) (lf 4362526767) (lf 4362526767)) (node (lf 6510338139) (lf 1130525562596212762) (lf 6510338139) (lf 6510338139)) (node (lf 3260711) (lf 8781623041275036631066) (lf 3260711) (lf 3260711))) (node (node (lf 33537051025421) (lf 136354743648356) (lf 33537051025421) (lf 33537051025421)) (node (lf 98531217821735768159698950) (lf 1026932871938015290) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400242012121219142) (lf 6124985639985762959368) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490145) (lf 792724798580326438) (lf 3490145) (lf 3490145))) (node (node (lf 88859811120685952352403462) (lf 8265096193911231774748) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 1008916274136957000) (lf 7449731147) (lf 7449731147)) (node (lf 16040943791) (lf 101164197134344) (lf 16040943791) (lf 16040943791)) (lf 13691347020)))) (node (node (node (node (lf 548883) (lf 1008892087766876188) (lf 548883) (lf 548883)) (node (lf 129204227498147) (lf 94561892663336) (lf 129204227498147) (lf 129204227498147)) (node (lf 6107603027) (lf 8486511192379956658252) (lf 6107603027) (lf 6107603027)) (node (lf 2056371) (lf 666609715362562060) (lf 2056371) (lf 2056371))) (node (node (lf 1155085) (lf 1053967666459263076) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 918828887084318764) (lf 12282388627) (lf 12282388627)) (node (lf 136903762043093) (lf 1130534357481406472) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227913) (lf 693636808134836246) (lf 3227913) (lf 3227913))) (node (node (lf 12013723795) (lf 116561118134336) (lf 12013723795) (lf 12013723795)) (node (lf 5033730115) (lf 7822320307239519846454) (lf 5033730115) (lf 5033730115)) (node (lf 6510321697) (lf 138001058676774) (lf 6510321697) (lf 6510321697)) (node (lf 3244351) (lf 909823886718533664) (lf 3244351) (lf 3244351))) (node (node (lf 253979) (lf 774704903854850076) (lf 253979) (lf 253979)) (node (lf 58829040083011) (lf 1117015860944044090) (lf 58829040083011) (lf 58829040083011)) (node (lf 1925227) (lf 8191029983444245594120) (lf 1925227) (lf 1925227)) (node (lf 3359091) (lf 972878685991010346) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597587) (lf 918828891043889196) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 1053942375476805672) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726248130400518164) (lf 8486511196778003169364) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986798647) (lf 909804095509102604) (lf 7986798647) (lf 7986798647))) (node (node (lf 7527046286980976582794) (lf 11543085096) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 135802102669479) (lf 7527172396562072010796) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909905947) (lf 137998641692692) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195157) (lf 972859988790263830) (lf 3195157) (lf 3195157))) (node (node (lf 10256777031044682629126) (lf 13690945612) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 97926681079912863791333380) (lf 1026920777310224438) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772459235) (lf 1130525564072607792) (lf 15772459235) (lf 15772459235)) (node (lf 3195211) (lf 91264163037220) (lf 3195211) (lf 3195211))) (node (node (lf 10625756967207516225552) (lf 864776894657544220) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1679437) (lf 8633995066380284166208) (lf 1679437) (lf 1679437)) (node (lf 9224435015574619766954) (lf 999873890375434248) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3441021) (lf 118759604551750) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13221568645) (lf 125351036928011) (lf 13221568645) (lf 13221568645)) (node (lf 3154468903) (lf 954873077803057192) (lf 3154468903) (lf 3154468903)) (node (lf 52232775720983) (lf 1117018059967332442) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056427) (lf 8191327223218675843084) (lf 2056427) (lf 2056427))) (node (node (lf 1695879) (lf 109962706092076) (lf 1695879) (lf 1695879)) (node (lf 3959840811) (lf 9150539918246993887276) (lf 3959840811) (lf 3959840811)) (node (lf 6241820701) (lf 1130525562327777302) (lf 6241820701) (lf 6241820701)) (node (lf 3211553) (lf 828753601236353050) (lf 3211553) (lf 3211553))) (node (node (lf 85232590831888008332066826) (lf 128657222615126) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7822338331541218279556) (lf 1035933474257109050) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13134604257418382180388) (lf 630578716770140168) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3277145) (lf 118753161953316) (lf 3277145) (lf 3277145))) (node (node (lf 55528357437477) (lf 7822320292945868685340) (lf 55528357437477) (lf 55528357437477)) (node (lf 990904631520952460) (lf 8486529200181396406336) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15906676909) (lf 8781397851398063046664) (lf 15906676909) (lf 15906676909)) (lf 11543863340))) (node (node (node (lf 9740205152083120300038) (lf 1026932874555457612) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 91880723694654925561987088) (lf 123151745499176) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1108007568553951382) (lf 1130484879457419272) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105593) (lf 909808493555646484) (lf 2105593) (lf 2105593))) (node (node (lf 9731940489) (lf 125356540198966) (lf 9731940489) (lf 9731940489)) (node (lf 3959873583) (lf 100061598400566) (lf 3959873583) (lf 3959873583)) (node (lf 6376087639) (lf 138000118136864) (lf 6376087639) (lf 6376087639)) (node (lf 3162411) (lf 107756703219744) (lf 3162411) (lf 3162411))) (node (node (lf 85837127663781805736230924) (lf 819740897712603164) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 40136939708425) (lf 963886874261880890) (lf 40136939708425) (lf 40136939708425)) (node (lf 15504007335) (lf 666607516339306504) (lf 15504007335) (lf 15504007335)) (node (lf 3391845) (lf 101166210400294) (lf 3391845) (lf 3391845))) (node (node (lf 1035927981061849222) (lf 9150539909450900865052) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972619) (lf 9150639012831959007304) (lf 14966972619) (lf 14966972619)) (node (lf 2105583) (lf 7453367386077380771848) (lf 2105583) (lf 2105583)) (lf 1106010)))) (node (node (node (node (lf 1138821) (lf 100064886702120) (lf 1138821) (lf 1138821)) (node (lf 1053936882281627786) (lf 954857684640038952) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14295916739) (lf 9150611993433217990732) (lf 14295916739) (lf 14295916739)) (node (lf 1126035161941164210) (lf 7453160222693544607756) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 80999653353768227677749252) (lf 100066027552796) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1458324) (lf 1035922479140782124) (lf 1458324) (lf 1458324)) (node (lf 136904298930389) (lf 137998104789004) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178765) (lf 7453178242589612261398) (lf 3178765) (lf 3178765))) (node (node (lf 1220629) (lf 125357211287616) (lf 1220629) (lf 1220629)) (node (lf 13624713411) (lf 7822338321638029361206) (lf 13624713411) (lf 13624713411)) (node (lf 141302345490649) (lf 1130514568285077542) (lf 141302345490649) (lf 141302345490649)) (node (lf 3547567) (lf 122058139484192) (lf 3547567) (lf 3547567))) (node (node (lf 778271) (lf 8633850931400998748188) (lf 778271) (lf 778271)) (node (lf 99739700883462732043010058) (lf 1053968763756265530) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076801099) (lf 7453178234893030866952) (lf 61030076801099) (lf 61030076801099)) (node (lf 3375481) (lf 8781559999676346351658) (lf 3375481) (lf 3375481)))) (node (node (node (lf 872488965) (lf 1053936880133685292) (lf 872488965) (lf 872488965)) (node (lf 90673421238059478307602444) (lf 112155286781992) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 117112149942421) (lf 9150639019429028773972) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781943) (lf 972854491231846412) (lf 16577781943) (lf 16577781943))) (node (node (lf 647199) (lf 13422362664) (lf 647199) (lf 647199)) (node (lf 1107986675685277846) (lf 7896125292435443646508) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12765570287955625000986) (lf 137998641971220) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3227927) (lf 84664811520026) (lf 3227927) (lf 3227927))) (node (node (lf 118209782210711) (lf 136353133035596) (lf 118209782210711) (lf 118209782210711)) (node (lf 125907840311491) (lf 8486511180285328752694) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007363) (lf 1130525565414785092) (lf 15504007363) (lf 15504007363)) (node (lf 3211601) (lf 909820588183601188) (lf 3211601) (lf 3211601))) (node (node (lf 2886000675) (lf 1008892084880883740) (lf 2886000675) (lf 2886000675)) (node (lf 5167996941) (lf 8265096213702441074752) (lf 5167996941) (lf 5167996941)) (node (lf 7315742765) (lf 882780298319003656) (lf 7315742765) (lf 7315742765)) (node (lf 3359103) (lf 972885277557702724) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1105927) (lf 128649974464519) (lf 1105927) (lf 1105927)) (node (lf 7449468967) (lf 112156226453544) (lf 7449468967) (lf 7449468967)) (node (lf 65426780905495) (lf 9150621013826612281444) (lf 65426780905495) (lf 65426780905495)) (node (lf 1711431637323710524) (lf 693635708891643924) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 7600842271574581133446) (lf 11543461932) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362575931) (lf 1053936877918961708) (lf 4362575931) (lf 4362575931)) (node (lf 15101304989) (lf 1130494776270176282) (lf 15101304989) (lf 15101304989)) (node (lf 3178789) (lf 7453250302382673575962) (lf 3178789) (lf 3178789))) (node (node (lf 86871888846986) (lf 15704342618) (lf 86871888846986) (lf 86871888846986)) (node (lf 8412670172896167501956) (lf 954873077803057210) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 129757741859012) (lf 7231754255613330292744) (lf 129757741859012) (lf 129757741859012)) (node (lf 3473755) (lf 999917870841004068) (lf 3473755) (lf 3473755))) (node (node (lf 1368103) (lf 7822338307344378200092) (lf 1368103) (lf 1368103)) (node (lf 1062970472097415308) (lf 8633995070778330677320) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 61030076833871) (lf 8781415865796572561416) (lf 61030076833871) (lf 61030076833871)) (lf 1105978))) (node (node (node (lf 109960357789828) (lf 1117004867103031372) (lf 109960357789828) (lf 109960357789828)) (node (lf 11879702701) (lf 1117019159478976552) (lf 11879702701) (lf 11879702701)) (node (lf 66526426882133) (lf 137997836353544) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105537) (lf 7969741118750436147220) (lf 2105537) (lf 2105537))) (node (node (lf 1543675923) (lf 13422362682) (lf 1543675923) (lf 1543675923)) (node (lf 1581121) (lf 1053942375476838454) (lf 1581121) (lf 1581121)) (node (lf 123710025162911) (lf 138003608223776) (lf 123710025162911) (lf 123710025162911)) (node (lf 3309867) (lf 130849265975328) (lf 3309867) (lf 3309867))) (node (node (lf 121506572181645) (lf 954848888546983964) (lf 121506572181645) (lf 121506572181645)) (node (lf 5973286981) (lf 1035944469373550650) (lf 5973286981) (lf 5973286981)) (node (lf 131407143526567) (lf 8781316786604770230280) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408231) (lf 1071957877524906022) (lf 3408231) (lf 3408231))) (node (node (lf 26940786663433) (lf 1026906483659063324) (lf 26940786663433) (lf 26940786663433)) (node (lf 6510207053) (lf 8486457149184428113996) (lf 6510207053) (lf 6510207053)) (node (lf 2105521) (lf 909801896486158344) (lf 2105521) (lf 2105521)) (lf 15436144742)))) (node (node (node (node (lf 1138823) (lf 9328869416) (lf 1138823) (lf 1138823)) (node (lf 33538393350187) (lf 1026915279751708712) (lf 33538393350187) (lf 33538393350187)) (node (lf 963886882651390098) (lf 963886874530332756) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2023543) (lf 6493947545257412608012) (lf 2023543) (lf 2023543))) (node (node (lf 112710479126669) (lf 116558702215196) (lf 112710479126669) (lf 112710479126669)) (node (lf 3691405335) (lf 7527136367765052981292) (lf 3691405335) (lf 3691405335)) (node (lf 1117015867454570708) (lf 1130500272888872972) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3293453) (lf 101165136379926) (lf 3293453) (lf 3293453))) (node (node (lf 14295408787) (lf 116561655005256) (lf 14295408787) (lf 14295408787)) (node (lf 15235375299) (lf 8633995060882726027318) (lf 15235375299) (lf 15235375299)) (node (lf 140752589668572) (lf 1130511270018580522) (lf 140752589668572) (lf 140752589668572)) (node (lf 3342661) (lf 118753161953312) (lf 3342661) (lf 3342661))) (node (node (lf 122056462254230) (lf 7527091322972686172188) (lf 122056462254230) (lf 122056462254230)) (node (lf 113813212455107) (lf 8265042170506912530496) (lf 113813212455107) (lf 113813212455107)) (node (lf 13355938164705535475754) (lf 747672307484590088) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3473785) (lf 882802288686039088) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1409392645) (lf 864791188308672523) (lf 1409392645) (lf 1409392645)) (node (lf 1062946280693907596) (lf 125351036928040) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510330671253) (lf 8412724221582542372950) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693419988264583256) (lf 7453250294686092181516) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1302673) (lf 737320) (lf 1302673) (lf 1302673)) (node (lf 12953526455) (lf 8486421102795223040044) (lf 12953526455) (lf 12953526455)) (node (lf 6510321755) (lf 1130488178931875862) (lf 6510321755) (lf 6510321755)) (node (lf 3162395) (lf 909811792090497050) (lf 3162395) (lf 3162395))) (node (node (lf 963870386419851398) (lf 125358553464916) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 112713432342661) (lf 8634112154473037873206) (lf 112713432342661) (lf 112713432342661)) (node (lf 8634112179769926238370) (lf 138003608223814) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391829) (lf 96761721258020) (lf 3391829) (lf 3391829))) (node (node (lf 6644129827) (lf 1116978477548388380) (lf 6644129827) (lf 6644129827)) (node (lf 51132458639373) (lf 9150539929242110165056) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941739) (lf 6272640657369000624136) (lf 1941739) (lf 1941739)) (node (lf 1105931) (lf 1071967769371164742) (lf 1105931) (lf 1105931)))) (node (node (node (lf 581639) (lf 918844284206678088) (lf 581639) (lf 581639)) (node (lf 16040468655) (lf 1053954470104891432) (lf 16040468655) (lf 16040468655)) (node (lf 119311441748119) (lf 16845283364) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105581) (lf 7969687075554907602964) (lf 2105581) (lf 2105581))) (node (node (lf 3288473613) (lf 128654404042796) (lf 3288473613) (lf 3288473613)) (node (lf 4362575901) (lf 8486529189186280128556) (lf 4362575901) (lf 4362575901)) (node (lf 1008927826794610844) (lf 1130511268944838682) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3309861) (lf 882790194058133530) (lf 3309861) (lf 3309861))) (node (node (lf 18143888236565) (lf 128657893703776) (lf 18143888236565) (lf 18143888236565)) (node (lf 56630687948871) (lf 1053952271081603130) (lf 56630687948871) (lf 56630687948871)) (node (lf 65428391780423) (lf 5534689829625983565832) (lf 65428391780423) (lf 65428391780423)) (node (lf 3342687) (lf 828755801064947750) (lf 3342687) (lf 3342687))) (node (node (lf 88858040197222780681601030) (lf 8486421093999130017820) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 778319) (lf 8265096218100487585864) (lf 778319) (lf 778319)) (node (lf 7449927727) (lf 7453277314084833198088) (lf 7449927727) (lf 7449927727)) (lf 12885426187))) (node (node (node (lf 106507) (lf 1008923970718318603) (lf 106507) (lf 106507)) (node (lf 12953460881) (lf 7527091331768779194412) (lf 12953460881) (lf 12953460881)) (node (lf 53332287332425) (lf 1130500272620437512) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195139) (lf 7969786154746709934100) (lf 3195139) (lf 3195139))) (node (node (lf 5570224147) (lf 737338) (lf 5570224147) (lf 5570224147)) (node (lf 1441187618913386528) (lf 7822284278442500816950) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123160269275294) (lf 138000520839204) (lf 123160269275294) (lf 123160269275294)) (node (lf 3178801) (lf 882796790993436704) (lf 3178801) (lf 3178801))) (node (node (lf 990878240020267148) (lf 1035913683047612444) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14564270277) (lf 123151745499194) (lf 14564270277) (lf 14564270277)) (node (lf 2040039) (lf 6124994647185017716744) (lf 2040039) (lf 2040039)) (node (lf 3391851) (lf 999890383050162214) (lf 3391851) (lf 3391851))) (node (node (lf 1333091880732491784) (lf 8412724189696705167388) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1513262256589733960) (lf 8412679180088710447180) (lf 1513262256589733960) (lf 1513262256589733960)) (node (lf 811091) (lf 8191264170624869285896) (lf 811091) (lf 811091)) (lf 16644104312))))) (node (node (node (node (node (lf 548869) (lf 918820095219302428) (lf 548869) (lf 548869)) (node (lf 90068884478223274941366282) (lf 9150620974244193681436) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1513262256455483408) (lf 1053954470105006156) (lf 1513262256455483408) (lf 1513262256455483408)) (node (lf 2023603) (lf 666609713080860684) (lf 2023603) (lf 2023603))) (node (node (lf 1269899) (lf 128652189450330) (lf 1269899) (lf 1269899)) (node (lf 1466531) (lf 8633895976193365557292) (lf 1466531) (lf 1466531)) (node (lf 12691900407449987498056) (lf 1130514566271811592) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3514795) (lf 1071938082557181972) (lf 3514795) (lf 3514795))) (node (node (lf 12013707411) (lf 16643981370) (lf 12013707411) (lf 12013707411)) (node (lf 140750441873584) (lf 8633941017687197483062) (lf 140750441873584) (lf 140750441873584)) (node (lf 53332690018337) (lf 1130496976098770982) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359035) (lf 909820588183601184) (lf 3359035) (lf 3359035))) (node (node (lf 270367) (lf 7084324429206577840156) (lf 270367) (lf 270367)) (node (lf 1663051) (lf 1026943867054456890) (lf 1663051) (lf 1663051)) (node (lf 16711983305) (lf 675614715594063880) (lf 16711983305) (lf 16711983305)) (node (lf 3309935) (lf 8781623047872106397734) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1335435) (lf 94567328596012) (lf 1335435) (lf 1335435)) (node (lf 33538124898317) (lf 918834384642424872) (lf 33538124898317) (lf 33538124898317)) (node (lf 102762974726248130400632852) (lf 1053958868151517268) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974951) (lf 747674506507845644) (lf 974951) (lf 974951))) (node (node (lf 6346382602072256233604) (lf 126454307012636) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 65424633159703) (lf 8486367059599694495788) (lf 65424633159703) (lf 65424633159703)) (node (lf 52233044189211) (lf 1130485979774369812) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260687) (lf 7453250300183650320406) (lf 3260687) (lf 3260687))) (node (node (lf 954848892909928580) (lf 136352864600136) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55531042054213) (lf 8486466144289054965814) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181475939) (lf 138000521019440) (lf 7181475939) (lf 7181475939)) (node (lf 3293511) (lf 1071975465952673824) (lf 3293511) (lf 3293511))) (node (node (lf 10625612834976808796176) (lf 8486322014807327686684) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1053955576194228362) (lf 918839883140268096) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 9224444023324234498250) (lf 74771488571400) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3375485) (lf 107764488126532) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4630814725) (lf 1053942377691824182) (lf 4630814725) (lf 4630814725)) (node (lf 3288719399) (lf 1053947873035026472) (lf 3288719399) (lf 3288719399)) (node (lf 990910679573102740) (lf 1035951066443415642) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 141303956054201) (lf 909804095509413900) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1695883) (lf 100067101294636) (lf 1695883) (lf 1695883)) (node (lf 4094124075) (lf 8412670155297269645356) (lf 4094124075) (lf 4094124075)) (node (lf 6510321741) (lf 1130500273559961622) (lf 6510321741) (lf 6510321741)) (node (lf 3391773) (lf 909811792090529818) (lf 3391773) (lf 3391773))) (node (node (lf 50031738740763) (lf 123159664394326) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840311429) (lf 105559156588602) (lf 125907840311429) (lf 125907840311429)) (node (lf 13134604257418382426148) (lf 5460866824533992112136) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3408215) (lf 999906875724562468) (lf 3408215) (lf 3408215))) (node (node (lf 15235113123) (lf 8265006121918684200988) (lf 15235113123) (lf 15235113123)) (node (lf 121509793800333) (lf 1116998268757950528) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941709) (lf 7453232278088559411208) (lf 1941709) (lf 1941709)) (node (lf 10470088732) (lf 8781650096957661364312) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 9740061023700435124228) (lf 963882479503720524) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 35737416605737) (lf 1053958868151468072) (lf 35737416605737) (lf 35737416605737)) (node (lf 999917878962176150) (lf 138003608412254) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 974943) (lf 909808493555613716) (lf 974943) (lf 974943))) (node (node (lf 3288604689) (lf 116560447045686) (lf 3288604689) (lf 3288604689)) (node (lf 532535) (lf 900819985864540214) (lf 532535) (lf 532535)) (node (lf 6510338135) (lf 1130534358689366042) (lf 6510338135) (lf 6510338135)) (node (lf 3309863) (lf 91262015537184) (lf 3309863) (lf 3309863))) (node (node (lf 18143888187405) (lf 136354877866086) (lf 18143888187405) (lf 18143888187405)) (node (lf 1646665) (lf 1035940071326974010) (lf 1646665) (lf 1646665)) (node (lf 13208400242012121219110) (lf 6493920521460625080328) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3514795) (lf 7453277330577507614758) (lf 3514795) (lf 3514795))) (node (node (lf 127005875298467) (lf 8412670146501176623132) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989319) (lf 1117002666804461640) (lf 6375989319) (lf 6375989319)) (node (lf 16040911055) (lf 972878683709308936) (lf 16040911055) (lf 16040911055)) (lf 14228185172)))) (node (node (node (node (lf 548899) (lf 1026906486276390940) (lf 548899) (lf 548899)) (node (lf 783720904639398026) (lf 864785690750451752) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5704933395) (lf 8634085144969901506636) (lf 5704933395) (lf 5704933395)) (node (lf 1859795) (lf 7453151215494289850380) (lf 1859795) (lf 1859795))) (node (node (lf 42334217707533) (lf 1117021359777448042) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416606357) (lf 954857684640153644) (lf 12416606357) (lf 12416606357)) (node (lf 123709622509769) (lf 1130484879725854732) (lf 123709622509769) (lf 123709622509769)) (node (lf 3260681) (lf 693636808403271702) (lf 3260681) (lf 3260681))) (node (node (lf 12013756563) (lf 117660629778496) (lf 12013756563) (lf 12013756563)) (node (lf 5033746499) (lf 900819987072614454) (lf 5033746499) (lf 5033746499)) (node (lf 6510288929) (lf 1130511269750145062) (lf 6510288929) (lf 6510288929)) (node (lf 3277119) (lf 972874282441244704) (lf 3277119) (lf 3277119))) (node (node (lf 6375596059) (lf 8264916049926136627228) (lf 6375596059) (lf 6375596059)) (node (lf 58829979623499) (lf 1035953265466703930) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030211084363) (lf 693629111553441800) (lf 61030211084363) (lf 61030211084363)) (node (lf 3391859) (lf 7453367404769078444074) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597603) (lf 918828891312324652) (lf 1597603) (lf 1597603)) (node (lf 59926672416805) (lf 1116992771199516712) (lf 59926672416805) (lf 59926672416805)) (node (lf 119311307530437) (lf 9150593983432754987092) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130775) (lf 972854491231813644) (lf 16712130775) (lf 16712130775))) (node (node (lf 7527046286980775231620) (lf 12214255656) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135802102669463) (lf 8265042159511796252716) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909840411) (lf 1130494775867523092) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277077) (lf 999881586957139990) (lf 3277077) (lf 3277077))) (node (node (lf 10256777044239291965446) (lf 123158993305676) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 112713432342723) (lf 1035927976699183158) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789635) (lf 1130534360165761072) (lf 15369789635) (lf 15369789635)) (node (lf 3244363) (lf 909818389160312868) (lf 3244363) (lf 3244363))) (node (node (lf 1335331) (lf 918820090991296540) (lf 1335331) (lf 1335331)) (node (lf 5167996997) (lf 9150503900445091135552) (lf 5167996997) (lf 5167996997)) (node (lf 1941613) (lf 747672307484622856) (lf 1941613) (lf 1941613)) (node (lf 3473789) (lf 122058139484230) (lf 3473789) (lf 3473789)))) (node (node (node (lf 10000375941) (lf 125353654517818) (lf 10000375941) (lf 10000375941)) (node (lf 385067) (lf 109957203165224) (lf 385067) (lf 385067)) (node (lf 48934106488855) (lf 8486529217773582450784) (lf 48934106488855) (lf 48934106488855)) (node (lf 893021) (lf 8781623033578455236620) (lf 893021) (lf 893021))) (node (node (lf 1433759) (lf 112161729380396) (lf 1433759) (lf 1433759)) (node (lf 3959840795) (lf 8412679162496524402732) (lf 3959840795) (lf 3959840795)) (node (lf 6241755165) (lf 1130534358420930582) (lf 6241755165) (lf 6241755165)) (node (lf 3244321) (lf 747682205236772890) (lf 3244321) (lf 3244321))) (node (node (lf 85232590957989897477251082) (lf 136353804124246) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8412634141899923931268) (lf 1053947873035026490) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676963) (lf 630578717038575624) (lf 15906676963) (lf 15906676963)) (node (lf 3359067) (lf 122052099489828) (lf 3359067) (lf 3359067))) (node (node (lf 10773096719422698307588) (lf 900805693421453340) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1062962225558880396) (lf 8634103152771341254720) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906480301) (lf 7231889363602151653384) (lf 15906480301) (lf 15906480301)) (lf 12214919222))) (node (node (node (lf 79174032212100) (lf 1035940073541779532) (lf 79174032212100) (lf 79174032212100)) (node (lf 11215841098488869093392) (lf 128649974726696) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1777753) (lf 1130485978969063432) (lf 1777753) (lf 1777753)) (node (lf 17249018081) (lf 828753600833699860) (lf 17249018081) (lf 17249018081))) (node (node (lf 11879456909) (lf 128655075131446) (lf 11879456909) (lf 11879456909)) (node (lf 483383) (lf 1008906378532044854) (lf 483383) (lf 483383)) (node (lf 6376087631) (lf 138000520839200) (lf 6376087631) (lf 6376087631)) (node (lf 3195179) (lf 4697915424) (lf 3195179) (lf 3195179))) (node (node (lf 86322065875085) (lf 85765799608348) (lf 86322065875085) (lf 86322065875085)) (node (lf 5973286983) (lf 116554273030202) (lf 5973286983) (lf 5973286983)) (node (lf 16577847527) (lf 7453151213295266594824) (lf 16577847527) (lf 16577847527)) (node (lf 3424613) (lf 909828290939273254) (lf 3424613) (lf 3424613))) (node (node (lf 1035927981531652230) (lf 963856088204754972) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040714443) (lf 954875277229064268) (lf 16040714443) (lf 16040714443)) (node (lf 1958065) (lf 7969876220142187741192) (lf 1958065) (lf 1958065)) (lf 15033491552)))) (node (node (node (node (lf 1204357) (lf 9328607272) (lf 1204357) (lf 1204357)) (node (lf 1053937981793255562) (lf 963864884028997672) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14295916691) (lf 8634112166567665778764) (lf 14295916691) (lf 14295916691)) (node (lf 991349) (lf 693631310845132812) (lf 991349) (lf 991349))) (node (node (lf 81000833945388945089052676) (lf 10469457948) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1507476) (lf 1053936877918699564) (lf 1507476) (lf 1507476)) (node (lf 136903762026697) (lf 137998104821772) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195149) (lf 82468069965846) (lf 3195149) (lf 3195149))) (node (node (lf 1243008891726479364) (lf 128655746220096) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 14161584323) (lf 918834385582129206) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214564942040) (lf 1130525563401519142) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178821) (lf 107756837699616) (lf 3178821) (lf 3178821))) (node (node (lf 10671579287) (lf 9150359765465805717532) (lf 10671579287) (lf 10671579287)) (node (lf 99740291179273090748661770) (lf 7527172407557188288576) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076604459) (lf 8191047997842755108872) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408249) (lf 8191327239711350259754) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1409359877) (lf 1116987274916986924) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292621) (lf 116553870164008) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510599237829) (lf 1008923970718351446) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577650871) (lf 6272640659568023879692) (lf 16577650871) (lf 16577650871))) (node (node (lf 81605370723245044590002182) (lf 13690830888) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076626847213796245654) (lf 918828888023990316) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765570287955624935450) (lf 1130514567077117972) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3277079) (lf 747682203089240090) (lf 3277079) (lf 3277079))) (node (node (lf 819742003734659206) (lf 117661971955796) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 125908377182403) (lf 9150593966940080570422) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007331) (lf 1130534361507938372) (lf 15504007331) (lf 15504007331)) (node (lf 3244369) (lf 972870983906312228) (lf 3244369) (lf 3244369))) (node (node (lf 3422871587) (lf 1026906483658801180) (lf 3422871587) (lf 3422871587)) (node (lf 6241755205) (lf 8412670166292385923136) (lf 6241755205) (lf 6241755205)) (node (lf 7315693645) (lf 74771488604168) (lf 7315693645) (lf 7315693645)) (node (lf 3383707) (lf 999906875724578884) (lf 3383707) (lf 3383707)))) (node (node (node (lf 73735) (lf 128652189450298) (lf 73735) (lf 73735)) (node (lf 909359) (lf 1008918473160097832) (lf 909359) (lf 909359)) (node (lf 103367511432038939215151174) (lf 9150639028225121796196) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2105595) (lf 6125012668180596998164) (lf 2105595) (lf 2105595))) (node (node (lf 1187857) (lf 123156845821996) (lf 1187857) (lf 1187857)) (node (lf 4094124077) (lf 8412724198492798189612) (lf 4094124077) (lf 4094124077)) (node (lf 14832804045) (lf 1130496975293464602) (lf 14832804045) (lf 14832804045)) (node (lf 3195173) (lf 792718201510559770) (lf 3195173) (lf 3195173))) (node (node (lf 85772310036618) (lf 16643981402) (lf 85772310036618) (lf 85772310036618)) (node (lf 56629748359235) (lf 109957203165242) (lf 56629748359235) (lf 56629748359235)) (node (lf 1892455) (lf 630578719320277000) (lf 1892455) (lf 1892455)) (node (lf 3490139) (lf 1071975465952673828) (lf 3490139) (lf 3490139))) (node (node (lf 30239321546787) (lf 7896125283639350624284) (lf 30239321546787) (lf 30239321546787)) (node (lf 1695823) (lf 9150503904843137646664) (lf 1695823) (lf 1695823)) (node (lf 61030076833839) (lf 828759097586614280) (lf 61030076833839) (lf 61030076833839)) (lf 475147))) (node (node (node (lf 109960827576454) (lf 116557561413716) (lf 109960827576454) (lf 109960827576454)) (node (lf 12953460911) (lf 1117021358502264872) (lf 12953460911) (lf 12953460911)) (node (lf 53332287348809) (lf 137997836386312) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248821441) (lf 7453250299084138692628) (lf 17248821441) (lf 17248821441))) (node (node (lf 1812111379) (lf 13690830906) (lf 1812111379) (lf 1812111379)) (node (lf 4362575921) (lf 1116992771199549494) (lf 4362575921) (lf 4362575921)) (node (lf 123160269340878) (lf 138004682096672) (lf 123160269340878) (lf 123160269340878)) (node (lf 3326251) (lf 765703198936973344) (lf 3326251) (lf 3326251))) (node (node (lf 86321998758028) (lf 85767947091996) (lf 86321998758028) (lf 86321998758028)) (node (lf 4899512329) (lf 1053958868151468090) (lf 4899512329) (lf 4899512329)) (node (lf 135805726941351) (lf 5682272789415183171592) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424615) (lf 882796791127900198) (lf 3424615) (lf 3424615))) (node (node (lf 26940786647049) (lf 1035913683048022044) (lf 26940786647049) (lf 26940786647049)) (node (lf 6510207049) (lf 8634031101774372962380) (lf 6510207049) (lf 6510207049)) (node (lf 140753462198448) (lf 972852292208869384) (lf 140753462198448) (lf 140753462198448)) (lf 15435874315)))) (node (node (node (node (lf 1204359) (lf 123154362794024) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 1053936877918584872) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 8265105231896812109908) (lf 1744981) (lf 1744981)) (node (lf 991351) (lf 693631313126834188) (lf 991351) (lf 991351))) (node (node (lf 112711552868493) (lf 117658213859356) (lf 112711552868493) (lf 112711552868493)) (node (lf 30239992635415) (lf 7822284272944942678060) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117012018962530504) (lf 137998105100300) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3326221) (lf 909809593067274262) (lf 3326221) (lf 3326221))) (node (node (lf 10537312389) (lf 117661166649416) (lf 10537312389) (lf 10537312389)) (node (lf 1017928978064244931) (lf 9150503894947532996662) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 140752589668568) (lf 138000118366250) (lf 140752589668568) (lf 140752589668568)) (node (lf 3162439) (lf 122052099489824) (lf 3162439) (lf 3162439))) (node (node (lf 35736342749213) (lf 7822239228152575868956) (lf 35736342749213) (lf 35736342749213)) (node (lf 129206509478091) (lf 8486403099391829803072) (lf 129206509478091) (lf 129206509478091)) (node (lf 13355938164705535279146) (lf 765686706262507528) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3506553) (lf 972874282441424944) (lf 3506553) (lf 3506553)))) (node (node (node (lf 2483134469) (lf 918834388870463542) (lf 2483134469) (lf 2483134469)) (node (lf 129753983303820) (lf 128649974464552) (lf 129753983303820) (lf 129753983303820)) (node (lf 990910679573217476) (lf 9150593984532266614870) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 206716307161204) (lf 7969759128750899150860) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1433745) (lf 15033172008) (lf 1433745) (lf 1433745)) (node (lf 16711622839) (lf 8633995055385167888428) (lf 16711622839) (lf 16711622839)) (node (lf 6241869909) (lf 137998775877654) (lf 6241869909) (lf 6241869909)) (node (lf 3195163) (lf 972862187813208090) (lf 3195163) (lf 3195163))) (node (node (lf 1269787) (lf 126458065109076) (lf 1269787) (lf 1269787)) (node (lf 125908377215173) (lf 900825483422728250) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 138004682096710) (lf 1876069) (lf 1876069)) (node (lf 3424597) (lf 909823886718533668) (lf 3424597) (lf 3424597))) (node (node (lf 11476983971) (lf 7379562406379015110684) (lf 11476983971) (lf 11476983971)) (node (lf 121509793849541) (lf 963875879414054976) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906726117) (lf 6494001586253917896712) (lf 15906726117) (lf 15906726117)) (node (lf 85771235328007) (lf 999917870841004102) (lf 85771235328007) (lf 85771235328007)))) (node (node (node (lf 1122439) (lf 1026930675263766600) (lf 1122439) (lf 1122439)) (node (lf 11745452199) (lf 1117004865827602472) (lf 11745452199) (lf 11745452199)) (node (lf 135804653084887) (lf 137999850315814) (lf 135804653084887) (lf 135804653084887)) (node (lf 2105565) (lf 81366276636692) (lf 2105565) (lf 2105565))) (node (node (lf 139277) (lf 136350985551916) (lf 139277) (lf 139277)) (node (lf 4094009373) (lf 8634103141776224976940) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 137999044624410) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 909811792090808346) (lf 3162407) (lf 3162407))) (node (node (lf 18143888236557) (lf 136354475212896) (lf 18143888236557) (lf 18143888236557)) (node (lf 98530627489893313900199942) (lf 1117002666804314170) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 65428391780391) (lf 5682263782215928414216) (lf 65428391780391) (lf 65428391780391)) (node (lf 3375457) (lf 7453250308979743342630) (lf 3375457) (lf 3375457))) (node (node (lf 88859811084653856798556166) (lf 8633995046589074866204) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 909391) (lf 9150539933640156676168) (lf 909391) (lf 909391)) (node (lf 13503516619794991923246) (lf 7969786148149640167432) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 13422878792))) (node (node (node (lf 221195) (lf 1026938369496236039) (lf 221195) (lf 221195)) (node (lf 864788446912544912) (lf 7822239236948668891180) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769429) (lf 138001058430984) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227907) (lf 101165002440724) (lf 3227907) (lf 3227907))) (node (node (lf 3422773267) (lf 15033172026) (lf 3422773267) (lf 3422773267)) (node (lf 141300197695665) (lf 864791190053584950) (lf 141300197695665) (lf 141300197695665)) (node (lf 1008928926440472734) (lf 16844898340) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3211569) (lf 91264163037216) (lf 3211569) (lf 3211569))) (node (node (lf 120956816359564) (lf 1053928081825529884) (lf 120956816359564) (lf 120956816359564)) (node (lf 119310502109321) (lf 125351037190202) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892553) (lf 6272568599774962565128) (lf 1892553) (lf 1892553)) (node (lf 3441003) (lf 1071947978161831974) (lf 3441003) (lf 3441003))) (node (node (lf 1400875) (lf 8486511165991677591580) (lf 1400875) (lf 1400875)) (node (lf 12396644405983100600336) (lf 9150548943038434689100) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 13651122103079349665842) (lf 8781559980984648679432) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 16643981323))))) (node (node (node (node (node (lf 286731) (lf 85771235835932) (lf 286731) (lf 286731)) (node (lf 90068884532267570048622602) (lf 9150638988642703196188) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1728595) (lf 1117004865827717196) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 6124985642184786214924) (lf 2056419) (lf 2056419))) (node (node (lf 1400971) (lf 136348770959450) (lf 1400971) (lf 1400971)) (node (lf 1466515) (lf 864785690750566444) (lf 1466515) (lf 1466515)) (node (lf 123709622509781) (lf 1130522262853320712) (lf 123709622509781) (lf 123709622509781)) (node (lf 3178761) (lf 7969903248337021779988) (lf 3178761) (lf 3178761))) (node (node (lf 14161191059) (lf 109964048269376) (lf 14161191059) (lf 14161191059)) (node (lf 1597507) (lf 9150449851752004452406) (lf 1597507) (lf 1597507)) (node (lf 6510338081) (lf 1130500274633703462) (lf 6510338081) (lf 6510338081)) (node (lf 3506491) (lf 882802288551657504) (lf 3506491) (lf 3506491))) (node (node (lf 6375612447) (lf 7527046286976412385308) (lf 6375612447) (lf 6375612447)) (node (lf 58829174317131) (lf 1035951066443415610) (lf 58829174317131) (lf 58829174317131)) (node (lf 2040009) (lf 7453160220494521352200) (lf 2040009) (lf 2040009)) (node (lf 3342703) (lf 7453277332776530870314) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1597579) (lf 864785695783780396) (lf 1597579) (lf 1597579)) (node (lf 59926403964941) (lf 100061598367784) (lf 59926403964941) (lf 59926403964941)) (node (lf 102762974708232082422267924) (lf 1117009263874228308) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974935) (lf 765688905285763084) (lf 974935) (lf 974935))) (node (node (lf 7526974222789667537028) (lf 128653330300956) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101717107957927) (lf 8633941012189639344172) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398212635) (lf 1130488178797658132) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293455) (lf 7453277321781414592534) (lf 3293455) (lf 3293455))) (node (node (lf 1237015) (lf 116561923440716) (lf 1237015) (lf 1237015)) (node (lf 55531042086981) (lf 9150548930943806783542) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 909823889604427824) (lf 7181492323) (lf 7181492323)) (node (lf 3342663) (lf 765703198936973348) (lf 3342663) (lf 3342663))) (node (node (lf 10625756950164884652048) (lf 8633895967397272535068) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1053954476615417994) (lf 8265060184905422045248) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9224444023324234498218) (lf 909801896485847048) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3391869) (lf 972885284000301124) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9463472261) (lf 105557411708939) (lf 9463472261) (lf 9463472261)) (node (lf 401455) (lf 1116998268757737512) (lf 401455) (lf 401455)) (node (lf 1761367) (lf 1053965465221333082) (lf 1761367) (lf 1761367)) (node (lf 16711884985) (lf 972854491232124940) (lf 16711884985) (lf 16711884985))) (node (node (lf 1302663) (lf 11543199788) (lf 1302663) (lf 1302663)) (node (lf 4094124059) (lf 8486457131592242069548) (lf 4094124059) (lf 4094124059)) (node (lf 6510321693) (lf 137998776188950) (lf 6510321693) (lf 6510321693)) (node (lf 3522845) (lf 1071941381091786778) (lf 3522845) (lf 3522845))) (node (node (lf 50031738707987) (lf 125358687682646) (lf 50031738707987) (lf 50031738707987)) (node (lf 125908377182341) (lf 1008911876090232890) (lf 125908377182341) (lf 125908377182341)) (node (lf 13134604253569890156580) (lf 5534653800828964536328) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3178841) (lf 1071964470836232228) (lf 3178841) (lf 3178841))) (node (node (lf 1017911383730471075) (lf 8633941003393546321948) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 130305886822541) (lf 8412724209487914467392) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941677) (lf 7969741112153366380552) (lf 1941677) (lf 1941677)) (lf 1105960))) (node (node (node (lf 9740205138888510980100) (lf 112159514902604) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055115281) (lf 1117009263874179112) (lf 26941055115281) (lf 26941055115281)) (node (lf 1108004270019068054) (lf 1130480481410842632) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 909407) (lf 972858889278324756) (lf 909407) (lf 909407))) (node (node (lf 270353) (lf 12214550582) (lf 270353) (lf 270353)) (node (lf 532527) (lf 918834384642457654) (lf 532527) (lf 532527)) (node (lf 6510338127) (lf 16844619808) (lf 6510338127) (lf 6510338127)) (node (lf 3326247) (lf 93461307228192) (lf 3326247) (lf 3326247))) (node (node (lf 51129505521677) (lf 136355146301546) (lf 51129505521677) (lf 51129505521677)) (node (lf 4899528773) (lf 1053954470104891450) (lf 4899528773) (lf 4899528773)) (node (lf 13208400238163494748198) (lf 828743704423596040) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3539297) (lf 7969786164642314584102) (lf 3539297) (lf 3539297))) (node (node (lf 819750800901554310) (lf 8486457122796149047324) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731143) (lf 9150593976835685220424) (lf 7449731143) (lf 7449731143)) (node (lf 1076488969238724782) (lf 999900281473581064) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 14228217940)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053928084040663068) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633859947400709554314) (lf 900814488306286632) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6107619411) (lf 9150593979034708475980) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 7969660049559096819724) (lf 1859763) (lf 1859763))) (node (node (lf 42334217674757) (lf 10469310492) (lf 42334217674757) (lf 42334217674757)) (node (lf 1507506) (lf 94564040261676) (lf 1507506) (lf 1507506)) (node (lf 136904298930391) (lf 1130485979237498892) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293449) (lf 6272586621870053474326) (lf 3293449) (lf 3293449))) (node (node (lf 14161240211) (lf 12885639232) (lf 14161240211) (lf 14161240211)) (node (lf 5570617411) (lf 8633977046484216512566) (lf 5570617411) (lf 5570617411)) (node (lf 12986944728738600517664) (lf 137999849930790) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3350935) (lf 12348604448) (lf 3350935) (lf 3350935))) (node (node (lf 253975) (lf 8412490002516081475612) (lf 253975) (lf 253975)) (node (lf 58829979639883) (lf 1053967664244621370) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030211084331) (lf 6272586614173472079880) (lf 61030211084331) (lf 61030211084331)) (node (lf 3506547) (lf 909820588183830570) (lf 3506547) (lf 3506547)))) (node (node (node (lf 7158066364012550996100) (lf 1008900883591462956) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 105557411708968) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311307530389) (lf 8486529211176512684116) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130743) (lf 765688905285795852) (lf 16712130743) (lf 16712130743))) (node (node (lf 253969) (lf 475176) (lf 253969) (lf 253969)) (node (lf 828762948696850582) (lf 8633977040986658373676) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 50033349713947) (lf 1130496974890811412) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162391) (lf 1071939182068809750) (lf 3162391) (lf 3162391))) (node (node (lf 84023517546408279781031942) (lf 125358016593996) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 117111478853827) (lf 1116992771199811638) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789603) (lf 138001863196740) (lf 15369789603) (lf 15369789603)) (node (lf 3342667) (lf 972868784883023908) (lf 3342667) (lf 3342667))) (node (node (lf 2617548835) (lf 954848888547131420) (lf 2617548835) (lf 2617548835)) (node (lf 6241755211) (lf 7896161332227578953792) (lf 6241755211) (lf 6241755211)) (node (lf 7315742821) (lf 792708304429416456) (lf 7315742821) (lf 7315742821)) (node (lf 3506557) (lf 972888582535184458) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13221601413) (lf 126452897726522) (lf 13221601413) (lf 13221601413)) (node (lf 7449468971) (lf 1117002666804314152) (lf 7449468971) (lf 7449468971)) (node (lf 47834326425623) (lf 9150621011627589025888) (lf 47834326425623) (lf 47834326425623)) (node (lf 892989) (lf 5682272796012252938260) (lf 892989) (lf 892989))) (node (node (lf 1695903) (lf 116559775957036) (lf 1695903) (lf 1695903)) (node (lf 3959775259) (lf 1008900880974168108) (lf 3959775259) (lf 3959775259)) (node (lf 15101305045) (lf 137999044313114) (lf 15101305045) (lf 15101305045)) (node (lf 3277089) (lf 7453232287984164061210) (lf 3277089) (lf 3277089))) (node (node (lf 85232590957989897410068490) (lf 15033172058) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8412670170696942895236) (lf 1116998268757737530) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789637) (lf 6124949611188743929864) (lf 15369789637) (lf 15369789637)) (node (lf 3391835) (lf 130849266253860) (lf 3391835) (lf 3391835))) (node (node (lf 88255274378863047984037892) (lf 8265042150715703230492) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1062970472097464460) (lf 9150620994035402981440) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1957999) (lf 765686708141637640) (lf 1957999) (lf 1957999)) (lf 12214951990))) (node (node (node (lf 900799099506311300) (lf 1053954472319729740) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11215908654132681342992) (lf 136347495645224) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287348821) (lf 1130488177992351752) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249018049) (lf 747678906701889556) (lf 17249018049) (lf 17249018049))) (node (node (lf 11879456905) (lf 136351656640566) (lf 11879456905) (lf 11879456905)) (node (lf 483375) (lf 1026920777309962294) (lf 483375) (lf 483375)) (node (lf 105784551419033653416149022) (lf 16844898336) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244331) (lf 111055640756256) (lf 3244331) (lf 3244331))) (node (node (lf 121506572230805) (lf 900805692213231644) (lf 121506572230805) (lf 121506572230805)) (node (lf 4899528713) (lf 1008922871206674490) (lf 4899528713) (lf 4899528713)) (node (lf 16040911015) (lf 7969660047360073564168) (lf 16040911015) (lf 16040911015)) (node (lf 3457381) (lf 972878685722574886) (lf 3457381) (lf 3457381))) (node (node (lf 26940786663461) (lf 8265105201110486532124) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040845519) (lf 8265096220299510841420) (lf 16040845519) (lf 16040845519)) (node (lf 17248936113) (lf 8191237149027105013768) (lf 17248936113) (lf 17248936113)) (lf 15033524320)))) (node (node (node (node (lf 1335429) (lf 112159246352424) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 94564040146984) (lf 1417261) (lf 1417261)) (node (lf 14430134467) (lf 9150621000632472748108) (lf 14430134467) (lf 14430134467)) (node (lf 958565) (lf 6125012663782550487052) (lf 958565) (lf 958565))) (node (node (lf 81000834017446539126980612) (lf 105563585773596) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1499191) (lf 1116987273641410604) (lf 1499191) (lf 1499191)) (node (lf 136904298930377) (lf 1130494775330652172) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244301) (lf 909809593067241494) (lf 3244301) (lf 3244301))) (node (node (lf 10182981046450943836164) (lf 136352327729216) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 15235326147) (lf 8412634131997808754742) (lf 15235326147) (lf 15235326147)) (node (lf 123709958095064) (lf 1130534359494672422) (lf 123709958095064) (lf 123709958095064)) (node (lf 3195205) (lf 972885277557686304) (lf 3195205) (lf 3195205))) (node (node (lf 14966579355) (lf 819740897981153308) (lf 14966579355) (lf 14966579355)) (node (lf 99740291233317385855918090) (lf 7822320312737077985344) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 58830516477995) (lf 8781343808202534502408) (lf 58830516477995) (lf 58830516477995)) (node (lf 3424633) (lf 8781623050071129653290) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483101701) (lf 100059450884107) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577741) (lf 6040272936) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510599237781) (lf 1026938369496268886) (lf 121510599237781) (lf 121510599237781)) (node (lf 1117028512710705334) (lf 828753600296828940) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1187979) (lf 14227767336) (lf 1187979) (lf 1187979)) (node (lf 1107986675685179542) (lf 8265060173910305767468) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12765561280206010400794) (lf 1130525562193559572) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3293463) (lf 765696601867157530) (lf 3293463) (lf 3293463))) (node (node (lf 963857191810515078) (lf 14227816532) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 117111747322053) (lf 8634103147273783115830) (lf 117111747322053) (lf 117111747322053)) (node (lf 15772442819) (lf 138002265882694) (lf 15772442819) (lf 15772442819)) (node (lf 3342673) (lf 1071950177184858148) (lf 3342673) (lf 3342673))) (node (node (lf 6644097059) (lf 1035913683047759900) (lf 6644097059) (lf 6644097059)) (node (lf 7315497029) (lf 8486457142587358347328) (lf 7315497029) (lf 7315497029)) (node (lf 7315693613) (lf 972852292208590856) (lf 7315693613) (lf 7315693613)) (node (lf 3408255) (lf 1071964470836248644) (lf 3408255) (lf 3408255)))) (node (node (node (lf 188423) (lf 136348770959418) (lf 188423) (lf 188423)) (node (lf 11879702699) (lf 1026932871938015272) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215151126) (lf 137997837049864) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056429) (lf 6272586620770541846548) (lf 2056429) (lf 2056429))) (node (node (lf 1140957193) (lf 125355869110316) (lf 1140957193) (lf 1140957193)) (node (lf 4094124061) (lf 8634085127377715462188) (lf 4094124061) (lf 4094124061)) (node (lf 14832803997) (lf 1130500273828397082) (lf 14832803997) (lf 14832803997)) (node (lf 3227941) (lf 7453277323980437848090) (lf 3227941) (lf 3227941))) (node (node (lf 86871821664394) (lf 125359358771296) (lf 86871821664394) (lf 86871821664394)) (node (lf 56630151028807) (lf 1008916274136809530) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029808365607) (lf 7453115184498247565320) (lf 61029808365607) (lf 61029808365607)) (node (lf 3277151) (lf 1071978764487606308) (lf 3277151) (lf 3277151))) (node (node (lf 56628003282983) (lf 918820091930968092) (lf 56628003282983) (lf 56628003282983)) (node (lf 647243) (lf 7896161336625625464904) (lf 647243) (lf 647243)) (node (lf 7449960527) (lf 7231916385199915925512) (lf 7449960527) (lf 7449960527)) (lf 1138746))) (node (node (node (lf 109960827576452) (lf 1008922874092453972) (lf 109960827576452) (lf 109960827576452)) (node (lf 12953460909) (lf 819749694074175532) (lf 12953460909) (lf 12953460909)) (node (lf 66526963769431) (lf 1130494775062216712) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162371) (lf 792714902975676436) (lf 3162371) (lf 3162371))) (node (node (lf 1812127763) (lf 14227767354) (lf 1812127763) (lf 1812127763)) (node (lf 4362575905) (lf 7379562420672666271798) (lf 4362575905) (lf 4362575905)) (node (lf 1008928926440472734) (lf 137999849668644) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391789) (lf 792724797103849504) (lf 3391789) (lf 3391789))) (node (node (lf 120956816408724) (lf 1008892084880736284) (lf 120956816408724) (lf 120956816408724)) (node (lf 5973286921) (lf 1117009263874179130) (lf 5973286921) (lf 5973286921)) (node (lf 1108016365720846502) (lf 675614713043927048) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457383) (lf 909818389160575014) (lf 3457383) (lf 3457383))) (node (node (lf 1333091880732508196) (lf 1053928081825939484) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6510190665) (lf 9150539935839179931724) (lf 6510190665) (lf 6510190665)) (node (lf 974947) (lf 999873890375745544) (lf 974947) (lf 974947)) (lf 15704580202)))) (node (node (node (node (lf 1335431) (lf 125353654517800) (lf 1335431) (lf 1335431)) (node (lf 59926672416811) (lf 1116987273641295912) (lf 59926672416811) (lf 59926672416811)) (node (lf 51133264076869) (lf 9150548947436481200212) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147495) (lf 7453178237092054122508) (lf 8121147495) (lf 8121147495))) (node (node (lf 112710479093893) (lf 10469720092) (lf 112710479093893) (lf 112710479093893)) (node (lf 3691307031) (lf 864785692495446060) (lf 3691307031) (lf 3691307031)) (node (lf 1117015867454570696) (lf 1130514566540247052) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3162383) (lf 6272640665065582018582) (lf 3162383) (lf 3162383))) (node (node (lf 117108525670533) (lf 123158724870216) (lf 117108525670533) (lf 117108525670533)) (node (lf 1613893) (lf 8412670160794827784246) (lf 1613893) (lf 1613893)) (node (lf 140752589652184) (lf 1130514568553513002) (lf 140752589652184) (lf 140752589652184)) (node (lf 3211591) (lf 130849266253856) (lf 3211591) (lf 3211591))) (node (node (lf 53328528793629) (lf 819740900128636956) (lf 53328528793629) (lf 53328528793629)) (node (lf 129206375243971) (lf 8633977051981774651456) (lf 129206375243971) (lf 129206375243971)) (node (lf 13355929156955920744490) (lf 792708304429383688) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3539321) (lf 8191264192615101841456) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630618117) (lf 1026920777309929483) (lf 4630618117) (lf 4630618117)) (node (lf 129754184654988) (lf 136347495383080) (lf 129754184654988) (lf 129754184654988)) (node (lf 990910679573217428) (lf 9150611998930776129622) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1693419988264583256) (lf 7453277316283856453644) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695889) (lf 15301640232) (lf 1695889) (lf 1695889)) (node (lf 136902151184567) (lf 9150503889449974857772) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241869901) (lf 137998775910422) (lf 6241869901) (lf 6241869901)) (node (lf 3244315) (lf 1071941381091754010) (lf 3244315) (lf 3244315))) (node (node (lf 50029859676187) (lf 128657088397396) (lf 50029859676187) (lf 50029859676187)) (node (lf 117111478853765) (lf 918839882200645690) (lf 117111478853765) (lf 117111478853765)) (node (lf 59930162520133) (lf 1130525565817438282) (lf 59930162520133) (lf 59930162520133)) (node (lf 3473749) (lf 972874282441244708) (lf 3473749) (lf 3473749))) (node (node (lf 12013854883) (lf 7527136358968959959068) (lf 12013854883) (lf 12013854883)) (node (lf 130305886871749) (lf 1008911876090445888) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726093) (lf 828753600028393480) (lf 15906726093) (lf 15906726093)) (node (lf 100064618266635) (lf 1071975465952673862) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 1237127) (lf 1053952273028038728) (lf 1237127) (lf 1237127)) (node (lf 16040452267) (lf 116554273030184) (lf 16040452267) (lf 16040452267)) (node (lf 122610110881943) (lf 138000118751274) (lf 122610110881943) (lf 122610110881943)) (node (lf 1941725) (lf 747678904554356756) (lf 1941725) (lf 1941725))) (node (node (lf 2214731785) (lf 12214288438) (lf 2214731785) (lf 2214731785)) (node (lf 4362559543) (lf 9150611975841031946284) (lf 4362559543) (lf 4362559543)) (node (lf 53332690034775) (lf 1130514567479771162) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211559) (lf 1071941381092065306) (lf 3211559) (lf 3211559))) (node (node (lf 33537319477275) (lf 126459138850916) (lf 33537319477275) (lf 33537319477275)) (node (lf 98531217785703672605851654) (lf 112156226453562) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808136231) (lf 666607513789169672) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408225) (lf 8781415882289246978086) (lf 3408225) (lf 3408225))) (node (node (lf 88859811120682653817520134) (lf 9150503880653881835548) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302214727) (lf 8265105225299742343240) (lf 5302214727) (lf 5302214727)) (node (lf 16040943847) (lf 8781442887394336833544) (lf 16040943847) (lf 16040943847)) (lf 13422911560))) (node (node (node (lf 352267) (lf 1117010364392734806) (lf 352267) (lf 352267)) (node (lf 1466419) (lf 819749696221659180) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 1130511267736879112) (lf 66526426865737) (lf 66526426865737)) (node (lf 3252619) (lf 882786895523250196) (lf 3252619) (lf 3252619))) (node (node (lf 5570256915) (lf 15301640250) (lf 5570256915) (lf 5570256915)) (node (lf 140750441873584) (lf 8265006136212335362102) (lf 140750441873584) (lf 140750441873584)) (node (lf 122609909481630) (lf 138002265882660) (lf 122609909481630) (lf 122609909481630)) (node (lf 3244337) (lf 909818389160312864) (lf 3244337) (lf 3244337))) (node (node (lf 1302559) (lf 1116978477548240924) (lf 1302559) (lf 1302559)) (node (lf 13490495625) (lf 126450683035706) (lf 13490495625) (lf 13490495625)) (node (lf 16711999689) (lf 6493929528659879837704) (lf 16711999689) (lf 16711999689)) (node (lf 3457387) (lf 8191264187117543702566) (lf 3457387) (lf 3457387))) (node (node (lf 58827026571307) (lf 8634085118581622439964) (lf 58827026571307) (lf 58827026571307)) (node (lf 1513252360850833424) (lf 1008918473160212556) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 2056439) (lf 8191327221019652587528) (lf 2056439) (lf 2056439)) (lf 16644137080))))))
set_option maxRecDepth 524288 in
private def p30235 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32fe0f88cbea29701fc03d8cc32276323a8a4c3e5198d451e0ac8154a28b0a7c662506b82fe02ec0668657047a339c835827ca28703dc0c4807f059e0a7c0a4912521061afa82fc00f016a417c33d51418eb21bca89fd13f19c911a62838468a27f0b3c69147198f221c6289ec5ed1a0d1c9e3878726a273090489d8d05049e44e289dc0830c9608d410850c3a18644e62f68d16a15f42bc05a51378f4644d635080b488d30f6c05a840308d21a7a873d0e7022944ce06f8ce8a26303d40798cd3207a3302897c087221944b6076827ca257432c0d25129859e0522655c0351955449e8648696a24b03dc0945123859e080a890c4bb081e137c25950f78c2a43da0a9c0850cb2096413e80bb01da054c816810302f9447e16c826505f5447632b864b047e08f488ac25704294436325910ca21f43fc88782bb2229446e02a80df030606940949119a1061b3288bc7830de1445666c903d21fe182c2ff82b2a1e701748794cd9a21e43fc30585ff19b20aec1594cd9a21e43fc30585ff19b20aec1584cd9a1fe0aa466c469d8e6e1c3c34e51138126444637987590d35443e325910e8d071a0c39b510f92060b8448a510d837a097410a510b8cce3332884c25903cd441e31e91058ca61e543d487a68dd31e243745037816a40dc0335103802a011c880c17d02a943fe87c864b05da23b287ec0bb018e421a342c6850e8143ee807850ea1f3192c48150f78c3a18f23a7c7a90e9d1e5e3cc8796a1eb1a9c05a463f8c2a187431f840b097a1e54212873b8f521cea879c0ef210d43c63258a9505c22a9a877cce521db199c67150eb810a192c109821100520334816503d832a40f2874c085020605b40aa50e78d561e8c34450e599aa165466f50e38cae17d227cc4f918dd4386186800ea1bf0f9468750dd81d642aa653c0bb018240ca646d0dd194e32340ad8c90994f05940ae8ca6a1bb32a466781611925423e325908f0bcd41ee83d90db80b21a9437180b50bb2078a86cc2632119435e10290d5816a417c37646eb8f421baa869c1b30abe078a868c7910dc1433e0948cc2a19b07bc0f98c74a1971b34864c7910d1542f602c81f32179431e2ca8d12a18b03ac03650c387ce343a860c057016a41fc09750bf888e114427f8d148e0b1ed438250bd806a019285dcd130abe34da85cc7a30d2940e681c826ca16f334c2af8cdc9fb717f43298fdb0f1541362a285fd209a1da285ac7a30dd942ce02c909aa16306040ae80b5012a42be34f87a10d2542b602780a8a157020c02380a4a153017c03790a78cb2011c024817a8cf300cc340806903ba1a1c00686790e3a0d7a852c3e307ce34da83bc7270d0702d434186a88d031b7437286790d021a1c3929076a1471a8c05a467f816a1a7c35186790cfe1a1c3909077a0ee01a2850c7910e41427e02c805b1a1d42760d68214a13706cc0ee5099861a11441b150978052085284ac6b30251424e07b907ca12301940008128a11f0f5483c508d8cae19542fa508b812609ac34a90898f461bf2843c04900d9421683f80b4a0fb41f405a50838f221aca840c06100d941fe35987910d4541f6352907ba00a04a283cc0b50d4e09bc381c6810e0541de002835ea0eb01f403f8cd4a0e71e84357507180ae00dc06f806520df02d481bd0370d0d41b63c186c0a0d70bcc0d2506988c604da828d0510db9419e0c48128a0cb1e8436e4fe987560f0469e8d3500b60f64184836720c2350c1f584fb09fe14042238fe8a0c71e8438e506187b2016c0c680b50d3e1a8c33c867f0e621c841fe84df06b9417e3d186a0a097412c353505d810a054a81ad03502ba020c651505b817609f282cc1010269415e35a87830dc54156094806520a71abc828c7a10d0d413e08a86cb0f461aaa826c7b50f153ffe0448ffea097076c824c6810dc9411e023806ca08b1ea43bd50438dca02d434086a6a0830df4817503d810a40f281fc1b303b540f60848156a07709ac81cc0b50df640de3d0869ea06b05640ad815d1972328c819c04d014940c61f28d3ca05f0174039502d810a055a815c3372053135421e502789161922812c1bf0382184a04dc4d901351a16342879c8c5318a41ac8454a0470a0c148501f8c5e407a810c62f0cd6407e15e8648a03b104426b8121087d1d562e286608e7b1e6439e47078eaa1d94383474d8f6a1d3280dc74d0f6a1e4a39cc4550e721d0e3da8742a03309ec13a80d2a02f17a43305015805200ac29d409b813605e2809c25d041d4046194800f0e2a1e8433b500f8f2e1e643b0500d802a00ac1a5500b80ba03bc03650098dba1e8437d50078e4640163c186b4a0070314065802e8edb194c3b687990f554006044864b19123ffe1f583a89ffb191c2504ffb820e106a7fcc4d1079d3fde1eb84009feb01740364ff3820204927f8c4d107a53fbe2e686609fdb01747f5c37f00e13fa61ae8fe787fa3f9638e84698f421cc2232c4690c0611927f1c6550cb2147a27ccc85095a322227ac4f9019e13d27f0c6091fbf13643304fdd8962194c3a68fdb8f6a1e927ecc25f04213f5e0de820c8b3b16c41c6859c9fab185431e85451fa71e543b5c7a90ed51be632986f90f121eb27e8c5cd1f9f13443304fcd897e0e3425b4fcb897612ca3d9c7b50f653f262098415005d3f1e25d84df081e12c231dc6150c75) (ReplayFast.packedGroup 6 0xbe48618d0683bf07fc1718cd101be07fc0bf80cf019a015432581f1035e415484882530eb2339437281de85c705fc34a82e301be015489286af0f421a1c2e98c9b19f600cc0f880648d2b037c0f9824520a9174e02a817f224a1ad43c186e30d5e1e84343869305c6037c06780cd0c96174c34a905500ca094c00180371a06077e0ef8b798aaa179a34ac0df0176033402a81f104fa085c5bc869504a6457a5bcc07d019a030432581ad0006085464c887b82ba024a34ac07d02fe1b8c06780cd0c96078c2aa85e721b6340a2e9c05502fe449435a87830de201f405d80cd0366092c13e83e9842e448a171c0df02fe02ec066805505c601f489286af0d6a1e843c186870d4a1b8c37883e903e607c467d913b04fa085c67c81b3049617b410280b503c6174c68143e981be05fc06780cd00aa192c82a8065048a092c1298003006e33ec0ef913b0aaa179c69142e381be07fc0bf80cd05c64154122824b19ae44ec66a42e383fe07c466841ff82fe033c06680c10c1617fc325903d032e415c88582e303fe0ae48998d1519d245c484c8d0521d6085410b8029005a05541d481591a2602041f482f922ca341c8b1913b0f06325c34c809287d345c489981a522361b3c8988783195a1a648748093192d07fe8858197207a44bc65b82ef07d207fa177c6590bfe1954304807f19d63474228846b0a36141c43d41ff996e44bc171910b032e40f40bf805503fe33ac06f82ef016a1a8c34a879100024252177d12f19d619642ff86550c12146c2358d1d0a0e11441778b788d2b442c8978ceb01be32dc171817f0176033406080550d3e1a8c3d087910d261b243598129228e03c417982f902aa34640ac827d1952085c04941ff81c60b8c885817f00aa07fc000869483ff038c171910b02fe030402a81ff02aa03c434ac1290d6a1e0c352916c83ff07fc8b481ff049a056465b82e3221605fc02a80b50d3e1a8c65487a10f221a5436486b3043a04b48358cec83ff056465b817f00aa07fc071916d19530b8c885817f00aa1a7c35187a10f221b243598129025a03cc654906b89ca069a654cc9321d232a20ffc159225e04f4887817f00aa022c06b869503fe088c05a869f0f421b24835469581ae05fc02a80930d2a1e8c350916d849a02d265bd12f05c6442c0cb817f01760334060805519e6348406f807f049a45b405a869f0d461e843c886930d921acc8a3812905e60be4078800101e634ac0aa8cb704fa05648748217012632828b6c19707b234ea171c2e3032e0a5c82b8d15225e348409e910f019e033406380c10c96079c016914b0752350c8b5c5951a7d0b8e82b817f019e033406080550c9645ac8998ce921be45c484c8d0521d6085410b8029005a05541d48cf702b2344c04082e30f461a540498c972276341c17c824703ea40ea171c6a10d9602d417181a4a133415c86f910b226604f4887817f019e033402a864b00fe093405a86a30f221c848b68d130b2a345c2f385552132343a8b8c033006a325c8748caca2db415c86f910b019e030402a864b0752343c183831308a20d741b58d0ca2d745ac1f4c3e9229640c28b5d16b0e421e44351912f02fe01548b88ceb01be45b4040914b016a45ce12a8d22a2e345ac39087910d4605fc02a807f049a038c05a516f85f209c28b5d16b22db44bc14b817f019e033406380c100aa192c0f38029005a05541d4815919e2347c06f807f049a02d434f87a10d920b940d2516ba25e0a5c885813d221e0334063805522d616540f68555213234728b5c29722160334063805503da155484c914b1a7945861b5835ea2ab15540f4514d8a0e100a885d03d032e332c82b8cc12216452e06780cd0c9645262b785e6a0af065c81e817f019a01548a69057197a332c06f8251229245548a580b50d461e443708cbf213b0334060864b207e076c84e8cc2a2ab40f482b8251197a037c8a6860b0bfe074c15c80550caa0c0c66281f305f220ec8aa5057a0ae45848b4c0df01d233b28b0d05722c207cc0f88cfaa2c345340bf825120a9456606680c10c9640fc0ed909d19d5415602a90910eb21b940ed80090006415282bd14d032e05fc06680c100aa192c8b0825120ae456484887590dca40fc0ed909d1a41424602a868f0d6e424282bd16104a245340bf80cd00aa037c06b8c9321d244ec6548ceb01e640fc82b8128a2b34584128914d02fe033c06680550c9645643c186a50dc6076c0f080070aaa02d42f3916787d240c28acd14d22ce458c8ac5167a2c2453481e860b0bfe074c15c8a26a2cb0b8457551638d9e1ad40bf80c100aa04a409680f109be05540ac81a6a2c307c40cb8d010cce457e2f68d02a2bb199c691515b8f061c328acc66722af17b467a514782fe030402a8129034a03c48a3514d853e40f402a8655197a037c128914d060645140f982f922aa0bb44235155a07a32f417c8197199645240bf80b5229f1a7c3d086fb04e1453681e914d191e00cc0cb8ccb2292094465e80df02fe0154066914b016a1a843d1867b0d3e1e8436486870d2604f488780bb018201940ea914f02aa05640d2809322a70bcc8a8c21704f9453e81e8cbd019e0304325802b01e2040c1d4800f194a33241c581650129453681e8197199645241288cbd01be05fc02a80cd229602d434f87a10d0e43a4652803500ca)) (q (ReplayFast.packedGroup 6 0x85c1b78cbe995707fc0cd912f20ea0f640bf80550d06458405a869f0f421a1c1b78cf9006e019a171c15903fe066c897907507b205fc02a868322c202d435087a30dda050c8bc917d000600dc6558cf9192a0b8c101517d83fe066c897907507b205fc02a868322c202d434f87a10d0e0dbc03350c38362430a8bdc055025545e60ae8ceb19ce06c41118202a2ef0dbc1af4cb7996e451a65fc1ff033644bc83a83d902fe01543419161016a1a943c1870d0d461e443908cbf01760334063835f22eb15548b9c1ed04fa0a5c17982f0a2a7015405a86a50f061c3435187910e421a843d186ed06d60c241af855503d207b40d682970406454c178517185e609f28b6c01703d145a60dd81b90b723f6a8b2c19b225e07fc8b1d10f21ca33921ccc595073132de0ff819b225e33540bf80550332330c8928cb705be06928b0c24d22e5457e35187910e420c1c016805506d645541af5159852e079a8abc3a91a3d453e8648734a2970b747ed4391849a0b3c005800d029e0e44104467f80aa19fa8a3c6671a41451610f8fdaa27b114486050958f224252898d0a51a7a0f7c6a0511b80aa00dc0fa806522171a2c3c886ff22dd437e34f80b4a0630be4804c2cf150d32fe8468683a296066e0ff817f019a030402a86590caa192c0cd90310d06334c6748d1521be01f406f8cbf0606341c17c9079042e0844682851b059e141c5a34cbf8bda32fa341c0cd0c9632fc0cd80c100aa1a0c67980df223617b469582f9201206b40d9910aa2371a0c65f819b03e617b4695510b842a3482341d031019e03343258cbf0bce15540ff817f0182015488d8683199e037c8859131042a00b40d683a90ba6020466f5131a0ea33540d985d2a2170f9466e4683a23640c406780cd0c9632fc2f3855502fe015403e86832216038c2e983e519dd442e06680c10c9606b40d9910a8d07037c03e911b206232fc0bf80550bda44c43419139816a0be48a75131819a192c06083e51a4a0be480481ad0366085468e511b997e173c0f9913101be0f6c341c1ff197e44cc03e85cf226240c40bf80550d06446a899c5ed19ad44c68ab8ceca23732fc2f68d250a0e42761b78402a0af0b3c5bd503184a232fc123913c997f32fc662c25504a2345a65fc0e3033607fc0bf80cd018201543258cbf1a2e339467a8d43206201f405a869f0f421b4c6628d23042a08440d682171a0607c4821c037039933160ff8ce500fa05fc02a9031016a1a843d186ed0d7a033c05d80c10c960b3c0d98203042e40d40a4814d001612b46a083a5075234f41d583131a6a0dac8304cbf81c6066c0ff86671a2a338c65f8d21059e33141f38d3a998b32fc69081b303fe338c03e817f019e030402a864b016a1a8435187a30f221bb439082090b2a34fc1d48d3b060e0c4c2af91611a6532fe0ff8ce300fa05fc06780cd018201543258215005a06b41d48d011a7e07c41f185d30abe34ea36ec2a105323f6a2e9d04303b9066e0cd8199198232fc2e946a78c0e17fc32585771725174e0cd8199198232f42e982f9198a415c36e81ff197601f412880df02fe015484e86e50eb21a9c1ee80b4a13b0944371c2e503b5174e0cd819919821b7412880cf019a015432585d303ba15542f38ccd0abe331a36ec0cd0182192c0d681b3042a330a2e9c055033606640ff8cbb198232f406f86e304a21b743d086fb0ba609c48a245d38332066c65e80df03fe32ec03e8cc104a205fc02a86e50eb21a9c05a86e10f221bbc34d85d3198606cc16782090bae415e2f68ccc8ba707fc0cc8cbb00fa32f406f80cd0182192c108913b042e174c64746e380fa09440bf80cf019a0304325909d0dca1b843ac87910d4e1c2c05a82f1059e330c10a802d07520f5c664419b8336415c37181ff199d402612280cf019a192c2f3855503ba4024138510b842a33aa875c1210885436e3d4878d0bf91b8e14f825102fe015489286b50f061b8c8ac81f119cd0fa60d983e8a187085c10150998a02100a835c2e111bd415e0cd8ce8995b0b948b242eb95fa0bb45a242e3842e329a0efc05503e200dc032419b82fe0bac0cd869505c6037c06680c100aa192c128905503e2077c1088cad224a1acc3c8870b05e20b3c67c4cad83fe192c06680c1042241d40bf805519ae33540d985ed19ca0f7405a90b70d4643440f141df83360bac32a81df0d3309dc181419b85d6049c0ff819b05c6037c0bf80cd00aa334c07b91250d32446c3598c9702b2056c3c88cad0e16329c82b8d05049a33ee16782f085d7049c0ff819b05c6037c0668055053e334c34c8c9705d605640ad8cad194e415c68282cf20d633ec478506b8cae08e282bc21700aa44ec6838cf7048e07d401b826b00ca432437f42eb8d32325c0ff8cd305c6037c0bf80cd0182015432581a5196e1b3c17582cf0f06341438082112276085c6838cf703ea09aa34cc1ff19a601f417180df02fe033406080550c9605740d28cb70d9e0b3c3c18d050d32084410b8033012533ee0bf80cd227634141678cb702b632b413b8ca6996f03dc03e814919531afc35e87910f461acc365812b034e21ee223850109e90b8e17282f301be07fc0bf80bb019a01540ef8cd300fa449435786b50f421e0c34986870d4a0b8c05a8cf7006e01940fa8d0704fa44e410b887b192d174e019887a85c7) (ReplayFast.packedGroup 6 0x85c0d6803307131b74049838902830504007421f8132087c252818d00fa199c69950ad862603b41e94d3381c609348b38055016a1a7c35187a10f221cc43908d3d22ce34ca7f4d17f075134ce02a836f0112192c27584e306ba0ff418383ab074d129610f80890c9612940688241074a0ea41d583071a6644bc8b28d1c9a67129406882411a66095c07180990c96087c04483a90626459c0c6807d00aa02d434f87a10d0e199c7f2c0551a2e34f46968d3503e600e41b580689a6702648ae44a58132038c252912f22b9129604c8cc5043e459c0c6807d00aa02d434f87a10d26199c25246dd8066025a252c08900fa066c3258d230422085410b802d074e340c1d58fe9006e025c65142e3888e04ea10fc099095a199c6a040998c96129404c808907da0e941d48d3b07560c1c1898d3300720dac03e805501c60f6410d824104b609846958d1503e6062c171421b87b2038c32585e70aaa0ffc7f2813e8133129469f84a7095e3194870807d00aa038c1eb80990482096c130825f1a56345469081f30366062c05a86a10d461e8c3c886ed0dc240e4104903f043e086c2cb86dc8133129469f83d7215a02646909129030233ca894c4a5225234fa89cc3d700aa0c348bb51298c96179c2aa83d701c601f402a824d016a1a8435187a30f221af43768721072234ec09fc05522ed026632584a501c6438403e819b00aa195c043910d0422085468a8217003e034c680827903e234ac11f82452072026409f896ca15b129469f84a51a760dbc05f80c507ae038c870807d00aa062c6548d21049a02d434f86a10f421e8c39886ed07fe0eac1c683ad0766081c6998ca1042e42b2654c055221a34541288ca91a01446e10d8fda894b446c130825b0482034406184a5095612b40c690e100fa192c8949139074a0ea41d5830706264622171c2e3016946260c6807d00aa038c1ed9165016a34bc34f837522af1e8439883fea27301546318d291a26038c1ed81b303e602d42e9869f0d421a8c3d087a30f221bec37686e104da08240ed85b30436149c36e5129a236097c064818d2251446e0cd86590cae192c8ab824d227202241f683a507520eac01083070626034c1e980d501da459467e8cef2236349289cd157049a44e4256818d21c201f402a864b22f203dc07183db016a1a7c35086a30f421e8c3c887310d7a1bb4390814923260f6c07180c5019602fc69b836f22aa462c1015157895a063403e864b22ae462404483ed00420ea264fcc9f047640c610e9030a273017c0c690e100fa066c02a86590cae192c8c4824d232202241f683a50752034c2f383ab060e0c4c06a83d301da15bc8b28d0f19de34941ed81f322714646256818d00fa015432580e307b602d434f86a30f421e4439887212322464e2f385551a6e0f6c071805506de100c26f8360a32301f425680e3031a01541ed80b50d461e4439086a10f461bb435e869f0f421cc402f819b018a02fc69b836f22aa080c8c5814901e2002c8c7c35d231b111c09b515580aa06b400681b306be4554689518b82b2196432b821723160294055804f0791462e1ed8c9f0122138c1fe503382b202fc062815b02ba32d48198c9ea31312b40c6807d22ae461c894d1291a39455e1ed90c31a6d43860a2814722ae43828bfc02101a5455e256864b059e45fc00f801b00420324065821522ad438603e864b059e3484043910d04be461c10a8d151a7e06b41288d01006e015407183d7016a1a843d1867b21c234ea825d04b016945fe25682cf22fe347469b9187810e192c12f8215005a0fb41d4517f859e0514894c3e5095a01f40cd86590cae192c861808907da0e941d483ab005a0c1c18983d32252459603e80e306de4182894c64b0482091c069821501da3462861c05519e2347c06f8087221a0dbc689825119fe32a605a81f1006e0b8e35190c900d107fe6a184511999066e07181ff05c6066c66e4683859e053a0cdd12919521a0c171917d22ca066c171917f03fe44bc83a817f00aa02d435087a30dda430a8c2c00500cd44a60cd912905c645fa894c68303360b8c8af912903fe44bc83a817f00aa02d435087a30dda1af483a817f230a05341678cbea30b32fc861c2cf218545ae333916aa30733d481a82cf042e053c00482028d531aa405a51818cce34fa8b4c4c1059e165425684af0722081c104839518ca198c16e9168a2f3332c2568cc8a28f199c69d5129a28e45e4654c19905c607fc0cd912f20ea05fc02a8cef198e44a407b8ca8a2ff09348978d1ca253331c68e80f7225145e68bc868305c645f61ee8d3ca2f3066c897868322c2050c17181ff033644bc83a817f00aa02d435087a30dda4594861c15919de056c0ae8cb3193a329c8618cfca2cb066c89782e31a39457e1ed8d3aa28f0b8c3418cb79a76199c69e42e387b21a0c0ff819b225e41d40bf805522c202d41718cb6997f451c6914cb787b21a0c0cd81ff019e033406380c10c9645941d4915f0626336a171c1ff033644bc83a83d902fe01543419161016a1a8c3c886b30d3e1e8436482e3197e348c65b8cea997f0b8c0ff819b225e41d41ec817f00aa1a0c8b080b50d421e8c37686bd059e32fc0a44cab88721282171c2e303fe066c897907507b205fc02a868322c202d435087a30dda1af465582cf029e32fe00580090406))) (q (q (ReplayFast.packedGroup 6 0x34da67bc64b2291325604c819b0ab613ec2808141049a01f40c58055016a1a843d186ed0d3e1e8439882cf1a1e06cc104838d1fed317602a85550ba607cc692421f831601f410f455b87de34f21c4c141049a01f40c58055016a1a8c3c887210d421e8c39586ed0d7a0b3c04c84dd03360e240dc8c630ab613fc223836f06ba1b4e37686bd00fa002c006830f0292082410184c105ba163c7ee455b8282093403e818b00aa02d435087a30d7a1bb439583890372156c03085cf0d461e4439082cf01a20dbc8aa8203042e423405f80d100c201f40c58055016a1a943c1870d0d461e4439086a10f461af43699175027d1b4e03e800b029240cc67841b9859e09340c5807d095e129c1c88595072a082410385b9001206c40dd81b90cc6052416e8c5b1fb5156e1c485cf0282093403e818b00aa02d435187910dc21c8435087a30e561bb435e82cf0336181c2ff85770ab6344c85d81b30ba6078c4278851040607cc17282171a522d2c80c8cf1027e40cc00581488ab7173c2ff86070aee0b3c126818b00fa192c25784a7072216541ca82091726081c2dc8009036606ec0dc855b029231748a543898132192c1c486d31a820fbc8a446d38282093403e818b00aa02d435187910e421a843d186ed0d7a02640cd839119ee32521c4c6d30282093403e818b00aa02d435187910dc21a843d186ed059e026426e83891a2634a40d981f30412080c84d85b30a4e16642b0877b8ef61ea4686c7b70cd11b4e0a0824d00fa062c02a80b50d3e1e84398809903361b4c12c8c951a820fbc27d8501213932560308141049a01f40c58055016a1a8c3c887210d421e8c37686bd0d3e1e8439882cf0132066c325839106de44e4136835d0aaa0eac1c683b3088e45b442a820709fe085c05f83ef0152328a369c3890bda35021c4c141049a01f40c58055016a1a8c3c887210d421e8c37686bd0d3e1e8439882cf01320e440cd805506de09b41ae838d088e082427f81b307de345a136c05506de0d7443d83fc8283062c04c807d028209b417a918707b245f217ac3d91a3909b60cd83eb09fe111c044864b07520c4c1838021005a015417a910d230e08546628257016a1a7c35187a10f221a1c3908fe5071209b4687438980aa0d741b1836b0abe343217ac19b07d613ec28080890c960ea41898307074a0eac68e8d1b05ea0dac7f341419a5a429469682550316026403e8055016a1a7c35187a10f221cc43908141225e347c1718d1c85eb066c02a82f485c70c3402a836f03c30d74223909909e905066968255031602648bb814103c2062c03e8d0f04aa015405a82e3019209b604386a30f221b8434f87a10df609540cd80550c9634940f9826d042e084c01481ad03b60a5c14f8135198d09b612a826c85c7021c3258211042a085c0d6869f0f421b4c6928cfd03e6410a0f0c08704aa01f40c58055016a1a8c3c886e10e42066c32583891a2642ec69481f303ba07840d6800d052e0a7c10a836319920324171438980fa015405a86a30f221c840cd830d0712341c64a8cf781a20bd627f844705e93256043869f0f421b4c3258211042a085c0d68cf7006e07d40e6438980aa02d435187910e4245a20a0c08700fa015405a864b04ae155c1088215042e06b40a08d370d421e8c33d869f0f421a4c03e805519fa327401b8388828301f402a80b50d421e8c33d869f0f421a4c64a803722fe344c64b830d028145fe02a855f03e2174a64ac6a10f4619ec34f87a10d2601f402a8cff192a0c3401981418282024a8bbc25500fa062c02a80b50d461e443908d1f1a0a34748b4c55f227134b604c8c651a820f5c6918087221a345c662818b00fa015405a869f0f421a1c8b38d2d03e634f41b7805500d200dc68151678d461e443708d23010e443468b8cc5033601543258d0304ae07c40d7821503b6007c0148297053e04d46664c658c960fbc632914984c24522632c5ed21c244a4632516583e644ee14f9054a2530f641eb8d36a1c3091c1288d0698cb17b41f7818b00fa015432580b50d461e4439086e118ca3474699cd3304be2de2699c0550c96343c68e8d25010e097c10a81f3035a0772632c19b07de13fc223805521860c3417ac36f06b9087e07b829f2181026604c821f05ea319409dc0e300fa062c167908d1a66350c69d83e7049e015405a869f0f421a8c3c887210dc204ec03086a10f461bb4398825921c204fc2aa81e9035a174410450e18112192c18383a707560ffa09dcd43049e34ec1f3819b00aa181c2ff8d150aee06cc2af81e3109e0d8414b829f088e04ec6654c658132087c6a182f51a760f9c03e8d2101c6062c6324d3386de34ea632cd3b01120dbc65442f581c60bd236ecd151a86181c2ff864b1a7615dc2aec55f1725155e12b913a85eb087c69f8099043e350c1f1807d00aa062c12a80b50d421e8c35e86ed0e560bd48978d210b2a0b3c8b484a5841200240a442f58132087c6a183e300fa062c02a8255016a1a843d186ed1a2a0bd46908595059e06cc10442f5843e345404c8d4307c601f40c5805504aa02d425384af094a34ac0f9808704aa02d435187910dc21a7c3d086fb18ca192c138903905ea085c10981ad0ba6076c680855d0aae0a641168fda894b021c35087a30cf61a7c3d08693043e01f402a864b04ae44ec10882151942) (ReplayFast.packedGroup 6 0x425c0ab43918132443c1c683908733063c0c98ccb207a338a1c8c08106de01541c7c0b522ae1a7a17ac055010241dc89c409981c6026210fc2f9168904fe65682ea8277461c89440fda18e345a04cc13b01fa0f541ec8ff71a4a0f741ec83d71a7a02646878d3703e6461c1cc82f481fb04ec32a86570bea04fc04c807d00aa192c10f838f225e33dc12383ef07da062c6308d371a76347405a82cf0d422e043d185910b2e199435e86ed0e560e440a78393001203fc07e83af2236080a1c7c18b027e087c2e7813b013201f402a864b048e02d435087a30d7a1bb41c782cf1702053c00480ff01fa080c10c868316fe149c31285630ee61ea43c68c5b0bf91a0e62e8d0e871f04ec03e8055027e087c12380b50d461e44370838f1a3a192c699438f813201f402a864b018a03440c58d0f04a207cc05a869f0d461e843c886fb0dc240e41388217195a084414b903f1a39087e09d8d24827f04ec32a86570bea04fc67b818b06de01f402a821f049a02d434f86a10f421e8c34386bd059e026403e8055029e0004033421f8276438410f813f06de01f402a864b016a0e3c8c3825f16f232da1c7c07d00aa02d435187910dc21a843d186bd0d3e1e8437d8687013234140f980690002000c0a781db05be09c210fc13b1a32461c632821f1a5504fe09d86550cae17d40c583ed07de0e3c05f80d1019603141b7809900fa015409f824d016a1a7c3508cb70f421e8c2aa87310d7a45b420183ff07561a0c69f83b3059e32840a68159014d1a0e1b78cfc827f0fb41f7838f225e0dbc09d807d00aa348468c8247027d0e3e09d86550cae17d40c583ef018a0dbc09d809900fa0e3c68a8d2b03e632a46908399859e28da1c7c3ed043f0dbc09d807d00aa438409fc0b50d3e1e843988cfd080504ee0cd821f02760f541ec83d722be13ec1c78d368277062c09f821f027634bc67b912f0132066c3258d3b09f634f41c78d1d059e2e04171c5951a6d04ee09f821f225e01f402a836f1a5e17b48b080b50d461e4439086a10f461cac35e821f225e026403e819b00aa04ec27f84fb088e0e3c1ae82e300161a0a09dc09900fa350c690813b073234fa697c21f225e01f402a85ed22c202d426e866720ad0e661868398827f087c89785ed027e02643258d3d0cce34741678b810b2a34ec1f58d36827f062c10f912f0bda458403e8055016a1a943c1870d0d461e4439086a10f461bb435e8d2f017e096403080991a6a0b3c0a7800b001204fc1018555042e45ca69ad12f1a420fac171c6a30f221c8434f87a10e6244bc1718d1e9a5f17b403e8055016a1a843d186bd09ba0fc41b780bf018a087c12c80610132192c69782cf22a62d540a6814f0cce34d40ac80f101ea0c4c65c83a700a20cdc0924d2f8cce459a67ec4e5221932de35187910e421a843d186bd218604fa33fc00300c90e5e125903e86c309dc108426d8f461caa10fc21f07b20f742f68d3c843f32dc13685ed198a066c27f84470bda01f40c58055016a1a8c3c8872106c21a843d1872b0d3e1e84398868709f614043258d0f1a7a087c663845f1a720ddc1fe83ab072e34dc1f4c08907490e5e04c807d19fa0ecc1cc8c9d0aae34721b0c05506de0d82136c18b196e026403e805507de0fac66280b50d3e1a8435187a10f461e44398872b0e420e5c6878d131a2e0c348aa826c872f01f40c58055016a1a843d1872b0dda1a7c3d0869307d6034406280990c9619fc1b7855b1a6e0fa41cb83930b2a0014697467f80fa062c02a80b50d421e8c39586ed0d3e1e8434385ff07de181c2bb83eb0196026433f8d3707d233f41c9467f80fa062c02a80b50d461e4439086a10f461af404c819b0cfe0b3c0a78b7f01e2002c07b855f06ba4634666467f80fa062c02a80b50d461e4439091670abe19fc89c81f119fd32de8a485ed196d45d602a80b50d3e1e8434380690006174a8b4c27901a534be68e85570422327410b809687d3094405f80c500fa0eac1d683b31a5e32742ab804f1a3a0fa40544cfd80aa001403481f119f945262f68cc507b201f402a818b229202d28aac3990766452e6828557192d45262f686a30f221c8434f87a10e621a1c82b836f07b2452409f855f1a2a453467450578caa196428d80991a8633d48b3850720ad452602a918486c30d741b08307061a427485d8d40a14b0154852510d80aa1a8435187a30f221af4390835d2187062c04c807d00160c340a782cf218543e605a907f02554296033800506b94276325909981120ea2821c6590cae022c1d983cf0c9640ce5b385d116c93f9e14f8fe58b2a2bca04cc0e301310e26030825901a506e669185571945050635e86ed0e5606e204cc09907120fac0a08fe51fce3fde32583dd229234f27f3c0890c9602641f583a9062634bc0cd84fb0a020e941d58d0f22fa17b469281f3007201541ba80690d161e4439a84049fcb0f640a04d3186e20dac69841418132066c1c483eb09f61404044864b07520c4c18383a507560504126818b00fa015405a869f0d461e843c887310e4209b46978d2d86ea0ff21c7c0890c960ea41898021074a195c12c80d301da3fc21c4c38907b234dc0a08389059e0e3c87c4c9585f22d321c4c141049a062c03e8055016a1a843d186bd0dda1cac1c48c95037234da64ac3890132156c69e8cf7192a)) (q (ReplayFast.packedGroup 6 0x1d2057c7830d5902661f78cf6800f07fc04c819b00aa192c10d8089000e0184897838901fa055c05780b307320fac27f909d074a0ebc223830706260eac81e845f19ba34c41ae855b0e39055e32580890132066c1778d3d19ba055c01583a907d6451a177c64b0112066c02a839106d6055c071802b07520e9c1ea83eb075619e405a807f19860bbc69046798d3e156e3d0873106de0ffa1b5c0990336015466b8cbb20ea339407083e7016a1a8c3c887210cf24274183831319b60dac1ae844708a213fc67143918132066c02a903d19ae41d467280e107ce02d435187910e4219e484e802b060e0c4c66d836b231d03f61f68cf6800f086c0ff80990336015400380af01660e641f584ff213a0ebc2238307062640f422f8cdb19ae33746698d31007207cc3b98068800f07fc8708099000e349466e8d0f01c240f41c8400783fe086c870855b0c9602240cd800702ae00ac07e83a8800f43842ad809900aa339466b8cd3216e0f9c07081f30cf242741898cdb06d645d4340800703b919e61f58c5a8ab702640cd805507da461c84e802b062640b466d8cd719ba334c83a803906d603840f980690d0e1e8434f83d901690a666308ccc8437086c0ff908c84370a6467b821a895328341708a0a843707fc10d8c65207a038c8708d251a1e0ebc1c8d165198d0bd625484a31fb5086e14c8cf70532086c81e83af03fe038c30585ff21c20ae417a825f072234a4689916519910ebe0c7818519790e4618683df01024384042819b02ae03c481e8055016a1a7c35086a30f421e8c3c886870cf61acc3708391075e330485f812a875f02140cd8157020603c481e80550366003c01a8cb1194a07cc14f903e872302140cd81570206346465790bd1a090bd632585e70afa32b2171c3df05e9086e14c809919be33dc18683df03fe026466b80e10336182c2ff865519a607cc10d84ff09f60b8c670845f091a32ec15c8303199e0a7c1b782f915ed0b8e0cd84ff088e01541b8835d0e3a1e84343806a8437026466981f30436097c66a81b307be020412380e100aa0e6405a869f0d461e843c886fb0dc21b8c138421b861a0264887864b0bce15f41b7821b071a293214cc1ff0132066c02a864b018a032c06883d507de038c1cc8299207a055c01480f1020608541c482e31a4a34dc6638cb3010202d434f86a30f421e4434386b3217a04a48ac8d0e85c707fc06880c503360a640ab802901960b8c2b781e8871309341238d1885c707fc870809907de0e6407180d10c9603140cd829902ae00a410a903d01e21a0c03f860b0bfe0ae432a8391060604fa14cc09907de0e6407183d500aa335c66f8ce319ba091c040836f016a1a7c3d08731229a333a0ffc5ed0336196432b864b075e07fc89782590cf2156c04483a5075242b41c441ff875e02640cd864b03fe0a6404483a919ba00ac0ab429983fe17b466283af0132443c0cd8c650cf2095c69e82e3207a347c661818f010a066c0ab80f1207a0264887805501020f8c2ca8d0519860a7c09486b50f061a9405a80df19d507fe2f68cc5075e02640cd80550c9607fc27f84470f1a02241d283a9075600b40158307062640b466d8ce519a642dc01c836b07ce0d8c38e871f0e4a1e843d187590e2a19ec372832b0652445404c910f0b5e149462c805520ea33540d9909b21a6003c0f882a105321034826478d875e066c0ff84ff088e13ec2f68cc50c1617fc304878d207a0ae4233848d195b0dbc471c8e305da23ca3c6d131013201546728cd319be157c186836319a21c940d781f10eb21b940ee41ff8bda0ebc04c819b0c9607fc04483a9005640b487741ff8bda33141d78099221e066c8988c5b0cf2095c65f807f22d602140cd815701e240f404c8399199a07fc68b829f01c6430233cc6590f19156e04c9162875f0f5406580c50bda02640cd805501c619e41d783990ab644bc8b08c65207a055c01480f11a3a331c03f80b522121a8c14b90948ab7026433c83af073217b46628cac875f03440628099221e156c1f582e3075d32b607183d501a203140cd80550c96319481e8157005203c410a8d1d1a1e331c03f8ca9853e41f2341c3d501a2031402a86831a0a330c040829f016a41fc8674c658132337233cc0d1019603142f68099221e066c3258679207a055c0148103042a458407e81e90aaa31941f58ca906de038c1ea80d1018a015417a8683196a01fc01a903698cb17b4632867881fb034432580c50336055c014821501e240f404c910f18ca0fac07e8ca9831e33346648c618b2a330a07ed16101c60f5404c910f00aa318462e807f016a1a8c3c886b301fa01542af8ccd053e04a2630c0e307aa0344062805505ea3504689868318c23322632c0d10c9603140cd8157005208548b0802b06de038c1ea809900aa0e641f883a7075632fc03f838e98c301fc0d9829f20f53176691855f1a0919e604c910f19ca19e48978c5c8cf30264672825506de038c1ea910f19a6157c33c8c5da1ca0fac8764679813201542ab8cd1192207c433c4c5b813243ba5bcc2511a091e36042905d02ae0074081878d01a50e4604c83ef07320fb41ea80c503360e4466f8d3f1a2640f40ab8cc901e20a7c89e478d81da05f23b9c35d0e57418c34343af8132066c3258cdd075e3472341c0990336192c66f8d1f075f) (ReplayFast.packedGroup 6 0x31c32a830319e2155c25742998c9601bc06780cd0bce02ec06380b30c1617fc32a830305ea066415c829906c20b3c2ab800718ee31ec6398c6d05f20a7c5714557808e06e214cc60b0bfe01bc17a8199053106e62be807080df02cc0dc806e8a3303a41ed80b480df347c1678007190a34a432c8655060633c417c84af01d6011c27c83ef09f613fc28f805d00dd13e65a28007190a017432c86551a7e13ac2718b43168e01bc28c44af9a3e34a432b8c9e894f08e4054436b8d4a02d217ac65501660c0c10183f1043f196432b823b02f2087c16782f506d612b4679903119410dae5a28a8f05f2087464942f599da326c695815d095a26c210fcd19193233ac690815d05f212b44e14203800e31e463d8c7309f20b3c10f41b98406341416780b31a0e06e402e86590caa0c0c17a8ce901d6011c17c8b45095a0dac68a43f1808e01748624203816606e402e90e10cb2195418182f501d6011c101836b87de13ec27f851f00df1234037420381d601640c5807d06d60b3c0d984a70d421e8c35e86ed0406085c85583f102b205340a480f722f1129e1eb80b501d2039c67643f1808e03ac041805d0cb217fc32b8609215602a40bb90a9079204041be906886d7195432c851b1a3233ac69082f9095a141c5df42f58caa02cc18186590c1617fc32b83cf02f20bd41f784fb09fe147c22f829985720a6217ac6570476196432a851b05ea0b3c1b584ad13622d7c5bd8b45151e02440d18c9285eb195432c851b1a3232646758d2107660be42838ba6837343840c5807d000e31dc63c8c7b00b203a41eb80b50d4a1e0c38682cf0316001c32c865518e60bd417c83ef09f613fc67d851f053e117c63640b38c9602cc06080cd02fe06e466f8cd30102016412883f122c633942ab821107c633446488217007a0ecc07e80d9199d0fc61319132875f011c805439180b2450a177c4ad05dd0d8605d80c7000e411c63c42998cb2195c1e7817907220b3c14c83af053e33a41b08c96875f32f41b08c8e872333ac6828c9919860ecc0ae829f13350dae6508cf306c305741d989ac85eb195432c851b000e13e46448c73058b141c5bd42998c962bcc575838d15cd06e62ff80b30bda181c2bb80cd0182182c32581b91a26350485d82990572332414f8af1059e0b8468f836116050a660cc9180837302cc2f68cc50bfe181c2bb9131213e01f40bf860b0c960bd415c81b90116155c1b582c50532452c67482cf0b2a039c1c88b8085330a7c14c82cf19850b1632582c5059e3f921b5c5ff0c0e15dc898807d000e196432b864b1916345c6668d3d19ea44fc14f80f701ce2bcc5758af121820e341ac8ae715ca0dfc1e441b98bfe181c2bb9131213e196432b83cf02f206e41b58c9719d20ecc821815d05da266a1b5c6570cb20f3c25383f1075d06e668b8ccd194606e414f83b3059e2b9a17ac0b30bda0334060864b03320ea41b582f5197d0b2e1d980dd216106e603e81b91a0633d41d980dd007a42c2059c0b3000e12bc63740b380fa17b4059864b010e095c10882170aae062c257800705963212257c0b3010e192c12b82f585ea0852165c00719160f8c63b80590595129e14f8c8f05da410a1d7c64b075e2cb21f8c64b0abe32741d985d116350ebe59d838d16310bd607782f48753001c64583a58cce322217ac01f059b005c03642cb800e31dc63a8c6704a200f41d980dd01fb42bc04b40b3816617b40c59162816717fc2f686070aee0b2c8b1860b01660ae416780fd1a2633246a090bb053e2bc207ec2cb0bda458c167860b0bfe02cc15c80fd20ea0dac16682f501de01742ff860909f613fc233848d00e90e664cb82e513550a66325829f198e333414c855c85eb0b3c32582f517022bac2ca83a51a2d0bd616782cd2262427c17a83a51a2e0e6467443a5853e331c66682990abe1a9a17ac0bf0196196432b864b15e60e3457383cf0792011c7f542cd800e192c63b8c6d1fce322a165c5ed22c6182c2ff80b30572347c6828cc3053e0b166918c5f0c0e17fc3258d1d0aee31745788b2d16760b3416384af094e198c2c9858d1fb5055e33282c505960bd2059c1570bda458c05983a485df196432a82ee874b196432a83a91a82199c1d28d3e8753196432a836b074b13ec27f845f0a3d0dae167836b0b2a199c36e436b8cb219546a184ad05df146c1b540b382ae17b417783d5017e017c07e90750c0e17fc1f884dd213e15dc1d28c631a2634dc10d8d41059e157c05a8b7f0d421a8c3d187910da61c84059835e874b17b483a815705de03f484f83d5017e192c16783a51702165467a80e7016a1a843d186bd0dda460c0a643a5859e17fc3038577213e0f5432583a50b2a05045c987a30d4202d40738ce90abe33ba1d2c3d5017e017c68b8cf50366039c05a86a10f461af437682030412085c1c690350292000407a90b11972328c02690c48733039c1c8d13702810dae167866716f6141c67a42ef800e181c2ff864b18ee321464582cf0b2a15dc2ae8c808437039c67841ff800e039c6394157a0ea17b40038c791a3e348c1f18d0500b2017c07e81ff02ae02d20ffc00718f2348c1f18d0500b203bc02f86a30f221c8468e830d18ba0d7c1b18365088e01bc00a8136833703648238c9880ef012c03b415781ba326402390c481fb09345bc40b386ca)))) (q (q (q (ReplayFast.packedGroup 6 0x38ac10d8eee843f039417c826a82a701fc0c582cf02a60522103c2471eba3b3c03f818b059e3bfc07282a31c7208740ae82070de61d6434d86c3043d0b1603f86cf0d961e0c3d186f10d7a1292151c04700be431214dd0890dd9066e8898206829f053c0cd8ed71eca3e1c753807d059e09440d9820903c31bbc3c886b302bd066e1f8819b03c23b4c7528e3b01b63c1417c815d0316057c88c81a483c3091c03f81b303c23a4c709818b059e036c10e82090de61d6434d86c31d2e057410fc0930002052210dc03d039907860d9807f048e078470f8ebb01b6087417c82050dda1e8c37e826e83c30a7c0c781b300fe016412382cf04121bbc37687910f461b84384903f19f607bc0ddc2f91ddd066e1238f5d1d9e3a8c71c807f03160b3c07b821d040e1bcc3ac86c3040605220afc18b00b20a7c89241578e6210020a7c19b1eca3d746e28ecf1d46091c03f82cf00aa03840c580f703c20a8c14d821f029e05242608eff05f2057c0ab8f7f03761bbc37687910f461acc365917b10f606aa0ddc07f048e086a0abc0f700fe344425581570412081c0dd9144853301fc10d41578dde1bb43c887a30d661a840ab812a843f0b3c03f82470d821e0c378821b841206c479641e18316038402a82cf00fe091c89286af0d6a1acc3d087830f221a1c0f086f10e16081c1328cfa83c3015403f90910eb21bcc33f8208833709440cd829f1d263a9c6c38ea500fa07cc07082cf0366082437687a30dfa45bc74b419b84a2066c6c98ed71d2603840f9818f20a9066e128805900fa062c0cd82cf0366082437786ed0f221e8c35986e10e1240fc67d81e1224a3a9a0cdc18b04a2066c7c3420382ba3bfa0f0c1f305f2369a0cdcea51ba207cc070905482af13a405a415381620822059c5c1047502c688b86c081331c3c397406f8f421aea036c06f000e02cc04c80b1225e0e2432a830300de01b4040903d000e31ec0748c6d18e6015c0c782f902a631ac0798157032e32241f080b50d3e1a8c3d087910d921acc0d5812902560a5c26f813e82af001c81e8c6d00ae020482e8159034a1b3436787910f061acc352812b016a111c1ea83e109fe32220a9c00718f231ec62b865721d2040c633823b205a08748788a9f032e2a1c2c8859702ae3222059c06d190902c6037903d0c1617fc15c865501320c0c0a9806d833602cc02e865900da431405d80b08337040c87e902c82a740f40038c7718f631b4639829f05f243345114099813244bc030806f207a182c2ff86550cae066c18082b302a643fc884823d05ea07820cdc09900c201bc0cd90ff2212005c014902d017601b40f0c099225e001c6428c790bda1654645419b8132066c077806f016642020dcc02b06a1066e04c806f000e32142f68c8b000e44bc63c859507c6093481e8c6d00ae31cc0c2808103fe02d435087a30dda0aec0a98217040a06c463a4141800e31f2059c049010a196488140b182fa417204cc06f207a182c2ff82b9013203bc02e80850cb201b482380150092440204cd0ff010a001c3258c850bda322c2ca8c7904ae0854014902d032e0e92037c06f225e02648b180b1225e333c0c28cd5049a335c07282f919ae337402d8261225e335483a8cd1043215bc84740b1813201bc89785ed22c5026632a80b1060601bc8978061000e192c0598c851a5233c468f84af05f20b3c02380eb169a13e404c8d410ba206e45a540b38162423403780b10caa0c0c059912f00c2196432b8cf7018a02fc1f7821f008e01c41bf83c9094d02ce897800718f6080c04c8298816302c40cd8007190a01bc2f68d41225e347c0c5916120ea086c1ee80b5016605020cdc05b1a6d050607782590d421a943d187830dda1c34891855722a102ce8978d1f036233fa058c5ed00de44bc83a82cd0166066c16780b101de44bc8b0825900c2192c0f08595170205043d187810bba155416241e181ce33d20cdc0ef225e01840cd8cea816701bc8979075016617b4166818b22c20784167855b0c9644c405a805b10a6165469e455b859e03bc12c86a10d4a1e8c3c186ed0e1a155c13e8217040e448c0d885951a05155e16780ef0316096403082f304ee33ec8b982970372005c88441e1a25e458469183e31a3a03bc02d830d016a1a7c35187a10f221cc439081e1225e01841b2836700e2012c68d42cd831644bc8b080070c96322c63c83e30b2a0b3c5c0885302821e8c35081ff016902ce037912f0166347c1678007190a03bc69f8cf100c2196432a851b0a0e01b40248047214e32344d940b380de17b40c5912f20ea02ca162c2cd03d102ce1628cf301ce0f5c32a86590a36458432580b3058a350c69082cf0b2a06c442982efa1aa0822162c2ef22b902ce67c8d0119ce0b3c25682c480df01bc66f80b321c2335c32a8303199e423466983d7010203940c28059016a1a943c1870d0d3e1e8437d82f90c9645bc83c82170aae33540438fd88aaf001c637805d19b2080410e82f119220764075855716950d8612f85e685eb005c862406f8caa02cc03790e28533001c3258c8b18f231cc2ca82cf192901be32b80b30c9601bc043825f0422085411f801f002e43840c5807d0276427c14c90c504be192c0438211042e001c63b80e9219a40e214cc007218a31ea037c0b300de0a640038c850c96033c06685e70176) (ReplayFast.packedGroup 6 0x3b5c7c38ddb049a0b3c0d982090dde43440ed81f11e790e5e1f8829900620e5c6e8829703e6091425781db035e3cca257c0e120921a3c0ef8f32872f0a641f880310366091414b839703e6369c6c982f9059e1a0c10490b50e110e5e0d98245052e0e5c36f90b50412081416784ae8e3b18d415842b781ea054a157c2af0c0a0ada14ccecf03163d7412682cf1eca00c414b8eff05f20bc414c87088e3701f483042cd849a0b3238bc07b211503f603d80fc8ba701642e9468180b61a02389c18320e1054e12681528e23038c696470f87b64532386c18322f51a560c1869480d30154034406580aa0192033c05500cd01ae02a806a8a8f185c2a345498c2e15220a4c07d0291076e02c81da812f01ec04b420580fe08120a5c07d02950d7e02d835e812701ec049439581020e521aec05b06b90d8e02d8362829b01f40a641e380b2078a0eec05903b904be02b812e8257015c095412d80ae04b2094c05702510e4e0408392812b01ec04a44278c32109a215c619085510a630c8428884b1864212420980fe082231ec6150c79190630a864088471864211454b8c2e152a2a1c6170a85151630b85448e17017c84347018f321dd2351c7a90d451bde3d486f68d8b1ea4362400f8f22003a37dc7910e911b5e3c886d68de71e8486f46778f4219da376c7130e211b1e38986c68dcb1d943b146e38eca1d02370c7890efd1b763c487768db71e2439446d58f121dba33ec7b50cf91b4e3da87788d9f1c3c3c346c38e1e1d6a360c70f0e6d1af6387871a8d771d643c246b58eb21b6a359c7830ead1abe3c1874a8d5b1e0c367467b8f4619ea355c7a30e2d1a9e3d186d48ca71ec432946a58f5e194a351c7a70ca51a863d286528d3f1eb4329468b8f56194a2fec78f0bf919f63c585fc801f19f4007467b8cf6003a33bc677001d086e06f805504351a0e167818b049a0bc233fc055030203840f9803502b6086a1cbc059072d19e607b805720cd199603091088cc718b481345ab810e404a1d0c089074102b604180ac8153020c05441e780c2079a1d1c08907450e9e04483a68b4f192c2d341eb80c207aa0f4c06103d107b603081ec842b021c10a420d810e0832107c087041d084604382108b53021c7eb4213810e084a2d2c64b0b5504d602f813480eb017403a40a78106029a052c083014902ae04180aa8273017c09c413780be04da2cbc64b0b51164e32585a480e301740384151810a05420aac08502a916461c2806c8b1b001c645455d800e32222adc007190d155e0038c848a33001c64044f9800e31fa274c00718f5129e0038c788713001c63b42a3800e31d214dc00718e509ae0038c6c840f001c635419b800e319a05ac00718dd00c601880b503363b5c6ed8f651f0e38fc12881b301ae3c2c0ae82cd04463cf20cdc24703363b3c6c98e1f1da63aec0f9807b043a06cc102829b04d5066e123807d0336081c6e88e3b1e0a03840f9803305f20574845822b1e65086e8958064840f01f412382cf0366082437787910d16081c0f980e100b2077c03280331c61081e1238da70712355a0cdc07d048e3d746e28eff1c720b3c070815d006608740cd414f80be416205ac031029e081c76b8ddb1eca3e1c03e818b059e015412881b304121bb437987a30eb21a8436586c31e16037c05a821b1cf2040406f807d00be04d40cc84a71f3e05640a684e1034d086e03e80f502b60522103c031029e081c7698f5d1ba2062c0f98f0505f2086c1518e74895714dc01742a38202017c09a81991f220be407082a30a0e06aa151c0e1048e1b3c3c1870122dd086e070815b225642f208ac7a30d560452103c031029e017c10381b30436364c75d82a31cb2040409a82f9030a038403f8247094e056425587a30dda0814257c2191d8912ae36581a4894f02ec0268083194e129405342a383e60384123910b2179086e0d9805900fe091c02f818b059e082437687a30d421bf4151821b020204d40cc84a701c207cc25582f90a323c82255c24704e1129e0cc818b048e14646fd42a3848e01fc0d982cf04121bbc3c886e10d1619f402c80f502a6056c6d380e103e600d484d800f00d20d5478c421b848e01fc0d982cf04121bb43d186fd1ada399407081f322dd081e03f824700be37147678eff01c2062c16782f9040e39c4080813503323dfc10d82998f461bb414c421b80aa1a8436580b509ce06aa103c15b058a0692078c0e1217901ce33a8fce8063053c02f80311dae3d947c3807d03160b3c12881b304121bcc3ac86c3054638fc0398f0b02ba054c07a84a71cf101ce03e80f1020205240b08e788063053c123820704363b4c03e8f0501ca0be41518e3b02ba01cc0188f3303de08ac845407380be01cc08084a7a1fa04d2039ce3b1e0a0394769807d00b239d401d807306fe3e3c7c683d9077242c2252c5cd0471086e02c824700fe06cc151821b1c3e3aec06d821d030a081437687a30d4202d41d2c3d91db90e2606d821d02ba0b3210dc24703660e2402f821b03de04d487e82f502a603d4735438981e204040a982f585ea05740ad8e0c85eb38ac0b08e648437091c03f81b3059e082437687a30dfa086c10e8e2b01ca45ba10dc24700fe0b3c10486ed0f461bf437787910dae09ac10d42cd80fe0b3c10486f30eb21a6c0a98001012509ae123821e8437)) (q (ReplayFast.packedGroup 6 0x138602780a689570fa484c83131fe10fce1af872b00d10ebe12382551bbd0e962988592872f134c0be41958e56019a084c195021205421c8c5cd07a10d6e28e865d0a2d0bd60868150859b03bc15bc04b1fd904a60c7829f0251080e03e805904a2062c82541bb8a7212aa0a6c4d70cc100c626883c8801300240a6803101c63742018c14d001200c478280d9075e38ea0a6c00901c60024018814d1b260ebc06e8e1e829b0024018814d037643cc6ab80d91b4d06ee0048031075e039c6d3415f85fa19820a6c20303660024018814d02be0ebc15b8e6501b238320afc2b71ad9053617a83af1ada056c6d340f5881612c2004c009040603d4018814d03e23cca0a6ced30316094489d8ea5029a38ec01980650d1242e40af8093042e06ec73a835b052e0b321adc101026a3c1406680bb22e21d220afc15d1e0905361288ed3031605340af88b1115e0b7c166cf33043706bc0ef905103b5057e1798f05043600dc799414d81da05647998f05035e00dc0ef815b0d1239d4353804d014a085c0e6411585060a3a07ac031001237441018ed301de43cc1d78e751c7603d401d8161029a04540c5825100ba01f402c86b1226a057c1ea8ea51fea004c1ed80d303323e420a6ced3075e38ec8798e7502c203d40c5825100fa096c7c98e3b21e639d402c814d07ba44d20a6c03b022901ae3398300801300240358203029a061475d414d849601fc02c8ec503be1a1c1d286f280d700241018031029a03b4035424f80660dd41dc80670413449c04a406b8316092c0d9807f00b20b3c10486ef0de242d403590c920da1ab489a81f1049d05360c5814c858b0ddc03382258d221b04201414d8062080c004814d03e2089412581b300fe016416782090dde1bc485a90c920da1ab489a824f849e38c40ae8eee84df02a426c85c503c10896003824b036601fc02c82cf04121bbc37890b52192420c83686ad226a057c74e8225049f1dd400080670cf23bba113c199026908960ac8eef02b639ac080804d014a029c092823709aa07862f98660829b062c0a6406b849601fc02c86ef216a4324868913500ca01ac859803306ae39120a6c203029a00220a9c5bf0b49053612581b300fe016416782090dde42d486490d1226a077c03590b306ae3d2207fc5bb0e8102c60098ff48013080c12581b300fe016401880ff01de03b46c98da71aae062c167815d058a02c41048009034e000485a8693226a0fcc04a40ff8406092c01880ff1b263aec1d78e1f02a63a4c0a681650e1639620a9c29f075e387c75d81851d8a092c0d9807f00b2088c10286ef216a420c8689135025a078c1ad8edc829b0e5c76240ff8406092c0d9807f00b207840c5824f04de320c6d382cf02a60b3400482c50412000407f8225044e1a4c0d386f1216a0254262906d226a1a84347814c85df12ec345426f84960e5c0d9826f07223a743858e6a849f022c12581b302ba0bd46d382cf04121bbc841815f0e163a5a126c25b04f90786101824b036601fc02c803103c2062c1268d571b4e0b3c1c88083058a08246c381a70de242d402f906d226a05341ea84e11bf606640698df304b60f9c6fe424d840606cc3b28153072203d4709870b1c1907860188203049606cc03f8059049a062c0f08d57059e020c10486ef216a420c89a815f07aa361c02f80d303320f6c6fd41e1849606cc1d781e0849b080c018825b049a355c167824f046e1dfa126c25b049606cc02c824d02b209cc86e41e185ea0b3c385820903c2384a127c15921ba02946d3804d02b635b2126c07f1c920b3c0c583dd05dd080e3b98dc5049a38e406b80331eba3b3c10180090d0e1a0c03342039d9e09341018e38849b093c7ae8ecf0eee3b3c7ae8eff049a093c3b98dc501be0b3c0c082c5034e0024343807d00ce3cb402a81b1041242d41fa9134849f00c407687731b8a0154767807d1eba056479681b11dfe060406f815b1ce2013405282170bda3e0412783dd21ad1dfe2cb89028ef3135433047778002000c0a94009859e093403786eb0eea00241044775859e062c0a447739d9e1d9477f8e3901b205747ae824d072e3cb23b7c5c704791d961d780308ec70494082828e8eb71224208902a8eb314341fe475786120d72373c5dd0d9e1b9a365c1a7012a42e4365474b85e20d3a3a4c03302ba086a3a0c52b0b491cde2dd85a48e5f432c0d3439784460e5a394c3b901291c9632382c28e4314340d347058e0a1a8238fc02d06991c76323849c8e2f413c0d340b1829202c410441578de6055a37ec30906bd1a6e2df86608d1f1d3427084b08d070dbc7bb467987ea069a1cbc03d0362024c888820485e30c5c18a8612853301948298678837703d4347403180620a5c14c8059072e06ec76b8f871a4e38fc12682cf031601f40d982090dde1bc485a914121a241b48ad869b03c60bc43128f0b02ba036417b814d02a60b3489a84ed0002089c2ec8669012a1edc25f86a2895f01247fa426f82c20ada0ddc397053206ec71d8f0505f23b4c0ae8f33048a07bc06d803d04561c5a0ddc299048a0e5c0d984af216a1bf40dd8ebb1c3e0be406c821d04dd06ee14c8031052e06cc1228397095e1bbc86881db03de1bc48ad81bb0d0512be10284af043a387a384c71d026d1a3e8738064895f0b3c1044397853200c414b83f1072e) (ReplayFast.packedGroup 6 0x15c0c890f4840b0c6c30941b381d601c2047c05b0abe02042ca81b3011e1b9c0ee408f811e081437a86cf0bb9023e133808f0bb91d4e3708752908304dc15c483d8f2a1dac2a14839882220ce31a8612902716d44094831809240ba40fc4952055206e19288198a4a150a40ac4d30a35204e19185428ef71dec2cc480f864a1ea2406c65f100705e40bb804d0151200631a84628fff0a1c08d82928fcf12ec27184b0837300540dc47e38b6e0b640e5826504651f3e02780ac8f9717442b241c980f2072441288391902030c01281e7102a1f2c0ec88510af221340e58e9b053e20e23e5c8250106021c7ad8e3704463ca222bc74308ad1f2626886750d351ef60e5854a8ee716c464942ff8be20bfa382c61105211bbe632850e81631884058438b89a20e2a2fec5fd0d8f1b8c21146bb89b20f3a352c07900d5194e2dc8c8883930bb43e7407980f207221c5c5c519150e1e04480870b6a16c441880ff106507260e487ca8597133426088668477020c04385cb04790756248843c8393020c0438277047501e603c87d682d3020c04284d7024205ea058c4730ddd026e26784870f15023e35d90f4811b39740ae8e0480f30b043ff8c810106021c042809b011a05a40478079100221dc64b84d5103620640a180911c3101e60ea80c3004a079c044808300f2021c0e4838701620e2c74f8dbb1eba38d402b81f51eb217b47af8ef507c60954165438b8106021c0f88d7d1aa2367414f815d100502c605b80b0870f02dc0098087010a3b240f88d8f0b0601c2047c169011a320416087ff0136023c01280130186079c05b8087010a07540e5880d10823fd44418143191e3b220eac0c3004a079c043808511163b02047c2d51002204c40f82810b6e075404782d083ab12e430a870482d3023432f8c8105821ffc04d80c3004a079c0448087040207540b485ed0b2d05a625c82d50c2a211440786a5070e044c64b84d510de16e404886530d8e05a21c3c083010a32320eac08d0cba0c0a047c1431035023664082c10ffe026c3f38c910fc6208441e80c3004a079c044808300f2021c33986610b8a170c35287730f923cc44358f331c5e3c9c7738e99048a200c3de8801100a0e1c1c5808d011e060c07b81d520bd32463f1883d018600940f3808705fa19842e187730f92222e64e886b10051f260e587c88ee7030c01281e70ee6210241ec82104021a92410c67314991f8e41e82010fc6325464847e38106021417e86610b8a16ec2e1886f101e20843f1888a907b030c01281e70112020c04380851c323a3c7648ed31d8208ac76882fd0cc2171414f83b31079325604180850446086470d4c8b8112020c1e748858a4a151243bc087191621dc0ae81611cc121de6458083010e38240ad8e2690d7020c0438e2f02ba3b9a3f3c08900d91f8e04881cb1c291dce2e28089010e170c2dd886b1106325444546a5910a203a04dc083010a026c26981788137030c06280c100360214352809b0fc51a9616a8083010a16e443b877309ae1f9c3528174993f1a2c3cb86408d4b044c352477390ee16e416a8083010a05ec08981210fce1a963f7861508fa1a9434586e30ee521de041808509721324262817b024221da644c089010e16cc2db8c88993b3a6414f8f2699370e342584c998816109264bc0230026049264ac201071a3a9414f8f5c99271494100838d0b3d32460418087010a3854760821d1d85323e14f8d7503e23a32646cc8d053e393c74581651c2115a62b48612991b020c0428eb51caa059470b423b8b8e08ea645c083010e021470c8eb702ca395a3a4c5270b6608043a4859a991321bc07f886a910b050c4424c8789c612ca642c6850849320e31686489903008c06081348f631ec42114c7f8c2a1bba63ec1611c5931ee12e81bd03d1298e02780a89497298c5288323149511562fb85fb08a931e60e181c50c2519de02c81af0ced31de1f1830d0abe0d8a63ac08107c21bca0e6c1f1035e0732639c4d1077e1982637c3751f4d31b612b820f0b76164a434cfd30c79217602f84648a9314942a4485b90ba216c192886890bb0c9c190885c832b06541ae4c6b80660ecc04a4c67895a0e4a0a4c18901ee0522632c6e50d49318e2df85a698c304348164c5f80ae43e262ec5330c66184a62dc5530b92172c0564c59848606c410c820498af060c842812c9727121c246834a8baf08dc07680a889db13b42eb866896f31ecc3344b438a46151259dc66f0cc12cb626786609633133c21e4af784ee0c12572c10302a12b8e2ff8660949b16ec3304a238b8e19821a9d09d0cc10d261a4801906a521ee335866090a7013c1e0831306951ed630785528f631b8c35247af8cda19823d6c4e30976143a3d5c79521ed1ea639d876b0a8617ec21147a78b8619823d2c5cf0cd11e8e1a084428f4318d423547998c6a0aca3c8c41108811e3e33a85148f1b19c428f478b882210fa3c4c3410aa51e1e33886608f0b14ac2c947838cea0c023b0c4e309691a3e34787608f03102c3a8873d08491dfe19586ab0e651dde3ca863a8eeb19cc33047738f2e10942fc863a823f047c22147658a5e14b401747498da61a823a0c27322d11bc609082928ddf441431d4693a2421d44347c7970c751a0e292859e8cf319d4330451d81020f8c379409b89b2026c069808302f1))) (q (q (ReplayFast.packedGroup 6 0x174a2acc0cb018e017c30485ff08ce13fa2abc05d1bfe0db46fb44558be2198220dc4390ab1023e22a829d01f20d9402e80210022106c047855d06ce37bc21c834b0aae19c43df408f81f20a7422a841b06ca14442898367011e018402e802100220e243e38dc08ab3155c3df408f81960084008808f0ab210e41a587bf0ac34274036455980ba13e4330408f87b2017c02e85571b06368c0c185591b9a092c2f4848b0be237c46f5808f1bad1566064801f0b8e16ec1074557887232e222ec0cb00ba008484e84598b22155a20dc05d08aa37dc07c8021003a117421784590835117622a805d053a37dc07c836508b9153625e8c9888bb01746f185130a22146406580c709fe121c22e8661051a36d4309854d00ba32e46f480611b8617c46ec85c503de216c525445586ea03e414e87f70ab2144c43f8511000e11b42b0848709261fa433087fb0b5a18841b7863b0f2a1e4c3b5874308aa150c2e187f08ac3037c003836500c2017c00e8011024a05643308cb906de3aa47ba8f430306158243fc00706ca008400887c70cfb0dbc78a45598cfa15623e3c4390e5f0d3c1a585c90f7d19f6030805f003a004406f836f1f6a3dec7568439030604940ac8f4d0ac31cbc0ef455986de3c72188c63b16f21e4a103c20705490c3e0308cb11ef10a961bb8f4a853b1fdc3f640f981f201746b580611cde1f1c734420783e2207207cc36f01f1078e06580c709fd06d62bc8c8881f3017407c81b5001a123c64a41b581f201746b887f706da111c02e820706ca35bc0da809b0a22144c62b41b580ba01846b1805f1ab631a402987c311120f640da81e3053a35cc2f68d6500ba01846b1881d03de35820f1c05d01ce357a0dac05f00ba356c0c18d5e81f31fdc02e80611ac6017c6ad8d670196014c6af8183194235bc65f83d901ce191c07c8359036a06dc0d5807b010235144228d6c836f01740308d6304a609146b985ed1ac906ae0c1836b21ea1ab482481aa836b01740308d63035e35820d5c18303c60a5c16182f3035503ee0db81b50cf903e602e80611ac6017c6ad8c6900a61f0443f8251053e428c86090a1001603e407d83630ac21564652429d8abe094c85190a106c6002c188830f21820a9414e8ca58c7619f43c94ca1889a1fa264ac36d1add315e65f8cb90cc11fde280812c8fe714942d785448f7f00740088fdf02491e8e2f881e08bbb091402991350ba619ec2b0855901f203ec33e87930c761fea285c50b1d720584714450b82ca056c70e412d825a21b41bb8365001a032c063849f09fa3292096c86d0a16111c1ba83770bba0fdc1fc8365001a1fec3f086410f2a1e6c3c9879d0ed61b743d986e50f7e143c3f987f10f46128409647a3882213543d147f398ae1fcc3fb85cf18ef18743344c578c3e148c2b385470f8f07c43e347f780c218c42bb85210a62150c2d787f68f7f12ec3f5450b90da0dd41bb85dd07ea0fe400687fb0c821e543ce873b0dca142c28784c3098e1f9409087c48a171eec089844700c2017c029850b08561f943df84391d523dd414f825118ad1efe223806100be3aac7bc8ca10c6a1efa096c05f1d56060c0308f791e96077c3439073053e04b2436c5dd00ba32546fb46cf8b9a028c1e945dd87f20fd41b6836f10da17ac1b2800d0196031c030805f00ba014c01084fb1bfe37246c58e0304a6157c6608d9500fa062435487270d9e17742c590991bf631dc223849e99830074063902c90db0d9c1b780cb018e017443684fb1bdd32de26b90ea8917032c010848a90db0d944368cb7001a128265bc36d196d21b61b68cc110da32da3dfc053053e09443df8c569983032c063805d09f61572436c3650afe3302432c86506b221b265dcc8f1abe35140ae8d5c991f323c6a581611b19323e0b2815b1a9115fe01080110b8a15441a6448b8b8a16ec1d1400d8afe191c00683651976122c647857b1911323e323805d0282190c6f18cbd191e330621a866099770d9402e8021002232ec6608de299770d9402e802100220dbc1b38cbb1bc10fce65e8de2801b161c3ee4003801a000c1f947bd8b6e1ef2314c4090c5133061b783750b020d3c7d24c8f8fda0fdc6474cbf997e0dbc1ba8e7e997f01746b583671ad132f61b783751f4932ee2c0834e997300840088551069d18be1b78fac8c5b172c330457f992a18bc65c862d00c215fc7c14cb98c5a32de64a8ca580ba37fc1b78fbc90ef1024211462d8c5a32941bb862f0aff15fc3ee462f8c5e0af443b4ca580ba1fb42868c951b5518b665b862d0b0e329265bc0611e0614343f64cb580c201746e18cb39e5607d47b14cb180c201741b683771b8532be0f78cad83e23772652c7ed19461f74650847b0fc9328e3f687dd08ea1fa2650c05f0822119a316c0cb018e18b427e4c8d8d560ca22bfc57f0f8e32343e64c9d80be11943f44c958196031c27d4c938b7a0e8a648cb790eb9323e2e287e0991b07643f94c8b89ae13641a54c898fe61f741ac87e8990307cc0f88f3898cb07cc3e3488b8b96220e3da828e90ef018402f828305690e061c0807490df1a34391836f2149174e12285d28d031a040ee486b86120da41ae41b3835e094c0ee4047808e06ca428c04b20811cb638c872c909b02fc05e85e6908b0f0437ac31307411b9e81281e6825f062407b812e84cf) (ReplayFast.packedGroup 6 0xd940658021213a0d4c1ab836500c2017c3308645093e19cc392863505060ae21dfc08b00ba1e8c6cc823f1b3e08ac41783f710550d5e065802100220efc649834c86a708dc047803501e20c3c010843506ca00441ab834d0aa219c401080cb06a50d5e01080cb213a19c4639430f81ba00ec045836f06ca032c030805d00a60084008834b19720eac34b909d077a0c3c6cd8d990d6e144c3d18dab1b3e06440f783568d6f0084065909d18e50c3e1b2830e8d2f0d9465c802100220d2c7fc8ffc8d2b1e8c6de450b81ce060c1ec8ca887eb144c330426f82ca056c7104237806a0dbc01a836d006a0f6402e808f1b5201846e3829f0f76060c0798053046e039c83e423780c201746e3824504a637742f68e0083bf180c30882b88253026c3f440f181e2017401a83d9011e017c6c080f300c236fc6d087bb01ce077c841812883bf017402f8d81030601846df805304a2428a0dbc02100220f1434a40f186de00d2049c4510fd101960c88451025500d60db808f00c201947878efd01e23c2401a8093046e077c77681f101720044053805d0a32078440b84d307ee20720efc093046e017428c81e1078a142a049c05d0a3202e4008826f014900d601a8e2901ae0fd40ef86970126085c02f8e9500c23bf406480b904fa0aec14f87cc83bf38a406b80611dfa43240ef8eec8a170dd478a43f5818e00740ac81510a1503c60db806500c2319477e406581e21adc0c281b7011e037c01a812d034e1b3486483f500c91ade09681b706ea1adc078808f01be00d41b286cb01e6060c38b412d8a0204b2365c05d0a32017c01080111d52322c3d146c389ae0d2a35bc7c501e300740ac80c7011e06dc1ba815101e11a5621a834a81e3056c0ac80df00ba146405c806100be014c008850b1d9a3a4476d80a703060f141e083c71dba078404083d71daa03c4122906e8ab304b440443f58ab232d410fc1f11e7506de02e808f036e369410f850100ba017c6c2818301e604ac84186cd018e007407381a702b21a5210fc05d00be361404781b71b4a060c079812b21061b34073812d034e05640b2821f1aa904b6283812c843f017402f8d85030603cc09586b70e060fd410f8dce87eb039c02e805f1b0a060c079812b21061b340308dc3018e007403f824b18be0fd40d3869582a2056c6c8421f81720044052821700c201746e182351b6a37640f78245043d174e0b280d90129078e31a82b8836f017402f8d85088e06dc6fa844b03c637da245c0210022133c2e941b780ba06dc2238de30d2a133c338805d0a320d9433085c50fc215fc2458de9075a37ca34ac3650e39155e0b286ca854b183422141b786ca111c02e8ca31bea127c00687ed09be1faa07cc3671bc1023e0db80f90aae023c152805d0d0b368c1b38da48aaf06dc047855709ba07422abc01d0022133c2698125197d145e02f805d06ce360a20dcdc306ce370207cc37501f110367f084d908850a7614f8694812f08ac04b40f986de06dc07c808f06ca10347d2864707b639fc02f8ea909ba0a74223849d086e0742206c67d054b141c3f6429d8fd206442368501091e121c3fd87e50c821e5439d8427081a102c09584ef0d861ae20e8c6710a3506de1b28021002206dc1a681d1053a0d940da429d811e137402f80f906ca008400881b7069610b4235860508720a4a0dbc29d01f2023c26e836500be06dc21c8647093a0a9430485ff08d50a961b2829d01f20a940dbc1d106de023c1d583e5083601740db805f1ab6064406580531abe039c200873118ea1bcc6b6807b108a351220dc1d100ba0dbc04785071abd0746047841b03a2141c73141d180ba35ac2ab805f1ca206441ed80e300c239bc1b280530042004428b90a30d521b5c36081d1069a0eac20041d18a7a39a401b81f1035e0742321c6c10801076e0d781da8aaf0184737824504a639dc2f68e848a2f032c03d80811c162114740441b80ba146414e80f906ca0084008843906960a9620d867105490b7e42c884f05be210a22ac6850c810c3e330864509410a96655864508350a7607c805d053a10e46b3836f1cf90a760478365054a03e426e805f061e146c321849d053a0a3a187c05d028232e4330864309410a9602e814106ca03e432e8435054a0dbc3978e7c854b01740a084350cba1cbc6b3429d8c22181423542078c4218ea07cc2a5011e155c22a829d01f20c3c1bb8f1b0a0e081a14ec45506da0dbc14e4455803a004426984cf02490a9604784dd10ba018402f805d08aa0a9428b83e50e2637746c48dc701d2091422887c104ce36dc82481af03de0a7c0ed47138a2e13742248c9c8a2f017426e885d00be37d43a18d84854b0dbc1bb830f09ba017c7ce8eab07b607cc12282a50a2e3c6c28387c30e251d0e22587e88aaf155c1b783771d05155e02e8c951ad511562f9845d08a90a7626e885d00be01746d48d890a0e114443c40f989ba217402f805d1b4a37d42868d85089621e2047c55706de03e414e808f0aae19c41bb800706ca0dd43a18fb2843707c410d455984c607cc65a4557811e0a7407c836500ba155c2ac87c71bea0dcc3df8de88f8f01742ab855906ca0db41b38ded0f7f19c43a1c7430afe1982397c02100221cba3a1c021002210ec2e9c4d106950d5e12281af045603f404b83570d2e43440ee459183de)) (q (ReplayFast.packedGroup 6 0x12ec4e2486183ca15da42fc4eb18752176028834c861f0c3c3e1485b8c2a327a42cc6310c251fa62d787e8909f213c4ef84c51401213e26684c7181d20f641e84c5098e2762421c4cd12ed20f660484cd13f51c063be87010ac920be3fb820e90572b0425d8ac2844316bc1108c9e8bbb171c2ee481d903a12ec26089e2903b308426389e0903716bc43488188ee316dc3514513864a144c363c6c70ee1205e2048c388feb132c3fa47858f0a18ea404c4bd099230023fdc7a307d11fde29785528feb12f426189f08fe3174431286688f63102c3d84683864e1ea2110c5250c821e543b590450a8a088434147ed83963f523f5c4bd0992130c5ff47e98b662a8a3f2c4d10a291a7e264869e8fc3148c30f8fd48ac7149c2e885628f8f068c17d47b18c321ec23e2c61f0c790c662e785f4840b0c6410247bf8b5e1efa3d1c0d1017e1e8a3e1c5270ba216623e0c7c10b6e16d455e47c195ba16e460847bf8b6616c455c47a384fa1e8a3ddc5530b060d2a3dcc9eb099a2fda3d2cfd30c811e8e1f685f48f4316bc35147858f2a1d3c7e347818346255a3b0c1a3114d1a3e347850e8ebb139461b411f89aa0d0c08f4743801a2182383c00d10bd0b4638382d08e5f033c09a4729805200ac10a80d121311c9619c84008d0716bc341471d8636426238bc6e30ee11c4e1f6825f042a00b484c46438c861ee2187c61d061e1df2387c47b0f021b5a07ec0dd01f91c0e27184e518351b6623b848117ad1b5e20587e68d2b102c3f3861d0d291b3e7fd86128d97106430946b98942118a35bc41902621e8235acc6f1bc91a5e3a6875c8d2b406c31e468187da03ea064c47d0855007e00f80c9042919de80786408ac70d642b14645868a154a321c79721ed177613b80fa8ba70d141e945ab8d461eaa2d4c1bd04ba08522c8c47b08fa11bc5f0457f88f611bc48e455988ee24d22abc5d1170d1526071886e84e303a4138451781be069a171c0e305c5025e01e80968a2716bc40d41cd806e0732285c0dd0e51122e25d8760849f0374127423781ce1c3a0eac4cf03a906fe0df823681e70f5c07940af832e02ba229c19702a100ee01d85d28803136436743f58ce62bda1e3c5af0a910efe0039000862301f40408cdf19ba01fc66a912f19a6461c67286070bfe0c421c9c1550056192c82e80cf213201b21c3c5bd0f0901762b5805c870316e41c3435784ba16a21a9c55f00050c462af85770fe90c3e3cb863c854f122421e426f839616dc5a1426784b207b211bc2a703d5000e0018680843f12f426584c913ad073e1378c7d1d7906de267843e836b24dc260889a835701247f9419181ba0f7407e412d8c260bc4094c535005d045e30e831081f719cc2fa40f386160eb41c940f1837a16aa063ccb303e6087a057c3eb09f5023e26986711445017630086070c1a409412c81e88083013c052403581de0e02010c5b50a85004630f8523107a18f2006c035001a00441b7805f00ba0db46c4401180be0174006803500220dbc6bb4011806a0dbc057800d006a023c089836500be01740108011018e351c0b280f100820d2c2ac843502f903c6047800d00be01740638d4702ca02bc089855909b205f2063c05d001a017c057826b006a0d9402081b7025a1e8c6bf805d00be01846bd8d7903de2072057c00d006a0d94020857f006a0034020805f00ba0d94245826b0f0d024e141829280830dbc28b400d806a0dbc006401d89aa110a006c041046e03c401a808f06ca024c0068ffd0226031c05c805d003a0044208844309ae13543e28151014e323a006c00d093d024e11b80f10126191c3fd4093808208dc2368035011e044c1b280610c72024c3f48c89093a114422984cf088618ec301860d0f2615dc3d987a4812708dc236808f006a044c04d87e50c821e5439d83670fd6014e25e840b08450036049800c80830d9411b803500420044020812d0fda014c1a68b930369014e0478041025a039c0c183ab00a600ec2ab4053846e03c432383ab011e010409680e7030600d41ec80f306ca014c1a0849d088e04ac32186b880a7023c020823701e2191c3fd861506ca04b43f6848b0f76039c01a83d906de11b4079811300a60084008834f02520d642288453089e18ec3c980af01f6045c128850a822f1174030805d0d2903ee1b2848b0306018402e80fb0712353c6e483c707e903ee0d78590815f018402e80531b5a0a8c3d180fb1b5e09140d54041806a0dbc1b28237011e03cc078805d061e099c14d8d4b0c8e06dc3d184a11b3e107405783ab0782369c040830d1b3200d41b7805d00c2366c074823701e2191c63883d908da023c0798041035e07bc33b85dd0e6206444368400815f01740308d9b01720084008834d0152029c29e821702b2366402081af03de073c36c80af022d099e1878035046e023c1b2848b07b20dbc05c806100ba00840088d9b0536352c3d18d9f01d209141a9834d01522e4c29e8551042e36643308041035e07bc28981cf1b561ad422887c104cd0d4e02e836f1a960f1c1b2848b00ba0a6c3c3430f806a0dbc1b28237011e03c4089805d01160c3c1a983570136369c1d983bf0afe3fe21dfc365004200441a6857910c90d5e21a836f06ca0174010801105360d5c1a68551077d0d5e04583650afe0f3a1a9c237011e00d4078830f086a) (ReplayFast.packedGroup 6 0x6b40788047051e0a4c0b68cab09f60b0c14b8bdd0007000c3338f551f4638047e18f851dc603a40fa83e104051b0e2a780cb0b86192c1c385a50bd6178c7ef86c297bb232c5ef46c3841a00b402786c2960f33fc67d46b98c6a1ae2582c28b005d2bde13081e8826b246c23e891e8197013c0418d03026a214c1898af701960d860908b02826b0d8409a84d70b861b8e03681e086c3340c2e18135066a0d8411c44fd969e0bb45834361809e020c090801f160504d6681804f01460d8402385c319fa13f409a806d0f0d13f62f984590cc104d602780a3069600b411c8c7b042a033406882410942013c051834b062a403418f8047026a164427e80030fd633cc089870308561b8c3ce90f710de2f74400c4e518711c0e3818c1c826b128427d8801026a1192171cfaf1ede3eac6f28fb11db2094c2af818b05c50f8e87b81170f3a0b8437290330aae13141f1850e96071ffc1498285005d2bce08b8b0305da2bca581cb050ba22c0a579cb4d0ba22d2a578d0f70f260b8417287b315e61fc457845578aae2e221f1c61d05c20bdc63f903307ee16c45ad40039f8a3d4c7d08fc11f7a3e0c6ff83e30abe07bc07080029a07013c05183610b8614ac1c385a710a60c4c10588450ffe400a67fc1f503de36fa676c12105290d862e18cff06c233b2361c6c30cc10d862e1825f06c208541f6802d00da0d2c2f5814c99cf339c48b4d018c6a1064145861299ff160467f478789a61e1a23dc47b16b933fe2e0864b0bd617b43308cfd047d078e27d84f50332078a67ec17319e70a5414982830585322e17282e115da138c5754b9b81461aea213cbbd084d2d06679842b16812e5e5cb8ba1177611ec5e44b97972e11fc23e8b9a95d32ba432042eb95f619043ca873b00a60baa610cf9905f23c4260ecc1d09d6308262bcc8b129e13ac4a2457f8afe315a67dcf611902375267cc6370c2533de0288cf706952bd617282e115e92bee57d82ed168133de14182f099eb2da45c583f716b933ce5a284bf167d2cd658e8b1107ee2cd2675cceb17912ba6172879505c21cec574805315d533c626987ae820b04140838612872313641c84cefa05a05d2676c5ed047133ae5d683f71741042e08584668c87190c63b4ce989a619e2673c90b08e624324a1c93708e6250a672c61d1035338e49f84731295336e66d894087370e6c7fc44ab879e0e6e255839b1ffd232e467847f1195338649f847f1245337e23f893499bb234423c88ca99b72494238894c99b3360c1b78ea8844f119c113846299af134c19b902b082620a432d83c91ffe0d6a414c4d30a3d003600688288b3f07f42cf4cd5871a3f0a001c36f0005167e1c2859e8b3314942cc4c9387da324a669c38d17f91ace30e86b2977b102c2048bbc99a3134c667c48d0f1933367d18e4d04563d52632c4bf124d1a8663286a099970b0c1474cc985820c02663c26d0e65330e05f84fe99830c943de4c1f8816103c60f4cbf897a310a65cc4d7087d1d4e3a98fcc996b11dc4a34cb388fa24ea04cc09907291cbe637872e996319cc80c8304995318c430981298a6604a2652c5c5066e0f22651c6230fd932861988442993b1b0436846b38b5e072c35947ed8a4a16bc3f647a58f4a151222bc4570f251d362d786b28d2711dc34944b588ee250a1e3c3c7071a1da43a684b48f1712243c54c95882e14cc42c469d8d3a0ff2442cc850c811ace31d8fd3110913be239894486d70dac35984ee94d7295425f8a6a992702247f44c8989b23222648cc910a1d323e261882a9917138c27289429497138c5254c898b8a21ea643c5d11549166e292859a98fb1db440c4c75898612ec6114c7383b2159227bc3eb09ed08161f68205213131c63a985988e2f10a438b881898771d4461d47c18f7e1f0262bcc571235317e62f891e8d2718843494c6f87d60fa2251c4170c250c3e251830e98d30e1418f83c898cb1d342594c5f88e2251262bc47512692fbe08e82928ea31d4439e805282ef1a8c686413d827a05da3f5c7eb17dd1ec619087b096372c6c2dc85b115092c6e58d85b314f530f61908052959330f42dc85b1159130f65fa85b3156130ee2058fca986f102c7e64c1b802e00b41a54b9997320c845d24bef97de131425d8bec97df2fbc25f8c20981b102c6434ad795ae16c42d98ab695af30342dc8ad68ba711f423f891e813f13642e4809f0ba5115622a842697ff130c25e8c48972f2ecc2408b9697ef130c25e8bbe97bf2574492847b12812f765f38c51187a313c1ac85d11f7d1f761b78a4e8db300343ee459197be164436c8bdc8193130c0644bdf97fe2f7c5fb4c118976309a5ffcc1d185a11e45ed4bdf88e611fc5ef4bf797ce11c461e4bdd983e11d45ee4be188ee120448e4bd7923e11e44a24ba7817e13da10dc25104351cbe1f4872f08d52e4e26284bb12552de612b820e95ef0d0418983a295c3400c06084fa957b015c8494ab9957216c42d98abe95732b842dc8c18949713945de4a0189d631da251d0f70b561e4c3d984a30fe127ee2728477022d278e09e84b693af0c4c1d349c5809a0292444c4c7097627da3aec4e30eb921fe31985350c2521e602680ed014921be27584e3187921b64368c4909822802436c4bb098e27e2430c60d0c062182434c869174e12fc5df4869897613145d248659386))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb8e1708afe82eb134c26c8b570cba134c26c84d7097219043ca873b062a0a0c14984a1022617d42e7811702ea0b8447e82e309c611841328a3682eb0f8c0ba8b4687c7138c67e8b9901910c5626984d909ae2ba464582eb15f60f8c5cc82ed09c62d1a171c5071e190b3e1438cee838f033482d417595ae2ab20b7c30109ae13645ac84d30b8615e457e824d02ea220c1478115052a403416686110c0a1284133816f044e164417141758006134c26b830109b22d642bc824d038e09f410880b7017602fc0ba41c78006134c26b830109b22d642bc824d01860334068825702eb13ec0ba816f051a047425082c3038e164431a8241082e118a0e3c4d309ae12842e184d915fa15e425c82410a5a154c18a86b9038e0b842ab8b35084d071e675867f038e2cd452582ce8483170c12087ba82eb05d46308292849b21341264b618bda0e1a5acc52b0b86154c2f683870b4e0c4c12b83a1163702fc13e43018006170c339830109a62c6a180c003060219cc2e184d71635142e01f850a96af25745aac92507ee24ca5a7c5c30a5617b42d34b419872334c62043018ce6000c2e1830116371984303855308bb11740bc817d010a205c081805100da2bce189802e8cff2b5c55685568603000c33983010b8605c454e867305762bcc25085c309b22bf425c81710af219fc5ef8bdd0c2a43dc67087950b661a8c16a8aff95fe2d5c23f8b6e95ff11f4681467f8cfe2b5c2ab8aad18a2303c6278c49071a17447e14aad8c2a190464f87950e760b545618ab7155a30f4567455796c22dec2ab8cd5171119fe33f86410f2a1d3c30a8b3505da2c6c64f82d515fd2cd632087930f662cd4271864320660fdc5ad87f116b12cd65af83f716a92bfe23082ed058e29f453f8a7b186e2a1257ec3a70a5a2bd61898552953b13642e1852b10a6154c189900d0f760e8408e8a9c90a7214c1c34af38bda0c0a54ec0cf19dd214e2e1852b0d8620ce00b802d0f7519fe67a82ed166905c613b823e8007170c04180030ce619fc0b8878708ba20547f1849d09e613c480c83028cff170c26b81210cc2182c14941bf91fa11f447b4171800620cc2e1857900060bcc02384d902e605c414982950c2218143078285050e0a0c0df85530942214c54e821704ee089c2c884f50cfe3a1c74183df15e519fe62b867e95e739cc7338e7b1d0e3a2402c8245030e039404090788cff3e846ff8ee11e4619fc7c14ad983fe0e3a54ec5c317ae298c2d280ed109a03ea434c6730d3111862308a8f09c6190a419c5c30ce61984303855310a601b240bc02d005240b406785608f632b6416c87eb181e2f9c6168c490b721ec23a4cb07149d1c2605d8cc28db316cc3e141c79f2e199c7ca4003838e000c04185c30aa6183c120c52f17de0902284c5c30a56154a27eca9d15421a5454f40f1894203c217cc283106503c617c866701e10b3e1678ee088ab1c2415741538a5a00b41cf8bd702a50be679182f91f41109e1708cf487c72bf42718afe84830a4c08c86d9005d08c660f8817184d071e00185c30a5a154a078cf2505f23e8a001c5790005032e3198b050c2502e657a84fc8007032c10b804f008e170c00180ed0be602a41e084591fbd000e06582170b8602e4429800309a619c464385f48007032c10b80030173013c04183410171000e0658853000603fc07881c717922eec5a78bcf17a2186426182d50ba21d220e3cb9710a603fc2a7804f063e011c04190f70f2a1cec67984a10db2044c08c8c1d0ab60b0c1468231005e071c1559025080e115448542318c2a085c18f833305e218d45a08869084e0b545648c9e81e3032c00180f105c22412078c2d910a603fc30a90f70f3e1bb40788ce10b6616ac17088af223e142447e40f190a603fc2a7804f063e011c0418cf309421b640898119183a156c161828d01e200bc0e382ab204a101c170845511ed03c687b87950e760c7c19982f107c618d43f580f08007214c2a780cb042e013c02385c303fa31ec5eb802d035a0a141a5828f052613640b68cab190e0b0c1c3829704220334068824109f62bcc1188b9700052bce5ef800284630b64023808b21ee1e5437b800319c216cc118826515e30b844574ae995e22bca175cae905d52f5e2e182130d860e1a583cb071b6232047944b8b97c22f5a23dcb9705c233fc23d8b8a9a0712045a94cff97760b845bb4cfd96da0b845d84c1d9f323d0410c8f8a81e310ac38140cb808e032c02780f101da02a41e084590b8617cc7ef46cb8c6a1b2a361c5a50bc6083214cc119005d03c6065804f010603c442983c10173298c05c836081e303c4361854f0196013c04185c3001a0d8460e84d90666321c2fa86710532332c67dc285050e00ba14cc00d009e011c04182970506045467984a117ba04640b6802f038e0aa414c42038406045a60eca63017621342fa867119f630721b0c33506c13076806902d058612845ee8c1c99f7298c036884d008e0a5c08a8cf302da04846558bdd19ee0ab414c4b0585122c12643c5eb184301b4330429984063d547d18e011dc63ac401b80e103ea0a62101c20305c2118654985d11529116e230845b0c25307676c8c2120123e2a101cc87154d070e50582ed141103c6361854f0196013c2e18211017a097c05487890bea19c410880d104be090406682130386) (ReplayFast.packedGroup 6 0x1cae395870e813b027411f4715a0c61c520cac0e303292e662d78c7c971311f44ac4421808610825b3c63305712d663158c728217042c1134b5783961fca3d4c7a90eed1c7e00b871e96ab19945a3c285051d07860f0802e80ab015402b805b1b092cd61ec83dd1e9d1cb62718c76872b0c2c1ca872d065515862b0831300d921de028843c8e7321dc20487389637103c64d40f18a6203c257fc4d708850a9e20882a6874b177c1d24afb82ca056c70b435387ce0d4a57ac25f04292bce26a844495d3186426586a295872b0c7034ad79c1e396c0ae8e66958739540ae8e5e955b00dc03341ed83da07a41559024878f12fc1e34a9d81ee04aa0a5c0f7029529c61f586f494cf0c5c1a64a4b872602d2442c44d09050f7e18683df06bd21be01980668e43039c390425d934225dc0ec89fc83cf06f412e81e690d73134617847d18a5219e02e85528eb30db43ac470d8b7a1c32429c5c7047120ce13081ec903b0f5c1ff4819898e1bba400c40908e622123fdc12120451fd61f583a08fdf235423e88ce8fbf2e141768b308fbb13541e945e18bc2169a3ddc41908cd1ec615d90228f470b5c35147898c2a0b5c26685aa8ee30aec08a41fd8dc207f23a8c67306051d0e30a84cd05b6327a231cfff08c51ae623986b90c8105460b681508e270f64226886a8e1f0f7c186835c8423084410681c50b25145e28281870a2d1086184836908420ca2386c52b0b4d038607080688e0f131435146e3870a164a36cc5a107451b5e0a19120834b037c0d290cb00cd1b2e261847d0d1d166e642863a83fb166c0fe82388d77184c21782928d731e5439d88768bdf171c2f7823e8a930f642a44271849209c2078c5bb01e10e4605183908b3316bc2cc459b8b5e166a345c4d5194919fe33a88148c8b1fd440e45e38b9a19122bac5a10e250f362d7881881b717243c4409781b6025a1e5c3cd0cbe0f2a0cac3750072019a000c54906de4014386800b000206522abc6170ee112ae25f868a884f0144806812487c7012403843d580a20d2a1e8c5a706ae15da1b0c08301120f42180c13108cd0ad609882b483c32c1436540fd897a1324433409f973a17445cf401f8fde12043ef400d8aea184a001c5c3000600342bc823d047e31ec13c801f07c60d1403885c3047e13640f083ab042e090435d8029084e17cc2f680cf07aa0fac7ef902d0aba0a8c662909f033602d40c6803d01f9007e00185c3001a08fc11e823b07c6027c0f084ab003e0d1c1b0409f800600341f185c3047e0c0426b85ed0a9e08741208387013e33ca28ac86f1002312227ec3e900d912ae1f185c3047a021c11f854f0be6087488e8660894714bc10e43e38b8608f411f855304e614bc295821485d718d425142e3909a17d2120c23d047e09cc10a416f8ea21b5a0a9c17d02f204640a9400d84820034236816f0006170c17583e305c62f7a1f1c6710f0e192c255851485c7003418082e3172d0bae00683010b860bac5ef86710f0e192c3fd806c85d705bc18085c307c619c43c3864b05d50f8e0068301172e1fac30a8bdd0ba60b642d585b9124d0b7e2f1825b0be900362e1800d0ce20c0400182df1fe23fe419987a3213a3f7a16fc2df0b860034338816f06020bae3fd85c30ce2308216fc00d0b86192c3c3400d801a09060b78121000605f2115c3350826110a101c5b90b662d9a078c5df0b4d00360b780030b8603c41e9800c82a70214017400d8602003411540f181e20034180815304060ccc0b783010006170c1e7909901a2105c2508211043108ae6758b550f61080e001830102de00340788153201a153c10e82130406128410c4203838e155a0a9ca9705c22aa2078c00d0e86170c29585790aa605bc00188dd0456054c10183450b86192c3308301070a022467d84a10a56170c2f985eb0b4e0a4c63d8113106203c412082df14ce293c5378bff0e1e29c216fc265195a3d9a120cdb71e7e3cbc7a581f30fb903c65dd8ba1179203c45e2422b84560d2c1898852845707842e1864b0cc20144429829502f617ac0578ffd045508762e188328407170c1e740f197fe1c3a04fc5c30aa6014410e400d801a05bc00185c3079e0c042e1809f0c1e0a0c2a9831f05d5027e2e183010af205bc00680f107c6000c5f784a105260a3c161806d013e154c2968241010a05e204fc113063e33dc31a86410f2a1cec3f5820309ea10ac381867e801b13f41c283010c821e54822857901e2170c35c860f050a0a1c1418553013e11ec383800d0db20b7a35cc4fd01e205bc00185c3052604641e983132132033c2abd02d02f113f607885c315f911ee0448af281e30c040b785c30c9619841f180030bd60e1c25080f1015e05e2078c387070a08ac07884fc845719fc3338ccc843b170c57a87ba840719043ca873b0406155c23d8a9e843308647c48e4104463cfa10cc21d043208ac71e421d9c66087479a467f9ea6392c1158fa08b230b941708a768aaf19043ca873b040611ec27dc2e1151d11ee02984e31585118651984c914690f8e0b783010006170c1f18417084e1b8a13ec0b7018609f2213c5c30be6198484e83e906660f4a12bc2570421105e0688b1a84b7095c12d85a687c705bc0f0c64b0b86078218ac257041905d6025902e82df05bc26b83010006170c2bc8a9d02ea135c2698b9708f6)) (q (ReplayFast.packedGroup 6 0x18440db47d38fb20b843e940e1a0ca1a1c0704d2587b20d72691c6110885058609081609a43028c2e6823e9a3f172c67847a98b6a1ea23e6c7cd05da1f4a259c4bd096534760c381a68e0b04843828afe9893044c2a64abd89821e8a0fac1f51b8d29de2678c4893e30b5416b8994932f29dc16e899686f3148c1bc416189ae1112046c161011905964f884eb13dd05860b0816502b638522b9c6710be90cae1dc803f06ce0c242b987150655275603e8abc8db71c241ad407f80fe01ec0408e3a83c30bac0f046d5881e2ec22b3c5cd1fe102c64e989df13aa087c058454787b20f741eb8fba87df0fbc27f43798daa1b6c36e854706f207c42b343c5878a1382421c4c51085063e2e085390416169a0c5c18f031606147454d1b8c2a441a36cc3ed0db11ee63dc84cb0992277a68cc2dd1519345e80383e0924b2e2c4924041879e01041e446f58dea304c2dc8ade8deb16dc2da8abe821f0fb437a410982aa0424087846a9733185c5cc4d03933616d44d14be3939e13045f14cdb88fa15324ccc13102211e66061879887330e6417082ed13312ede2088b189033068c40c4761976e17445dc43b18ec2256a004c5b107620022086c10d02a9335e26a8754953b060454e46838b6a1a0a3e5c6250f9521560738854963712fc58d4cc78922335a3abc3d90ead328626a8ca080631714018486f81ae21ba429c27710a505c62e38170991f192c5c043a58b760e92187c615061d02c630c80b08bfb18642fe42218c2a0882361c5bb0d8531f62e3824083c70fbc0f144b5896a255216fc5bb05bd317e62f8cda983b14046474c0d897a3032340c5c50d012a7606c8c1c87c3062454e40f387c20eb428380f3198e1c425efc04f06260f041a64915922a0db45ef4915922a0dcc1bb8de8922b31f47d947e58ce21f92440c66f1a051d863b089148f531314193847d0f5112c62588385110134562e3814c840f43ec1034d1389ae0a9a0fcc1d903f1344633a882888af115c31d46a18982050c35044b388163264259811302791a0e26486828b5718542d54d0f8a462d62409c64707e91db630b85230b6a1db44094d0d8ce2134428d4aa78b5e16dc55347cb8a4e1f2a37cc2dd0122133437c823299bf160c0014c5f98be11e466f4c5f923611cc48e457f8afe317c49c48598a522162683c4670202089a682c2bd0229340e160828f0c0a192267fc28121b533f680c87508e6f06ec39b4cf58ce629322cdc4090c42166a000c3d9000133be0c181a6999319bc664456f8ade20ca4d5c9ab130a0b4c4c149ab85b20b544d54a9785ba0b5c54b4b8987d62e22675c3b31bd52e7600b802902491d2e028874a8a0b0f94282844906ba2e742414c6787c2319a38bc3270e2d198e335866299ab1d946384cd3809a029a639c65f18e61ed63da8292999b19c45264c9189c63242568c5b90b6a2b4234bc50f0d2e12c2662c47d18fd330e6618cc51b3e07c477b4cc583ea07bc6cd4cc39dd236640f98ee4901b171c4064cad85ae31fa652c31b074d327e2e286711f9d29363258a4c993733ec1494c8b864e00821a1c3430039321e32e83d297130c4c84c49cd85b60b4c4d8493d899627322accb89127911be277895d128211bc4a644f7832e13da277c55909de24e22acc47d0ab13216493892d08fa24ca640caf70b4d1c063e185270e0131f65ef83751be9299e2dd838714ce164a639c335068e10ec5814af3866e2bca638c5cb0aa530b616c85569823048c1494bff97fe30446164b9b8b9a2e6a158c60f0c020ac2630c3c113ad05460818150900b201443fc2e505da23c2430c65d02f90f9e1b783e68dfb40940f4457387b20d9c37e400d8ae60032234c18708d10a26144886110fd314e1ee8255214503860f980e098a3037c0334c4f8d8208da626c6c107f91d5e1b387568de7061412386f28adb066409b43e781c601a21a9c0e904a607cc1b7835286c7157c18483e706c515a62b68568901b17144064bdf86ce0dbc6f645d397be04d609a85d3090224e25dac8d7165b16e44974ad78b6a233253ccbc708fa2ed2470c8e116020bb45a448e185ca0b8457745918b2229e41768a86911f1fbc46e4799960a1e62440c4d90791087601681c1043a0d4243ac5770b1121561ec850d06da100a40ec3ad10390b1607182c49017002c1ae4807832e4172402d06b11c1109645e88b10346223a1c5c0ef00e90b2e26584cd17e5073e208885882a710242398424810b172443a4027840202240418087010a024471d8e19071a050c42a40258ce22cb200dc1cf15ad004e00d8083004e004c01284b90596054c40384bf097620141c5880a8597131c26082cb07162202624c4910f1921d626a834106c11dbe04180870edd218e24881b681fb03f443a84bf10c502ce04180870165311e1c685b118e212c261ec61902ed30e62e68fde811b023472941619c463acc0b08e5c985f05847124c21847609f260fc089010e1cda2cacdbb0b2a372a60ec15d034d303e302828e97cf171c43d42a589aa0d0415280da97c316c426686a297bb2f7426084bd135d2f764d884cb16d926ce4d98b7b098e26c24d9c4c1097626ca432c865098e13045df4bd787da0e8207fc087011203fa4ffc23d01da029a444c88913fe13046234bcf98f601742d34bc985ba131c3514bbb864e0f325ced0630e8d) (ReplayFast.packedGroup 6 0x2f84260892a986b227c255889893df27bc2608c349aeb242c23e89109ae7228423b889c8b3f0cf42cf4d71925211e448c4a6d94b612ac53647258e4a000a294c529039d35be4188cf282171814250810a916b22dc3bb88b49a6f011c418817c9a3307643e54cd5866a32c2419c267106617d25cdc40108f62e6a5e5c57d179533160e58a8a9943131c42d4bc98c0a042a152c31f0721036e2d98bc8810b036c04282a48eb3080c54a42a597e60a920b5cd1902d5167e3ff859f18e2183c60843438c220d0a010c47d0041037e07387588003037c00047c98c961f2222ec65908b932462098ca0896312ec25847178b6a1c5a380c5d10e011a5e25d86968de712ec64844c389863312072c0e50de5087600b821c988f12fc623475987b21d622cfc23b19a90e4669b859f072134661d885af0f03228c3c089128ec701443b149af935e0b5c68c49af935e0b544c4499393260b7416a89b89ad30b5c4c04993952a0b5c4c94d6785b20b4c4634d639ac60b6c16988949ac7225c16b88f0969b23dc23988f8938f358c5a682d7138d358e16d82d31371352623c894a975f18441468bae86a301441a84cb588f2251c40d894a844f18c42088489044d30be30982f108660f52431c86303a930a623c890c984705a45fac7d31ade1bc25d7cca106870a146a7834319612dbe5b684bb16dd26d663a8c288dab1b545d74863867e0cbc6a784df10c525a64b4896d05ba282a2fec40b0bf905ee18f817a931f263c4da82dd1521263e16a82d7131d2fb646b82d511fd2f6e65a8956966f135c5ed4afb92ae131c4514a619a9224ea528cd6314c2131452849e9866e348a4f3c33d0fa51a8620784eb0d4127866ba84cd1ae52396474847d11c902c610f80b1099a276e2608bec8597279c16589da92f325e44f484c913b925e626584cd17e902c6328821f13c202c242fc979099a295a3c8c4890f211d763ae885e954b2a9416c82d315252b0e5618afb185e3ad2404c80917e212fc6114aa39ae22a8a4f2cb3713c92c9630f8b2498130bb451b48298ce212444144bdb82421e2a599cbdb1ace30224f2cd6913c9279e16589e693232ccc4c882d715252cce16e82d5136d2c86599847d164125c64b885b112f9349e01580191a4d35be19f832f196133f619385fc99f70b54464410b8c22042a52ac0bb017e33ea421c84314aa131c4b84b37899613244ec4a85966e2a0c2d78a84966f16cc2db8b368fd32a9c3f48bcc96270a1467e499d9ade2c4c266899c9adf132c264899a9adb35bc2658d6c92f725ec2668a58964b18843118b2497a712fc2628c44955f0d1c19a802e95572f4c55585b1155d2f4e2d985b917a52c5626684c1162935d64f984bf13b135ce2608c0085a30a04168496985ae0b544b44d7185a60b645484c1d820215b2567c4cf093d20ae60e882b097a2b3a6b0cc7b1ac130ae082812496972d2c60584c9185535be52884cd12e535b626489709ad7172c11f4bf38a5a2fca6b0c1e904b208e2640cc7b19010c0631a83009a9718d42088d6097e714bc6a74b499a96251a4edc4c913b52a8e55182d516912d2e26184c517e52a9655282d51695252623b89489aaf40546804cb39966255a383c5b50e0d26ae4d58d5705ae0b745434d69899a2fc2621c41108d5217e42f8c429acf132461442118422165a6b2c2bb07e9358e26184c914a9278625f89e0974f02ec5d34d618c26196421f4d5f85c22f1a63bc70318ed357600b8293009a31f26adc4791171353e0918d4e9aaf0b6c4d54b7b897a130c5bd4d5197c212ac4f0487790ee10fa40cc2db1031040e0818154840f12ec10347fb85761fea37cc5b90df1353e08d802e9a9711cc49d4d49899612f44f94bdb898a130c5f84b958346081a4dec9bd099a2e524e5c103024917e62fc8bdb1395351e16c85aa976f121c5db4bdb8bf2131c5ed4d45981a1eb40ad854c9a870b742ab4d4189aa293229fc40b0a7d34fe3258a229a7b16d46564bd98ce22f6269dc5b50b552f66268851e920f0b542ab48f391e60b84483493d8cea0c0a0bdc4d902f51d4e49e89cb099613045ec42d184020b4225bc143081e1d4a168c38d081e050c16884b69a73131c68d420788ee081a3a9c7530ee532a62088ca8840b13543098205085a0f222ebc17d009e175a675cceb075a0ee46ab42af89ae0aba67fc60d0aed33f65ce829283c303b4055405f80be07823ccc05f0f311cde02f87369937017c64d4cd580be3352094c05f025132a602f8ca898e7017c6394cfb80be33f2065c05f01951d9602f876488f7017c23d4cb180be33ea581c05f16052c1602f8b0493c7017c658412d80be04b23a0c05f0e81273e02f901881a7017c069402f80be00ba26fc05f1f91081e26f82068d8f0b5463f45f98996130c4e745f78b9a2cea010c4c9064e1ea42fb85f90d8e00823bbc6830eed05ee051839102f60e144f143d18a620f4249ec4bd127914fe67f853f00a534de2e680a3047934d630981bb80be06ea699c5c51fe10a661989028823b017c08e82989a63040409b4ceb99d6354a697c309065134b6267849c9a57172403947cd8b6a12aa02fc05f0f99348e69182928fa70484378861115fd0abe09086f10c2210fa030c5c50ee9017e3e9806100be0aec15741b7836e0a4a694c61d099a346a693c12505251f6614f8d88836f))) (q (q (ReplayFast.packedGroup 6 0x206c4c741c38f7a06ce4f0898f0b5504e630a89690b56236440d89e0815b003c339817101f2156c09c8699015904e63398cd7002e00b438f8b0308761e9a056c00f01f21ffc0b88079155e03e40b88079118a19cc2ad8cd7001e1f3c3ff82c105e616242aa80ad149a21dc3ba843f005e17c42f4828d05e2220c2b881f51aaa06bc0d986df21a21a9c37f8271039a084c10c40ad82e20b042c480f90ce6156c66b800f0f9e0aec32f843b0526181430781390742084c05641638bbe0f4209cc6650ade03ea056c5770bda07d410c81c2801f003c2368914801f03e40b8800f002e00b458186730582245424f8437027229340568a23074e01b2056cd95001e00b407c8171002e2c0c48a84370582127c09c8673149a0a141108589085e14d42aa889d0d7615a42f8861b0ae2106c0b1841b0f82005c056863b0f2a1dac19587c1123508862e187f6801f05c403c82c101f22314007846d163211d2007c86902e20b04007849f1229003e0b882c101f201e44568589118a1ffc33982bb099e29346918123051a353c0948139015a003c1108025054613e40cd8213094e088c55f832315bd08862c486570be2184c2b8841b02c7230c490829e8273365464f400f8c3a0c1c33984cf149a04e43e080ad044200941c98311016a0a8c27c819b04d6084c07b804500ae129c11181b11b22003c63f86bf0592058c0a44221815a1f042c4861d0c761e543b581290aaa195c2f885e90c260c742b8841b04420cae195829f06ea07c42a5429f9b3e07bc6ce422188360e1409c8763053e0882456c5c30aa6183c29688ac83bb29245078a4f12de133416e85aa836706cc0ee82451f450cae195892186de031a195c41b1aa636840f78dd70656376248dc46d0c761e5c3ca861512d231fc5f08a6c91db02340f88ac291b325f4536467982e20b0407c849f086a19e2462c611082622b66a78292913b05c416080f9093e10dc33c4171997a05c22f0c37706de391a1d0c5df0aed0c162f083a082e305c433a830501f205c414784cf0c1617c433c454f8a9e36fa440c4cf0a3d21d62f488748ec733641ba8762844328a44b58a09145628b451284cd04411f662e28d888d6b2534275895482e303e414782950c1605c421d87750ce60bfa0b8c77102e2220447184750d6905c607c8295051e182c24f8437167617c40b8476386ce361223ac47512491ae66ad88c288eb2e2c23a40f981f219be339807504f60c0a07ccb130ee219cc07c834f0d720b0424e8c5f0ec607d4337476381f22c4c35c82c104ee17b418a80f08d7319cc2dd83f5060a0a3c2f683150d7103c6078870d0b111ae630785a68cdf22bc17688ac8a9f0dbc7b542f59bde0d9c6fb40898b4e165c04481ba82e30b04337830481f303e40238171162632f4418807505820a4c05d827b093a317c17a82130ec50d3e332830283eb07d46578db703e63cfa0facf6703ea3cba143c051185503e607c82c1093a317c2ad8673069e1e9c25c8771162615e40f588691b7a0c7c2a78293050e04e447188931aaa220c3ec81f1118622e435c88b68a9f03e4160849d18be156c1a787710af236f42a7805111d9220e6db836f1e950f1646c81d911890d3e339830301f20b0424e8c5f0ab609ec2f8815f0972220c18f83c5069e0a4c086801b1152226c35c889c869f0a340288d27069d220e07c82c1093a1dc46dd476380360864448471780a20d3a07cc7710ce60c1414782950ec617c42f68b550c16181430781131106198407c888110e903e625c849909a203e44918921123a246c38b891891db18dc615489391de23b444988c505ba35fa6dec49d1b772454471424b8496094c6e94d559b8e0dbc7bc441b9aaa106a6dccb2518fd36ce4c9885a9b630b5c35043e987a60fa26d7c02b00320492656ccad05ba231a6d6c2d7118d369e4b48c7e9b4336d46dc8d4d1b5a36cc2af832a9b3f36d41b38db281e73d447798f471d8e3d5c25680f29aab0dd41b78f749aa7354c1b38d549b3b375c1b38dd88b2b16546e242719bba09c47004079857601e26cdc83102ea348a6cac4f906ce14621f9c4cf0aa20cd41a38679160610e42ad40f981f20fca1a1c43906620d0a23ac95d08ea2532581c2bb00f22c0a65ec83105292b2e418817508830a4c30884408403080456540f9997a03e26a8c08301120f2a4bec97d05ae28f2445c88b0ec71d8c14a4c0b864e361a187c30f14a5300e0188bd39ffe34324edcbd3180612ec60549d38ca235444ed89d29b2711e44a34d919b22133425f898a9b23261c2608ab49b1f363c26684bf1361363e5af84c1135931d663a8ba5098226fa6c5ca8f097a2a32634c975097a25ca4e0c9c109822ec22ccc76b208a0f3463485989b130e6c3f24c4593fa13046224c5d98ba04a40654b15962a266c25f899e8e2f102438b4b2993421304594453f8e7614fa6c3c76b0e76150c2fd84289b0711cc3bb417b8a9a014c089817a9b03021c041823c8f6b15340298113063e1ed25dec4cb17790a9629282a5103535fe2d9885a96b317445ac4d518b62354265fc5b1175131d626684bf138502c632680b0936b26d463a8cbe9afb16c4545422b8456348c1a38b02859b011c166823e977b12f44e146d5977a1b521a1c343052135ee18f87d29af318e42c18c5e9aef16cc2d888cc986b11b41574be1986a) (ReplayFast.packedGroup 6 0x16d42db8a9a836b06d41078aa882a7054c0f9420f836a083a18bc68506ea19f2187c5c505ff0cdc3ee42fd8fc2276a17acd290519061e0c388a8854317846ac4251805a094214fcdaf0e2d0a461a38cd4851b0a3417682e5167d0a3657382e115f109fe61985d118610806619820116ed094629b8168844708f40b9866084330db41bb8df8841f0b6c4ca41538a9a054c5688bf883e707cc2da85b7156107e64ff823883e72b142dc8bf083cf2ef44e041dd8ca60e0441641cf8b6e16d40e6ca8b05da29ea0e1c5b7165906d616e82d91391061e4ae81a3122d05fe325869a82e3243c271891082d316ec361859282bf259c454894d12aa24144b18933096e23720a7cc1f00bd047e5c782d515b9043616e82d51129042e305883105250026337800881e3121c440407f8cb2195c325806d0ac20fa2035c9f1152e26ea02ecb9105da2ce2007c12d18fd0026035800f0576017403f80f10011040e0c08183016a40f413540f19a1a238c27885611b29002603f805d00120b0400780f1094204843048aff023e05a2078d01d0ba6156a03fc05d0576003c304864b0bfe01fc036405d8012017403cc4d900c1017600482c1000603c4004805d03ce0d240af81210bad0176078800900f2003c081805d0cfd040e007800901560b040e640f1801203c4160800281e3002407881e70692048403c8673144605f452a8a6281e300240b882c1001e02ac49e84a08157104465b400985760024036864b11c636542b08b8907da0ea203fc72f00560e9a031c47f036a088a02ec4f309e2273a012c9d913ba261c4ef8ca31335002603c82c10576003c02e80250526070c0048d2b0215002616082bb0ea20174012807903860a4c13f828505fa0d3c031807f0aa2057c25c810d063e11b4131857904ee17b43e7831501e2275c055800911da224c452889b114e227c31585270bf902ae65d80ab0206187431d879b0dd2224c0fc88a482072814503817f135102ae4b4829f12fd01fe30780ac80c70aec01282931792003a012c05d0ea20bf403c82c10576003c089828d004a2c4c03f85c91a56057c25085d304ee17b40318219063e0ef41438c6d0b2e186c3228893015603ce17689048157185431d87950e7610ac49f889b119e036c49c407f8ea2003c160807905fa0174146802500fe11b4213850905762c4c1a7811304c615e413b82750be217b43d3827b105e154c25c80ab020614846528187029e077455580f3062e073c5f48b1117ca18ac0ec8290839f187431d87950f361cec36e81cf16b22c2c64c8b0c839f264442d414f88da106c00481f103e500264b4814f0012216c51f82ed1459061e2848553194a11b4675814f030e187431d879b112624c437481f8830f305c58e8c1902ff07642ca414f92d2296452d8a1114ba16cc18740f396120bb45a8407f80ba003c16080790ea20bf41468025084e0aec031c5f10432154a012c529004901763a882c10576003c2c4863104ea17b402e82930c22183c373857680bb1d4416085ed0b12003c31882fd05760a3402e8063193e335c250831c80bb199402e81cf1739018e3a882c104f609dc055828d0be21dd425c85ed04ea162400786310576111c195846d086e12842888b130692349c28085770c1a14c4235820f074e053c03f817f11c615dc298828d0206349c1d382c10576106c0c3805904a2224c15082ff03e2018c59a80f30d52199c3938f4506c63d320c3c57705ea1a1420d8d530a62061c1ed805904a201ec06c83a70cce0dac0818d97095a37f2195c631063b33fc3188d06862f2c3c1768b5a85ff22fc45a88c2853f25c442d41f3912607cc0ec88a485230e3438041f3912607cc1e2829103b2185437c8930852325940ec889284e30dd41b78f9a83bb283c0ee85b9149108ae3258531039d088e465847f0b560b5447b42198c1a183c3008d07052507362508170838731cc11541b79186120445e40ad8b86154a012c5890f4e10ec056400f804a003c4188075008e03bc430830281f337741b78f9c804b03e400781b7004a0b040e182c119d90096007849d093e04841cb804f004a05a6090816906622c0c1a14025800604841cb804f069a0c5c3d886730e3e0d3c378860b0c0a21d401241b781f2003c0e681b683cf135c26c8348839b19cc16086490b0217fc3028c89052204841a441b7801e06dc157800f000603e43398c5f0692156c3aa41b781f2003c26b84d900060d2207cc0f9001e06dc160870503871e0c24c41b7801e1f4c24e40f98ce605c407c800f0e0a34442bf855b05fe19820b8c2bb1b7503e600784d709a612643b8800f09ae134c2bf88e318ae13d47dc83751bfd003e07c81710582003c5658acf1b3504e64eb806c825b264c3a6898e8037006c454400f801e05c415d88e2815b0884456400f81f21ffc339817100f20b0415d800f015a11b423a86b9099e06dc091828d086604b413b8853144613a40f390cd071104b63398475099e293435c846d02721e9c0968588827301b418989d71ffe1f92096c31f19ae04b43e7861b196a23744b188a91266072c04883771a9902b6007831f01f205c43398079058202b424f8439086a0fcc1498a4d0c162ebc33c8a230b5a04e449988c311ba258c35a8967115224144aa81cb02860f1a09cc61d0c761e543cb876b0272070c6c885ab1b66)) (q (ReplayFast.packedGroup 6 0x14244d5801f19c2232c2d984750b55007e009859b0ee2004428489ab015a19043ca85c3003e01ac23a885a80d71dc430a866502be0f9c26882e10b29007e30e89ab1ada194c63f40118026166c3b8801f00d602c423a89ab0c3a31fc18f86650c821e5439d82e1002101ae3b889ab1ada070200fc31f003e0d142cd8771135618742de852b002640bc058806b08ea31fa058c46d17b204d2035c64d0c961dc431c86410f2a1cec03582f9080e108c45b406b893a22cc4558883045a08bc07c82a104b644b200fc59b0ee226ac0098d6d018216aa009c5790b06166c14180b10526048c08d8509010a1dc431c80ad0eca01ac0ee8bb71356007c00940b18b361dc44d580850162054c2d540b18372166c3b8808501620b840e741c18ca616aa0dcc33d0b36192c141852b10721dc44d58085038233740dc85ab1b1e0b8461489bc837316e448482e1037107064d581c102a6216a0e0c1cf05c207020e7c9090b7223220e0c8c7037316e447a41638b36057e3b8863919e5054e1d48d8e818312a42dc8a3305c22902035c2830c021d940e080c11081004651a8a31146e11fc029400f801e166c035801102be058c0a990f70f2a1dac0dc89af118e0b743de8327135906e687b87950ed60024113899104de231a0b1c15f0c3a073c68d8d8f05da2c520afc61d131e278468d815f05da2a0c2dc8b16802325a401280090c9a12e46b6885f054e0c7c113801112f5057e5b185b91521009630e90f71a361e5401285570b6a28420a9c2ed0bc102c63ac82031af901ae4d5859107320a342dc82f480bb16ec0b1400f8162003c37a806b00ba2412096c315169d02c600785710171009650d85b914ad003e007859b100a0094096860f0162054c0af82cb1ada26743f082ed03960e020afc61d1a3626bc1de85e082a7263c4f28b4910b502c633987c10b5a0b7c29485a70b9e073c5a4831d022e13ac1688acc804b00940968804804b003c2cd88050012184414288630c3a02c40128651131e25a44c887e10aa2072c26540258c3a0092058c1cf17b618740e7863b11fe1e54176874f06d61f7a012c2fd1a35003e0078153004a0a4c66580090ae206e433980b10afa1ee41c1846d0501009666580090afa0092058d0f3060500960a9800f0526041c6658571022602c430e80250c6e187432586130a42057c2d589af0bc2263c1dec969132200443f082ed064e33120afc1f30c7a20043ca82d10ed62b346458ab282a71ffc00740258c7a1e543e08d1b135e263c4b48c0b0049017602e82ed1351017602e861705da2c9c3508b2e801f003c665812d8afa0022024cf5f1e6e07c46e9400f8c6e0a4c0a9859b001e136c402849b08de0494024855b10420ef2007c59b02a60a4c31b8123199619cc218800f0a9610bc0af400f8f820bf4096861d095a003c25b4431949a10c4333c64b1a69166e2b8880482a70a4c0898667199619bc092804900a20024058838308da0a0430e863b0f2a1dac39d81531b4e216c4d7898f13221ddc2cd826f156519be6658a770011199e2b88cca8ccb28342d98a4488af188422b41c183821d9406181e88107020c63e46539aee230217ec843107a0bf40e58d90850f2da41c68b82804f14ac14385088027004c42d80268c930fc42c4837f07a500360068af68c631ec4679454b8a96230a048c97f14ba024450f462b818e370c0f78dd88c472eb45e8838d17890b263a790450d460b2461b461f95b60b545c6461b88fa22da302c26f111d12b62a5863b0f2a1d3c45784ad143a28645088a17071a1812256c6c7095a29aa2cec82900110b26164859c8bfb288451d86230bf9181650a8fc7142d17f651a8a390f5228ca1b1c85b06c6346a2f0c99705aa35a22efc1d916fd175e2eb89f9097e277a2ebc4cd0982301a2b4c56911f9009601282dd05ae2a2a294cb130419003e00781cb0a5116565058a39147a036c4b645718b0600222b7c2c3111507ae5a381ea8ad311dc47c43f395f62c0459889a316562e54591436b9a060dac57742d18b6e16e45fd412d91ba0fcc16881cb025910be217855197b6072c46a847711a1152e45e8477117114a663f84cb995a224225bc98f107a216a256c4bb098a294a240cab50eee2b021f9c06b13c20fca23acc690982132c52f42d180d60b4450f443f89460832168ca6f12fe13045378a7512fe29a45168a3f05a2297221acac90b7216cc0298c0485030a044b1442f8f822f6c21787e1129110be4ad87f30ed21b4c47e88d5125a1dcc4a7412d8f820bf40af87c1164a04b46dc42fd909e0bf441e42278ffe089a138c2711b390ef66d78b9d0779106e7ff851a860b0c140b443f3982631545c88a031672312c56f82d1187d0fb63068537069a110a013c88d1022215c41a8873004e221a140c8ef120a0a04477893312ca25344a0862b0a46102467e43e9841607e21f3c3d3009a02941e480bf0e39087e30a8c7f0c7625e410f87950f2e274a1e8c03707cd0cd619a8d4e853b3c947c28e011d620a747d143539e363c0478683531b510f1e0268124878b0294076832a877b14ec36743a985c231d21d0c5b7130d0e064c184cb15190d3e1a784cb09822b021b5cb2b0dae2c8a1b1c61f0c462c821a7c989097a262a1a4c8d30a9a233a1a1c8d5098e2242198c3dd09ce045a195c84d0ae50c765688c00841f) (ReplayFast.packedGroup 6 0x25a42f08d190afa2a4a003c15b21ee1e5430e825d000e03ec48382ed130103ee1768284800f18740ad825d02a600241b285c521ee1e543b583ab0c7214f42688073000e0e4c18882030b9e03ec2be864904ae0a4413380b50712092c84f814507ba2b6212ec9b913061fb44b64211a1ee1e5430e82110982155c2d585af152908465478b810fda007a101d0f70f2a054c1768599134d056e00481530f92056c87b87930f661e6c36e857d042217742e7825d05ae09d43968a390406343c5c34275853a2baa12ec61d04f6148c2b2825d0e5a0a644cf421182b6054c32585bf0ce61de4004857d0f92193c87b87930f661e543a7873b0c72084416e827511aa0a843078293111e044c1a442a1826a102c4d74275a1ee054c3e4815b0c9616fc33987790c9e00242be821105ba234a108c7930f661e543a7876b05220a8439685cf01f609d415387e7070a0842153c5fb081615144c481cb12e50a864c6897704de27f2148c98b12ea09bc4fa41358e5a04d43f342859652131c25d899e82b70a1432590f70f261ecc3cd86dd0f2a054c03080090972155c2d5857d02b617742e7829105da0a743968b871a1e28e214eca371a1e2dfa14cc9f51a1e25d2148d0f70f261ecc473872d11d1056e87b87950e761d3c3ce86e502a6192c03084d50522233c87b879d0dca1e543a7873b0c3a185c46988d508fa336c60687ad0a7e056c4c1429193022a0453e8a7f08fa0a3666d8c0d02b61eb2142c7c902a50a0627289ec84f7269417689b684b715f44c8422f84c61be20a9c22f02a6018c129c2e111fd08be007806302a6244a035c06b0481054e0a9800f1ac5077627581dc845b18846c14227864e10a2110c20f0b6e087e1708a8a82a7054c007821b92120b8447a4153801e054c69d40cb8a62032a101c9a105ae2bb20fec1131b0d07ce209829883e3039c2344189831227520eec40f188d07362ee85cf03f907264ad8477129507060158119193505a618c872c823f1a541d6805281f3124428f400f90d21dc400740258c723212007c0090afa009431c800903922fd4007402581f2187408f88bd0c36018c0128a5121ee1e540b489070bf905a65088777142500960318a51004a286c16a85fc823f43dc3ca876b01f2018c31c811f196618142ac411f81f243dc3ca811f02d21dac0e08ac716e62d2c48341c184de29f41768a8c82d343dc3ca86830ed605a45a58abb120e2d920b4c26f0399047e07c80631666047c0f98ac506c60b545b8411f80c603e4599861d21ee1e5439d81c106c6047c089854d039e0b545be411f81f2018c599861d03820d8c87b879b0dba0a4c30f860f050a073c16a8aef170a346408f8169070a1a545be41cf95060bb454841c1a1ee1e5439d800906ca018c3df81c1063a153402181cf0fbd03e60e481dd09a6074449e827b01f2065c4e783eb00da17c467441dd839218e400741cf86621a541db839483872ed40e18ad6838318ec3ca873b03e6014c18e85b7090106e636d84e083232094170882682c704c415941358b9e1b8a096c3591c8d01ae026806a822f16e42d540c7818e18ac6da40f989a6200a046c08d1976086c56140c1924e11cc49440b181de08fa056c25303210216216848719f1018e31c8cdf0025009e0368612802718e40098283002208ec3078c710522160c004856e8027004414985710c72018c0428583016235744028125020e009c00882930162357403180850ae220140928101162631f42e585791ac2160c418801318e2180415c4013a1ee1e5439d8107100a044c31c831f078202b46558645060210ac38180128163018c2c1808500220a4c2b881130af2172c31c864b0a56142464f85e3063e32ac6658b13026a20c46b0814f0c82191427a87950e7610ac3818f531f063c8c6ff81f10849018e00882930ae215e42e580631aba20140fc8c7b01622e7429782210b0610ec21c883113ae1e340608b8b08b220e2060c28f052620c421c843b0ab630bc51182ad0be617ac14e81f5084a0d4a058c06b18f9018e00882930a12160c0318426815b116464f406b83f2334c05e821480c7142402885cb047602141f48334804f11b41808c5e803f30245134011802218e466f40118af2160c0084013822e19043cd86dd0c3a1d841708b7516d62d4c2b18b728023166c3b889ab00260044284801f19c2232c2d985ab00c61d4a00fc639002202b429686010c1a1424009859b003e009c60184a10602058c092804d08c60f2a013c6390022007c28480130b361dc424e816310622f6448a89ab0bf216ac01385b315120b8454c402796b60b845cf401f8b361dc400989ab0022142431c86410f2a1cec30e821f01622aac56483210c62044c2a68ab50b663012008c06b0b361dc400880130c72009c199834502c604940838301003e1282013c639004d02c621a8ac900a62ad42d88ad280d7166c3b889ab002218e40ba831f0026127462f855b00d6058c0898b9d0426327c32087930f661e5439d84f50c8a16ac215870318ee3c8c7ca858f076101ae31c8771004f109c679401f8ce213441a285c3078a106c1e740118026166c14186390c9614ac2de801118be04d4175867101620b7c60d843f0609004631c81750022004c2cd877119e616f4295864b004e2e7431a8c81025a12740fa40118b06004c2cd87710022)))) (q (q (q (ReplayFast.packedGroup 6 0x52601d84ae80df10e47b48f6b06ca00ec1da83b9075a0edc71b804d19a63be40ac816d1d9601bc7fa8dbe80df060407384471a1200e40ca81a50d0e1a3403786ad034e141c7b88c1d1d42113c0a4814b05a63f72054cf6b08723da421b8367015106866468688815300ec6858919093e0ee471b804d17ce02a20c2c56d1ee103be1b8872b10dd03ae01d8ff4816f0ee434e850a812f313c368407f86fa20c2033c1950d0e418c3ab8f6a800300047b5403b80760f647b5403b80ce3dbc01d8dbf1df21434162803b1b7e00dc794407b87ae3db201dcf6b01d638dc0338f6f012e01ec7b481a107b23be40758e3700ce3dbc11e80bb01be1cd439990a1217200ec73680b7000a0d74223844d00fd02de0758e37016e3be203dcef901d638dc11e80d5077200fc06f87350e66428438c90b90e2634bc21080951d42107473681590355019e7b580671c6e06a41018f6900b60f641dc8ef901de3d8403d823d01aa091c0c2838e840721440d4c0671ed6025c77c8e371b7e0f6411e80d50732000439a809f1ed208941fe81a187560ecc072ca711ed902de06a80bb007606a404a409f87b20ee41ff40679ed603ac0768333012e3dac0338f6907b208f406a86870d221b041ff84030756027a000c44708be0004750409f8a02418c375804f1df203b47b080eb047a035405f80bb016e0dec0728f7313c6027c7b68bdf00c616043a4409f8492418c02d838507be147453385550342027a072c23d017e080c7b68ba700fb111c387406781d636fc7b5823d01aa00e403386870d221b048318757088e3be40768f6107b2016c11e80d5103a100c7b6850109ee3b2c03e80e4844b14045d34097812e3dc42838ef8812f3dc47b582bf1c6e3be403d805b047a07c411b83db047a08946df80ef1ec2090c7ad82cd0e6a1ccc850826d2172025c7b6830d07661c3c63384511d9640f475040978746025c79443a387560ee436c83131ed108de7b983a31ec203bc6df8ef9047a08dc39a8399847a0e621d1c07b00b608f412481f11df10afe7b58f7101da03ac15f83339b7e2c1c1e88f28857f1a44360823d07b60afa112c3db047a0354112833282bb05747654333847a21ba166c23d057f035420141a9835239b211ec3650a9e3dac1b381751ed1080e18986d907463d6c2c58c591e5106a60ac815d15ca3b2a0c6c4531d9501fe6988ea08023063403f821709721dc40d4820317fe058400889b484070b0459d860b051d06a62e287ea80ff06343b8818d0c8a1fac41583e500fe2ffc0b089b480ff20ac3f5818d097217dc036827707ea161c34082bf00fe42720cdc2031a4106360c68b7b16dd063617081a8815b11c4314403d8c9608f42d483e70c16181c2ff86090756172c10b83a906720ccc1668a4b05460e2402c83e90336116401e8575077e16340c680ac87d3192c1f4423d8c0e178c32583e70b9608f462d83e998c201b2081c10305350f9e2c0872487cb1c941e2c58500110ef652684fd0cc10eee32585c10f0d0ea62a986570c250e6e05c81ff11c10e66864886e872b309c603832117c90446306860f02210e4e1c9836f06da36a21c9cda506ee3c6a048c1f5012101fe00c807f11c601b400c802b005a11ec6ca407f808e01c405f807e855f124c1574381857a0bf21b5c4d319990d8e2d887c286a70b845ae434f97d217445f5430b875a2074185877e83b709140f781da8693196c643415f8242057c0ff43458bd6405a19ac5e50aed0cc623b8784863b186434f43198c2e16e43b586f70d461ef41dd8232860b12445794301916e11f445e41358f2a1e4c3a787b302690196839906308a20f94405806485fb002440242f590622452175c507123d0b3e41883f100ea0a4c05d82ce85bf13440bf42d187e202c403a41638c5e379a091d0230c6a0a0c2088839024640940b141dd94e629d429381dc825b291c1708a3e8123293c5398a6901221ae4096408d9976038c04641638a5a058a140c4e30501058e31a8b0502c600ba14ec63505390b2e0e3841709fd07765348a5d14de077453a421d8b86219c10e81e884eb0a2c13a42b58a4e311a158c31f09610ab6141845b07050a9e30b87068543033409b429d85160ad214cc40908e2144a148cf4306de367a0fccc7903f104360868dad11210a1626384bb08ee27b20d4cbf7035109ee38a8d2e8197192c065427588322662133c0a10676159a12ec56b0561096e08c8b9a84970c941918ba28423033406785e6840717cc61c41ff82c220120d4cbb109762eca0b0c00702b219cc0b084d3149a19fc00780090a020d9417983ab0b8a327c1cd83f1053607fc08181a9193a10120b0c009000e308c0b081bf05da23920b0c009000e308c0b041cd8ce6171419b840c82c318e4003800f0012136403086a514aa182c1d58365052612bc2ad849b06f6146422384f906120f6469290a103fe1cd41ff415b89b204844f44145866e05820a1c37b080103ee0a18c0c800f001c40240f989a203e200fc5cd04ee0732003c86902b643dc3ca86170a7a0024003801f028a03ec3d182ed1509051687b879b0dba1e5430b82110b2a264c2f08d1904b5007e0a9815b000e00242e290f70f2a187430b8073028a0b5c1018abd0f462ba400f824b04af29dc1a7424b8fda29dc61242038b5e43fa0a2d0f70f361b74108899305ba) (ReplayFast.packedGroup 6 0x18b43c681c7062a11b421c80850052006c22a40678b02018c2c18009017214ac2c180090b86154c2c0864b050618d46178cf280cb0d0419b8588808317141e7804101da0b8a00dc33d005214bc00d842d0c260aac0ba87cf02aa0a5c04688a880371f3c0aa801a807f102c0bd403b89a21eba019c1eb000100162db87950f361e7c3b586f706321ba437687bd046607ec88f803902ce0012005c4d109a6054a000c2951ed600fc7b480671ede002c000850106d200cc20e84cf087a041c01d8ea1089a22143a3907300ca0f840c68f708077000401984cf007e019c21e8107176e10747b483091ede0da477c8505030900ce00580331c6e013406f803b00ce3dbc01f8f6906d21134037891d00f712bc1c1406f80ce3dbc2268127006638dc01f8f6900021194279815100de3b2a019c0671ede00fc7b4836900160004280803b07b203bc06e803307fa36fc39a870b21421c4c750403f9ed6019c7b7800b00760db401f8735219201fc7b6807b1c6e21bc0d0407b8782334a01fcf6b00fa02540338f6f06da0f6400580010a0205246df80e300f600fc1fe8e371eda0eac437868d0d5e054c2428449034902560058dae807f000428080e300f600fc1fe407f80ce3dbc1b690a1012e1c3a03ecf6b00ce3dbc1b683d900160004280803b012a00ac18981f31eda138471b80dd076601fc1fe8dbf0e6a027c850807c812b10747b580671ede0db400580010076342c04a809f1b7e02a439a90c910de38dc64f8cd28153038c0338f6f06da0f64000850100f60ff471b83ab0351027e7b580671ede0db4054837f1239025620e8f6b00ce3dbc1b683d90002140422384830e8e1bec83187350e1e3db41ad83eb0fea21141d58e3701ba0ff203fc0671ede0ddc43786910d821a3435680d70016000428083fd07b63dc42298ecb153a3be203dc00b0076334c0338f6f00021404071837700f5019e01d8001095e36fc2808f6b00ce153c1ec80e300663da421c807f0756025203fc0331ed2038c00580010a0200ec27083d51c6e0c4c4378f6d0d220ecc62640679ed600ec2578dbf07b2019c019c00b000214040778195229e1c42005c0010a0205640198e37009a05b477c8ecb0302002c7b480e7034e1b34864819501d636fa005c0331c6e3be40b68ecb03020564000850101ce069c36886c11ed60f64005854f0805002e7b583d91df20004280815901ce00ec03f8f6f06da002a03dc3ab078201ec1fe403380020564280809f1ed202dc6df8ef90a9e035c43780330d1a3dc43568d1c816f3be4000809f1ed202dc01d807f1ede05642808f6b06da0f64005c00b0e163a82005c18319de113400586c8813f027c05bc0d91df1027e0ac80010a0200ec04f83e31ed60d941ec80b6813f05641278dbe800b21bc06b8208800300047b7814b000900fe1d98e36800b00047b7800506ca00ec77c803f0e163dac750844d07b2060c005873110a9002e831907306ba002c095403f9df2027c7b48051000a0d946df803f01ca057471b40e581ce00ec66983ab07823db41eb809583560ff201fcdbf1df200fc7b8809f1ed200141b281590066080c71b403381ce00cc43786892172025463583ab01c9080e0ac8dbf00023dbc0b68ecb03021c843568f6b0a92025e22380a8807f00047b78005007600fc0ac82031d421c2c6df8ef906ca025c28b420380023dbc22581270a061374101403f80023dbc28184dd013e3da4028803f1fe63a84225820388ca25120aec03f1396057445041ab8e6a43245568f28813f3be418f8001000a00ec04f8ea10e160e0a04fc09f029236fa04fc0011ede1434073800506ca065434686910d5a1b04677815901de1012000c03b00020682037cd170ead00060378ef90002027a077c03b07560ee46698e36813f3da4002809f01de38da04fc1950d221b040738365013e3daa077c03f192e36bc0268cb1051d00060378f69032a1a343568ef901ce00fc01d8d0b02b2093c71b816d02e63b2c0c081a70a0e3dc400080ef093501be1bd800480cf0dec7b44005807e00ec0028f6900de0f8c6df8499088e019a077c80d10f501be7b7803f0ba601bc3358c8280df3dbc01f857e800b01bc01f80050afe3dba037c03f09320016002807f1b7e00147b5836f1df200041758f70800b111c7b58f6f00de36fc07783ab000a3be206fcff31d4100161ec837101be1cd485090c906ba001462840ef9ed60dc401f803b07aa0c4c7b680ef0e1e38dc39184e102da1ab477c81591d960604390406f80a200ec038403f9ed601bc7b7814b00de3dbc1b6891f007e01bc7b78f6b1df214340548944835321bc34886c1035211247b88ef901be0ecc3fa8f6c835321bc34686af01de120c7b68503034b1fd47b8403f86ca01bc7b7841d0076111c7b5803f1a260adc0d2403f80de3dac3ad844706ca3dbc20e803b19a638dc01f8f6906fe06966df85490d5e120c0a5c50d1df100fe3ab803f077209ea054c449089a3dc460e8ea080df107401d84391ed202a403783ab029606862578dbe8297052c0d040a9834a0eac05441a588723da40a5841d00760f8c6df81a18072065434486ab1a5e3daa0a5c3671ed502a621c8f69007602a2037c06f08723da401d8489125202a61dc8e370242334a037c4391ed2107422380a906ca3dac184806f029236fc01c81a10329)) (q (ReplayFast.packedGroup 6 0x16cc05482d50d4612ec10b80c50a02085c02140a98c2a036c10b8501112a010e2d980c70c3a18543b5873b0e9e033447d84bb0d460b64478800901720d945ab8bed13ce06fc47b863f0d1e014c05480e700860c2a066c5b30c72185416a86a3002212ec66f815f12a1031e30e84e311a623ec2d982d5098624dc17688e705c21fec0b840c5913e036c469400585b20012061c00911e502e606288c3017222fc0ff8771018503162c3800901872bc445840b98002160405c81b70b0622ca05cc8c30c821e7437288bd0b06000c00484250f5a22ea05bc621066102b626482268047008c0e040a9897a03d204fcff50c9621342be902e812f192c0a740958a560fb2048c807021102362d782a4806f00dc07081da810b0cdc3ad849101f20d2436d89c48103173469083c7047d01fe023817507a500163ca8265000a155a025c55d00c1007e1bd87d3003e1254025808111ba16dc03f40818096125400f88a909122534248895d09ca11b42cf89630b6a16bc499896709aa1a2c67a838512aa245c20781a30d2d012e00f8495115212244a680810b3e258c30b804b12a9020600f8495092221b44548489129a2574272862711861ff43fc846d06ca237416e858312c6185c0e588190dde05dc48b83dd01ce067c12a8673060608bc1c7407f8b06258a025cdb1120900a61d58152803f160c014846d0c821e5400f84890096228c47f89470e9e1b5c4a8404b80fe1fec025407f803e01be12989128097007c2c188eb05da23fa00fc1ff184601043458385009600a423686410f2a1d3c244806f003e252c7e38952803f19043cd85af003e358c650807e80df19043ca810d00de16bc650877100ff225c170889480df229c46d84c71a85012e025802908da1904244806f0d160e1403b88f905c2243203bc7950e9e3f1c03ac8fb05c2243a037c04b005211b43208c230f2a358c153821a809716ec325802908da19043c987b30f2a19cc0a6861d009601bc13b8169172623ec4958d3d113d01be29e81c3021a34e41538898809719cc6a040298922012c325802909aa0184488804f85c223f2014c46d0922160c4ab892d0b6a00a4488874318462282014c92d0b6a00a40b0404b8922012c2c1895680971244025857d12b1012e248895b09122514310846d0c761e543b587f3079a150482287c3070a1a2c020cc2302a500a649688fd0f121fec450401b9fe20fc41c1400180c60002009c58119bd000601485790b02160c00080410026259466f804f140e277c4e889eb13f2006c19083630efa1cf4025404f809e16042bc80290b060104009800912ce245c16d8965128216c418e86e105c20a1c1b1404f8b020104499404b80a611b41ad4049801233ca014c001099e074200dca0713f20e344ef40018082004c6378671005201b400085110c59000602780130af208442e186710bea16040278579002608440cc8197019a006c2c18001008231bc26e867100c6259428f81dd0096133c10e823100920d6478f8f7d1dbe3abc2a380e703ae07640c4404f803615e42c185810002137402080130e120fbc0318965009601bc2678511046201241ac8fbf009e0dcc03b8fb680df00a43388041002631bc036862c809325945f58bd5056a2f92014c0130ae2006c2e18671059615e401482110be900a61f785f4803715c4014801b00de010400085810af2337c03180750bae004c33880f10082128c5bc824d0b022ae466f81b512ca01fc26e812d009208043128c3c80eb160c1c540298b86004c2bc8583065601d433885c30bea01040098c6f0af213c42f3826100da16042c18063025a00a403e8511068901f60fa836d018d01be27884f30026170c3a0806f0af20caa037c4f109e61d042e1867101a608e412f85f4803708ec00985830012170c338827d0af2006c2fa40018002173c2e186710bea160c0048c2080030104338806f00fa021404680010af2170c419825902460872000c06f0082023427884f30e82018c2b885810b06000c042857912ca004c63785010b9e00042af8f0f1f52151c311808101ce078472183b3183221c44ef85d5033a055a046c6710af2160c042806300fa16044b28041002613741a7804b06b21e9c267851104fe11c47d5408580de018c03e85710b0219c42e1857912ca160c26e804100261e1c1a785d7010a1894025808d0a221e9a046c965069e0d6428f84cf04fe02b423887390e8a0e5439d87b4810b19c407885790b06010403f838b05860a0c31a808508be0ae2042c63519e633dc48a407f84b2087203ec041002631bc036406f8ce2173c2e185f48097012c62040418b02337c68684d10026170c33885790cc22b8c30486070c1600f41d48b890081019e2d985aa809f08647df404b8a4e18945fe8b410b6217443bd401b818603142f340138ce20b7c037801b0b02005c00985830af2019c29585c300c6154c640804b009e0d1c66f8c5f093a0242037c013003614ac2e18553009e08fa00dc583205e160c2c0801b0053002403183531741006e2c0858300ce006c6968ccc803719c452680130ce2170c2fa84cf09a6004c2c18067122a043c0dc834b1ad60942009c64b0b861e1c2c085830012006c009850900a20a4c14180b8803717b43868583001216042bc85c3179e192c3c38b610a5603fc33880630aa60c4c658834b099e) (ReplayFast.packedGroup 6 0x3414b8447054613e4135804500ae02540168307048243a418880b5025e03dc358867b035e06c41c4912f094d025604a8635188502567ff806c80ef18d4208843908cd0056208801518b901966c0803d1a0a0a0c0068635082204c404a843900a201dc1788c5d00ca0d3203bc06d0626118a035c07700d502563e9809481330a441ba8d9e812b0a0c6088bb70262360401e8d05050618d40238009022a1624154812919520a6c1c482a3084a07bc2bb85ed09d100f61418293050600f441c85cb1b022fca01ec06d007a172c0068afc80ff14ec03bc01703f101c62d38bd70b49011e02380b100e101761978790801b1704325863508220a0c60882f9045614e429b807f013601dc02e813104ea02bc15c864b18f600342cb407f8c96104417c85370a7217046c08d4e80ef1adc20882831822170431a8667010e02cc2f6808880bb2b84333402b8262106400a82750c6a201c2354015826218d43dd837b0056005408d8716802b0054817841902620a2c015863500ba1e6414e814110b21bf202ec1310c6a1eec15e80011955010e0b08cb2807f322c2fd80ac8037006c01f806317b500fe000801b007e364c021401b807e006c0e48d49008729dc061401b807e010c5c58c23008616bc00d85ab1ae60b5c2b44043807e33942368a7717b2030c1918d70807f006c6718d79169216bc2d58d79169207fc31c877119ce0b4c5a6401b803630d4021401b928612fc060805d007e11b431c8b4918be172419c801a80bb338c02e841f19c9017602e8c651285017601f846d17b1010e01f846d17b2054a01fc03f1716010c2368011129e12fc0a2892c808718e425d84b4807f315c14289ef08f22f8c32188890ba215f4622403b912223240d188d4806b00d42bd8004806b001448080350076225401f804300ee23fa021c0430c4a23ec30b805d08da002c47e800509c61bcc0bb81a30b6e23c440988c68077240401d88f5006a1714002866b0c4a002c47e84d911f6138c33487b700ee23fc2cc8a4d120501de2c080048087002c02188fc806b002c47e8035008712ec47d4035807600d43b386ed0ebe1dac00289010b9e1744481858111fe192c01d88f50b8a19ac00588fd0bea098c05c826f118e30e42ee8895007e1f1c4784035808600142c380c300ba11b400588fd0a1e0fe448080050b9e19ac47a85c5017217442fa805d006a191c021858111fe161c06185db0bb211b400588fd0faa1f4447d807711ee198c27a816280ef1894192805302de30ec39f818106f21aa41aa80988077002c47e803b07ee030a02ec0051992001447882e52042237a021c00b11fa138c47d403b8b0e0012005c0050cda00ec478800b203e0b9446f400b807623c400580050cda358c2698d671a7e240c3288493092e123c47b80c31a6e23e41c082990282347c47f403b99920012005c0050b0e030c002800111fe00ec47a8323001616ec4818b990992133447b82af1129002e47a8323008600146788895099a1db400540438c96240c47d84bf173100ee00284d10076195c03f8381028100ee2e2803b000900fe6648d62801715ec4804005800a23e4482800b000223f400789fb1206173c1c38385016e23ea005c8ff00861dc447f8043000a241400588fd0ad223c4482800511f20b9c2728297007e1e7437288fb00ee103c3d6869307ae115c0738188801723fc01f87950ed60174481800b118e2d5c05c400b920a00fc3ca800b0c3a206c18f86710f261ecc3a7800511f2171c33088fb09d61fc458d890111ea15f403f8d950185017633888ff0086192c2dd80950c6602a402e40958b76192c33888ff007e1e543b58901012a231c054c00511f224143308fd1099e23d411688f6812b09bc05c404383fe241201fd0f71209001600288ff00c62412002c905008607fc14186f1120a025402190f70f2a411430e8005118e00fc0468902807f192c04a8043000a231c47b890521ee1e543a7873b11f612f401f808f037d001647b8905012a07fc02184d9017243dc3ca873b0ed62d5c0e58cc1120600140bf88f10cea1ec447d81bf1891025602188f5012a241487b87950ed618744818bbb103635ec47b40958086241487b879503fe192c47a8283012223dc09084d718222cdc04a8838812316d4264832703fa0a4a021c90502a6241400380430ee2358a021c895120a43dc3ce86e50f2a1d3c39d804311ee2ba42d789030c96327c47e81bf1a8a23ea021c905000e225430e80431a36130447d4043882218d414187d70b5e240c3258c111072199c08d813101220442007c00f0b5e018c47f90f70f261ecc1708913001225442be84e30fe2257a007c7ab208a1874062804301520a9400787ab018a1dac05485250a860c7c28080c70fa60042063c7ab208a03143b5861d008602a415285250a860c7c30a86a30fa6031c01088f705a6242a063c8f505a62422054c0c50f5607fc30a87710152358c35140a9898e02a2021c7ab018a07fc02188c70ee20b8446440c58f56010c31c80c511ae337c3d58043018a235c30a850106861a8c2b889aa818b03143d5874f0c2a018c49784c50d4623fc4a8838d058e122a062c7ab0c2a140403180c511462bec3d188fe818b018c47f80630f56185406286a305a6244c13b8d20818b018c280801105c2056c0048912815312ec44f40438c2a))) (q (q (ReplayFast.packedGroup 6 0x3ba4121830901c61c6a004c0091846135419b8443082a16fc1e4836105fe0e7c010875b002e083415080b4802f180c00b81bd014a02ec0334009866e13542df83c90b420d8417f839f07e2000414b875b083a0eac1b2804d00ea207c0ea80cb18f604840528ca710f203540048ae500aa353c0d685090ee200ec0c58cc30126019401c8da51dfa3c2401b8eec80cb3bac6d18f07006e3bea01cc3090072019469781470e3201fc75f4039807201146cc40758b7e0bfc026833709aa0f241b0839f00421d6c30184df037a308c653806780120ae2010c611160a013400e400d998e0212004cd31026e105422140078c7e0002001c67304ee171c0b4800180ea00242c380d3100a01ac30e8021001a00043f680b880030084006806b000e023403380830002000c4f38010811b001c66f8b7c801b0324010806b21ee1e54822876b0c3a001c031800d12a20234611892b177624da064ca8f01a60b8454f402181a6008406484fb153d032603580070192337c04185bb0c960372064c0d301922f0a06ec78700ad020e06980e48043034c041802101c903261708b8080430084035815f000d00860038021191e023c06e800700d643dc3ca873b01a623f45b68401063e03240898cf281bb00840418b7d00d6008414190f70f2a2d7c0488b6c8043020c170800700d6034c5e08bc31216192c0478bbf0042066c5d240d380d601744a88013000d00ce2dd864b1a02017c105823f07861cda003c0070b0e00ca04fc5dd04ee027c2744007800e01aa019c009001a04fa003c007001a160c00390f70f2a00340a980df0066034c07288d300ae155c04280dd08e903965be82e11781034e3b88007800e034c070c58301890376326815301be187400390f7001a1e5406e80570fda02145ee80e105c21f240f340e1806627dc5748c2481bf018c06f800701a5037e06f863905c2001206fcd65121d037612b8342810b02141824033939a038416b8a37168a03745c18d05006615ec2ef8aea81bb038416b80df16fa27345a280dd1aca001a070c9cd01be270c4f980e113f21dc400340e192ea3414019857b133e07644fa40df939a018c06f82d713860f144fc40df968a0f145c140dd81ba262c16b8a8e81bb0b5416e89b080cf0b5403340db85c2244a06cc3a113b1035e2ee85cf12ae190c27180d396560bb45be40cd9966015c3f740c78146192c0a187d88093139c02440c58012003440240c1848e03a402440b78816138c1588052816b0d5c0ef40b3997e2f32058c8d70b662582057c90b097a2a7a056c90b177a1b5421140ab89a634fa054c4c10d45029e33b850e813b0a040b2409b84f2027204cc23915ea005c053823e812b00340ff4093947e28ec02b8a0a80cb0194808407f80ca314a03ec06503e10126032838e804f019481d400d8186045403e800d057a327c03f8115057a0254013800d009200042c4807d193e0264049846d050600242d685e90b8e17c414482710136054c3e9849d192a047407e885b0452064204dc115057a01aa024c115057a012204ac115057a00246b74093822a0af40048d6f004e245203fc78700fd01f608580271b290036006802700fa0b3c48a407d822a0af403e85d3001a009c0048093030e01440a985cd05a22452049c0271e2e0d9c78d407d801a009c17a8440801b045415e80270506002424f84a1015600341498831062e01460c380630075009e0498579012618cc0ba8283004e0504811874b086609743094027804e024c15e82830c660aa404a82f100fa014404d407d8012171442e8cf280a30a0c01380930de218cc1548095057a02a40ba80090ce217cc6798cab00a201f421240a9852610ec330409b8e2e0a4a04ac607066a1582049c009012602542c080010006018c0c38050812b34142c44027812a0af401380830b1101460ba8cab0725009e049809b02320a0c37880510c66009c2bc874a804f0a0c304802716cd026e04d8579053d026e02886330506046c21982b9004f18cc14181e50ad611ec013403b830e00ec02b8780812b0a0c60782b28107018c035407f82a601aa019c2c10af600ca035c06b0ee203cc47740718146327c22e8d3280d701dc48b406580ca18e400282e10fb615c4032877102c220fc176884a80cb1ff40328d0500e23414170806a80e301c4423407785c200d2038c2ed107501ae42382e5106d019666487fc80af017402b80650c72048467940658b6e187410b89ab1a36219417089b280af015c02ec77102c1015e02b82d91aea015c16a82d9145e017402b86410f2a1dac10b826f0afa2a9202ec0110b6e18e402e8d47172d017600885b70c821e543b5890700ae0b6402e81cb0d661ef43d285210bf62cf43ca80110b6e203c125893917722ec42df813480bb22cc4078a4280af187400885b71a35011e01685c10a72082c038403d8ce6345200ac131057100360238b37008e015c244875b05060034208805d087a21dc1978139107200f400a8535010500f6006875b007a0a0c31a84111072171c03f405d808e015c3ad800d0c6a104432f865900d5015e244875b007a0a0c006863508221e2c02e87911a9632e432f8659067e00ac6c08ca900fd011e14182930b8e0a0c6088283008e20e402b8d81007a34146a785350b11015e1418047107200f468285330b11011e032804700ee) (ReplayFast.packedGroup 6 0x43dc3ca873b004a1534493401f8b8e06ec2f58592803b43cc1f8823e802f0a0c5f7802305261dbc00e8047023a11ec00b401d874e275c00b401986ca192c32a8659077a01b406880bf019e31bc6498ff5053614642ae858d00b6095403e401582a6171c3c3867100da02ac6378814801b07fc01480c5002a003200bc019005a0c6c00e805f0935005600c802d00120a0c149825b1b5d00360ff802921ee1e543b5800d208a16bc29283cd063e0e4406280091626005401985cd0482028401783f10ee218e400b8bd30091005e01880111ac616aa006c0c5001a1344014800903fe0054019801f16260114050802f0b9a005c1e48fff0e52134425285f30a35005e00090f70f2a1cec18f802b00361dc402980ad05c22dd2006c029018a002431c81ff21ee1e5400a8033003e0114050808b05061b1429e8011009600ac00d849b0ee20a4c00b89c70762044c05385ab001a0272025c639002a00a4062800903fe00cc00f8b13008a028401783f10a7a00ec1d8829b001215f46ab849b070501260048fff07061adc24d4045802a00a40628009003e2c4c2e6824080773594014401f8146007c0cd4033805217346c04015802a00ec06280090052192c64f8639093607fc14185cd0526026c03d4015818a00ec6a88029080200240ff82830c6a15f400a839d162600cc139874103d204cc15c4033801218d4141864b0526020425285a30209005601480c503fe00ec6a8857d0c6a100400482830b9a0f241e580a1006609cc11a8b130e6e07a400a40338cba15f431a864b193e173401985f50c1a14e40dd8af70262078c235403b818a00a43258c9f001207fc18f803b0ee200040228049037e0b846ba4049a1ee1e5439d805312160b844244045865a0cec004802b09b2028c3258fef02fa04742f7818e805700ac0928c9a807703143258c9f001213bc062831f21ee1e5439d800100a600ec1c2864b193e00243c987b3008a173c63b4045818a00a41d281ff06760a0c2e685930b2e1834300808718f6199c1498101057100ee3258c9f018a002449c800121ee1e543a78fc7126900a602e804b0076016487b85010f3e015c37680c500520d94022898310462a1c5058a8b0346187400482fb151a091c13482e900921b2a022c03b00b2140402b804505c22612022c03b00b2140406290f70f2a1d3c170807f0012242c07d800080770114028803b0f56012c30a8067154e02bc3514067808a014401d87ab00961854034801100cd01a602280510f56012c30a80690d460b846c5404580a200ec0ff90f70f361ba43d586f70ed6012c02b84d3018a0a0c1b2804500ea30b40418b57039609bc13287e303ee0c6404581d303a2333c60a8397183a2d9a041c2e108c1011602b85b7193e000402283cd0f7a013453240458756015c28085b7063e34cc1f8851907b20c241fd873521421c641af8b43008a0134697405180c2020c0288000810701cc02b40518a7a00ec3e090f70f2e012c30a80510f9a087c03a403b86d6020c0ff87ab00960a0c378805700760a9c466408386d6015c2dd87ab0e9e1cec04a8009010602241708aa0811314f404180cd010b000417080b71215020e02b88fd151a11f405b800080ff012c02b8aa121ee2a6c153879480eb134c33880c5149a201487b82830f2a1dac414890b0122290454d8b57175501ce41480c480d316bc2db853d09a6333403f87e880b301a402580c500e6002402c80750b6a088203ad0f70f2a1854054800080b3031403980090a7a01642da80d880b3185402590f70f2e01cc062800900ea016417089ac80eb083c02c89be80e7012c29e800100ea130403980830fd216aa041c4c121ee1e540258615185a02a42d7807f85c22a5203ad0f70f2a012c03a807f0aae0b844c1407f85c22f7203ac1e70aae2612039c64b0002012c26080730b56327c10740738002130487b8795009630b42d585b50c960b8464f8a8a80d3015c0278aa080cf1e8446d406583861a8a030c00901890166255800080ab15f4062405185de12ac55b404d897a16aa025c639000a359c67d403b850624e40488ab680730ab40ef82f8804f013c5e340218cae09dc11f83f10cae09dc11c912f042e0bcc274838900b20914866810301d2436409d8026803f196432b864b0482205c0bc401d922a0e0c061401789ea005c3f288fc802f1f9417089108013161c2c1830f07e21d6c01d84f5001200740ff803909aa005c00f804a803b00ec01c800909aa1d6c27a8515003a0c3c0108060807700ec32d80f880770cdc0ea86110c1200240398cca8073279c0908009039a0e6a01bc13d1f95007e00f851480430fc42ae401f83fe1d7200ec2c3030e3c4a00bc87f07e5002600485cd05fe0fc419b801f070500363278d6502d50026004800d061e1a2c84c80bf002e308c4e2401789aa27a2006cc91061e104c183802d003a34140108009001a000414b83370eb610741d583650afa045409082bb00a213d46538879138a417414d8213017a03540f680171986019402283290d7a1a440348da51b1a0ebc38d8daa80430024010830f0afa048442689c48043002419b84d5088a110c30186090c1a18442e28204803b0fc4187400980120cdc2df82ff006e007402680210236022201bc0090c1a318c010c4d50c960d1200bcee71dda3bc46cc8eeb1d66)) (q (ReplayFast.packedGroup 5 0x2e0038013006a00240068007000616ec32587871966002c26c8cf521ee1e543a7873b010a357a005c00d0ee22a8c00185bb001243dc3ca80070c9618543c3801100c9002600b800782a6000c3258c9f018a002400590f70f3e1bb405c800d002a160c659800f12722b540038781223e2f1a007c00d018a00242c1893b001a03140048583196643dc3ce86e5000e1e04007401580160034062800900c632cc6b2878112ae43dc3ce86e5001f1eb4000400b81c20034470800f0016140400680d6801700344ab801505da002a00ac00d11d5003e006800f12ae00340628019001200144d18015163d00161768639000900660e1800d0365003e001864b193e054a001c0e1018a006c00c800f0006003400487c113c216aa00dc00f000600344c74019801e000c006898f000600640068a610b550066007801e800f1ec40898006802b0054000400f801a25842e3800f21ee1e4c3d9861d0006003400084ed003209dc06283650ae615f42e7832b0c86280404c84dd03260eac64f84d104ce1e3c04f848d10fa030200cc00f0016003406d400f801e00344ab4003801a43dc3ca90450002006c5c7800316c60e341b180c50afa2e32001c01b0006000400c807121ee1e5c006861515460074255804d16c601845b840198ee2006200dc0190ee2000c00d808f001a000487b87950c2a031406380731012008435182d312162f345d482c90ba22f2a010c00d05c202ca00dc00d00022a8c00d802105c21fa2010c0c500120134170890a803743dc3cb800d0c2a1f0403984ab009a2fc200cc001001a201400182fd19a243dc3ca874f0e7619fc26e801b0b3a134c2598b1f05da2dc2001c02100063594006806e8007201400c8043100a003432087930f66000c3ef4021818a308c00f90f70f2a003430a801117da1a8a00fc00d016100765c785b31521005623e86410f3a1b943ca874f0e760a32006c015001a01040624019804200f200bcc23018900560ff80c50052003401d82830526005408990f70f3a1b943ca873b0ed600040158019007e005c49c83010f59006687b879d0dca1e5439d80250a9a1eb449c40178c7214f4014800d02a600ec1418293002a171c5f78019022600040158017003a008c3b790f70f361b743ca873b0ed61e5c30a85b5007e12ac485893905a6081c00f802d008e06ec04b8b6a805b09cc14182930b8e17cc1118215005a07145b583510071007e00f857d03a62dd43e58b72803f171c2be80470376320200bc5c705060a4c00e801717de008c3b7823f047205cc6618661003e16a2015d0f70f2a1cec3b58797001a185401585b5007e12ac17b890a8057) (ReplayFast.packedGroup 3 0x466480011a0a2012000c06b00c6000c280800d001232cc00280010c821e543a7873b0006002c32e800719b6138c2058113006d0016006893a8007002c006800f000619cc5e34003800600141dd8006801f001400380030c96023c027400b801a001c00280030156002c013800b000e001400185c10002192c61c80ab029a0034007879500ee1cec5d4890b14f2047a007c007000a000c05585c10c96053402a800d0c721f144358640801721a4002c00f01c2002c00380030c9600340028aef05aa0b845808cf500f212e408b8b16801f0384005800d039d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30235 : (runProg 6 (evenMask 217) (s30235,get4 s30235 0) p30235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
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
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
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
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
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
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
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
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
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
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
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
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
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
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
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
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h31 h40 h63 h64 h76 h80 h82 h84 h90 h93 h94 h99 h104 h109 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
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
  have u95 := (R u31 Z1553 31)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s30235 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4052 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1032,Z5040,Z1032,Z1032⟩,⟨(R (R u40 Z2054 40) u56 56),(R Z5726 u109 109),(R (R u40 Z2054 40) u56 56),(R (R u40 Z2054 40) u56 56)⟩,⟨(R u121 Z2955 121),Z6880,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4624 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1248 57),Z5215,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2259,(R Z6004 u99 99),Z2259,Z2259⟩,⟨Z3326,(R Z7152 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4821 u12 12) u76 76) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u95 95),Z5437,(R (R (R Z1655 u80 80) u94 94) u95 95),(R (R (R Z1655 u80 80) u94 94) u95 95)⟩,⟨Z2454,(R Z6392 u82 82),Z2454,Z2454⟩,⟨Z3548,(R Z7419 u80 80),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z707 7),Z4922,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u116 Z1864 116),(R (R Z5562 u93 93) u109 109),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6754 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3820,Z7622,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4176 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1081,(R (R Z5088 u84 84) u93 93),Z1081,Z1081⟩,⟨Z2151,(R Z5761 u109 109),Z2151,Z2151⟩,⟨(R u57 Z3021 57),Z6928,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z292,(R (R Z4744 u12 12) u76 76),Z292,Z292⟩,⟨(R u31 Z1359 31),Z5240,(R u31 Z1359 31),(R u31 Z1359 31)⟩,⟨(R Z2294 u76 76),Z6092,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3384,(R Z7217 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4843 u12 12) u76 76),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1723,Z5468,Z1723,Z1723⟩,⟨Z2507,Z6484,Z2507,Z2507⟩,⟨Z3645,(R Z7476 u80 80),Z3645,Z3645⟩⟩,⟨⟨Z768,Z4959,Z768,Z768⟩,⟨(R Z1919 u109 109),Z5596,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2761,(R (R Z6783 u28 28) u80 80),Z2761,Z2761⟩,⟨Z3866,Z7727,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4348,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1129,(R Z5116 u84 84),Z1129,Z1129⟩,⟨(R Z2186 u122 122),Z5812,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6988,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u90 Z1433 90),(R Z5269 u109 109),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2358 62),Z6184,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3446,(R Z7308 u82 82),Z3446,Z3446⟩⟩,⟨⟨Z606,(R (R Z4866 u12 12) u76 76),Z606,Z606⟩,⟨Z1755,(R Z5511 u93 93),Z1755,Z1755⟩,⟨Z2579,Z6672,Z2579,Z2579⟩,⟨Z3713,(R (R Z7527 u28 28) u82 82),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z853 65),Z4981,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1957,(R Z5626 u109 109),Z1957,Z1957⟩,⟨(R u126 Z2807 126),Z6810,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3939,Z7837,Z3939,Z3939⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4506,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5150 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2225,(R Z5926 u99 99),Z2225,Z2225⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7070 u80 80),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4800 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z5308,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨Z2403,Z6280,Z2403,Z2403⟩,⟨Z3501,Z7392,Z3501,Z3501⟩⟩,⟨⟨Z657,(R (R Z4890 u12 12) u76 76),Z657,Z657⟩,⟨Z1790,(R Z5535 u93 93),Z1790,Z1790⟩,⟨Z2633,(R Z6734 u82 82),Z2633,Z2633⟩,⟨Z3760,(R Z7578 u28 28),Z3760,Z3760⟩⟩,⟨⟨Z942,(R Z5013 u109 109),Z942,Z942⟩,⟨(R u7 Z1992 7),Z5678,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2854 120),(R Z6840 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R (R Z4006 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4094,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1049,(R Z5058 u84 84),Z1049,Z1049⟩,⟨(R u57 Z2086 57),Z5732,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2959 121),Z6889,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4666,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1276 121),(R Z5223 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2270,Z6020,Z2270,Z2270⟩,⟨Z3352,Z7167,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4827 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1663 1),Z5443,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2467,(R Z6409 u28 28),Z2467,Z2467⟩,⟨Z3608,(R (R Z7437 u80 80) u99 99),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z716 7),Z4927,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1876,(R Z5568 u93 93),Z1876,Z1876⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6760,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3830,Z7639,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4206,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1087,(R Z5096 u84 84),Z1087,Z1087⟩,⟨Z2161,Z5768,Z2161,Z2161⟩,⟨(R u57 Z3032 57),(R (R Z6939 u80 80) u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z296,(R (R Z4749 u12 12) u76 76),Z296,Z296⟩,⟨Z1375,Z5245,Z1375,Z1375⟩,⟨Z2306,(R Z6112 u80 80),Z2306,Z2306⟩,⟨Z3390,(R Z7265 u99 99),Z3390,Z3390⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4850 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1734,(R Z5481 u109 109),Z1734,Z1734⟩,⟨(R u121 Z2535 121),Z6512,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3656,(R (R Z7491 u28 28) u82 82),Z3656,Z3656⟩⟩,⟨⟨Z782,Z4964,Z782,Z782⟩,⟨(R Z1923 u109 109),Z5602,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2769,(R Z6789 u80 80),Z2769,Z2769⟩,⟨Z3875,(R (R Z7748 u28 28) u99 99),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4384 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1139 7),(R Z5127 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2194,(R Z5821 u109 109),Z2194,Z2194⟩,⟨(R Z3120 u122 122),Z7026,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4771 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1455,Z5273,Z1455,Z1455⟩,⟨(R u62 Z2365 62),Z6212,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3469,Z7320,Z3469,Z3469⟩⟩,⟨⟨Z620,(R (R Z4871 u12 12) u76 76),Z620,Z620⟩,⟨Z1759,(R Z5515 u93 93),Z1759,Z1759⟩,⟨Z2585,Z6715,Z2585,Z2585⟩,⟨Z3727,(R (R Z7546 u82 82) u99 99),Z3727,Z3727⟩⟩,⟨⟨Z876,Z4989,Z876,Z876⟩,⟨(R Z1971 u104 104),Z5636,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 Z2815 126),Z6815,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨Z164,Z4530,Z164,Z164⟩,⟨Z1199,(R Z5163 u84 84),Z1199,Z1199⟩,⟨(R Z2240 u99 99),Z5957,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7088 u82 82) u99 99),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z4806 u12 12) u76 76),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u63 (R u31 Z1563 31) 63),(R Z5421 u93 93),(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨Z2412,(R Z6300 u80 80),Z2412,Z2412⟩,⟨Z3512,(R (R Z7400 u80 80) u82 82),Z3512,Z3512⟩⟩,⟨⟨Z677,(R Z4904 u84 84),Z677,Z677⟩,⟨Z1820,(R Z5540 u93 93),Z1820,Z1820⟩,⟨(R u116 Z2640 116),Z6740,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3775,(R Z7589 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R Z966 u84 84),Z5017,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1997 7),Z5700,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z6856 u99 99),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,(R (R Z4014 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4116,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1073 u93 93),(R Z5062 u84 84),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u121 Z2112 121),Z5739,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2963 121),Z6901,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z267,(R (R Z4734 u12 12) u76 76),Z267,Z267⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5229 u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2279,Z6040,Z2279,Z2279⟩,⟨Z3359,(R Z7181 u99 99),Z3359,Z3359⟩⟩,⟨⟨Z436,(R (R Z4831 u12 12) u76 76),Z436,Z436⟩,⟨(R u1 Z1675 1),Z5452,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2481,Z6425,Z2481,Z2481⟩,⟨Z3619,(R (R Z7449 u28 28) u80 80),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z723 7),Z4932,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1888,(R Z5575 u93 93),Z1888,Z1888⟩,⟨Z2729,(R Z6772 u99 99),Z2729,Z2729⟩,⟨Z3854,Z7675,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z35,Z4232,Z35,Z35⟩,⟨Z1100,(R (R Z5103 u84 84) u93 93),Z1100,Z1100⟩,⟨Z2169,Z5781,Z2169,Z2169⟩,⟨(R u121 Z3058 121),(R Z6953 u82 82),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1389 u95 95),Z5258,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2316 u61 61),Z6128,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3424,Z7289,Z3424,Z3424⟩⟩,⟨⟨Z535,(R (R Z4854 u12 12) u76 76),Z535,Z535⟩,⟨Z1743,Z5488,Z1743,Z1743⟩,⟨(R u121 Z2544 121),Z6616,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3689,(R Z7501 u82 82),Z3689,Z3689⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4971 u93 93) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u40 Z1927 40),(R Z5609 u109 109),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u62 Z2780 62),(R (R Z6796 u28 28) u82 82),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3879,(R Z7765 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4404 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5138 u84 84),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2207,Z5848,Z2207,Z2207⟩,⟨(R u62 Z3193 62),(R Z7046 u99 99),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4775 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1472 u61 61),(R Z5286 u109 109),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2388 126),(R Z6240 u82 82),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3475,Z7332,Z3475,Z3475⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z4877 u12 12) u76 76) u109 109),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1763,(R Z5521 u93 93),Z1763,Z1763⟩,⟨(R u116 Z2598 116),Z6719,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3737,(R Z7556 u82 82),Z3737,Z3737⟩⟩,⟨⟨(R Z888 u26 26),Z5000,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1975,Z5648,Z1975,Z1975⟩,⟨(R u63 Z2836 63),Z6823,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R (R Z3993 u12 12) u76 76) u93 93)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4545,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1207 u56 56),(R Z5176 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2244,(R Z5969 u80 80),Z2244,Z2244⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7101,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z387,(R (R (R Z4813 u12 12) u76 76) u93 93),Z387,Z387⟩,⟨(R u31 Z1574 31),(R Z5426 u93 93),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨Z2432,(R Z6328 u80 80),Z2432,Z2432⟩,⟨Z3522,(R (R Z7408 u80 80) u82 82),Z3522,Z3522⟩⟩,⟨⟨Z687,(R Z4910 u84 84),Z687,Z687⟩,⟨Z1827,(R Z5545 u93 93),Z1827,Z1827⟩,⟨(R u116 Z2648 116),Z6745,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3782,(R Z7594 u28 28),Z3782,Z3782⟩⟩,⟨⟨Z973,(R Z5029 u109 109),Z973,Z973⟩,⟨(R (R Z2024 u99 99) u104 104),Z5711,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6862,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R (R Z4026 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4148 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1077,(R Z5066 u84 84),Z1077,Z1077⟩,⟨(R u121 Z2125 121),Z5748,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6920,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z287,(R (R Z4740 u12 12) u76 76),Z287,Z287⟩,⟨(R u31 Z1352 31),Z5235,(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R Z2290 u76 76),Z6056,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3376,(R Z7203 u82 82),Z3376,Z3376⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4838 u12 12) u76 76),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u65 Z1703 65),Z5459,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2503 u80 80),Z6452,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3635,(R (R Z7468 u80 80) u99 99),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z749 71),Z4953,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1897,(R Z5590 u109 109),Z1897,Z1897⟩,⟨(R Z2740 u61 61),(R (R Z6779 u80 80) u82 82),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3861,(R Z7693 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4316 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1124 u82 82) u94 94),(R (R Z5108 u84 84) u93 93),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z2177,(R Z5794 u109 109),Z2177,Z2177⟩,⟨Z3071,Z6965,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1393 u95 95),Z5262,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2348,Z6168,Z2348,Z2348⟩,⟨Z3430,(R (R Z7300 u80 80) u99 99),Z3430,Z3430⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4861 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1750,Z5497,Z1750,Z1750⟩,⟨(R u121 Z2551 121),(R Z6640 u99 99),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3707,(R (R Z7512 u28 28) u82 82),Z3707,Z3707⟩⟩,⟨⟨(R u1 Z828 1),(R Z4975 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u40 Z1937 40),Z5613,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u62 Z2792 62),(R Z6805 u82 82),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3883,Z7812,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4450,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5143 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2216,Z5890,Z2216,Z2216⟩,⟨(R u126 Z3198 126),Z7062,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4779 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u62 Z1515 62),Z5296,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2394 126),(R Z6256 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3493,(R Z7358 u28 28),Z3493,Z3493⟩⟩,⟨⟨Z652,(R (R Z4884 u12 12) u76 76),Z652,Z652⟩,⟨Z1773,(R Z5527 u93 93),Z1773,Z1773⟩,⟨Z2629,Z6727,Z2629,Z2629⟩,⟨Z3756,Z7567,Z3756,Z3756⟩⟩,⟨⟨Z926,Z5006,Z926,Z926⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5664 u109 109),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u63 Z2842 63),(R Z6832 u99 99),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R (R Z3998 u12 12) u76 76)⟩⟩,⟨⟨⟨Z194,Z4594,Z194,Z194⟩,⟨(R u120 Z1224 120),Z5209,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2250,Z5984,Z2250,Z2250⟩,⟨Z3318,Z7122,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4817 u12 12) u76 76) u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u31 Z1614 31),Z5432,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6356 u82 82),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3531,(R (R Z7413 u28 28) u80 80),Z3531,Z3531⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4915 u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R Z1842 u52 52),(R Z5552 u93 93),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6750 u82 82),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3801,(R Z7614 u99 99),Z3801,Z3801⟩⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z5034 u109 109),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u40 Z2048 40),(R Z5717 u109 109),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u57 Z2940 57),(R Z6868 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4041 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4064,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1044,Z5045,Z1044,Z1044⟩,⟨(R (R u40 Z2055 40) u56 56),(R Z5727 u109 109),(R (R u40 Z2055 40) u56 56),(R (R u40 Z2055 40) u56 56)⟩,⟨(R u121 Z2956 121),Z6882,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4628 u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5216,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2264 u12 12),Z6005,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3328,(R Z7154 u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4822 u12 12) u76 76) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u95 95),Z5438,(R (R (R Z1656 u80 80) u94 94) u95 95),(R (R (R Z1656 u80 80) u94 94) u95 95)⟩,⟨(R u40 Z2459 40),(R Z6400 u82 82),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3550,(R Z7420 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z710 7),(R Z4923 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1866 u99 99) u104 104),(R (R Z5564 u93 93) u109 109),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6756,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3823,Z7627,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4197 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,(R Z5089 u84 84),Z1082,Z1082⟩,⟨Z2157,(R Z5762 u109 109),Z2157,Z2157⟩,⟨(R u57 Z3022 57),(R (R Z6932 u80 80) u82 82),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z293,(R (R Z4745 u12 12) u76 76),Z293,Z293⟩,⟨(R u31 Z1360 31),Z5241,(R u31 Z1360 31),(R u31 Z1360 31)⟩,⟨Z2297,Z6100,Z2297,Z2297⟩,⟨Z3385,Z7221,Z3385,Z3385⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4845 u12 12) u76 76),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1724,Z5475,Z1724,Z1724⟩,⟨(R u57 Z2509 57),Z6492,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3647,(R Z7483 u80 80),Z3647,Z3647⟩⟩,⟨⟨Z774,Z4960,Z774,Z774⟩,⟨Z1920,Z5598,Z1920,Z1920⟩,⟨Z2764,(R Z6785 u80 80),Z2764,Z2764⟩,⟨Z3868,Z7729,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4350,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1132 7),(R Z5117 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2187 u122 122),(R Z5817 u109 109),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u116 Z3114 116),(R (R Z6994 u28 28) u99 99),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5270,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2360 62),Z6188,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3447,(R Z7309 u82 82),Z3447,Z3447⟩⟩,⟨⟨Z609,(R (R (R Z4868 u12 12) u76 76) u109 109),Z609,Z609⟩,⟨Z1756,(R Z5512 u93 93),Z1756,Z1756⟩,⟨(R Z2581 u52 52),Z6708,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3716,(R (R Z7539 u82 82) u99 99),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z854 65),(R Z4983 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1959,(R Z5628 u109 109),Z1959,Z1959⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6811 u99 99),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3947,Z7839,Z3947,Z3947⟩⟩⟩,⟨⟨⟨Z160,Z4516,Z160,Z160⟩,⟨Z1182,(R Z5151 u84 84),Z1182,Z1182⟩,⟨(R Z2236 u99 99),Z5930,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u63 (R u31 Z3229 31) 63),(R (R Z7075 u80 80) u99 99),(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z4801 u12 12) u76 76),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u31 Z1558 31),(R Z5418 u93 93),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R u63 Z2404 63),Z6284,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3503,Z7394,Z3503,Z3503⟩⟩,⟨⟨Z660,(R (R Z4892 u12 12) u76 76),Z660,Z660⟩,⟨Z1791,(R Z5536 u93 93),Z1791,Z1791⟩,⟨(R Z2634 u52 52),Z6735,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3762,(R Z7581 u99 99),Z3762,Z3762⟩⟩,⟨⟨Z943,Z5014,Z943,Z943⟩,⟨(R u7 Z1993 7),(R Z5680 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2855 120),(R (R Z6841 u28 28) u99 99),(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R (R Z4008 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4096,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1056,(R (R Z5059 u84 84) u93 93),Z1056,Z1056⟩,⟨(R u57 Z2089 57),Z5733,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2960 121),(R Z6894 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z247,Z4680,Z247,Z247⟩,⟨(R u121 Z1277 121),(R Z5224 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2271,Z6028,Z2271,Z2271⟩,⟨Z3353,(R Z7173 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4828 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1666 1),Z5444,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u40 Z2469 40),(R Z6412 u28 28),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3609,(R Z7438 u80 80),Z3609,Z3609⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z4929 u109 109),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1877,(R Z5570 u93 93),Z1877,Z1877⟩,⟨Z2719,Z6761,Z2719,Z2719⟩,⟨Z3833,(R Z7648 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4210,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,(R Z5098 u84 84),Z1088,Z1088⟩,⟨Z2162,Z5769,Z2162,Z2162⟩,⟨(R u57 Z3033 57),(R Z6940 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z297,(R (R (R Z4751 u12 12) u76 76) u84 84),Z297,Z297⟩,⟨Z1376,Z5247,Z1376,Z1376⟩,⟨Z2308,(R Z6116 u82 82),Z2308,Z2308⟩,⟨Z3413,(R Z7274 u99 99),Z3413,Z3413⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4851 u12 12) u76 76) u109 109),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1735,(R Z5482 u109 109),Z1735,Z1735⟩,⟨(R u121 Z2538 121),Z6524,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3663,(R (R Z7494 u82 82) u99 99),Z3663,Z3663⟩⟩,⟨⟨(R Z783 u12 12),(R Z4966 u93 93),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1924,Z5604,Z1924,Z1924⟩,⟨Z2770,(R Z6790 u80 80),Z2770,Z2770⟩,⟨Z3876,(R (R Z7750 u28 28) u99 99),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4399 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1141 7),(R Z5128 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2196,(R Z5826 u109 109),Z2196,Z2196⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7031,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4772 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u31 Z1458 31),Z5275,(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R u62 Z2367 62),Z6224,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3470,(R Z7322 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z621,(R (R Z4872 u12 12) u76 76),Z621,Z621⟩,⟨Z1760,(R Z5516 u93 93),Z1760,Z1760⟩,⟨(R Z2586 u52 52),(R Z6716 u80 80),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3729,(R (R Z7548 u82 82) u99 99),Z3729,Z3729⟩⟩,⟨⟨Z877,Z4992,Z877,Z877⟩,⟨(R Z1972 u104 104),Z5638,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 Z2816 126),Z6817,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z3984 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4532,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1203,(R (R Z5165 u84 84) u109 109),Z1203,Z1203⟩,⟨(R Z2241 u99 99),Z5960,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7089 u82 82),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4807 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u31 Z1564 31),(R (R Z5423 u93 93) u109 109),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R u63 Z2413 63),(R Z6304 u80 80),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3517,(R (R Z7403 u80 80) u82 82),Z3517,Z3517⟩⟩,⟨⟨Z678,(R Z4906 u84 84),Z678,Z678⟩,⟨Z1822,(R Z5542 u93 93),Z1822,Z1822⟩,⟨(R u116 Z2643 116),(R Z6741 u99 99),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3776,(R (R Z7590 u28 28) u99 99),Z3776,Z3776⟩⟩,⟨⟨(R Z967 u84 84),Z5019,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2018 71),Z5703,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6857,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,(R (R (R Z4018 u12 12) u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4132 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1074 u93 93),(R Z5063 u84 84),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u121 Z2117 121),Z5741,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6911,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z268,(R (R Z4736 u12 12) u76 76),Z268,Z268⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R Z5230 u93 93),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2280,(R Z6044 u80 80),Z2280,Z2280⟩,⟨Z3372,Z7182,Z3372,Z3372⟩⟩,⟨⟨Z440,(R (R Z4832 u12 12) u76 76),Z440,Z440⟩,⟨(R u65 Z1692 65),Z5454,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2486,Z6428,Z2486,Z2486⟩,⟨Z3620,(R (R Z7450 u28 28) u80 80),Z3620,Z3620⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4933,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1893,(R Z5577 u93 93),Z1893,Z1893⟩,⟨Z2731,Z6773,Z2731,Z2731⟩,⟨Z3858,Z7677,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4240,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1102,(R (R Z5104 u84 84) u93 93),Z1102,Z1102⟩,⟨Z2171,Z5784,Z2171,Z2171⟩,⟨(R u121 Z3059 121),(R Z6955 u82 82),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1390 u95 95),Z5259,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2318 u61 61),(R Z6144 u99 99),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3425,(R (R Z7293 u80 80) u82 82),Z3425,Z3425⟩⟩,⟨⟨Z538,(R (R Z4857 u12 12) u76 76),Z538,Z538⟩,⟨Z1744,Z5489,Z1744,Z1744⟩,⟨(R u121 Z2547 121),Z6620,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3690,(R Z7506 u82 82),Z3690,Z3690⟩⟩,⟨⟨(R u1 Z823 1),(R Z4972 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u40 Z1928 40),Z5610,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u62 Z2781 62),(R Z6798 u82 82),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3880,(R Z7799 u99 99),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z88,(R Z4405 u93 93),Z88,Z88⟩,⟨(R u7 Z1148 7),(R (R Z5140 u84 84) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2209,Z5855,Z2209,Z2209⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7054 u82 82),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4776 u12 12) u76 76) u109 109),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u62 Z1504 62),(R Z5288 u109 109),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2390 126),Z6244,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3488,Z7337,Z3488,Z3488⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R (R Z4879 u12 12) u76 76) u109 109),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1764,(R Z5522 u93 93),Z1764,Z1764⟩,⟨(R (R Z2611 u82 82) u122 122),Z6723,(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3738,(R Z7561 u82 82),Z3738,Z3738⟩⟩,⟨⟨Z917,Z5002,Z917,Z917⟩,⟨(R Z1976 u104 104),Z5659,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2837,Z6828,Z2837,Z2837⟩,(R (R (R Z3994 u12 12) u76 76) u93 93)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4548,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u120 Z1212 120),(R Z5185 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2245,(R Z5972 u80 80),Z2245,Z2245⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7103,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4814 u12 12) u76 76) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1606,(R Z5427 u93 93),Z1606,Z1606⟩,⟨Z2434,(R Z6340 u80 80),Z2434,Z2434⟩,⟨Z3524,(R (R Z7410 u80 80) u82 82),Z3524,Z3524⟩⟩,⟨⟨Z696,(R Z4911 u84 84),Z696,Z696⟩,⟨(R u40 Z1829 40),(R Z5546 u93 93),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2652,Z6747,Z2652,Z2652⟩,⟨Z3786,(R Z7596 u28 28),Z3786,Z3786⟩⟩,⟨⟨Z976,(R Z5030 u109 109),Z976,Z976⟩,⟨(R u40 Z2032 40),Z5712,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6863 u99 99),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,(R (R Z4030 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4160 u84 84) u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1078,(R Z5067 u84 84),Z1078,Z1078⟩,⟨(R Z2131 u109 109),(R Z5753 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3018,Z6921,Z3018,Z3018⟩⟩,⟨⟨Z288,(R (R Z4741 u12 12) u76 76),Z288,Z288⟩,⟨(R u31 Z1353 31),Z5236,(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨(R Z2291 u76 76),Z6060,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3378,(R (R Z7205 u28 28) u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4839 u12 12) u76 76),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u65 Z1704 65),Z5460,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2504 u80 80) u104 104),Z6464,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3641,(R (R Z7470 u80 80) u99 99),Z3641,Z3641⟩⟩,⟨⟨(R (R Z754 u80 80) u95 95),Z4955,(R (R Z754 u80 80) u95 95),(R (R Z754 u80 80) u95 95)⟩,⟨Z1898,Z5591,Z1898,Z1898⟩,⟨(R Z2741 u61 61),(R Z6780 u80 80),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3862,(R Z7705 u99 99),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4319,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1126 u94 94),(R (R Z5109 u84 84) u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2180,Z5796,Z2180,Z2180⟩,⟨(R (R Z3092 u52 52) u64 64),Z6976,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R (R Z4760 u12 12) u76 76) u84 84) u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u90 Z1421 90),Z5263,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 Z2351 62),Z6172,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3441,(R Z7301 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4862 u12 12) u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1751,Z5499,Z1751,Z1751⟩,⟨Z2556,(R Z6644 u99 99),Z2556,Z2556⟩,⟨Z3708,(R (R Z7515 u82 82) u99 99),Z3708,Z3708⟩⟩,⟨⟨(R u1 Z830 1),(R Z4977 u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1942,Z5615,Z1942,Z1942⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6806,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,⟨(R (R Z3895 u12 12) u76 76),(R Z7822 u99 99),(R (R Z3895 u12 12) u76 76),(R (R Z3895 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4470,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5144 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2219,(R Z5898 u82 82),Z2219,Z2219⟩,⟨(R u126 Z3201 126),Z7064,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4780 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u62 Z1516 62),Z5298,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2396 u109 109),Z6264,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3495,(R Z7370 u99 99),Z3495,Z3495⟩⟩,⟨⟨Z653,(R (R Z4885 u12 12) u76 76),Z653,Z653⟩,⟨Z1782,(R Z5528 u93 93),Z1782,Z1782⟩,⟨Z2630,Z6731,Z2630,Z2630⟩,⟨Z3757,(R Z7568 u28 28),Z3757,Z3757⟩⟩,⟨⟨Z938,Z5007,Z938,Z938⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5665,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u63 Z2843 63),Z6833,(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R (R Z3999 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4595,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1228 120),Z5211,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2253,Z5988,Z2253,Z2253⟩,⟨Z3319,Z7124,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R (R Z4818 u12 12) u76 76) u93 93) u109 109),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5433,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6360 u82 82),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3545,(R Z7415 u80 80),Z3545,Z3545⟩⟩,⟨⟨(R Z703 u94 94),(R Z4916 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u116 Z1858 116),(R (R Z5559 u93 93) u109 109),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6751,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3803,(R Z7615 u99 99),Z3803,Z3803⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z5036,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R u40 Z2051 40) u56 56),Z5719,(R (R u40 Z2051 40) u56 56),(R (R u40 Z2051 40) u56 56)⟩,⟨(R u57 Z2945 57),Z6871,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4042 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4080,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1046,Z5049,Z1046,Z1046⟩,⟨(R (R u40 Z2056 40) u56 56),(R Z5728 u109 109),(R (R u40 Z2056 40) u56 56),(R (R u40 Z2056 40) u56 56)⟩,⟨(R u121 Z2957 121),(R Z6887 u82 82),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4636 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5218,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2267 u12 12),Z6008,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3337,(R Z7157 u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4824 u12 12) u76 76) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5439,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2461,Z6404,Z2461,Z2461⟩,⟨Z3589,(R Z7428 u80 80),Z3589,Z3589⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4924,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1871,(R Z5566 u93 93),Z1871,Z1871⟩,⟨(R u116 Z2706 116),(R Z6757 u99 99),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3824,Z7629,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4200 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1084,(R Z5091 u84 84),Z1084,Z1084⟩,⟨Z2159,(R Z5764 u109 109),Z2159,Z2159⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6933 u80 80),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z294,(R (R Z4746 u12 12) u76 76),Z294,Z294⟩,⟨Z1361,Z5242,Z1361,Z1361⟩,⟨Z2299,Z6104,Z2299,Z2299⟩,⟨Z3386,Z7232,Z3386,Z3386⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4847 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1726,Z5476,Z1726,Z1726⟩,⟨(R u57 Z2512 57),(R Z6508 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3649,(R Z7485 u80 80),Z3649,Z3649⟩⟩,⟨⟨(R Z779 u12 12),Z4961,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1921 u109 109),(R Z5600 u109 109),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨Z2766,(R (R Z6786 u80 80) u99 99),Z2766,Z2766⟩,⟨Z3873,(R (R Z7741 u28 28) u99 99),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4356,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1135 7),(R Z5123 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2188 u122 122),(R Z5818 u109 109),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3116,(R Z7016 u99 99),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4769 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u31 Z1449 31),Z5271,(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨(R u62 Z2362 62),Z6192,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3452,(R Z7314 u82 82),Z3452,Z3452⟩⟩,⟨⟨Z615,(R (R Z4869 u12 12) u76 76),Z615,Z615⟩,⟨Z1757,(R (R Z5513 u93 93) u109 109),Z1757,Z1757⟩,⟨(R Z2582 u52 52),Z6713,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3718,(R Z7543 u82 82),Z3718,Z3718⟩⟩,⟨⟨(R u65 Z856 65),Z4984,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1968,(R Z5630 u109 109),Z1968,Z1968⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6812,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨(R (R Z3974 u12 12) u76 76),Z7850,(R (R Z3974 u12 12) u76 76),(R (R Z3974 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4518,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1193,(R Z5153 u84 84),Z1193,Z1193⟩,⟨(R Z2237 u99 99),Z5942,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u63 (R u31 Z3230 31) 63),(R Z7076 u80 80),(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4803 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z5419 u93 93),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R u63 Z2407 63),Z6292,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3505,(R (R Z7398 u80 80) u82 82),Z3505,Z3505⟩⟩,⟨⟨Z663,(R (R Z4896 u12 12) u76 76),Z663,Z663⟩,⟨Z1818,(R Z5537 u93 93),Z1818,Z1818⟩,⟨(R Z2635 u52 52),Z6737,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3763,Z7582,Z3763,Z3763⟩⟩,⟨⟨Z958,Z5015,Z958,Z958⟩,⟨(R u7 Z1995 7),(R Z5685 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2857 120),(R Z6844 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R (R Z4010 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4100,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1070 u93 93),(R Z5060 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2093 57),Z5734,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2961 121),Z6895,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z263,Z4716,Z263,Z263⟩,⟨(R u90 Z1317 90),(R Z5225 u93 93),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2273,Z6032,Z2273,Z2273⟩,⟨Z3355,(R Z7174 u82 82),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4829 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1672 1),(R Z5446 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u40 Z2472 40),Z6420,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3610,(R Z7440 u80 80),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z720 7),Z4930,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1879,(R Z5572 u93 93),Z1879,Z1879⟩,⟨Z2722,(R Z6764 u80 80),Z2722,Z2722⟩,⟨Z3835,Z7661,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4212,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1089,(R Z5100 u84 84),Z1089,Z1089⟩,⟨Z2164,Z5772,Z2164,Z2164⟩,⟨(R u121 Z3047 121),(R Z6942 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z298,(R (R (R Z4753 u12 12) u76 76) u84 84),Z298,Z298⟩,⟨Z1377,Z5251,Z1377,Z1377⟩,⟨Z2310,Z6120,Z2310,Z2310⟩,⟨Z3417,(R Z7275 u99 99),Z3417,Z3417⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4852 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1739,(R Z5483 u109 109),Z1739,Z1739⟩,⟨(R u121 Z2541 121),Z6532,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3665,(R Z7495 u82 82),Z3665,Z3665⟩⟩,⟨⟨Z811,(R Z4968 u93 93),Z811,Z811⟩,⟨(R u40 Z1925 40),Z5606,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2772,(R Z6793 u82 82),Z2772,Z2772⟩,⟨Z3877,(R (R Z7751 u28 28) u99 99),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4400 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R (R Z5130 u84 84) u109 109),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2198,Z5838,Z2198,Z2198⟩,⟨(R u62 Z3191 62),Z7033,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4773 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u31 Z1459 31),Z5279,(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨(R u62 Z2368 62),Z6232,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3471,(R Z7325 u99 99),Z3471,Z3471⟩⟩,⟨⟨Z623,(R (R Z4874 u12 12) u76 76),Z623,Z623⟩,⟨Z1761,(R Z5517 u93 93),Z1761,Z1761⟩,⟨(R u116 Z2587 116),(R Z6717 u82 82),(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3733,(R (R Z7549 u82 82) u99 99),Z3733,Z3733⟩⟩,⟨⟨(R Z885 u26 26),(R Z4994 u109 109),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1973 u104 104),Z5639,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 Z2818 126),Z6821,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z3990 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4534,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1205 u56 56),(R (R Z5168 u84 84) u109 109),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2242,Z5964,Z2242,Z2242⟩,⟨(R u126 Z3302 126),(R Z7097 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4809 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z5424 u93 93),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R u63 Z2415 63),(R Z6308 u80 80),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3519,(R (R (R Z7404 u80 80) u82 82) u99 99),Z3519,Z3519⟩⟩,⟨⟨Z683,(R (R Z4907 u84 84) u93 93),Z683,Z683⟩,⟨(R u40 Z1823 40),(R (R Z5543 u93 93) u109 109),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u116 Z2644 116),Z6742,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3778,(R Z7591 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R Z968 u84 84),(R Z5021 u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2019 71),(R Z5709 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6859,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R (R Z4022 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4136 u84 84) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1075 u93 93),(R Z5064 u84 84),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u121 Z2119 121),Z5743,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6918 u82 82),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z269,(R (R (R Z4737 u12 12) u76 76) u93 93),Z269,Z269⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R Z5231 u93 93),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2282,(R Z6048 u82 82),Z2282,Z2282⟩,⟨Z3373,(R (R Z7195 u80 80) u99 99),Z3373,Z3373⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4834 u12 12) u76 76),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u65 Z1694 65),(R Z5456 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2501 u104 104),Z6440,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3632,(R (R Z7461 u80 80) u99 99),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z742 71),Z4935,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1894,Z5587,Z1894,Z1894⟩,⟨Z2735,Z6776,Z2735,Z2735⟩,⟨Z3859,Z7682,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4248,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1105,(R (R Z5105 u84 84) u93 93),Z1105,Z1105⟩,⟨Z2173,(R Z5789 u109 109),Z2173,Z2173⟩,⟨(R u121 Z3060 121),Z6959,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1391,(R Z5260 u109 109),Z1391,Z1391⟩,⟨(R Z2319 u61 61),Z6148,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3427,(R Z7294 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4859 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1746,Z5492,Z1746,Z1746⟩,⟨(R u121 Z2548 121),Z6628,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3691,(R Z7508 u82 82),Z3691,Z3691⟩⟩,⟨⟨(R u1 Z825 1),(R Z4973 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u40 Z1935 40),Z5611,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u62 Z2789 62),(R (R Z6799 u82 82) u99 99),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3881,(R Z7800 u99 99),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4408 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5141 u84 84),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2210,Z5858,Z2210,Z2210⟩,⟨(R u126 Z3195 126),Z7055,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z334,(R (R Z4777 u12 12) u76 76),Z334,Z334⟩,⟨(R u62 Z1509 62),Z5292,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2391 126),Z6248,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3489,(R Z7346 u99 99),Z3489,Z3489⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R (R Z4881 u12 12) u76 76) u109 109),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1768,(R (R Z5524 u93 93) u109 109),Z1768,Z1768⟩,⟨Z2613,(R Z6724 u99 99),Z2613,Z2613⟩,⟨Z3739,(R Z7563 u82 82),Z3739,Z3739⟩⟩,⟨⟨Z919,Z5003,Z919,Z919⟩,⟨Z1977,Z5661,Z1977,Z1977⟩,⟨Z2838,(R Z6829 u28 28),Z2838,Z2838⟩,(R (R (R Z3995 u12 12) u76 76) u93 93)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4560 u109 109),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u120 Z1217 120),(R Z5188 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2247,(R Z5976 u82 82),Z2247,Z2247⟩,⟨(R u126 Z3306 126),Z7112,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4815 u12 12) u76 76) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u31 Z1608 31),(R Z5429 u93 93),(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6348 u80 80),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3525,(R Z7411 u80 80),Z3525,Z3525⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z4913 u84 84) u109 109),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u40 Z1831 40),(R Z5547 u93 93),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2657,Z6748,Z2657,Z2657⟩,⟨Z3787,(R Z7605 u99 99),Z3787,Z3787⟩⟩,⟨⟨Z982,(R Z5031 u109 109),Z982,Z982⟩,⟨(R u40 Z2035 40),Z5713,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u120 (R Z2928 u104 104) 120),(R Z6865 u99 99),(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩,(R (R Z4031 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4162 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1079,(R Z5069 u84 84),Z1079,Z1079⟩,⟨Z2136,Z5754,Z2136,Z2136⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6925 u99 99),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z289,(R (R Z4742 u12 12) u76 76),Z289,Z289⟩,⟨Z1355,Z5237,Z1355,Z1355⟩,⟨(R Z2292 u76 76),(R Z6076 u99 99),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3380,(R Z7209 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4840 u12 12) u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1706 u99 99),Z5462,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2505 u80 80) u104 104),(R Z6468 u99 99),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3642,(R (R Z7471 u80 80) u99 99),Z3642,Z3642⟩⟩,⟨⟨Z761,Z4956,Z761,Z761⟩,⟨Z1900,Z5593,Z1900,Z1900⟩,⟨(R Z2743 u61 61),(R Z6781 u80 80),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3863,(R Z7714 u99 99),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4328,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z5111 u84 84) u93 93),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R Z2183 u122 122),Z5800,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6978,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u90 Z1424 90),Z5264,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2354 62),(R Z6176 u80 80),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3443,(R Z7303 u80 80),Z3443,Z3443⟩⟩,⟨⟨Z599,(R (R Z4863 u12 12) u76 76),Z599,Z599⟩,⟨Z1752,(R Z5509 u93 93),Z1752,Z1752⟩,⟨Z2560,(R Z6652 u99 99),Z2560,Z2560⟩,⟨Z3710,(R Z7516 u82 82),Z3710,Z3710⟩⟩,⟨⟨(R u65 Z849 65),Z4979,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1955,(R Z5617 u109 109),Z1955,Z1955⟩,⟨(R u126 Z2803 126),Z6807,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3898,(R Z7827 u99 99),Z3898,Z3898⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4490,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5146 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2221,Z5902,Z2221,Z2221⟩,⟨(R u126 Z3202 126),(R (R Z7068 u80 80) u82 82),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4782 u12 12) u76 76),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u62 Z1520 62),Z5299,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2401,(R Z6268 u99 99),Z2401,Z2401⟩,⟨Z3498,(R Z7377 u99 99),Z3498,Z3498⟩⟩,⟨⟨Z654,(R (R Z4887 u12 12) u76 76),Z654,Z654⟩,⟨Z1787,(R Z5530 u93 93),Z1787,Z1787⟩,⟨Z2631,Z6732,Z2631,Z2631⟩,⟨Z3758,Z7572,Z3758,Z3758⟩⟩,⟨⟨Z940,Z5008,Z940,Z940⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5670,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R Z2848 u56 56),Z6835,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z4002 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4597,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1229 u84 84),Z5212,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2254,(R Z5992 u28 28),Z2254,Z2254⟩,⟨Z3321,(R (R Z7130 u28 28) u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4819 u12 12) u76 76) u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1650,(R Z5435 u109 109),Z1650,Z1650⟩,⟨(R Z2452 u127 127),(R (R Z6376 u82 82) u99 99),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3546,(R (R Z7416 u80 80) u99 99),Z3546,Z3546⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4917 u84 84),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1859,(R (R Z5560 u93 93) u109 109),Z1859,Z1859⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6752,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3805,(R Z7617 u99 99),Z3805,Z3805⟩⟩,⟨⟨Z1023,Z5037,Z1023,Z1023⟩,⟨(R u40 Z2052 40),Z5723,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6873,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R (R Z4043 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4092 u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1047,Z5052,Z1047,Z1047⟩,⟨Z2083,(R Z5730 u109 109),Z2083,Z2083⟩,⟨(R u121 Z2958 121),Z6888,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4644 u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5222 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2269,Z6016,Z2269,Z2269⟩,⟨Z3351,Z7159,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4826 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1659,Z5441,Z1659,Z1659⟩,⟨(R u40 Z2463 40),Z6408,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3595,(R Z7436 u80 80),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z714 7),Z4926,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1874,(R Z5567 u93 93),Z1874,Z1874⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6758,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3825,Z7637,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4204,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1086,(R (R Z5094 u84 84) u109 109),Z1086,Z1086⟩,⟨Z2160,(R Z5766 u109 109),Z2160,Z2160⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6934 u80 80),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z295,(R (R Z4747 u12 12) u76 76),Z295,Z295⟩,⟨Z1369,Z5243,Z1369,Z1369⟩,⟨Z2304,Z6108,Z2304,Z2304⟩,⟨Z3388,Z7242,Z3388,Z3388⟩⟩,⟨⟨Z493,(R (R Z4849 u12 12) u76 76),Z493,Z493⟩,⟨Z1729,Z5479,Z1729,Z1729⟩,⟨(R u57 Z2518 57),Z6509,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3651,(R Z7489 u82 82),Z3651,Z3651⟩⟩,⟨⟨(R Z780 u12 12),Z4962,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1922 u109 109),Z5601,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2767,(R Z6787 u80 80),Z2767,Z2767⟩,⟨Z3874,(R Z7744 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4371 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5125 u84 84),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2189,(R Z5819 u109 109),Z2189,Z2189⟩,⟨(R u116 Z3117 116),(R Z7018 u99 99),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4770 u12 12) u76 76) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u31 Z1450 31),Z5272,(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R u62 Z2364 62),(R Z6208 u99 99),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3458,(R Z7319 u82 82),Z3458,Z3458⟩⟩,⟨⟨Z618,(R (R Z4870 u12 12) u76 76),Z618,Z618⟩,⟨Z1758,(R Z5514 u93 93),Z1758,Z1758⟩,⟨(R Z2584 u52 52),Z6714,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3725,(R Z7545 u82 82),Z3725,Z3725⟩⟩,⟨⟨(R Z859 u82 82),Z4987,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1969,Z5632,Z1969,Z1969⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6814,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4524 u109 109),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1194,(R Z5155 u84 84),Z1194,Z1194⟩,⟨(R Z2239 u99 99),Z5956,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z7078 u80 80),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R (R Z4805 u12 12) u76 76) u109 109),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u63 (R u31 Z1562 31) 63),(R Z5420 u93 93),(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨(R u63 Z2409 63),(R (R Z6296 u80 80) u82 82),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3506,(R (R Z7399 u80 80) u82 82),Z3506,Z3506⟩⟩,⟨⟨Z667,(R (R Z4899 u12 12) u76 76),Z667,Z667⟩,⟨(R u40 Z1819 40),(R Z5538 u93 93),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2637 u52 52),(R Z6738 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3764,Z7584,Z3764,Z3764⟩⟩,⟨⟨(R Z964 u84 84),Z5016,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1996 7),Z5691,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2877 u127 127),(R Z6845 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R (R Z4012 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4108,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1072,(R Z5061 u84 84),Z1072,Z1072⟩,⟨(R u57 Z2095 57),Z5736,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2962 121),Z6897,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z266,(R (R (R Z4733 u12 12) u76 76) u84 84),Z266,Z266⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R Z5227 u93 93) u109 109),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2274,Z6036,Z2274,Z2274⟩,⟨Z3357,Z7176,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4830 u12 12) u76 76) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1674 1),Z5450,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2477 u64 64),(R Z6424 u99 99),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3613,(R (R (R Z7446 u28 28) u80 80) u99 99),Z3613,Z3613⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4931,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1885,(R Z5573 u93 93),Z1885,Z1885⟩,⟨Z2723,Z6767,Z2723,Z2723⟩,⟨Z3840,(R Z7667 u99 99),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4226,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,(R (R Z5102 u84 84) u93 93),Z1095,Z1095⟩,⟨Z2166,Z5774,Z2166,Z2166⟩,⟨(R u121 Z3048 121),(R Z6947 u82 82),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1388 u95 95),Z5254,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2313,Z6124,Z2313,Z2313⟩,⟨Z3422,(R Z7277 u99 99),Z3422,Z3422⟩⟩,⟨⟨Z519,(R (R Z4853 u12 12) u76 76),Z519,Z519⟩,⟨Z1740,(R Z5486 u109 109),Z1740,Z1740⟩,⟨(R u121 Z2542 121),(R Z6604 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3670,(R Z7497 u82 82),Z3670,Z3670⟩⟩,⟨⟨(R u1 Z814 1),(R Z4969 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u40 Z1926 40),Z5608,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u62 Z2777 62),(R Z6795 u82 82),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3878,(R Z7755 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4402 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1145 7),(R Z5136 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2204,Z5845,Z2204,Z2204⟩,⟨(R u62 Z3192 62),Z7037,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4774 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u31 Z1461 31),(R Z5285 u109 109),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u126 Z2386 126),(R Z6236 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3472,Z7326,Z3472,Z3472⟩⟩,⟨⟨Z625,(R (R (R Z4876 u12 12) u76 76) u109 109),Z625,Z625⟩,⟨Z1762,(R Z5519 u93 93),Z1762,Z1762⟩,⟨(R u116 Z2589 116),Z6718,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3735,(R (R Z7551 u82 82) u99 99),Z3735,Z3735⟩⟩,⟨⟨Z887,Z4995,Z887,Z887⟩,⟨(R Z1974 u104 104),Z5645,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2825,(R Z6822 u99 99),Z2825,Z2825⟩,(R (R Z3992 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4540,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1206 u56 56),(R (R Z5170 u84 84) u109 109),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2243,Z5968,Z2243,Z2243⟩,⟨(R u126 Z3303 126),(R Z7100 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4811 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u63 (R u31 Z1568 31) 63),(R Z5425 u93 93),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨Z2423,(R (R Z6324 u80 80) u99 99),Z2423,Z2423⟩,⟨Z3521,(R (R Z7405 u80 80) u82 82),Z3521,Z3521⟩⟩,⟨⟨Z685,(R Z4909 u84 84),Z685,Z685⟩,⟨(R u40 Z1825 40),(R Z5544 u93 93),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u116 Z2646 116),Z6744,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3780,(R Z7593 u28 28),Z3780,Z3780⟩⟩,⟨⟨Z971,Z5022,Z971,Z971⟩,⟨(R u71 Z2023 71),Z5710,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 Z2913 120),Z6860,(R u120 Z2913 120),(R u120 Z2913 120)⟩,(R (R Z4024 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4146 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,(R (R Z5065 u84 84) u109 109),Z1076,Z1076⟩,⟨(R u121 Z2123 121),Z5745,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6919,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z270,(R (R Z4738 u12 12) u76 76),Z270,Z270⟩,⟨Z1341,(R Z5233 u93 93),Z1341,Z1341⟩,⟨Z2285,Z6052,Z2285,Z2285⟩,⟨Z3375,(R Z7196 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R Z465 u26 26),(R (R Z4836 u12 12) u76 76),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u65 Z1695 65),Z5458,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2502 u80 80) u104 104),Z6448,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3633,(R Z7464 u80 80),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z746 71),(R Z4952 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1895,Z5588,Z1895,Z1895⟩,⟨Z2738,Z6778,Z2738,Z2738⟩,⟨Z3860,Z7684,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4315 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1118,(R (R (R Z5107 u84 84) u93 93) u109 109),Z1118,Z1118⟩,⟨Z2175,(R Z5790 u109 109),Z2175,Z2175⟩,⟨(R Z3069 u127 127),(R Z6961 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1392 u95 95),Z5261,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2320 u61 61),Z6160,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3428,(R Z7295 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R Z4860 u12 12) u76 76) u109 109),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1749,Z5495,Z1749,Z1749⟩,⟨(R u121 Z2550 121),(R Z6632 u99 99),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3696,(R Z7511 u82 82),Z3696,Z3696⟩⟩,⟨⟨(R u1 Z827 1),(R Z4974 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u40 Z1936 40),Z5612,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u62 Z2790 62),(R Z6802 u82 82),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3882,(R Z7802 u99 99),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4416 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5142 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2212,Z5874,Z2212,Z2212⟩,⟨(R u126 Z3197 126),Z7056,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4778 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u62 Z1510 62),Z5294,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2393 126),Z6252,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3491,Z7347,Z3491,Z3491⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z4883 u12 12) u76 76),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1771,(R Z5525 u93 93),Z1771,Z1771⟩,⟨Z2626,Z6725,Z2626,Z2626⟩,⟨Z3754,(R Z7565 u82 82),Z3754,Z3754⟩⟩,⟨⟨Z924,(R Z5004 u109 109),Z924,Z924⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5663,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u63 Z2839 63),Z6831,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R (R Z3996 u12 12) u76 76) u93 93)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4564,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u120 Z1223 120),(R Z5208 u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2248,Z5980,Z2248,Z2248⟩,⟨Z3317,(R Z7121 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4816 u12 12) u76 76) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u31 Z1609 31),Z5431,(R u31 Z1609 31),(R u31 Z1609 31)⟩,⟨(R Z2449 u109 109),(R Z6352 u82 82),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3528,(R Z7412 u80 80),Z3528,Z3528⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4914 u84 84),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u40 Z1836 40),(R Z5549 u93 93),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R Z2665 u99 99),(R Z6749 u80 80),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3789,(R Z7612 u99 99),Z3789,Z3789⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5032 u109 109),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u40 Z2041 40),Z5715,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u57 Z2939 57),(R Z6866 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4034 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4168 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1080,(R Z5071 u84 84),Z1080,Z1080⟩,⟨Z2147,Z5759,Z2147,Z2147⟩,⟨(R u57 Z3020 57),Z6926,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z291,(R (R (R Z4743 u12 12) u76 76) u109 109),Z291,Z291⟩,⟨(R u31 Z1358 31),(R Z5239 u109 109),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R Z2293 u76 76),Z6080,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3382,Z7215,Z3382,Z3382⟩⟩,⟨⟨Z484,(R (R Z4842 u12 12) u76 76),Z484,Z484⟩,⟨Z1712,Z5467,Z1712,Z1712⟩,⟨(R (R Z2506 u80 80) u104 104),Z6472,(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3644,(R (R Z7473 u80 80) u99 99),Z3644,Z3644⟩⟩,⟨⟨Z762,(R Z4958 u109 109),Z762,Z762⟩,⟨Z1903,Z5594,Z1903,Z1903⟩,⟨(R Z2744 u61 61),(R Z6782 u80 80),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3864,Z7720,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4347,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1128 u82 82) u94 94),(R (R Z5113 u84 84) u93 93),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R Z2185 u122 122),Z5805,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6986,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1427,Z5266,Z1427,Z1427⟩,⟨(R u62 Z2356 62),(R Z6180 u82 82),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3445,(R Z7306 u80 80),Z3445,Z3445⟩⟩,⟨⟨Z603,(R (R Z4864 u12 12) u76 76),Z603,Z603⟩,⟨Z1753,(R Z5510 u93 93),Z1753,Z1753⟩,⟨Z2566,Z6664,Z2566,Z2566⟩,⟨Z3712,(R Z7518 u82 82),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z851 65),Z4980,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1956,(R Z5625 u109 109),Z1956,Z1956⟩,⟨(R u126 Z2806 126),(R Z6808 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3915,(R Z7829 u99 99),Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4498,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5149 u84 84) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2222,Z5906,Z2222,Z2222⟩,⟨(R u126 Z3207 126),(R Z7069 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4799 u12 12) u76 76) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u31 Z1554 31),Z5301,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2402,Z6272,Z2402,Z2402⟩,⟨Z3500,(R Z7382 u99 99),Z3500,Z3500⟩⟩,⟨⟨Z655,(R (R Z4889 u12 12) u76 76),Z655,Z655⟩,⟨Z1788,(R (R Z5534 u93 93) u109 109),Z1788,Z1788⟩,⟨Z2632,(R Z6733 u80 80),Z2632,Z2632⟩,⟨Z3759,Z7577,Z3759,Z3759⟩⟩,⟨⟨Z941,Z5010,Z941,Z941⟩,⟨(R u7 Z1990 7),Z5673,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2852 120),Z6838,(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R (R Z4004 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4614,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1235,(R Z5214 u109 109),Z1235,Z1235⟩,⟨Z2256,Z6000,Z2256,Z2256⟩,⟨Z3322,(R Z7145 u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4820 u12 12) u76 76) u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1654 u94 94) u95 95),Z5436,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6380 u82 82),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3547,(R Z7417 u80 80),Z3547,Z3547⟩⟩,⟨⟨Z705,(R Z4919 u84 84),Z705,Z705⟩,⟨(R u116 Z1860 116),(R (R Z5561 u93 93) u109 109),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2700 116),Z6753,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3806,Z7620,Z3806,Z3806⟩⟩,⟨⟨Z1027,Z5038,Z1027,Z1027⟩,⟨(R (R u40 Z2053 40) u56 56),(R Z5725 u109 109),(R (R u40 Z2053 40) u56 56),(R (R u40 Z2053 40) u56 56)⟩,⟨(R u121 Z2954 121),Z6878,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4044 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30235 ok30235)
