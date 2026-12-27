import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s34457 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506557) (lf 7969885242734605287460) (lf 90117)) (node (lf 8338730055520019054755) (lf 1035913683047972892) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259987013) (lf 1026932871938097228) (lf 57729259987013) (lf 57729259987013)) (node (lf 909415) (lf 693636807732150280) (lf 909415) (lf 909415))) (node (node (lf 81000833945388945089052676) (lf 1035922481624170540) (lf 122058542874686) (lf 81000833945388945089052676)) (node (lf 11068532859376786243596) (lf 94565114232876) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1071978770998051014) (lf 9150621013826612281444) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9445854496202495295672) (lf 127555697704968) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 46732801122323) (lf 1035933476740448320) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824099) (lf 1117012562409111604) (lf 12550824099) (lf 12550824099)) (node (lf 123160269373646) (lf 1130493676490096662) (lf 123160269373646) (lf 123160269373646)) (node (lf 3375389) (lf 7305658327697637818380) (lf 3375389) (lf 3375389))) (node (node (lf 88521223348365) (lf 1026940568519524363) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691421857) (lf 105558888316992) (lf 106115691421857) (lf 106115691421857)) (node (lf 135805324288199) (lf 1130531061228175402) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375445) (lf 999892585831284758) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1204359) (lf 774704900767711243) (lf 909828290939273254) (lf 1204359)) (node (lf 1368103) (lf 9150620974244193681436) (lf 1368103) (lf 1368103)) (node (lf 50032947060803) (lf 1117004865827848268) (lf 50032947060803) (lf 50032947060803)) (node (lf 893033) (lf 891797393312530440) (lf 893033) (lf 893033))) (node (node (lf 253969) (lf 9060401204) (lf 1071984267011932264) (lf 253969)) (node (lf 8707655931444491223180) (lf 864793387331960884) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 46734814781461) (lf 137999715434504) (lf 46734814781461) (lf 46734814781461)) (node (lf 1810621) (lf 972886377069330440) (lf 1810621) (lf 1810621))) (node (node (lf 14563860629) (lf 126453166161992) (lf 14563860629) (lf 14563860629)) (node (lf 34638576050203) (lf 8265006138411358617658) (lf 34638576050203) (lf 34638576050203)) (node (lf 1153045214564941984) (lf 1130507970409906202) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3375405) (lf 7305793435686459179020) (lf 3375405) (lf 3375405))) (node (node (lf 4228112411) (lf 1117015862219309152) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595480224) (lf 981890278997311552) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7047274597) (lf 1130512370872401982) (lf 7047274597) (lf 7047274597)) (node (lf 3318163) (lf 6272631660065350516762) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 85767678558219) (lf 8560262118987189125158) (lf 4630618117)) (node (lf 3288637449) (lf 864785692092792876) (lf 3288637449) (lf 3288637449)) (node (lf 1679437) (lf 1035953265466703956) (lf 1679437) (lf 1679437)) (node (lf 2023651) (lf 972867685371379720) (lf 2023651) (lf 2023651))) (node (node (lf 1695919) (lf 864793387331960843) (lf 1044957173837004888) (lf 1695919)) (node (lf 11879702695) (lf 112155286896692) (lf 11879702695) (lf 11879702695)) (node (lf 53332287348809) (lf 138004279394312) (lf 53332287348809) (lf 53332287348809)) (node (lf 3449251) (lf 6493920523659648335884) (lf 3449251) (lf 3449251))) (node (node (lf 50029725442067) (lf 112159515033676) (lf 50029725442067) (lf 50029725442067)) (node (lf 9224227823600260169882) (lf 1026922976333430842) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 59930162520133) (lf 1130514567882424352) (lf 59930162520133) (lf 59930162520133)) (node (lf 3440955) (lf 828752501322055700) (lf 3440955) (lf 3440955))) (node (node (lf 10625756950164884652048) (lf 8486276978811053899804) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1613893) (lf 112157300195400) (lf 1613893) (lf 1613893)) (node (lf 15638249700) (lf 1130534361642156102) (lf 15638249700) (lf 15638249700)) (node (lf 3359083) (lf 7305649331493499338784) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1630343) (lf 864785690750451723) (lf 1044936280431722544) (lf 1630343)) (node (lf 102815948431523) (lf 8265060173910305767468) (lf 102815948431523) (lf 102815948431523)) (node (lf 1062970472097464460) (lf 126450951569494) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16712130791) (lf 882798990016725000) (lf 16712130791) (lf 16712130791))) (node (node (lf 96767761850508) (lf 102261695397899) (lf 96767761850508) (lf 96767761850508)) (node (lf 401425) (lf 119852807913524) (lf 401425) (lf 401425)) (node (lf 122610245066955) (lf 1130514566540247052) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244303) (lf 6493947545257412608012) (lf 3244303) (lf 3244303))) (node (node (lf 8043618172539877081226) (lf 136347495596043) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 516127) (lf 1116994970223198266) (lf 516127) (lf 516127)) (node (lf 9003074085041038983332) (lf 134702523793446) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3162439) (lf 1044936278552674324) (lf 3162439) (lf 3162439))) (node (node (lf 2617548835) (lf 7527136358968959959068) (lf 2617548835) (lf 2617548835)) (node (lf 1026932878448541828) (lf 119853881704520) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315742821) (lf 855760899175186440) (lf 7315742821) (lf 7315742821)) (node (lf 3506547) (lf 7453250307880231714852) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 155659) (lf 3408255) (lf 6494019617145101828134) (lf 155659)) (node (lf 3557138469) (lf 1035913683047989276) (lf 3557138469) (lf 3557138469)) (node (lf 4899528713) (lf 8265123241897275113548) (lf 4899528713) (lf 4899528713)) (node (lf 7449960527) (lf 765694402843820040) (lf 7449960527) (lf 7449960527))) (node (node (lf 95118293082253) (lf 1116987274916986924) (lf 972885284000301124) (lf 95118293082253)) (node (lf 130304007577771) (lf 8486484153190006341676) (lf 130304007577771) (lf 130304007577771)) (node (lf 6510190665) (lf 137999716098084) (lf 6510190665) (lf 6510190665)) (node (lf 2105595) (lf 909831583300042760) (lf 2105595) (lf 2105595))) (node (node (lf 10182981046450943836164) (lf 1116998270033264704) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1387172460461703188) (lf 1117015860944044084) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123160269275294) (lf 1130507970141470742) (lf 123160269275294) (lf 123160269275294)) (node (lf 3490077) (lf 7231889365801174908940) (lf 3490077) (lf 3490077))) (node (node (lf 121506572181645) (lf 1117012562409111563) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691323553) (lf 1035933474257272896) (lf 106115691323553) (lf 106115691323553)) (node (lf 127008828350631) (lf 1130512369932877872) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490133) (lf 122058139942934) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335435) (lf 837755296490422283) (lf 1071957877524906022) (lf 1335435)) (node (lf 127005338427555) (lf 918828887084269612) (lf 127005338427555) (lf 127005338427555)) (node (lf 99740291179273090748661770) (lf 126450683002964) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657385143260479536) (lf 792721498568917000) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1187975) (lf 123154362794036) (lf 8560181067388035842110) (lf 1187975)) (node (lf 1433647) (lf 1035930175722176564) (lf 1433647) (lf 1433647)) (node (lf 102762974708232082422267924) (lf 138000520839176) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3129406) (lf 972888576092618760) (lf 3129406) (lf 3129406))) (node (node (lf 14563942549) (lf 112155823800331) (lf 14563942549) (lf 14563942549)) (node (lf 1414162721943142426) (lf 9150449853951027707962) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6913040483) (lf 1130514567479771162) (lf 6913040483) (lf 6913040483)) (node (lf 3375413) (lf 999910177346502668) (lf 3375413) (lf 3375413))) (node (node (lf 12819112095) (lf 1117018061242564708) (lf 12819112095) (lf 12819112095)) (node (lf 4765294659) (lf 1008911876761583680) (lf 4765294659) (lf 4765294659)) (node (lf 8121032807) (lf 1044939575007182910) (lf 8121032807) (lf 8121032807)) (node (lf 3490145) (lf 7010510430214329516058) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074117765) (lf 1008892084880637963) (lf 7305703380186586021930) (lf 11074117765)) (node (lf 1333091880531165192) (lf 8412580083304722071596) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 7315496973) (lf 1117019159478976596) (lf 7315496973) (lf 7315496973)) (node (lf 2056403) (lf 101166210138120) (lf 2056403) (lf 2056403))) (node (node (lf 2214731789) (lf 918836583665713163) (lf 2214731789) (lf 2214731789)) (node (lf 12819226795) (lf 123151745351732) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769429) (lf 1130485979237498892) (lf 66526963769429) (lf 66526963769429)) (node (lf 3383707) (lf 7305577262904345001996) (lf 3383707) (lf 3383707))) (node (node (lf 85232590831888008332066826) (lf 5772050443) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559213) (lf 1035930175722405946) (lf 12953559213) (lf 12953559213)) (node (lf 107598678058756990325784612) (lf 1130496975964553252) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3350935) (lf 6494001592850987663380) (lf 3350935) (lf 3350935))) (node (node (lf 10805829789) (lf 85767544537116) (lf 10805829789) (lf 10805829789)) (node (lf 55530505183301) (lf 123151745450056) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030211084331) (lf 138004280361064) (lf 61030211084331) (lf 61030211084331)) (node (lf 3506539) (lf 7453232291282698944544) (lf 3506539) (lf 3506539)))) (node (node (node (lf 106507) (lf 918828891312324652) (lf 8560145030894435418160) (lf 106507)) (node (lf 837765199746654346) (lf 9150503889449974857772) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 647243) (lf 1026940568922259546) (lf 647243) (lf 647243)) (node (lf 206716307144808) (lf 855780690384781320) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1812127763) (lf 105562176553024) (lf 1812127763) (lf 1812127763)) (node (lf 105564995961004) (lf 7114227764) (lf 105564995961004) (lf 105564995961004)) (node (lf 9224371956933029675162) (lf 1130488178797658132) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178773) (lf 999883789067042828) (lf 3178773) (lf 3178773))) (node (node (lf 15944730714125) (lf 119856096297046) (lf 15944730714125) (lf 15944730714125)) (node (lf 105565935583406) (lf 981890277923422272) (lf 105565935583406) (lf 105565935583406)) (node (lf 57731273252903) (lf 1130512369261789222) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342663) (lf 7969885233938512265236) (lf 3342663) (lf 3342663))) (node (node (lf 6644097059) (lf 8412580074508629049372) (lf 6644097059) (lf 6644097059)) (node (lf 47834058006599) (lf 1117015860944044104) (lf 47834058006599) (lf 47834058006599)) (node (lf 893005) (lf 1044912086343319560) (lf 893005) (lf 893005)) (node (lf 3424633) (lf 7969786163542802956324) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548899) (lf 3539327) (lf 8560054953404329705510) (lf 548899)) (node (lf 125905692565667) (lf 8486484144393913319452) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047028805) (lf 8412724216084984234060) (lf 7047028805) (lf 7047028805)) (node (lf 16040706222) (lf 882787994900283400) (lf 16040706222) (lf 16040706222))) (node (node (lf 112710479093893) (lf 9060286516) (lf 122059079745606) (lf 112710479093893)) (node (lf 97318390243469) (lf 8486511174787770613804) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644405983100600336) (lf 137998104625160) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 2105581) (lf 1071961172301299720) (lf 2105581) (lf 2105581))) (node (node (lf 85771907383428) (lf 9060401224) (lf 85771907383428) (lf 85771907383428)) (node (lf 3422871575) (lf 126450951569460) (lf 3422871575) (lf 3422871575)) (node (lf 193520556769312) (lf 138003608682518) (lf 193520556769312) (lf 193520556769312)) (node (lf 3244321) (lf 7010555458514021908492) (lf 3244321) (lf 3244321))) (node (node (lf 8117414157133615939724) (lf 1035951068658057312) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557105825) (lf 1008911876090413120) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076870068535266394310) (lf 1130534360165761072) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424599) (lf 999907978994302998) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597603) (lf 85766739034123) (lf 8560145025396877279270) (lf 1597603)) (node (lf 126455515504774) (lf 94565113954348) (lf 126455515504774) (lf 126455515504774)) (node (lf 120410416455883) (lf 1026940568519524436) (lf 120410416455883) (lf 120410416455883)) (node (lf 811059) (lf 122056528363528) (lf 811059) (lf 811059))) (node (node (lf 1302667) (lf 126450682724363) (lf 7969885260326791331908) (lf 1302667)) (node (lf 7449485359) (lf 105558753935412) (lf 7449485359) (lf 7449485359)) (node (lf 48934106488855) (lf 138001863180296) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248821441) (lf 1071975465952673800) (lf 17248821441) (lf 17248821441))) (node (node (lf 118757994446996) (lf 112159514869836) (lf 118757994446996) (lf 118757994446996)) (node (lf 105015911276715) (lf 1008908577555415098) (lf 105015911276715) (lf 105015911276715)) (node (lf 6913024035) (lf 1130493677161185312) (lf 6913024035) (lf 6913024035)) (node (lf 3506485) (lf 6125012668180596998164) (lf 3506485) (lf 3506485))) (node (node (lf 14966579355) (lf 1117019160754192486) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 1035933474525855808) (lf 13624713411) (lf 13624713411)) (node (lf 860261) (lf 138003609059396) (lf 860261) (lf 860261)) (node (lf 3424613) (lf 8560036932408750424090) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221798021) (lf 85771235967004) (lf 1071957877793341482) (lf 13221798021)) (node (lf 58827831877675) (lf 94563637723180) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713566560397) (lf 119853881704534) (lf 112713566560397) (lf 112713566560397)) (node (lf 1728691) (lf 909818389160312840) (lf 1728691) (lf 1728691))) (node (node (lf 3288473609) (lf 102263910219834) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 136347495497780) (lf 16040583343) (lf 16040583343)) (node (lf 16644833497) (lf 1130493675819008012) (lf 16644833497) (lf 16644833497)) (node (lf 3260681) (lf 8781316788803793485836) (lf 3260681) (lf 3260681))) (node (node (lf 120407194837147) (lf 123154631229524) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564735) (lf 9150566947541339553850) (lf 1564735) (lf 1564735)) (node (lf 128108474425509) (lf 1130512369127571492) (lf 128108474425509) (lf 128108474425509)) (node (lf 3473729) (lf 999890386673778708) (lf 3473729) (lf 3473729))) (node (node (lf 15100813469) (lf 85769020932124) (lf 15100813469) (lf 15100813469)) (node (lf 97926090784102505085681668) (lf 136347495596104) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61030076801067) (lf 666609712007053320) (lf 61030076801067) (lf 61030076801067)) (node (lf 3408241) (lf 6272640672762163413028) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1155211) (lf 94567328825388) (lf 7453376415266868084784) (lf 1155211)) (node (lf 26941055131685) (lf 1026915279752036396) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 1117012562409242714) (lf 7449731147) (lf 7449731147)) (node (lf 136905775325369) (lf 972874282441244680) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013707411) (lf 105558753935371) (lf 12013707411) (lf 12013707411)) (node (lf 105564995944592) (lf 125351037157428) (lf 105564995944592) (lf 105564995944592)) (node (lf 15101305051) (lf 1130500273425743892) (lf 15101305051) (lf 15101305051)) (node (lf 3326229) (lf 7305631306099873546252) (lf 3326229) (lf 3326229))) (node (node (lf 1279038238836817932) (lf 126450683002891) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015844126878) (lf 105560230395968) (lf 105015844126878) (lf 105015844126878)) (node (lf 13208364209916567371814) (lf 1071947978631921702) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3293515) (lf 999883789738131478) (lf 3293515) (lf 3293515))) (node (node (lf 11476967587) (lf 85767678918684) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 1117019159478976584) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315497005) (lf 792714901499052040) (lf 7315497005) (lf 7315497005)) (node (lf 3539321) (lf 891813892295540772) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1204357) (lf 9060401163) (lf 8560081975002093977638) (lf 1204357)) (node (lf 1026915284114751620) (lf 8486511165991677591580) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7047159881) (lf 1026932872340865100) (lf 7047159881) (lf 7047159881)) (node (lf 7449976881) (lf 122055857192968) (lf 7449976881) (lf 7449976881))) (node (node (lf 7526974222789667537028) (lf 112159514787892) (lf 122060287705176) (lf 7526974222789667537028)) (node (lf 103915460010125) (lf 9150611975841031946284) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107619411) (lf 134700240912392) (lf 6107619411) (lf 6107619411)) (node (lf 2007261) (lf 122058944577544) (lf 2007261) (lf 2007261))) (node (node (lf 5838725143) (lf 123151745351691) (lf 5838725143) (lf 5838725143)) (node (lf 170427658059798) (lf 7527136375461634375738) (lf 170427658059798) (lf 170427658059798)) (node (lf 141302345490593) (lf 1130494776270176282) (lf 141302345490593) (lf 141302345490593)) (node (lf 3457321) (lf 891813890684928012) (lf 3457321) (lf 3457321))) (node (node (lf 2214846491) (lf 123152416636939) (lf 2214846491) (lf 2214846491)) (node (lf 141300197630113) (lf 1116998268757917760) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076870068535266164902) (lf 16846143672) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440987) (lf 6272613645666841002010) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483101701) (lf 85770967351324) (lf 7969885243834116915238) (lf 2483101701)) (node (lf 7046750245) (lf 8264979109117012951084) (lf 7046750245) (lf 7046750245)) (node (lf 927853687049044106) (lf 1026943867054456916) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056437) (lf 101166075904008) (lf 2056437) (lf 2056437))) (node (node (lf 1433735) (lf 9329000500) (lf 8781623064364780814404) (lf 1433735)) (node (lf 4228243495) (lf 1026926274868150324) (lf 4228243495) (lf 4228243495)) (node (lf 1777753) (lf 138002265882632) (lf 1777753) (lf 1777753)) (node (lf 3219847) (lf 5903624713299868942348) (lf 3219847) (lf 3219847))) (node (node (lf 118759605141652) (lf 1008918476045942860) (lf 118759605141652) (lf 118759605141652)) (node (lf 9224227824150620029098) (lf 8265060181606887161914) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15504007363) (lf 138001058627616) (lf 15504007363) (lf 15504007363)) (node (lf 3424567) (lf 6272613642368306118676) (lf 3424567) (lf 3424567))) (node (node (lf 8191210140627843104918) (lf 7084324429206577840156) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161600707) (lf 112155958018120) (lf 14161600707) (lf 14161600707)) (node (lf 860233) (lf 1130514570432561222) (lf 860233) (lf 860233)) (node (lf 3359079) (lf 122058139975706) (lf 3359079) (lf 3359079)))) (node (node (node (lf 319495) (lf 94561490010123) (lf 855785096081817648) (lf 319495)) (node (lf 90068884478223274941366282) (lf 1026915279751938092) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886822541) (lf 123152416637014) (lf 130305886822541) (lf 130305886822541)) (node (lf 958549) (lf 1071947978161569800) (lf 958549) (lf 958549))) (node (node (lf 401425) (lf 1026922978950807610) (lf 401425) (lf 401425)) (node (lf 4362477613) (lf 1026932871938015284) (lf 4362477613) (lf 4362477613)) (node (lf 190221619183642) (lf 1130507969470382092) (lf 190221619183642) (lf 190221619183642)) (node (lf 3244301) (lf 7305586270103599759372) (lf 3244301) (lf 3244301))) (node (node (lf 6862900449933387776138) (lf 9060565076) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362592303) (lf 9150593969139103825978) (lf 4362592303) (lf 4362592303)) (node (lf 9003074085041039229124) (lf 1130534359360454692) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178821) (lf 8560081965106489327636) (lf 3178821) (lf 3178821))) (node (node (lf 15100813457) (lf 8264979100320919928860) (lf 15100813457) (lf 15100813457)) (node (lf 125907840311429) (lf 126450683002952) (lf 125907840311429) (lf 125907840311429)) (node (lf 13355938164705535279146) (lf 738667307118723080) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3359091) (lf 8560036937906308562980) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1155085) (lf 1008900880973791243) (lf 8560262124484747264048) (lf 1155085)) (node (lf 11068262641749675245580) (lf 981879282807259180) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040714443) (lf 1035951066711900256) (lf 16040714443) (lf 16040714443)) (node (lf 9445854497302812360920) (lf 108863999754248) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14161207443) (lf 1008911878707740736) (lf 14161207443) (lf 14161207443)) (node (lf 3557187619) (lf 1008926169741606964) (lf 3557187619) (lf 3557187619)) (node (lf 15101304989) (lf 138003608666132) (lf 15101304989) (lf 15101304989)) (node (lf 3162395) (lf 7305649320498383061004) (lf 3162395) (lf 3162395))) (node (node (lf 103914654638235) (lf 136348502523990) (lf 103914654638235) (lf 103914654638235)) (node (lf 175926223028256) (lf 8412634137495366893632) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108608643239) (lf 1130507971483648042) (lf 128108608643239) (lf 128108608643239)) (node (lf 3178833) (lf 7305658333195195957270) (lf 3178833) (lf 3178833))) (node (node (lf 12013854883) (lf 8412634117704157593628) (lf 12013854883) (lf 12013854883)) (node (lf 126457663250566) (lf 112157300260940) (lf 126457663250566) (lf 126457663250566)) (node (lf 130307430383788) (lf 891794094777597960) (lf 130307430383788) (lf 130307430383788)) (node (lf 3391869) (lf 1071957877390688292) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 8560181053094384680996) (lf 155653)) (node (lf 1351717) (lf 85769021194268) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 1035940071327055948) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927727) (lf 720658405899026440) (lf 7449927727) (lf 7449927727))) (node (node (lf 81000834017446539126980612) (lf 94565113888779) (lf 1044939579503476798) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 1116987273641639980) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510207049) (lf 1117018059967381604) (lf 6510207049) (lf 6510207049)) (node (lf 2056411) (lf 130854232637448) (lf 2056411) (lf 2056411))) (node (node (lf 46732801187861) (lf 105560230330379) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824083) (lf 1026943867054456884) (lf 12550824083) (lf 12550824083)) (node (lf 1008928926708908190) (lf 1130494776001740822) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391773) (lf 7453232280287582666764) (lf 3391773) (lf 3391773))) (node (node (lf 103914654638221) (lf 1035947767908483083) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691389105) (lf 981890277923520576) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805324288167) (lf 1130534359763107882) (lf 135805324288167) (lf 135805324288167)) (node (lf 3391829) (lf 828759098526138390) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335431) (lf 774704907143184412) (lf 972878685722574886) (lf 1335431)) (node (lf 319523) (lf 1116978477548781596) (lf 319523) (lf 319523)) (node (lf 58829979623499) (lf 119852807929940) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315726385) (lf 909811792090447880) (lf 7315726385) (lf 7315726385))) (node (node (lf 647215) (lf 5771788299) (lf 7305793463174249873470) (lf 647215)) (node (lf 8707709976289488486540) (lf 102259413696564) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933972254741) (lf 91267317153800) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445858999802391134396) (lf 122059078811656) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 12416458903) (lf 7114129419) (lf 12416458903) (lf 12416458903)) (node (lf 1414164371814629418) (lf 8412580091001303466042) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1153045214564909216) (lf 1130511268944838682) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3391789) (lf 8560172032700990390284) (lf 3391789) (lf 3391789))) (node (node (lf 4228112407) (lf 1035953267949748324) (lf 4228112407) (lf 4228112407)) (node (lf 9445602264933327044768) (lf 9150566950839874437184) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8121032807) (lf 1130514569895690302) (lf 8121032807) (lf 8121032807)) (node (lf 3375457) (lf 6493992588950267789338) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483200005) (lf 85771235803164) (lf 8781623047872106397734) (lf 2483200005)) (node (lf 7046832165) (lf 864785692227010604) (lf 7046832165) (lf 7046832165)) (node (lf 5167996997) (lf 125351439925332) (lf 5167996997) (lf 5167996997)) (node (lf 2023635) (lf 1044925280483049480) (lf 2023635) (lf 2023635))) (node (node (lf 7600842271574581133446) (lf 864793392365174842) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819243183) (lf 5637734452) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769431) (lf 138004682096648) (lf 66526963769431) (lf 66526963769431)) (node (lf 3482023) (lf 828743704692031500) (lf 3482023) (lf 3482023))) (node (node (lf 50031738724379) (lf 1117004865827602443) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559227) (lf 1035930175722389562) (lf 12953559227) (lf 12953559227)) (node (lf 57731139018789) (lf 138003608764448) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473723) (lf 7305649324896429572116) (lf 3473723) (lf 3473723))) (node (node (lf 10625756967207516225564) (lf 774704904928591900) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 46734143692867) (lf 1117004865827602504) (lf 46734143692867) (lf 46734143692867)) (node (lf 136355080093924) (lf 138003609108554) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391851) (lf 6272640670563140157472) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4899086345) (lf 94562832187399) (lf 1071957878195994672) (lf 4899086345)) (node (lf 102816082649251) (lf 8412634126500250615852) (lf 102816082649251) (lf 102816082649251)) (node (lf 8707854107422429315212) (lf 136347495776342) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16645021926) (lf 891806189405683720) (lf 16645021926) (lf 16645021926))) (node (node (lf 1204243) (lf 102263910383674) (lf 1204243) (lf 1204243)) (node (lf 106114751783085) (lf 123151745450036) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610245001371) (lf 138003608600588) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 7010456379322219577356) (lf 3260687) (lf 3260687))) (node (node (lf 1286173) (lf 136348770959444) (lf 1286173) (lf 1286173)) (node (lf 106115691405487) (lf 918839882200711232) (lf 106115691405487) (lf 106115691405487)) (node (lf 1892455) (lf 138001058676774) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 1071957876316946452) (lf 3211591) (lf 3211591))) (node (node (lf 2885984291) (lf 864776896133988380) (lf 2885984291) (lf 2885984291)) (node (lf 125358017388676) (lf 1026943867054456904) (lf 125358017388676) (lf 125358017388676)) (node (lf 7315742797) (lf 882782497342062600) (lf 7315742797) (lf 7315742797)) (node (lf 3252619) (lf 828759099465662500) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548875) (lf 3441023) (lf 828755801064947750) (lf 548875)) (node (lf 6778363941) (lf 85769021210652) (lf 6778363941) (lf 6778363941)) (node (lf 48933166964745) (lf 8486484170782192386124) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040902862) (lf 792716001010696200) (lf 16040902862) (lf 16040902862))) (node (node (lf 112710479126669) (lf 102258474123275) (lf 122058945527876) (lf 112710479126669)) (node (lf 95119232770189) (lf 981879283881033772) (lf 95119232770189) (lf 95119232770189)) (node (lf 630857) (lf 137999850315814) (lf 630857) (lf 630857)) (node (lf 2056429) (lf 972881979022753800) (lf 2056429) (lf 2056429))) (node (node (lf 10182981059645083369476) (lf 112159246352456) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11363716796102272647188) (lf 1035953265466703924) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610177917086) (lf 1103490770423824406) (lf 122610177917086) (lf 122610177917086)) (node (lf 3522845) (lf 7453250294686092181516) (lf 3522845) (lf 3522845))) (node (node (lf 6936696433977169445004) (lf 1117012563684425818) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 141300197744801) (lf 105560230494272) (lf 141300197744801) (lf 141300197744801)) (node (lf 135805726941383) (lf 1130514568956166192) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539285) (lf 1044936278686892054) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597579) (lf 837755301926486044) (lf 7305766428382346068006) (lf 1597579)) (node (lf 95668720124038) (lf 981879282806980652) (lf 95668720124038) (lf 95668720124038)) (node (lf 99740291233317385855918090) (lf 7114244180) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 958563) (lf 101165807435784) (lf 958563) (lf 958563))) (node (node (lf 1302673) (lf 123154631229492) (lf 1044957172092174398) (lf 1302673)) (node (lf 3288719403) (lf 102261695397940) (lf 3288719403) (lf 3288719403)) (node (lf 12544308434414017740820) (lf 16443179016) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 25636487230) (lf 122059347279880) (lf 25636487230) (lf 25636487230))) (node (node (lf 14564139157) (lf 112159514853452) (lf 14564139157) (lf 14564139157)) (node (lf 105016045559979) (lf 918836583665827898) (lf 105016045559979) (lf 105016045559979)) (node (lf 7181475939) (lf 138003608715290) (lf 7181475939) (lf 7181475939)) (node (lf 3391797) (lf 999917873928011788) (lf 3391797) (lf 3391797))) (node (node (lf 14966595743) (lf 126450951569419) (lf 14966595743) (lf 14966595743)) (node (lf 5033730115) (lf 9150593972437638709312) (lf 5033730115) (lf 5033730115)) (node (lf 7047274569) (lf 1130534361105285182) (lf 7047274569) (lf 7047274569)) (node (lf 3514795) (lf 7305658335394219212826) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 1008892087766876188) (lf 855785095679164458) (lf 13221601413)) (node (lf 1333122667527847972) (lf 8486367059599694495788) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 12249124496039062568972) (lf 136347495776340) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056371) (lf 855775192826560520) (lf 2056371) (lf 2056371))) (node (node (lf 3288473613) (lf 102260219002891) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 125351037042740) (lf 16040452267) (lf 16040452267)) (node (lf 66526426865737) (lf 693631316280950796) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178761) (lf 7453151215494289850380) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957989897477251082) (lf 9328836692) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953559197) (lf 102261695627322) (lf 12953559197) (lf 12953559197)) (node (lf 107598678076771388835266596) (lf 1130500274499485732) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375425) (lf 828753600833699860) (lf 3375425) (lf 3375425))) (node (node (lf 123705863954589) (lf 981870486713958428) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042054213) (lf 125351037141064) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930565173323) (lf 138004683014254) (lf 59930565173323) (lf 59930565173323)) (node (lf 3539307) (lf 7305793446681575456800) (lf 3539307) (lf 3539307)))) (node (node (node (lf 221195) (lf 94567060373548) (lf 7305793455477668479024) (lf 221195)) (node (lf 837764100167843978) (lf 94563772039212) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 647239) (lf 9150612001129799385178) (lf 647239) (lf 647239)) (node (lf 206716307144792) (lf 882802288551657480) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 5570224147) (lf 105557948629003) (lf 5570224147) (lf 5570224147)) (node (lf 97318457409680) (lf 136347495596084) (lf 97318457409680) (lf 97318457409680)) (node (lf 9224371956933029609626) (lf 1130493676355878932) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195157) (lf 8781343810401557757964) (lf 3195157) (lf 3195157))) (node (node (lf 18143888187405) (lf 123154362794070) (lf 18143888187405) (lf 18143888187405)) (node (lf 105565935583390) (lf 1008911876090298432) (lf 105565935583390) (lf 105565935583390)) (node (lf 61029808365639) (lf 1130514568285077542) (lf 61029808365639) (lf 61029808365639)) (node (lf 3162443) (lf 8560181044298291658772) (lf 3162443) (lf 3162443))) (node (node (lf 3422904355) (lf 8486367050803601473564) (lf 3422904355) (lf 3422904355)) (node (lf 56630687899719) (lf 125351439925320) (lf 56630687899719) (lf 56630687899719)) (node (lf 892973) (lf 675621309442588680) (lf 892973) (lf 892973)) (node (lf 3449251) (lf 8560081973902582349860) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060122635) (lf 828759099599880230) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 981870487788011548) (lf 125905692565637) (lf 125905692565637)) (node (lf 4899512329) (lf 8486511192379956658252) (lf 4899512329) (lf 4899512329)) (node (lf 131407076245678) (lf 891795194289242120) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112711552835717) (lf 4832264203) (lf 1044943977549987910) (lf 112711552835717)) (node (lf 130304007577765) (lf 1008900881645305900) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728595) (lf 134700106678280) (lf 1728595) (lf 1728595)) (node (lf 2105565) (lf 891820483057057800) (lf 2105565) (lf 2105565))) (node (node (lf 1237015) (lf 9328836680) (lf 1237015) (lf 1237015)) (node (lf 4228177943) (lf 1117019159478976564) (lf 4228177943) (lf 4228177943)) (node (lf 123710025212121) (lf 1130534358420930582) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277089) (lf 7305703363693911605260) (lf 3277089) (lf 3277089))) (node (node (lf 8117414155484147122316) (lf 1035951066443415563) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115288670369) (lf 1026926274868330560) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870068535266394278) (lf 138001461477438) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490135) (lf 8560181045397803286550) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7158066364012550996100) (lf 85771235688476) (lf 8781505954281794551846) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 1116987273641361452) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410282221763) (lf 1035947767908483156) (lf 120410282221763) (lf 120410282221763)) (node (lf 679987) (lf 1044923081459761160) (lf 679987) (lf 679987))) (node (node (lf 1433739) (lf 126453166161972) (lf 8560181070686570725444) (lf 1433739)) (node (lf 3154468903) (lf 105558888153140) (lf 3154468903) (lf 3154468903)) (node (lf 47834326425623) (lf 108859503460360) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303889002688) (lf 127558247841800) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 972878685320429716) (lf 981896874993221643) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 105015911276699) (lf 1026922976333332538) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504023779) (lf 1130494776672829472) (lf 15504023779) (lf 15504023779)) (node (lf 3522869) (lf 6272586620770541846548) (lf 3522869) (lf 3522869))) (node (node (lf 12819095703) (lf 136348502524010) (lf 12819095703) (lf 12819095703)) (node (lf 14161584323) (lf 9150620994035402981440) (lf 14161584323) (lf 14161584323)) (node (lf 8121032805) (lf 1103509465208782916) (lf 8121032805) (lf 8121032805)) (node (lf 3457381) (lf 7453250302382673575962) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1105927) (lf 1116978478555529244) (lf 7453340383171314171946) (lf 1105927)) (node (lf 58827831894059) (lf 94563771940908) (lf 58827831894059) (lf 58827831894059)) (node (lf 121509793849485) (lf 1117012562409111638) (lf 121509793849485) (lf 121509793849485)) (node (lf 9224480056518695862450) (lf 972868784883023880) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 139273) (lf 981886979388424203) (lf 139273) (lf 139273)) (node (lf 1450033) (lf 112155823800372) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 1130494775330652172) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 5682272791614206427148) (lf 3326217) (lf 3326217))) (node (node (lf 102814874558611) (lf 125353386082388) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362592315) (lf 8412724206189379584058) (lf 4362592315) (lf 4362592315)) (node (lf 130307766132933) (lf 1130514568150859812) (lf 130307766132933) (lf 130307766132933)) (node (lf 3506497) (lf 8560036929110215540756) (lf 3506497) (lf 3506497))) (node (node (lf 106113677893777) (lf 7084387479601361141788) (lf 106113677893777) (lf 106113677893777)) (node (lf 97926681079912863791333380) (lf 119852807929928) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61030076604459) (lf 675616911396012040) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441009) (lf 6494001601647080685604) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1269899) (lf 981879282806915083) (lf 7969885249331675054128) (lf 1269899)) (node (lf 26941055131661) (lf 1035922479140995116) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 8486529217773582450784) (lf 7449731143) (lf 7449731143)) (node (lf 141303956185305) (lf 1044931877552914440) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14161191059) (lf 105562176667712) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 126450683002932) (lf 1466419) (lf 1466419)) (node (lf 14832853197) (lf 1130507970007253012) (lf 14832853197) (lf 14832853197)) (node (lf 3211543) (lf 7453205258689818394636) (lf 3211543) (lf 3211543))) (node (node (lf 1279039888305586188) (lf 9060565078) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1581121) (lf 918839882737614912) (lf 1581121) (lf 1581121)) (node (lf 13208364209916567142438) (lf 1130534359494672422) (lf 13208364209916567142438) (lf 13208364209916567142438)) (node (lf 3342667) (lf 6272631657866327261206) (lf 3342667) (lf 3342667))) (node (node (lf 12013838499) (lf 1026906483658915868) (lf 12013838499) (lf 12013838499)) (node (lf 113263053914246) (lf 136347495776328) (lf 113263053914246) (lf 113263053914246)) (node (lf 15906676941) (lf 101165002031112) (lf 15906676941) (lf 15906676941)) (node (lf 3187075) (lf 972878685588357156) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 123154362793995) (lf 855785095410728998) (lf 1335429)) (node (lf 125355399856260) (lf 1008892085552283676) (lf 125355399856260) (lf 125355399856260)) (node (lf 5973286921) (lf 9150611993433217990732) (lf 5973286921) (lf 5973286921)) (node (lf 909417) (lf 1044917583901540360) (lf 909417) (lf 909417))) (node (node (lf 7527046280383705464964) (lf 9060384820) (lf 1071975470918910040) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 1035922479409578028) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569923) (lf 137998775795720) (lf 14698569923) (lf 14698569923)) (node (lf 2007229) (lf 1044942872669356040) (lf 2007229) (lf 2007229))) (node (node (lf 10256777031044682629126) (lf 123154631229512) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16711688377) (lf 864793388674187322) (lf 16711688377) (lf 16711688377)) (node (lf 1153045214564942040) (lf 1130496975293464602) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195179) (lf 909828289194442764) (lf 3195179) (lf 3195179))) (node (node (lf 2214846487) (lf 123154631311456) (lf 2214846487) (lf 2214846487)) (node (lf 7121298999747529801888) (lf 8265123235300205346880) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9076870067985174806694) (lf 130854232694894) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473755) (lf 7010483408616565243930) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630585349) (lf 85767544340491) (lf 999907980068044838) (lf 4630585349)) (node (lf 3288653833) (lf 837764095804915756) (lf 3288653833) (lf 3288653833)) (node (lf 981897982156300426) (lf 1035951066443415636) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007267) (lf 855774093314916360) (lf 2007267) (lf 2007267))) (node (node (lf 1695879) (lf 136347495333895) (lf 1044957172494827588) (lf 1695879)) (node (lf 7449468967) (lf 1035933474257109044) (lf 7449468967) (lf 7449468967)) (node (lf 53332287348821) (lf 138003205521416) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227907) (lf 6051198665889813790732) (lf 3227907) (lf 3227907))) (node (node (lf 1269787) (lf 1035940071326973963) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 8486421110491804434490) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15504007331) (lf 1130507970812559392) (lf 15504007331) (lf 15504007331)) (node (lf 3522871) (lf 828750302298767380) (lf 3522871) (lf 3522871))) (node (node (lf 1318945) (lf 774704903452196892) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 981896874993221704) (lf 15235342531) (lf 15235342531)) (node (lf 8121032777) (lf 138003609075782) (lf 8121032777) (lf 8121032777)) (node (lf 3408231) (lf 7305793443383040573466) (lf 3408231) (lf 3408231)))) (node (node (node (lf 581639) (lf 94567328546860) (lf 882806693846089776) (lf 581639)) (node (lf 90068884532267570048622602) (lf 1035922479140896812) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1062970472097464516) (lf 1117015860944044118) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 958517) (lf 792726996127137800) (lf 958517) (lf 958517))) (node (node (lf 10805715085) (lf 1035930175722176523) (lf 10805715085) (lf 10805715085)) (node (lf 401453) (lf 112157300195380) (lf 401453) (lf 401453)) (node (lf 190221619118106) (lf 1130511268005314572) (lf 190221619118106) (lf 190221619118106)) (node (lf 3260685) (lf 6051225687487578062860) (lf 3260685) (lf 3260685))) (node (node (lf 8043492070650799079562) (lf 7114227723) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 532543) (lf 1026922976736215098) (lf 532543) (lf 532543)) (node (lf 9003074085041039229092) (lf 1130496976098770982) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195205) (lf 882806691967041556) (lf 3195205) (lf 3195205))) (node (node (lf 15101075617) (lf 8412553052910864777244) (lf 15101075617) (lf 15101075617)) (node (lf 125358017388738) (lf 7114244168) (lf 125358017388738) (lf 125358017388738)) (node (lf 13355929156955920744490) (lf 747674506507681800) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3391859) (lf 6494019616045590200356) (lf 3391859) (lf 3391859)))) (node (node (node (lf 42333143932933) (lf 1008900883859898412) (lf 8781623053369664536624) (lf 42333143932933)) (node (lf 11068532859376786292772) (lf 1008900880974135340) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14966972615) (lf 9150621011627589025888) (lf 14966972615) (lf 14966972615)) (node (lf 9445854497302812360888) (lf 111063023042568) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12013756563) (lf 1008911876090232843) (lf 12013756563) (lf 12013756563)) (node (lf 483379) (lf 1026940568519524404) (lf 483379) (lf 483379)) (node (lf 14832738461) (lf 1130534358286712852) (lf 14832738461) (lf 14832738461)) (node (lf 3195163) (lf 6272640659568023879692) (lf 3195163) (lf 3195163))) (node (node (lf 86322065875085) (lf 136347495612427) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926222913568) (lf 8486421113790339317824) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805726957799) (lf 1130512369530224682) (lf 135805726957799) (lf 135805726957799)) (node (lf 3211601) (lf 999890386807996438) (lf 3211601) (lf 3211601))) (node (node (lf 15235080355) (lf 8486421093999130017820) (lf 15235080355) (lf 15235080355)) (node (lf 1035941177349128326) (lf 1117004865827668044) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1957999) (lf 972858889278226440) (lf 1957999) (lf 1957999)) (node (lf 3416479) (lf 7305766427282834440228) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286725) (lf 3359103) (lf 999917875538624548) (lf 286725)) (node (lf 3557072931) (lf 1008892084881113116) (lf 3557072931) (lf 3557072931)) (node (lf 5973286983) (lf 112157300277324) (lf 5973286983) (lf 5973286983)) (node (lf 909359) (lf 738672804676943880) (lf 909359) (lf 909359))) (node (node (lf 81000834017453136398098442) (lf 94567328989228) (lf 1071961177267748926) (lf 81000834017453136398098442)) (node (lf 103915728511147) (lf 8265123224305089069100) (lf 103915728511147) (lf 103915728511147)) (node (lf 647241) (lf 1117019159479009382) (lf 647241) (lf 647241)) (node (lf 2056379) (lf 882809985133166600) (lf 2056379) (lf 2056379))) (node (node (lf 46732801122309) (lf 1116998269764829248) (lf 46732801122309) (lf 46732801122309)) (node (lf 102266595197074) (lf 1035951066443415604) (lf 102266595197074) (lf 102266595197074)) (node (lf 123160269373598) (lf 1130496975025029142) (lf 123160269373598) (lf 123160269373598)) (node (lf 3440925) (lf 828755799320117260) (lf 3440925) (lf 3440925))) (node (node (lf 121506840682637) (lf 119853881704459) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691389089) (lf 1008911876090396736) (lf 106115691389089) (lf 106115691389089)) (node (lf 128108608413863) (lf 138001058758704) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424597) (lf 7305703369191469744150) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597575) (lf 85765396856843) (lf 122058140074022) (lf 1597575)) (node (lf 385063) (lf 864785690750517292) (lf 385063) (lf 385063)) (node (lf 58829979607107) (lf 123151745466452) (lf 58829979607107) (lf 58829979607107)) (node (lf 892977) (lf 738678302235164680) (lf 892977) (lf 892977))) (node (node (lf 81605370723245044590002182) (lf 119852807651339) (lf 7969876249829001691198) (lf 81605370723245044590002182)) (node (lf 8707709974640019669132) (lf 981886979388424244) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544308436063486623812) (lf 137999849668616) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3129454) (lf 1044943972181000200) (lf 3129454) (lf 3129454))) (node (node (lf 14563942551) (lf 9329000520) (lf 14563942551) (lf 14563942551)) (node (lf 1414164371814629402) (lf 8486367067296275890234) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1153045214430691488) (lf 1103490770692259866) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3457325) (lf 7969885229540465754124) (lf 3457325) (lf 3457325))) (node (node (lf 10805829787) (lf 125351439925259) (lf 10805829787) (lf 10805829787)) (node (lf 9445602263833815416992) (lf 8412724209487914467392) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7047274569) (lf 1130522266477199422) (lf 7047274569) (lf 7047274569)) (node (lf 3408225) (lf 6272640667264605274138) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630683653) (lf 981870486713761803) (lf 8781695105466144456742) (lf 4630683653)) (node (lf 7046733833) (lf 8043645201829859950636) (lf 7046733833) (lf 7046733833)) (node (lf 5167996941) (lf 1117018059967332436) (lf 5167996941) (lf 5167996941)) (node (lf 2023603) (lf 765703198936973320) (lf 2023603) (lf 2023603))) (node (node (lf 1187857) (lf 102259413696523) (lf 1187857) (lf 1187857)) (node (lf 16040468655) (lf 5771952180) (lf 16040468655) (lf 16040468655)) (node (lf 66526426882121) (lf 1103463281961631756) (lf 66526426882121) (lf 66526426882121)) (node (lf 3514795) (lf 7010429357724455305228) (lf 3514795) (lf 3514795))) (node (node (lf 50031738740763) (lf 1117004867103031372) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107373) (lf 102261695610938) (lf 12685107373) (lf 12685107373)) (node (lf 107598678076773038304280644) (lf 1130534359092019232) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506491) (lf 999889287162134548) (lf 3506491) (lf 3506491))) (node (node (lf 10625756967207516225552) (lf 864776894657495068) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55531042021443) (lf 5772050504) (lf 55531042021443) (lf 55531042021443)) (node (lf 16644907238) (lf 1103509465611436106) (lf 16644907238) (lf 16644907238)) (node (lf 3441003) (lf 828753601639006240) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9740205138888510980100) (lf 94567060275244) (lf 7305766433879904206896) (lf 9740205138888510980100)) (node (lf 6862972516324592599178) (lf 8486421102795223040044) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062970472097415308) (lf 1008926170412744794) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2039929) (lf 972870983906312200) (lf 2039929) (lf 2039929))) (node (node (lf 1543675923) (lf 1116994970222805003) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766673) (lf 125351037141044) (lf 106114751766673) (lf 106114751766673)) (node (lf 120410684874907) (lf 1130534357749841932) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293455) (lf 7305604284502109274124) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236565) (lf 119855827861590) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691405471) (lf 105558754000960) (lf 106115691405471) (lf 106115691405471)) (node (lf 61029942616135) (lf 1130507971215212582) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227975) (lf 7305793440084505690132) (lf 3227975) (lf 3227975))) (node (node (lf 6644080675) (lf 8043645193033766928412) (lf 6644080675) (lf 6644080675)) (node (lf 1630279) (lf 1035951066443415624) (lf 1630279) (lf 1630279)) (node (lf 7315742765) (lf 891789696731021320) (lf 7315742765) (lf 7315742765)) (node (lf 3375481) (lf 7010555471708161441828) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 286739) (lf 3473791) (lf 7453250308979743342630) (lf 286739)) (node (lf 6778429477) (lf 8265123215508996046876) (lf 6778429477) (lf 6778429477)) (node (lf 57729259986953) (lf 981896876067078220) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040902830) (lf 101165136265224) (lf 16040902830) (lf 16040902830))) (node (node (lf 112711552868493) (lf 102263909990452) (lf 1044942878038360132) (lf 112711552868493)) (node (lf 103915460059277) (lf 9150566939844758159404) (lf 103915460059277) (lf 103915460059277)) (node (lf 794701) (lf 138002266234954) (lf 794701) (lf 794701)) (node (lf 2056413) (lf 122058541875208) (lf 2056413) (lf 2056413))) (node (node (lf 10537312403) (lf 9060384840) (lf 10537312403) (lf 10537312403)) (node (lf 1387172460461588500) (lf 125351439925300) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1843297) (lf 1130512368188047382) (lf 1843297) (lf 1843297)) (node (lf 3178785) (lf 999892585160196108) (lf 3178785) (lf 3178785))) (node (node (lf 8117288054694580748428) (lf 1026943869403299936) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115557171377) (lf 1116998268757901376) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143297191) (lf 138003608895536) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359063) (lf 7305793441184017317910) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335443) (lf 864776894657298443) (lf 7969849215037097885734) (lf 1335443)) (node (lf 1035923583015338118) (lf 1008900880973856812) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385788735498) (lf 136347495612500) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958547) (lf 882793492458504200) (lf 958547) (lf 958547))) (node (node (lf 1433745) (lf 125351036878859) (lf 8781695118660283990078) (lf 1433745)) (node (lf 3288719399) (lf 105557948629044) (lf 3288719399) (lf 3288719399)) (node (lf 12544308436063486509076) (lf 16845832200) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 17249018081) (lf 122060286918664) (lf 17249018081) (lf 17249018081))) (node (node (lf 14564139169) (lf 112159246434380) (lf 14564139169) (lf 14564139169)) (node (lf 105016045559963) (lf 102260219117626) (lf 105016045559963) (lf 105016045559963)) (node (lf 7181492323) (lf 1071941381562155034) (lf 7181492323) (lf 7181492323)) (node (lf 3424565) (lf 5682272796012252938260) (lf 3424565) (lf 3424565))) (node (node (lf 10671579287) (lf 126453166194790) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 8486529200181396406336) (lf 5033746499) (lf 5033746499)) (node (lf 8121032805) (lf 1103490773510832196) (lf 8121032805) (lf 8121032805)) (node (lf 3375461) (lf 7453232287984164061210) (lf 3375461) (lf 3375461)))) (node (node (node (lf 11074183301) (lf 1035913683047514123) (lf 909828291207708714) (lf 11074183301)) (node (lf 1333122667527831560) (lf 864785693569187884) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 121509793849541) (lf 1008926169741606998) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859795) (lf 882796790993436680) (lf 1859795) (lf 1859795))) (node (node (lf 139277) (lf 102263641784378) (lf 139277) (lf 139277)) (node (lf 12819226791) (lf 126450682888244) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769417) (lf 1130488178260787212) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211529) (lf 999880490532110348) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957989897410068490) (lf 119852807913483) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12684992669) (lf 8486484160886587736122) (lf 12684992669) (lf 12684992669)) (node (lf 107598678076773038304034852) (lf 138001058660388) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3408193) (lf 7305658332095684329492) (lf 3408193) (lf 3408193))) (node (node (lf 10805813393) (lf 1026906483658752028) (lf 10805813393) (lf 10805813393)) (node (lf 55531042086981) (lf 126450682986568) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930565173291) (lf 1071984262515638376) (lf 59930565173291) (lf 59930565173291)) (node (lf 3285391) (lf 8560172043696106668064) (lf 3285391) (lf 3285391)))) (node (node (node (lf 352267) (lf 94563637493771) (lf 7969876242132420296752) (lf 352267)) (node (lf 837765199679471754) (lf 981879282807242796) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 909391) (lf 1035947768177016922) (lf 909391) (lf 909391)) (node (lf 141303956300009) (lf 891809487940616200) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10134659219) (lf 918839882200645643) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 119852807929908) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9224362949183415074970) (lf 1130494775867523092) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227925) (lf 6272613637970259607564) (lf 3227925) (lf 3227925))) (node (node (lf 1279039888305635348) (lf 123151745466379) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 864796144299262110) (lf 1026926274868215872) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 61029808136231) (lf 138003608813606) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195211) (lf 5903651740395191353366) (lf 3195211) (lf 3195211))) (node (node (lf 6644129827) (lf 864776897476165660) (lf 6644129827) (lf 6644129827)) (node (lf 56630687883331) (lf 1117018059967332424) (lf 56630687883331) (lf 56630687883331)) (node (lf 7315693645) (lf 720657306387382280) (lf 7315693645) (lf 7315693645)) (node (lf 3473785) (lf 855785095276511268) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1106053) (lf 9060286475) (lf 7305703377987562766374) (lf 1106053)) (node (lf 94569074278532) (lf 9150566931048665137180) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166948361) (lf 1008918473831350348) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407076245678) (lf 909809593067159560) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112711552966797) (lf 9328721972) (lf 1071965575314260038) (lf 112711552966797)) (node (lf 103915728511117) (lf 9150593961442522431532) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839167571) (lf 137998641561608) (lf 5839167571) (lf 5839167571)) (node (lf 2105533) (lf 909834881834975240) (lf 2105533) (lf 2105533))) (node (node (lf 47830836371475) (lf 119852807815179) (lf 47830836371475) (lf 47830836371475)) (node (lf 170428463464486) (lf 136347495776308) (lf 170428463464486) (lf 170428463464486)) (node (lf 141302345490649) (lf 1130491477735243802) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326241) (lf 855785093665898508) (lf 3326241) (lf 3326241))) (node (node (lf 8117414157133615890572) (lf 1035951068926492768) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 141300197695665) (lf 1035933474257289280) (lf 141300197695665) (lf 141300197695665)) (node (lf 8781695141208057757862) (lf 138001998348358) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359067) (lf 999917874599100438) (lf 3359067) (lf 3359067)))) (node (node (node (lf 872488965) (lf 918820090991050763) (lf 7305793449980110340134) (lf 872488965)) (node (lf 3288653861) (lf 7084387488397454164012) (lf 3288653861) (lf 3288653861)) (node (lf 120410416439491) (lf 119853881704532) (lf 120410416439491) (lf 120410416439491)) (node (lf 1666395640378834994) (lf 747687700647411720) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 1695883) (lf 9060565044) (lf 7969903274725300846660) (lf 1695883)) (node (lf 4228243499) (lf 981890277923356724) (lf 4228243499) (lf 4228243499)) (node (lf 1540279456911474758) (lf 134703462531080) (lf 1540279456911474758) (lf 1540279456911474758)) (node (lf 3162371) (lf 5534689831825006821388) (lf 3162371) (lf 3162371))) (node (node (lf 118759605059732) (lf 981896878281670732) (lf 118759605059732) (lf 118759605059732)) (node (lf 105015911211163) (lf 1035930175722291258) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789635) (lf 1130496975696117792) (lf 15369789635) (lf 15369789635)) (node (lf 3359031) (lf 828747003763834900) (lf 3359031) (lf 3359031))) (node (node (lf 14966579351) (lf 136347495776267) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 1116998268758081600) (lf 15235326147) (lf 15235326147)) (node (lf 8121032777) (lf 1130531062973005892) (lf 8121032777) (lf 8121032777)) (node (lf 3506533) (lf 7305703371390492999706) (lf 3506533) (lf 3506533)))) (node (node (node (lf 73735) (lf 1116978477548142603) (lf 8781505956480817807402) (lf 73735)) (node (lf 58827831861283) (lf 981879282807144492) (lf 58827831861283) (lf 58827831861283)) (node (lf 130305886871693) (lf 1026943867054456918) (lf 130305886871693) (lf 130305886871693)) (node (lf 991349) (lf 122056931065864) (lf 991349) (lf 991349))) (node (node (lf 3288604689) (lf 1008908580441292858) (lf 3288604689) (lf 3288604689)) (node (lf 401455) (lf 981896874993221684) (lf 401455) (lf 401455)) (node (lf 50033349713947) (lf 1130496974353940492) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178765) (lf 5903633720499123699724) (lf 3178765) (lf 3178765))) (node (node (lf 120407060603027) (lf 126452897726548) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244527) (lf 8486511182484352008250) (lf 35738356244527) (lf 35738356244527)) (node (lf 130307766132901) (lf 138003608797220) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522881) (lf 999892585697067028) (lf 3522881) (lf 3522881))) (node (node (lf 123705863938193) (lf 837755298235498524) (lf 123705863938193) (lf 123705863938193)) (node (lf 97926681115941660810297348) (lf 123151745466440) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13355938164705535475786) (lf 693631310173929480) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3457393) (lf 828753601907441700) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1400971) (lf 981879286095626284) (lf 8560181059691454447664) (lf 1400971)) (node (lf 24741897609229) (lf 94565114216492) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 1026943867457142880) (lf 13893198023) (lf 13893198023)) (node (lf 141303956185273) (lf 104465953177608) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10403111059) (lf 105558888153099) (lf 10403111059) (lf 10403111059)) (node (lf 434227) (lf 7114244148) (lf 434227) (lf 434227)) (node (lf 14832853149) (lf 1130512368053829652) (lf 14832853149) (lf 14832853149)) (node (lf 3227927) (lf 828752500785184780) (lf 3227927) (lf 3227927))) (node (node (lf 88521223397525) (lf 7114244107) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356162593) (lf 918839882871832640) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407277777123) (lf 1130500274902138922) (lf 131407277777123) (lf 131407277777123)) (node (lf 3457357) (lf 828753600967917590) (lf 3457357) (lf 3457357))) (node (node (lf 15235063971) (lf 1035913683047874588) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177349128326) (lf 1008918473160163404) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906676909) (lf 855765297221763080) (lf 15906676909) (lf 15906676909)) (node (lf 3219847) (lf 122058140057636) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 136348770959367) (lf 882806693175001126) (lf 1597573)) (node (lf 1026915284114751620) (lf 1026906484061798428) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7047028745) (lf 1035940071595622476) (lf 7047028745) (lf 7047028745)) (node (lf 7449944113) (lf 720660604922314760) (lf 7449944113) (lf 7449944113))) (node (node (lf 7527046286980976582794) (lf 5637570571) (lf 127558248497256) (lf 7527046286980976582794)) (node (lf 6936768500368374268044) (lf 9150620983040286703660) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698569875) (lf 137999044263944) (lf 14698569875) (lf 14698569875)) (node (lf 1941725) (lf 1071964470836232200) (lf 1941725) (lf 1941725))) (node (node (lf 86871553228934) (lf 125353386082376) (lf 86871553228934) (lf 86871553228934)) (node (lf 16644571321) (lf 864793388808405050) (lf 16644571321) (lf 16644571321)) (node (lf 1013431976714764448) (lf 1130500273828397082) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3260715) (lf 1071957875780075532) (lf 3260715) (lf 3260715))) (node (node (lf 4228128799) (lf 1117015861950873696) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933595545776) (lf 8412697187890150195264) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1908841) (lf 138004682702958) (lf 1908841) (lf 1908841)) (node (lf 3490139) (lf 7305631313796454940698) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409392645) (lf 85771235786780) (lf 8560181054193896308774) (lf 1409392645)) (node (lf 7046832167) (lf 864785691287486508) (lf 7046832167) (lf 7046832167)) (node (lf 981896882577490058) (lf 123152416637012) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007219) (lf 882795691481792520) (lf 2007219) (lf 2007219))) (node (node (lf 1433759) (lf 136347495333899) (lf 8560262136579375169606) (lf 1433759)) (node (lf 7449600047) (lf 105560230330420) (lf 7449600047) (lf 7449600047)) (node (lf 48934106603593) (lf 16846143496) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260675) (lf 6124985642184786214924) (lf 3260675) (lf 3260675))) (node (node (lf 32437673631771) (lf 112157300195335) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224227824150619963546) (lf 918836585679126586) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 1130511269347491872) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 7010483405318030360596) (lf 3359035) (lf 3359035))) (node (node (lf 53330676293661) (lf 8043555121041219354652) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161633475) (lf 1026932871938015304) (lf 14161633475) (lf 14161633475)) (node (lf 136904835916005) (lf 1103509465343000646) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424615) (lf 7969885237237047148570) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1237127) (lf 837764092583575563) (lf 891813893100847152) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 94565114118188) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 990904631520952460) (lf 1035953265466703958) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2040053) (lf 101166478606344) (lf 2040053) (lf 2040053))) (node (node (lf 11879456909) (lf 1035930178205564986) (lf 11879456909) (lf 11879456909)) (node (lf 4362477613) (lf 1117004865827602484) (lf 4362477613) (lf 4362477613)) (node (lf 1558295504352788506) (lf 1103490769752735756) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162383) (lf 6125012663782550487052) (lf 3162383) (lf 3162383))) (node (node (lf 8043618172539944263818) (lf 9329000532) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4228341807) (lf 1035930175990972474) (lf 4228341807) (lf 4228341807)) (node (lf 9003056068993060733092) (lf 1130500274633703462) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227973) (lf 891813891221798932) (lf 3227973) (lf 3227973))) (node (node (lf 8265006124671624773776) (lf 837755299711893532) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 112163408068740) (lf 136347495612488) (lf 112163408068740) (lf 112163408068740)) (node (lf 1941613) (lf 792710503452475400) (lf 1941613) (lf 1941613)) (node (lf 3424627) (lf 828755800930730020) (lf 3424627) (lf 3424627)))) (node (node (node (lf 42334217805837) (lf 1026915279751708683) (lf 882809992917844030) (lf 42334217805837)) (node (lf 11068532859376786292748) (lf 1026915279752052780) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16040714439) (lf 1117015860944126048) (lf 16040714439) (lf 16040714439)) (node (lf 9445854497302812229816) (lf 118759604551688) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7748434236364146507923) (lf 1026926274868150283) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 417827) (lf 1035947767908483124) (lf 417827) (lf 417827)) (node (lf 123710025195727) (lf 1130488178931875862) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244315) (lf 828753600296828940) (lf 3244315) (lf 3244315))) (node (node (lf 103914386186381) (lf 136348770959446) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691421881) (lf 918839884214009920) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407277777095) (lf 1130514568553513002) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244369) (lf 7305676347593705472022) (lf 3244369) (lf 3244369))) (node (node (lf 12013887651) (lf 918820093004709916) (lf 12013887651) (lf 12013887651)) (node (lf 4899528773) (lf 981896874993303628) (lf 4899528773) (lf 4899528773)) (node (lf 7449960551) (lf 122055722958856) (lf 7449960551) (lf 7449960551)) (node (lf 3441021) (lf 8560145024297365651492) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 8560262117887677497380) (lf 548869)) (node (lf 55528894275619) (lf 1026906483659030556) (lf 55528894275619) (lf 55528894275619)) (node (lf 7047028807) (lf 1117004865827684428) (lf 7047028807) (lf 7047028807)) (node (lf 7449960551) (lf 747680004065902600) (lf 7449960551) (lf 7449960551))) (node (node (lf 81000834017453136196747268) (lf 1116987273641295883) (lf 891820490707484740) (lf 81000834017453136196747268)) (node (lf 97318390292621) (lf 8412697176895033917484) (lf 97318390292621) (lf 97318390292621)) (node (lf 794703) (lf 137998105485324) (lf 794703) (lf 794703)) (node (lf 25502318700) (lf 891817184522125320) (lf 25502318700) (lf 25502318700))) (node (node (lf 10182836931262867980292) (lf 1116998268757737483) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1387172460461703204) (lf 123152416636980) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1008928926708908190) (lf 1130500273559961622) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473693) (lf 7010528436916257636364) (lf 3473693) (lf 3473693))) (node (node (lf 103914386137229) (lf 119856096428122) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197744825) (lf 1026926274868314176) (lf 141300197744825) (lf 141300197744825)) (node (lf 131407143526599) (lf 1130507971886301232) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473749) (lf 891813891356016662) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1204363) (lf 85771235524636) (lf 1044936279760633894) (lf 1204363)) (node (lf 843815) (lf 94562832252972) (lf 843815) (lf 843815)) (node (lf 99739700883462732043010058) (lf 125351037157460) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 860209) (lf 747685501624123400) (lf 860209) (lf 860209))) (node (node (lf 1187979) (lf 119856096297012) (lf 7969885257028256448574) (lf 1187979)) (node (lf 8707709976289488437388) (lf 1008908577555300404) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12544308436063486623764) (lf 138000118136840) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 25636487230) (lf 1071965570347876360) (lf 25636487230) (lf 25636487230))) (node (node (lf 12416458901) (lf 136348502523976) (lf 12416458901) (lf 12416458901)) (node (lf 1414164371814563866) (lf 864793390150582330) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1859683) (lf 1130512368456482842) (lf 1859683) (lf 1859683)) (node (lf 3522861) (lf 8560181039900245147660) (lf 3522861) (lf 3522861))) (node (node (lf 10805829783) (lf 1117018059967332363) (lf 10805829783) (lf 10805829783)) (node (lf 1597507) (lf 8486511185782886891584) (lf 1597507) (lf 1597507)) (node (lf 860263) (lf 138003609010238) (lf 860263) (lf 860263)) (node (lf 3440993) (lf 828753601236353050) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000375941) (lf 1008892087498440732) (lf 828759099868315690) (lf 10000375941)) (node (lf 7046832137) (lf 8265006130714777223212) (lf 7046832137) (lf 7046832137)) (node (lf 5167947789) (lf 126450951569492) (lf 5167947789) (lf 5167947789)) (node (lf 2056419) (lf 792724797103849480) (lf 2056419) (lf 2056419))) (node (node (lf 1140957193) (lf 102263910105146) (lf 1140957193) (lf 1140957193)) (node (lf 11745452199) (lf 119852807815220) (lf 11745452199) (lf 11745452199)) (node (lf 53332287332425) (lf 1130484879725854732) (lf 53332287332425) (lf 53332287332425)) (node (lf 3547567) (lf 7231790286609372577804) (lf 3547567) (lf 3547567))) (node (node (lf 85231410240267290920763402) (lf 9060401236) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685107357) (lf 1008908577555529786) (lf 12685107357) (lf 12685107357)) (node (lf 107598678076773038304280612) (lf 1130494776941264932) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522875) (lf 6272640663966070390804) (lf 3522875) (lf 3522875))) (node (node (lf 10625756967207516209168) (lf 918820090991247388) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 46734412161093) (lf 119852807913544) (lf 46734412161093) (lf 46734412161093)) (node (lf 16644907236) (lf 1130534361910591562) (lf 16644907236) (lf 16644907236)) (node (lf 3457387) (lf 7305658338692754096160) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1138699) (lf 94567328710700) (lf 999903582692556848) (lf 1138699)) (node (lf 783720904639398026) (lf 918828889097732140) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695823) (lf 9150593986731289870426) (lf 1695823) (lf 1695823)) (node (lf 1693419988130267224) (lf 101166881308680) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1812111379) (lf 1116994971498381370) (lf 1812111379) (lf 1812111379)) (node (lf 864788446912544912) (lf 126450682986548) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9224371956933029675210) (lf 1130485979774369812) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326223) (lf 7453178237092054122508) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236557) (lf 119852807929867) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144299262110) (lf 105558888218688) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 61029942616103) (lf 1103490771497566246) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260743) (lf 999906879348441108) (lf 3260743) (lf 3260743))) (node (node (lf 2886000675) (lf 8265006121918684200988) (lf 2886000675) (lf 2886000675)) (node (lf 47833655337027) (lf 123152416637000) (lf 47833655337027) (lf 47833655337027)) (node (lf 893029) (lf 122055186022408) (lf 893029) (lf 893029)) (node (lf 3408249) (lf 7305703376888051138596) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548883) (lf 3506559) (lf 999892586905026598) (lf 548883)) (node (lf 55528894341157) (lf 8412697168098940895260) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286981) (lf 9150566957436944203852) (lf 5973286981) (lf 5973286981)) (node (lf 131407076245678) (lf 855766396733407240) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 95118293049477) (lf 105557411659787) (lf 972886383511928902) (lf 95118293049477)) (node (lf 103915728511141) (lf 8412724198492798189612) (lf 103915728511141) (lf 103915728511141)) (node (lf 794697) (lf 16846143605) (lf 794697) (lf 794697)) (node (lf 2056381) (lf 1044939574134423560) (lf 2056381) (lf 2056381))) (node (node (lf 10537312389) (lf 9328820296) (lf 10537312389) (lf 10537312389)) (node (lf 4228276247) (lf 1117018059967332404) (lf 4228276247) (lf 4228276247)) (node (lf 6510288929) (lf 1130514567211335702) (lf 6510288929) (lf 6510288929)) (node (lf 3211553) (lf 828759097855049740) (lf 3211553) (lf 3211553))) (node (node (lf 8117414157133615939732) (lf 1026943867054456843) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557171361) (lf 981890277923536960) (lf 106115557171361) (lf 106115557171361)) (node (lf 135805189808295) (lf 1130531061630828592) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408215) (lf 7969885235038023893014) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597587) (lf 85770967253020) (lf 999903582021468198) (lf 1597587)) (node (lf 126455045701766) (lf 1026915279751774252) (lf 126455045701766) (lf 126455045701766)) (node (lf 113813212455107) (lf 1008926169741606996) (lf 113813212455107) (lf 113813212455107)) (node (lf 811091) (lf 891800691847462920) (lf 811091) (lf 811091))) (node (node (lf 1695889) (lf 125353654517812) (lf 7453376426261984362564) (lf 1695889)) (node (lf 4228259887) (lf 918839882200645684) (lf 4228259887) (lf 4228259887)) (node (lf 48934106587207) (lf 138001460477960) (lf 48934106587207) (lf 48934106587207)) (node (lf 17249018049) (lf 1044953867785797640) (lf 17249018049) (lf 17249018049))) (node (node (lf 101165808402580) (lf 112155958018059) (lf 101165808402580) (lf 101165808402580)) (node (lf 103916399583387) (lf 102260353335354) (lf 103916399583387) (lf 103916399583387)) (node (lf 6913024067) (lf 1130534358689366042) (lf 6913024067) (lf 6913024067)) (node (lf 3473717) (lf 5903633724897170210836) (lf 3473717) (lf 3473717))) (node (node (lf 12819095707) (lf 1117019159478976523) (lf 12819095707) (lf 12819095707)) (node (lf 13356277955) (lf 1026926275271098432) (lf 13356277955) (lf 13356277955)) (node (lf 7047258185) (lf 1130512371275055172) (lf 7047258185) (lf 7047258185)) (node (lf 3391845) (lf 999890387076431898) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221666949) (lf 85769020735499) (lf 1044936280029069354) (lf 13221666949)) (node (lf 1400875) (lf 918828887084433452) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 1035947767908483158) (lf 130305886871749) (lf 130305886871749)) (node (lf 1859763) (lf 891803990382395400) (lf 1859763) (lf 1859763))) (node (node (lf 2214731785) (lf 102260353220619) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 7114129460) (lf 16040452263) (lf 16040452263)) (node (lf 16711950553) (lf 1130491476795719692) (lf 16711950553) (lf 16711950553)) (node (lf 3227913) (lf 8559955859918876213260) (lf 3227913) (lf 3227913))) (node (node (lf 102815008792731) (lf 123154362794068) (lf 102815008792731) (lf 102815008792731)) (node (lf 864795044787617948) (lf 981886980462428218) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 128108474425541) (lf 1130507971080994852) (lf 128108474425541) (lf 128108474425541)) (node (lf 3440961) (lf 7453232284685629177876) (lf 3440961) (lf 3440961))) (node (node (lf 12953329821) (lf 1035913683047710748) (lf 12953329821) (lf 12953329821)) (node (lf 55531042021381) (lf 7114227784) (lf 55531042021381) (lf 55531042021381)) (node (lf 61030076801099) (lf 1130534363923857512) (lf 61030076801099) (lf 61030076801099)) (node (lf 3375473) (lf 8560181050895361425440) (lf 3375473) (lf 3375473)))) (node (node (node (lf 614411) (lf 94567328809004) (lf 8560172052492199690288) (lf 614411)) (node (lf 1417261) (lf 1008900880974118956) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 9150621008329054142554) (lf 5302214727) (lf 5302214727)) (node (lf 136905775456473) (lf 909823886718533640) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10403094675) (lf 105562176651328) (lf 10403094675) (lf 10403094675)) (node (lf 105564995960976) (lf 123151745466420) (lf 105564995960976) (lf 105564995960976)) (node (lf 9224371956382669815962) (lf 1130496974890811412) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277077) (lf 7010483400919983849484) (lf 3277077) (lf 3277077))) (node (node (lf 1279039888305635340) (lf 126452897726550) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105565935485086) (lf 1035933474257174592) (lf 105565935485086) (lf 105565935485086)) (node (lf 13208364209916567371846) (lf 1130531060959739942) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3244363) (lf 6051225692985136201750) (lf 3244363) (lf 3244363))) (node (node (lf 11208532131) (lf 918820090991411228) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 126450951569480) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693613) (lf 747678904554258440) (lf 7315693613) (lf 7315693613)) (node (lf 3506553) (lf 882806693040783396) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1138821) (lf 112159246352395) (lf 7969786164642314584102) (lf 1138821)) (node (lf 125355869642914) (lf 8412724189696705167388) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729259970569) (lf 9150593979034708475980) (lf 57729259970569) (lf 57729259970569)) (node (lf 909421) (lf 972859988789870600) (lf 909421) (lf 909421))) (node (node (lf 6346382602072256233604) (lf 112155286732811) (lf 1044946176573243466) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 1026915280154820652) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107603027) (lf 82471224000520) (lf 6107603027) (lf 6107603027)) (node (lf 2007277) (lf 972885277557686280) (lf 2007277) (lf 2007277))) (node (node (lf 5838659603) (lf 123154362794056) (lf 5838659603) (lf 5838659603)) (node (lf 170428463464470) (lf 864793387868880954) (lf 170428463464470) (lf 170428463464470)) (node (lf 123710025179297) (lf 1130493676758532122) (lf 123710025179297) (lf 123710025179297)) (node (lf 3424553) (lf 882806691430170636) (lf 3424553) (lf 3424553))) (node (node (lf 1302559) (lf 123154362876000) (lf 1302559) (lf 1302559)) (node (lf 141300197695649) (lf 105560230510656) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076843046387410583718) (lf 138002266783818) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391835) (lf 6125039693076896153626) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409359877) (lf 918820095219302428) (lf 7969876236634862157862) (lf 1409359877)) (node (lf 2617548809) (lf 837764094328520748) (lf 2617548809) (lf 2617548809)) (node (lf 8043708269824413548682) (lf 1117012562409111636) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023669) (lf 792723697592205320) (lf 2023669) (lf 2023669))) (node (node (lf 1302663) (lf 7113965579) (lf 8560262135479863541828) (lf 1302663)) (node (lf 7449468971) (lf 1008911876090232884) (lf 7449468971) (lf 7449468971)) (node (lf 1540279456911474710) (lf 138001997414408) (lf 1540279456911474710) (lf 1540279456911474710)) (node (lf 3195139) (lf 5682263784414951669772) (lf 3195139) (lf 3195139))) (node (node (lf 118759605141654) (lf 1008918473160097803) (lf 118759605141654) (lf 118759605141654)) (node (lf 102816351084699) (lf 102261695512634) (lf 102816351084699) (lf 102816351084699)) (node (lf 15369789603) (lf 1130500274231050272) (lf 15369789603) (lf 15369789603)) (node (lf 3408183) (lf 7010456383720266088468) (lf 3408183) (lf 3408183))) (node (node (lf 14966841503) (lf 136348770959466) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 112155823800392) (lf 13624729795) (lf 13624729795)) (node (lf 991337) (lf 1130534361507938372) (lf 991337) (lf 991337)) (node (lf 3539301) (lf 891813891624452122) (lf 3539301) (lf 3539301)))) (node (node (node (lf 188423) (lf 1116978478823964700) (lf 7969876238833885413418) (lf 188423)) (node (lf 90067113590792198824411146) (lf 1008900880974020652) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793800333) (lf 1035951066443415638) (lf 121509793800333) (lf 121509793800333)) (node (lf 958565) (lf 1044926379994693640) (lf 958565) (lf 958565))) (node (node (lf 270353) (lf 1026922976333217803) (lf 270353) (lf 270353)) (node (lf 4362477615) (lf 1008918473160097844) (lf 4362477615) (lf 4362477615)) (node (lf 190221619183690) (lf 1130500272888872972) (lf 190221619183690) (lf 190221619183690)) (node (lf 3195149) (lf 6272568601973985820684) (lf 3195149) (lf 3195149))) (node (node (lf 120409073885339) (lf 126450682986507) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362592315) (lf 1008908578226700346) (lf 4362592315) (lf 4362592315)) (node (lf 128108474179749) (lf 1103509463061299236) (lf 128108474179749) (lf 128108474179749)) (node (lf 3547567) (lf 828759098391920660) (lf 3547567) (lf 3547567))) (node (node (lf 123708011454621) (lf 8043618171436002656284) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840311491) (lf 125351037157448) (lf 125907840311491) (lf 125907840311491)) (node (lf 13355938164705535475754) (lf 720652908340805640) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3482023) (lf 7305658340891777351716) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1663115) (lf 1008900883591462956) (lf 999917876343930928) (lf 1663115)) (node (lf 26941055082509) (lf 1116987273641623596) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 9150612004428334268512) (lf 14966972619) (lf 14966972619)) (node (lf 136904835801273) (lf 107764488110088) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12013723795) (lf 981890277923356683) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 136347495612468) (lf 3959857203) (lf 3959857203)) (node (lf 15101305037) (lf 1130514567077117972) (lf 15101305037) (lf 15101305037)) (node (lf 3277079) (lf 7010501415318493364236) (lf 3277079) (lf 3277079))) (node (node (lf 88521223397517) (lf 9329000534) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926223028272) (lf 8265060184905422045248) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108608643271) (lf 138001058709546) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490125) (lf 7010510428015306260502) (lf 3490125) (lf 3490125))) (node (node (lf 11476983971) (lf 85769021095964) (lf 11476983971) (lf 11476983971)) (node (lf 126457193447558) (lf 1035940071327039564) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906480301) (lf 882786895388639240) (lf 15906480301) (lf 15906480301)) (node (lf 3375485) (lf 1044936279626416164) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1138823) (lf 136348502523915) (lf 891813892429758502) (lf 1138823)) (node (lf 125355869642884) (lf 1035913683316555804) (lf 125355869642884) (lf 125355869642884)) (node (lf 1663051) (lf 9150621000632472748108) (lf 1663051) (lf 1663051)) (node (lf 909361) (lf 855768595756695560) (lf 909361) (lf 909361))) (node (node (lf 7527046286980775231620) (lf 9328820276) (lf 130856783380590) (lf 7527046286980775231620)) (node (lf 8707709976289488486564) (lf 1116987273641803820) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119860928987282) (lf 137999446966280) (lf 119860928987282) (lf 119860928987282)) (node (lf 1941693) (lf 909835981346619400) (lf 1941693) (lf 1941693))) (node (node (lf 10805764245) (lf 126452897726536) (lf 10805764245) (lf 10805764245)) (node (lf 1531963) (lf 8043645209526441345082) (lf 1531963) (lf 1531963)) (node (lf 9445746397716005191840) (lf 138001058578458) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3309867) (lf 7453340366678639755276) (lf 3309867) (lf 3309867))) (node (node (lf 2080595991) (lf 1117015860944044043) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595545760) (lf 8486484164185122619456) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7047274597) (lf 1130511271360757822) (lf 7047274597) (lf 7047274597)) (node (lf 3539291) (lf 6125057707475405668378) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483134469) (lf 85770967367708) (lf 999917875672842278) (lf 2483134469)) (node (lf 7046750217) (lf 7527136367765052981292) (lf 7046750217) (lf 7046750217)) (node (lf 981897982089117834) (lf 1117015860944044116) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056439) (lf 891802890870751240) (lf 2056439) (lf 2056439))) (node (node (lf 1695903) (lf 136348770959412) (lf 1044957172629045318) (lf 1695903)) (node (lf 11879702699) (lf 1116998268757737524) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882133) (lf 134705744510984) (lf 66526426882133) (lf 66526426882133)) (node (lf 3350935) (lf 6272559594774731063308) (lf 3350935) (lf 3350935))) (node (node (lf 32437539397651) (lf 112157300195339) (lf 32437539397651) (lf 32437539397651)) (node (lf 9224218816401005428890) (lf 1008908577555513402) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 57731139264581) (lf 1130512368859136032) (lf 57731139264581) (lf 57731139264581)) (node (lf 3391803) (lf 7453205263087864905748) (lf 3391803) (lf 3391803))) (node (node (lf 10625612834976808796176) (lf 8264916049926136627228) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235375299) (lf 1035940071326974024) (lf 15235375299) (lf 15235375299)) (node (lf 136355080093924) (lf 1130531063107223622) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457383) (lf 8781559990880253329434) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1368199) (lf 837764098019508268) (lf 972878686393663536) (lf 1368199)) (node (lf 102816082665643) (lf 918828887621337132) (lf 102816082665643) (lf 102816082665643)) (node (lf 1062962225558880396) (lf 125351439925334) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007269) (lf 855777391849848840) (lf 2007269) (lf 2007269))) (node (node (lf 11879587985) (lf 102261695397895) (lf 11879587985) (lf 11879587985)) (node (lf 532529) (lf 5772050484) (lf 532529) (lf 532529)) (node (lf 1558295504352788506) (lf 1130512367516958732) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211535) (lf 6272586616372495335436) (lf 3211535) (lf 3211535))) (node (node (lf 8043618171440365453450) (lf 136348502523988) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516155) (lf 9150620990736868098106) (lf 516155) (lf 516155)) (node (lf 9003074083391570215076) (lf 101166210785318) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342661) (lf 122058139926548) (lf 3342661) (lf 3342661))) (node (node (lf 1335331) (lf 864776895194464284) (lf 1335331) (lf 1335331)) (node (lf 125357547602052) (lf 1026940568519524424) (lf 125357547602052) (lf 125357547602052)) (node (lf 893035) (lf 101164465094664) (lf 893035) (lf 893035)) (node (lf 3473779) (lf 7010528450110397169700) (lf 3473779) (lf 3473779)))) (node (node (node (lf 80999653353768227677749252) (lf 1035922479140667403) (lf 891817192172601406) (lf 80999653353768227677749252)) (node (lf 11068532857727317475340) (lf 1035922479141011500) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040845519) (lf 1035953265735155812) (lf 16040845519) (lf 16040845519)) (node (lf 9187586568371679461560) (lf 14899675144) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1220629) (lf 1035933474257109003) (lf 1220629) (lf 1220629)) (node (lf 417811) (lf 119853881704500) (lf 417811) (lf 417811)) (node (lf 123710025195679) (lf 1130491477466808342) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277083) (lf 7010510422517748121612) (lf 3277083) (lf 3277083))) (node (node (lf 121506572230797) (lf 1008926169741606923) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691421873) (lf 9150503900445091135552) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407277777063) (lf 138003608846378) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342673) (lf 7453250300183650320406) (lf 3342673) (lf 3342673))) (node (node (lf 15235113123) (lf 1026906483659014172) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 1008918473160179788) (lf 48933166964805) (lf 48933166964805)) (node (lf 909419) (lf 1044916484389896200) (lf 909419) (lf 909419)) (node (lf 3473789) (lf 8560172045895129923620) (lf 3473789) (lf 3473789)))))))
set_option maxRecDepth 524288 in
private def p34457 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d2c39e47e98fd61fa2372c6e5014948fe69091871a1148f63c987ab101d1e0e3fd8782a477196c17b8308a47310fc6d1523784da35e291ac68524670d7c593523185ee0c1a917cda308e236aa916c0730d0a09ac134802d017a459a915c1a52359461e0d69186a4530bec1af8324a387036c8e14805900e201435446eb8dd61fd436652279a36174c694522588fe1842911c1af06e148861208d46a43f0b44308521d81de463a90cd21923fd460605580b12301484e32d9212a4371a1418d8368a4330b44342921786e20b4405f8610a42b17fc6ce521385ee454a8f7d1ef19fa066467f5211832e34d40cc819b1a36461c682520f84b202948d0871aa41b02fc0608370a4171a0c6be912b1af5482606880cb1921481e11a823b1941481638892038fc61b3a900c683197244ac65b51ff8c3e36728fec5d31ad547ee341847108e635ac8958d68a3f31a0c2858d6ca3ef03640525153860e454c19251f5900e1cf28f9c0d501a2327a8f8c65b060e458c33451ef8336067c68a51ed9ad615b46dc51eb8fea1b5a871c6350d0e438c3ec51e98caa479e36486a8a3cb433c3d6518b8c6a462c3d651e38092025a8f0c7f50e35477e23d91cea3bb1b743f986d4a3b71a142ff8b5ca3b311c42398db88d7f1da405286bf0dcd475e37080a4a3ab02941f886e123a71f8c3b251d180b2016c6b451cf8d06142a8e6c02d04d946ee8d68d36a373362c8958d88a30f01cc8c35193a25636ea10fcd9d2372087c8e646b98d0a06a41b8421fa352087c166805f0d0a1a0c8c98371045602c405f8197036e00c40ef81ef087e46ec6c680571afe370c35c827104e633428dcc2cd00be45dc8dc51cd8d1e1a2434291bf03520e941b451cb8fc61bd28e4c6f50fc61b828e3c5d31a1d4716035806d1a35470e0388181230146168c286caa37346e48e0c2cd237b017c11551b9859a01c48dc8d9d0d0600c48df80bf032e06dc0d4843f1afe077c8de80571aaa47046c646ff8f9a1bfa8e0c24104e232e435cc2b700da11c42e982590e361ae436f80a501aa350a8dfc2cd232146f6166868506e246ee0db81b31a2146e634281f704d946de3b0870ca36b1a141c18368a3670b0c8c851b186e60da28d7c2cd06e146b60bb919aa3571fd437d51a98d1e1a2c34282a3054e01d416491a783e209b28d2c4770a151d863f98760a3471bec8d0c7f50dbd467e0d4868505860e241b6519d8e1a07028cdc6850d064666039815ca307460c0b3807119c9465e34786890d0a0da48cac37105860e928c9c68503520e141b651918d0a0dc28c7c1af22cd46363fa86eaa317201c3ec421f8d0a01d410f510d80ee44328c4c8090f871fec3e151878d0a1a0c8c3421f859209a210bc2170036087a8bec073230d36768be8d9ca30f03d40b051858fe61b728c1c16302ca059c67d8ce52303011c04b517f9b8244ac6e3517d8d0a02dc05c83709b3b367416682c31ae6364411d8cc29b3b1a141b48cc31b3a0e0c6c8823b048235cc8bdd1771ab145e602f82cd22ef07bc1155175847636428b9c80d0fab18a4361c6c30fa945c6353916fa1a2199a8b6c061075e0fda8b5c01d006208528b4c6a70d93201436487f78fee1a1a8b3c6850d06459603981608e7711ec285436b88f6146a1b4c36b017a0da2363c6c70e75454e8a9873c83f707e40fd865283a70d2c27d81d28d8b1b143f751638fce1cae3fd872a8d831fa4360874f06ed45861f584b4a2bf0304284515d83ea00ca3d3c5110cb212543d38785094d456e0f8804904311d2e364874b06f145663a58735900e1cd28abc2df21dd1cb639683790d821d3a8aac80522a7201c39451518612444e34391130e59453e17a822706291f763ee8634a29b1c143c2c7eb0f09452e3c08795900e1e528a4c6350f321fac3ee478d900e1e328a3c68506760cf41808266a28b1c148a1c7eb0e59450627d808b03aa064289fc1ff0596099a0e9c1d30116064289ec34b0d4544ee1648264a2730b1c13351378fd21fac3d3513586b60c52899c659097a12542525131803200bc1ee512f83e607c4893512d8676449c03a81f10592099a878c3b721e144ae03b8475076e10fa894d121080e3a82340c6ad0d010cfe3428345067d449e342833ea24b02ac0578502a2470d24351512188321014752511f80c20fca37bc7cd0ded0fd6030847507ea15de2bb85810ca544760da811ca23702d405d8032a233179c88bc6570a9a445634387b122271fac3fe41f583e607d4329511180c211d41f9510f80ee32f4886c477087d442e23f80c2a21313dc23051078356140a882c6af0d0119fe330867ea20700bc088510189ee119287fc0a9016e077287ec65d0d0143ee17790f9817a077287bc5c70b82198433e86890ca543d606f839305dd43ce1628612a1e301dc23a84368a0b01841d783f48a03141405f8500a1df1a1c1bb87f90ff61d32876c4fb069a1a8a875c4fb0d4543a621185e321cf135c872c6870f2a438e40387f6a1c30b2c13450df8bc6108c2ec50dd8caa19a42a387e70f5f1fec3d750db8d0e1c943eb87fea1b313dc35150d789be11c435250d588461372869c6690d4e43463f290cf900e2012866c2cf0455432e32a866aa1930bec1a98322846707dc1638232a18f126426b50c585ba17ac13d50c3844e092a333c6550ccd305e245848f182d) (ReplayFast.packedGroup 6 0x33fc15d82bd1ac933fe6b982b91b5533f667e8dcb19fe1ae40d98cfd0f2e1a0c6b68da71a5649246bf8321250211c42399193a326370a940d2491afe079c3cb8d2b00d6065c05f80b100aa1a0c05286df0dc21fd43f1871b0eca09742e98dc3225610fc6dd83a7076215b46d8d2951b61492605e80b10d0a09b46c9c1f1046e35526a5c2371a9534ce68c823b1a39340e93682371a2d33fe35c81a719fa033c6a146b98d72344467ec6b9036a340c11386b9036a340c11d8d0723f61e5c67e81b71a1208dc680926d1a0a0c84699806b057206ac67f80cf032e01546c98d130d06191c31f868504ba2d7438d859b0fea44ac36f8d0f08e202926c9c1b50d7247ec2ff8d129a6702f4058868503be079c1368d048d7334cc18986b88d9f1a0c238847325191ae669986cf0d7234ec11d8d931b0e0e4c92446b9817a1b3c69986b9015602f411d8d39250234da945c1ab036e34ea924c0ab017a0bbc6c347db8ff61f6c31a51ff83ce0c846a3c26f04ad34ce3678d33035635b2367c6cf1a8e47fc8da8d62a3ff1b3c6a380bf017a357430891fea46f0ebc1ee4d479a8e06dc94751a784de46026a3c1b70db746d46cc46cf8376044c3cb81b9254a033c02a86cf1a32359436d8cd3234e058c6a38d650d1e1a241d0923523f617fc6b951fb817e02f430851a78db6334c3cb8d19019e065c05e80b10d0a465c1908d5b04da49fc0f892211ab91b6e3cb8d1900d64a940678197017a02c43428167037e465c38983210f9a356c36d826904de00d403f4d4780d6065c05f80bd24fe478c6ad8d47056a0c840f1919702ca33b48c0826f04ae184438d8d730fea47ec93a519781d201ac95481468d9f06ec3cb80cf032e02fc05e80b700aa1a3c34686890626348491b806b01d24a2c0b18191234e06fc1d087110e2649fc3f187cd1af21aec36786f50dc60acc08d80a5232e019400983e9074e49228cbc0ab017a00e48cb8d4ea5170c4c91b811324964a2a952c1130d0a0dcc1b492a50626469c925923725174aac01a803919b2353c8f1928aa5571e5c69080e900d6033c05f80b70162015434180650d961fcc35a8013074e10fc6d183ad24930fcc6d05237817a02c434281df03ce48da8d3c68506d20c4c067819702c649240e087110fc61b3c8d3924b817e02dc20484131b42492c6cf524983761e5c3428369022606e4341923ea34f1a3c34681bb0f2e064434283690226033c02a8065007208ec92491a6a5531a0c37d87f50e1e4a9e91f81c0a54b0dcc342836906b63592951c5630c2935666c1926d1ab1492605e92491aaa06dc1898d4ea5430ad41558d86a52302fc05e846f08e236ec6e58dc98b1a18523cbc1b10f2e35b494b8d5524de35fc09d815d017e02f405b80b10d0609141158dc900624a4421f929f9b964a762e98dc2882f015401d841700c94a6e15e8d82a53349bc6a49297817a02dc8bb517b817a02dc8bd4dbf8b1a4a446a882451b7d4a5620183f0a527158c1165291817e02f42bf8614a51f08ec6c6528d9a8244ac69f4797836206bc3cb83131b4d4a2e11d91a6a51309bc17351a79b0e0c4c68351a1a3961bf23d0c013014a468435b471f8f421c7a6a5c6851a9635d403a91a6a50b4a14697526d83e249b2943c43f1aa54a161908d828ebb1f8c3ae528383e20a8a3b4c7490ed14a061c182eea4ff01c4342828704d149f61628610a4f74774052527980920a2c93bc1f1042949d636f80a4a3470c8405291a3028d49ce01b8055019e059403286eb020d49c66ba83211b0d49be03a866aa4db1a1403a828304d549ae1908146a4d30154063926899d700d401b8ceb198e478c678526980fe0194933d2030db149961908256a4c7126426c526180be3532929c0bd24a5497e03682568cd31954334525da2ce03bc0ca525b85b20dea92cc0730d1e1a34341868500320134024815f02c206940ca525786ae0dda335c6850cd54956404873f8ff61cfa929c0ab05dd494606e9196a49f037c177524b875e0fca924c0dd05220b9a923c2c105dd49060818b8aa3c701c406e829123c519ae0fb82c704d90576335835f02b948fe28685008f2f461c3cb519785220baa8c2c2c1045544de3348da58d0e1f9c3fd87f89b0b1cbc38cc7d70e31347e2048b45814a4614032479783623442335c68511c61a0c5a7815d06b648d41a88d1f06362aac5b0865b168a125c6c2866b0fce1fec3cb84d89a3f1a3c34186890d0a347c924839e9b0b1a1425f8b4a8d8b1b143c44d4d858245da674d1370a2105769208ce9247e3484341868511c6044c6a6924b02ba36146d28b45232e2d5c0e88130a32f1a1425d8b4a9b0b1a0c6c98d850a02369a6c2c6851556196c267831d16c22cdc2dd924e9a9b03bc925916699d349043428aab06d2494467481af06e20b341619247232e358c6c282351a99491e342924115560da49288ce9035e0dc416182d1059a196c323863f248e089c5ae85930b3a493e342831b249e2d82674c6850d1e1a3468f8ce9070a063c4eec9dd02062d12928d21d1a3e46d490c8d1ca49f19a48d4c8050fc9454e32d82f70412454a8cbd1971a3e06a48cf918f235a00b400c91a90429465e8cb81af1a3d49362de8592a49706c46d35249834a073c0ae5247a3fe3572922c80924871fec3cb52418d5220243fd873f24511d2e16f83768e7b)) (q (ReplayFast.packedGroup 6 0x47140cb80550d0a35fc6918d01037234f46ce82b7014a1b743f9870d19f236c46a14cf98f2e1ae493791c519b6348c0cb80551afe34040dc8d3d1b3a0adc05286df0fea1c6c3418163028633e46dd4d3d9a0e1ae43cb81b9236a336c05f80bd1b923652680c6b919b6348c9378d7f0f2e47140cb80550d0606cc6d38321056a029468086df0fea1bec38d91fb028e003412e8dbb1b9634e6895929c9a471a0c6dd9291250134060b186b924de336c6bf81b31b4e0ad41908797238a065c02a8683014a1b7c3fa871b23f636ec6e58cf99a8644ac0b281671b8633e467185d3230209bc12d4ceb8d0645fa66dc7970d7249bc8e2819700aa47ec2358cdb1a5e346c69182b70149336e66d91fb0d7249bc34186851a0234f46758b4f1a7206dc6bc8dab1a9e174c6d14d398d06340469e868519d62d3c6cf91fb0f2e48540dc4ceb9a0234f46cf8cdb032e33ac69c81b72516465c6844d399a02367c23591fb0f2e1ae493791c5032e015469c8d4d014934e66758d011a7133ae680814119d5340666d8d009a7b34f46cf8cdb08d647ec3cb86b924de47140cb8055234e02946a681b7236335e415b8daa9a9b1ae49378797037235346ce51a799b6065c34186dd0fe61c3469c92a7251534e636e87f30e1a367c6838797032e1a140dc91b51a7236c68d881be9b3f336c08981b32529353e3cb86b924de4714235819700aa336c8fd8dab1af20adc05280bf017a02dc0588683087e36c41d88d9e9a7b336c09f8ceb1a0306ec69e4ceb99d606dc6804d4d856e35fa680cceb0db6341a675c16319b611ac8fd8d070f2e1ae493791c5032e01546bc8dab1a760adc0b28167014a33cc66c86df23c646043fa8d4f04de1adc38d923899b711ac8fd8d070f2e1ae493791c5032e02dc02a917b014a1b7c3fa86fb0e36348c67581a70356355466d91a7028e35fc00680e701d2095c673826f1a9a470c68082751991469e35c926f06424a926aad1c51aaa05340748d109aab0c846bf4cdb82c61e5c35c926f238a11ac0cb805523f645ec0528d2319d606ac0d386df0fea1c6c37d8d07016e050c6bf8cdb1a9a4ab48d3826f1aa9469e05f80ab01621a34341868b012e027400e804b087e116a66dc0b7017a065c35c879724de4714683846b23f645ec02a80a51a4633ac0d58d7f256a1b7c3fa871b017e02c434686830d1635348d392bd257e3554137918119b64aec2304d558f2e1ae493791c504ae078c6aa51a7806a4b1a691c46b23f61ae43cb80bf017a02dc0588683255610fc6d883b11a4533ae3cb86b924de4714235819700aa47ec8bd80a50dba1fcc3868ceb234e4ae469a51a799d61e5c35c926f238a11ac0cb805523f645ec05286df0fea1c6c37d8d07015602f41908147001a095c13782ea9a6334d40b28cee99d733ac3cb86b924de4714235819700aa47ec8bd80a50dbe1fd437d8d31064205340078409256534c60b187970d7249bc8e2846b032e01548fd917b014a1b743f986cb1a0e34d4204816719aa478c6a4803900c933ae0b187970d7249bc8e2846b032e01548fd917b014a1b7c3fa871b1a0e0b4c0a192971a624b1c002803919d6352466891a704ad4b1e3cb86b924de4714235819700aa47ec8bd8d1ea58b102403252c39a0a332468091811a8f078c6a352c180aa046a698c1671a6a34c40f1827504ad4afe05580b10132338a95ec6b924de47ec8bd846b0f2e47140cb80bd016e013c02392b519b54aee1d8843ea52f4a5c35c52b9a46a35fa95bc0ab017a0baa959c7970d7249bc8e2846b032e01548fd917b014a1b843f18765017a02dc95952b580aa029437087e30eca100c1d492b387e24ac62b18230a55f006c11652ad9a2233e467180e902d2051a955c6b924de1e5c94dc15d244e34ba94cc5d3085948d63cb86b924de346c0cb9234a4931ae49378d350f2e346c0cb8cd502ce35fc91ac1b51a0a465c1a981bea2f70ad494d4db18dc21f8c3b283a700620154201929307e134f69458da70352350a68ad2030ef9341e68a8d071b0e06dc6c64d3783da07ac2f890e2884b0ad4190800f00220534212825c9a0f1e5c68a8d1d0d7249bc6ba8321032e1a3c3458d3d1a6e36340da8d07232e058c0b2816719e2335c94b829f230134f60d58d8c9a2b02fc05e8611246a1ae410f92491b621ae4937821f1b1e48d43cb91c5032e015434786890d0a45ec36780a525321b8468a8d3507421f8c1908b270eca174c69e46cf88e21b3a94cc1ab0d724a5c1208d54a2f71ae4120917a9b631ae491a821f06b6492269ec6cf017e02c402a86830c0e36c40d58d41225610fc69f83a707620fc42018d3c9b6302fc05880550d06370c895843f1b760e9c1d88db08d9f1a0c94c86ce861f0c3c87152a5835635fa94cc4730356464a940d12b1b8549269458da6a4731ae49378d790f2e471405f80b100aa1a0c01c81e3002609641d385d3247148d616f86b9017e02f4308821f0d121a3c0dd83a105b649bc3cb868b0d0a492491a8d2f1b064a0414f81ef0d724a1e05e80b7045548d635c80bf017a02dc0588683048208ac94c9235006207bc2e99286a4931ae41209248a3b347646e0846f1b8d4a566d381b51a114a3636e80a4a5030dd41908a34a4934a5c6a74d8fa5420abc6bc46b9817e02f430886b899fb363c2be8d888d731ae40d98cfd19ff) (ReplayFast.packedGroup 6 0x11a46dc4b37855e0ae46ae46db8d0600140dcc47f0a15018e69b806303721b6c008c0d300d606841908dcb0022187c6c640118d0644ac59b8dcb1b7611cc15b8055014a1b743f986cb0dc21f8c3b28d4300be1b7c3fa871b058200446dfd2b11a7d004615b80110bfe09726a1cdcb1b7611cc02a8d6d0ada34041f841b980c635fc03b866b1ada06e49474b378d0644ac2048dba837301dc15f86f480c734dc6e58dc30372033c06880c71a863634671919f1b4e34f46bf85d306421a140318b369b6315b45ae4d3d857e49fa0dccd371b8606e436dcda71a7a35b436d821e9a7b4a3c0028685058634f41b641b99a6e372c238806b00aa068415e80a50dbe1fd437d871b0eda36c493781b91afd36c669b8dcb08e201ac0d08055057a029436f87f50e3635b46d88d7f0ba60c840f3825c9b6335b469b8dcb08e201ac0d08055057a029494780750dbe1fd435b86dd0fe61b5403580550d0a0afc93f826904da338c13781df006a10866a6807f084205060a080129b2b36841b683831b293236646843e9b5735946cfc23b1b0d36662ff860123b6050c50f4d939b3a36aa6c0d1751ae5353e30f8d748463017c1184d4d806a020a6a4c0af05dd351e30f8d8a9a6f34dc6a386e69a6f34dc6a3c2c5059e363411d8d6c9a6f34dc3084d3988d201541d68d389a7f015469cc40907e134de6e18d371a72369a69ec3831b3134e600291909a6f11f46dd8409075a02d423480d300d601540d086f51afe0ad405286e10fc61d941f88d358ac6183237ac6850cd61bd266bc0d1018e335a691cd751a0f08ec6ad4cf98476362267acd8b19e708ec6b54ce786e2368a66dc00300c9323e02a81df0022079c1f892931ad5323601280c28f2f0b441b846f584da364c6b646e788f2184235cc68500ea0b2c13680310d0611e421f4609859618422e4c6851afa01d433582cb04da35ac0f8830f846e354a002c0d30d721e5c05f80bd0d06336c0028d2722563724955400599b61e5c35c926f238a065c05f80bd00aa001418781a7035206ac6738d23014a1b7c3fa86fb0e361db43048dc90d0618248958d7f0b9233e4074814d0642369a2e4cd130b9236aa304cd0d1af636842e4c0e906420532187c00519b61e5c35c926f238a065c05f80bd00aa1a0c3428c8f036e06d467391fb0b921bd4895830f0dce1bec3fa86df014a34d49178321169e465c3048d448dcf05240a580e906423422187c0bd017e1ae466d81b719ce1e5c93791c5032e01541878c8d014917268fd8c8f036e001466d86830d0a058c67986e719ea44ac9178321169e18242e44cf588da3702373c16319e647ec05e80bf0d72336c64781b719ce06d40028d070f2e49bc8e281970156015434180a50dba1b7c3f987f50d961bec38d876d0dce33d48958cf901d205341908da324964a64680c00700c933e66848d0f084a4a6267acda1064233d2679d1fb017a02fc35c8cdb191e06dc673926f061e3402647c6b924de323c8fd80bd017e336c6738d9d056e341c664d1b51aed323e8fd86b91a0e336c69180050f2e49bc8e2819700aa029464791b51b3a33cc664868322561e5c35c926f238a065c02a80a50dbe1fd43b6800519f24a646cb4cf9817e02dc2e84cf399b63652664c6b924de35da647c6df0fea1db438d86fb238a065c3418c8f029605240078d7f064236846d5912b2532368a647c197015602c434181631afe1b9c6478da11a7644ac0b281671b4633cc66c85d3008e10ac2208098991f1a0c342832119ea34e45a746e79a8a36ac8c1832104de053400682568d9f1b9c052400599b61e5c35c926f238a065c05f80bd00aa1a0c00281a90356369c6738d7f1a46029436f87f50df61c6c3b691fb1b7644ac6e58dc303730c842e984d5084a096c12e8429191e34da002ccdb0d72065c05f80bd0d0606e40db81b5000a339c6648cf90dea44ac6e4922f064234d48cb86ce9a6b344c2388d0e8deb06d40db8cdb0f2e1ae493791c5032e34fc95486f499f349bc6bd8dc9061d339e67382b5056e36846e48daa99cf49bc6bc8d7b1b9245ea664c005037206d40db8cdb0f2e1ae493791c5032e02fc05e80550d06029436f87f50df61c6c37a912b1b9232346648147001a03a412e91c71a2533260dc8005191a1b743f9870d036e065c3418321254e34ea646c6dd0fe61c340db86b924de35e491a8d348deb34346bd8da101d249aa002c00523f61bd2367c6cf1a891bd666d846d0b9117461d383f28b9311a4675430fa41611c46c14005837206dc35c926f19f2001404ed17b236100160dc81b719f2050c0b18cdb1a0e1e5c35c926f238a065c05580b100aa1a0c05286dd0dbe1b843f987f50fc61b2c38686fb0e361db437a8d0119ea44ac0028d452516350421285d30852096c220807d04de027466740058282050c0b181b5036e341c3cb86b924de47140cb868302ca059c66492c10932140428681c519ce00142e485d10ba6368c646830e800b1e5c35c926f238a015412e835b000a492c0324ce786b636aa664cce71992478c9614cf582c634fc0b2816719ea337c8f191811a8e3542680c7970d7249bc8e2819700aa029436e87f30e1a336c68380bd016e35e46bd924923c6352412282310b0a360267cc16319b6341c35c80bf017a18546e48d3f02ce337c8f18dbe8373336c3cb86b924de))) (q (q (ReplayFast.packedGroup 6 0x11146714d318dea01540318d0108ce01ac0d08cff014a1b7c3fa86fb001e0d7c0a644258dbe1fd438d86fb034201ac6758d43084a1b7c3fa876d0df6068423380af016a018c0358ceb1a86109c1908441088611140a58db719ca058c02580989a03068423380c1016a01ac342847908fa36e46b482b9014a1b7436f87f30fea1b5437d871b0eda33b42138007084a337e6bd8d3d04d2337c137808299db0ae405780b500d6110422184451b5e337c69e804b1af647fc04d4ce7834201ac2128d7b046e49b46a846f580c61a0c323863f07ca1bd493e859b19ce35946678d9299cf1bd493e8cff08d601ac02a81a119ce0292669d299088a356c69e8cd299cf11ac93e86e10fc61d9436f87f50eda1b743f986cb0d06372c6738077087e0e9c3008d3e99cf102423583e500c601ac6738d3f23da17f42164ce780aa340237ac6f51b4d333e2b685ff18d91bd6204846b00d601540d08ce719fe029436e86df0dc21fcc3fa87e30d961bec3b286f5199e047c0328007006e34fc67d856d19d9333e05d8063000a333a37ac06b0342015405286df0fea1bec06080b500c604ec37a8d54999301546644ce7834211ac035805519ce029415c8d6c99cf11e4060846b0dbe1b843fa87e30df61d942e48d351a7d333e08e81a1018202d40358685005a038c076826d029a05241908d308b930684031806b001e0eb40a683210b91018e0698062828302948e4811a80c7018c34180050282142a664c065000e0fba5aec68503320dc469d473b8d06051603b843e82831cec031847b08fe364c0a0814504b7187c6c44145800a0304342873b00c611ec6ca81418e76018c23f8d9304b6050410f861f1b0d0506031847f04b61cec6c98141056e11dc23d846700d60154323863f0b3633d421080a5028a18048ed44218dc21f8c3b28cc91a71096e39d806308ee096c6d191b51b2d096e210873b00c611fc6c98141056e02bc060806b0d0a174c12d860116b9096e2b18d390ec60bac3fa826f0e36096a210c06308ee030439d80050d0a339c233806b0e76018c23f8d9302820adc02a8145014a1b843f187650c0234e20a0c06308fe1cec0a0842124de087c6bc442180c611fc0a0873b1b2611dc23d84670c8e18fc2cd8d4f084205148ed8cc98ada187c6ae442188422cee15882bb1ab9050639d814124de33246bc41418e76018c23f8d9308ee11ec233806b00aa191c31f859b1aee45d459d81411a7a35e46ad919f057645fc90886be82831cec66c8141233e06646674b3b8d1a1a2c03c844508c21a1459e8607167535de39d806308ce030403580050d0a05140a191c31b92050469e8d7906da0e0c6bb41418e76018c23f8d9308ee119c66a814119a5470e39d806308fe364c23b84671afa35ac0a0c2bb0281372601a844501021b5c3fa877b1ab11cee069873a9aa7017c16080c283d71bec38d876d03d51cee3418063000a469439d4d478826124267ec0770d0610fc1d8802508761a2c16080c301ba440239dc063000a1a0c39d84670a1533461678dc8990f0dd4593473b99a20ad40d0806300d6001402a8683014a1b7c3fa86fb0e361db46438cfd03d61cea67ecc8700c600143418c890a15323e1608610991708ec11f8cfc991311ec23f8dc0990f018c00286830a16334415a806b0342015405286df0fea1bec38d876d1aa607ac645805f0dc21f8c3b2832101821024647825704de351c05781ed81820baa0f5c321056a0684035868509aa10942e9842904ba238c12d84410be200340f181ed03d609bc0a3816300fa438c6438c890092027a645cd530bf60f9466882b500d6068402a80a50dbe1fd43b6871b0df60c84323863f0b36322c8bad1ed23b5322e19082b5034201ac26a84250ba610a412e825b0be2079c0f681eb1916438a6a9c06322ea354c6e391b188fe469e16786109aa7018c00286831aa646c28bad1a722ea33d28d3c063234e0b048d892251b8d46c602f8cd1056a01ac0d08055014a1b843f187650dbe1fd438d86dd0fe61de41908063000a1a0c3428d391ab2158c2208423088a4abc471825b0a1609bc057847f013633928d3c06322ea371c8c0c47f24f945d666882b500d6068402a80a50dbe1fd438d86dd0fe61de41908063000a1a0c6ac842304ba142c0f3847f1ae535663418409247e1242668c06319a21a0c00291a499a3018c00286db22ea356415e81a100c601ac00280550d06029437087e30eca33449378d7d230233e69378cf91a9d465e00291ce99f30b0402f92b11a7133466ac82bd0342018c8c1814119a233e239dc73b1b7133e60318cf9000a1a0c39d8d6899f30014341873b19f1334615e81a1084333d403580050d0610846ae8cd11aa703042854cd180ea1a1413681f12441108602a80a50dc21f8c3b2917e828301d40358055014a018c0028685057e49b469e826904da09bc0ef814123be36e436f87f50d6e1b743f986d500d601546a88cdf007210820a0c06b00aa029436f87f50d6e1b743f986d519a200e411b8d6b19a60eb40a04cd18dbe1fd435b86dd0fe61b5403580551aa633441d680350283050403f5183857a01ac0d08055014a1b843f18765000a1a0c6be8d5b22fe460639d8d7aa2ff15b469c4d5980c61b6c6ac5175a3be47626accd8300ea19ac6b991751a87360c03a866b1ae608dc6ac4d3788d6) (ReplayFast.packedGroup 6 0x8b42b18ce704ad1db63b2926f001a11fc187846701a60b1468d82b504b51d9623f84791b86003423f830f08ce02d416280050d061a143b28161005a09b43b682b50572356a3b6c0d3058a096a3b2c00d08fe0c3c23380d3058a346415c825a8d7f3484039919b02c2008407786bf08fe369a38dc0732336058401080ef0d7f1afc06146fb801a001434186851a4e1b6e0b0802d23091afe06e80df032919ae3b086ca884b003400286830d0a34846bc80730849174600680050d061a1469384251af5172600680050d061a146948d7d084b47340b0430f834634448c38d2a84b734d412bc05500de1afc69c400d81a60032031d1fd1ae50036006846b08da11a467186db19d5004634191b8801b10940068d9d0c3e0c3c0088425001a367412d800523be3632006c0630c3e10942e4926f013a01ac02a806304ae068405286df0fea1c6c37d813b0019172603184250b9100366c192850019018e008842500c61d942e891971b19174600880750cd6357412780c11a95109600286850f2e0c3c21291a708fe11f46dd4425861e109400286830eda174418784250eda004459d84211ac92cee0358055061e109415780a50dbe1fd438d86fb16760c840064b3b861e10943b686110596341a3b6c47d0dc308ec6b444258022362423e8cd11aba1086645860a861f004403186830c8e18fc1f28421061e087c6ce859b0c3e333c6ae430f861e001434185d108421b84937806300221092370c01108420c3c00286830a1636342e4c61f19bd1086187921f061e469c00286830ba21024008806b00aa108495080a50dbe1fd437d871b0b920034190823b1ac91726035805500224a8405286df0fea1bec36e87f30d96093c031927119b5108600884210b922cdc1568d648b931084187806b00aa029468386b905964a8c2e444218022361c6ba86b905961b82187c01100c61084937830f043e1d943b681a104ad1db60318011084249bc187821f084b1d9404e806b00aa029436f87f50df61c6c212800d0642095e30f8d92801b018c035814d001a0b6c12b47658d061a149388cd91b2110966ba861f1b050c3e06080050d0a11fc5ae80c1000a1a141b88479018200440358055084a11e4210926f0182004403580551af235d4157830e884300443b284210342364c30f876d1b0d108606080050d0a0dc400887651676323c127806b00aa02941f2863f0c8e166c0318b4d047635b46b28d7308ee0c842109174969b0f9431f86470b361a0c3428d5d24e236442b68b4c967733fc59d8d9c991f0044060876519a6323a66fc23b1ae5334e30f8d80991f352c6ae476581820014342847f0eca2d761b88cec8ecb0304002868506e21d923b6c005018246423b2c479018200446d586e1802201ac02a8b37061d1096950830f99a60292008c005061e0044233868308d611b42348ce319d6141c6688cfd1b71004618782c1000a1a0c212801103422d748cf85d18a1633b2008c011061e001416091908023109418780050022469c2e88da723be36822e8d26f00c60014341850b0d061a146dd8d7f1b9644ac2e84011884a0c3c937806300d6001402a86830eca027405286df0fea1db40088d791b26369c370850719fa368a008c6df0fea1db4187926f000a1a0c285806300d6372c6bf80110dc2370a3b2cc8f061d109618782c1000a1a141b884248dc30eb494c44258dc210940d08ced08f63682212c6e1084a368423d8da6884b0c3c9378cdf013a01ac02a80a50dc2018c3418685084a1d941908cd98bfe2d3a3b2cd7f08f635ea370c30f000a1b840d0819f1a023422370c30f24de337c04e806300d6015405286df0fea1db43708da71b2611dc6d183ad19b11b86187926f19be02740358055014a1b843f187650dbe1fd437d82c100be018c67c8321029a003c6df4cf9a4de35fc23b86e10fc61d949378d4319f235f2680c05f230a00b408e4cdf88fe11f46768cdf1b7533b60d08da699bf11e423f830f24de01ac02a8cdf014a369c673c2b51afd337e18782c119a734d42e4c6e10fc61d9436f87f50df634e469f85c91b450c3e1878779800a46ca2e8c321253a2d3a187c5d1061e119c8cb430f861e35942e880050d06142c031806b08f611fc23b8da11b26368c2b683ad1a7233643b186f58fea1db2187c30f08ce11ac236846924fa33aa187c5d1000a1a0c187850a887701d415f80c2885701dc21d430f83421744031806b00aa11ec23f847719fe029436e86df0fe61fd43bc876d061e35a46b58d73075a334c6ac430f80d6068402a80a50dbe1fd43b6871b0dba1fcc36a847708f6030405a80630d0a0c3c2048c891b7233b421584270ba6001c66f430f80d6068402a80a50dbe1fd43b6871b0df611fc23d847700c60c3c6dc8ced19ce109a187c06b0342015405286df0fea1bec36e87f30d96018c698806b0342015405286e10fc61d946a191830ada49b469c830e8ba31bd467185d11b4d338e34184692325174668086f524fa33fc6dd8683225601ac0d08055014a1b7c3fa876d00c617446718d3b1b95174603085d09a630c8466dccdb0299338e36f87f50eda018c0358ce29a0334046d34cd9a532109c6bc84451a7a3362680c4670dea018c03580550d0606846808cff014a1b7c3fa876d1b7644ac2128d3119c634ee94c8dc299c7370c6bf84271a7a)) (q (ReplayFast.packedGroup 6 0x6e23cbc0ab015e142a0f5d26f000a32a400891b10f2d02760028caf000a32e45a681b924de47140d0926f013a001434186851986329c23885d306422d3c46f81eb0fea1b7c21f80a4969b00440dc82c124492d160028ca7087e32dc66082b508d2016c1d6840723a92cee23e8cd084b701d487041b984b606e459bc26913a7187c3bc44d589aa438a3cbc0050d0a330c6538c9f0ba60c8464341b9a3f606e23bcc00519511db628580108ecb1b8c05246fb88d247da0dcc68303720042370c0051939096e0028caf04b617422e4c005195d0c3e00285c884d30014661425b84b606d4008425b800a32740028caf00d60c3c342825b00ea0afc134826f1a7a49b40d08005197200146618471194a0164370430f84b61bec23f8d2b04b61bec23e847f061e369a37dc2bf0c210c3e035830f04b601d415f868504d209bc69e926d23a234dc00286e119711bbe016802302391b860028ca51942324415c803f088a033436ed27b01050c3e36e8d2123020c3a36ed18119d91afe1ad89d28ba3001465285c98626326a12dc42504b64a6c00286470c7e1a146528caf1972330c19085d3197a477c2cd8db1196d096e12d927c887f001406b8c9e884b001465343f3858a0bba12dc47f0023001465e400d8f9a1bba002c011001a00148df400d801a01dc00286830d0a0fcc0b0802f087e0304212400d8022001434291af001a057412d8011084a0b2416885d11b3a348c2e98cf2884b1a14002837100210fce2e4825b8ef20042031c2c306e1004600680050d061a140088d2100e6058401786fb001a004469086830d0a01cc0028161004200b40ae80631aca49bc6bc85d3219a364a031c4251b3e0046212800d000a1a0c12d806324de1c6c21083f3083e1afc675861f00211afe3418077000a1a1435f8161169a00bc077843f08ce11dc6c6861f00aa360c36e8cfa8d7f0034697861f1a39108623c91a687e746941874063884a1a0c12d912b083e018c370801080c7109412d83f30d0601dc00286850b9205840178063087d0fce006800508f21cec01791671a65096e12d842124de1e5c341868500e600140b0802f005a1afc3b28db900be0fca3b2c25b084249bc3cb86830d0a01cc0028161005e00b4212800d02ba174435f800d02ba49bc02f87650ba635ec1f9c22b01820fca3b2c05f1b82091c6e7858507ed1afe12d8425001a0574210926f0f2e461c5a685d10eda1e5c341868500e600140b080ef22f60f948ec80550eca1afc6be8cf70dbb01b401b8d1e8d7f45ec02a806f014a1b743f9870d0d9600340ae86830d0a01cc002816101de466c0b186bf1b92174c59d8375037d1d960068b4502b917466c58d750ba63642210c42504b61724341868500e600140b0802d230e1084285825b084a172403991870d061a140028161005a10848fc8425251d108634280c10ec9096e12d91a7084a096c2e8842100e60014341868502c200840178b371aba35a41fd857d048e35ba59bc42504b617442108073000a1a0c3428161004200bc11d84251b12322c1fd4421801a108468c45d184b6469c12d85d116ba10945a6861105962cdc67a4b5d801a0014341850b061d2d3600280cf01a246ec66b4b37875a11bc0378b37000a015405286df0fea1adc69191f90d061a14039800502c203bc071805503ce004c01b823b19e1174612d91a7084a17260068d3284b7109400286830d0a02d405d80c108fa17440b0802d04b6362411d822b1ad1096e2128685018202d434180050ba20584016826d0e3603bc006847f061e02ec12d822d0ac6172238dd2a11b1e35d235fc0d300aa33bc01b92c484b7109467a8467084a2cdc006847f061e034c060825a8ba3003423f830f01a611f423380c11a3a34a469382af04b51096006815d000a1a0c34286bf0ba234846c9807302c200bc21285d30df7368c21f84771b4d10962e88425057e35e22e8c5d1000a1a0c28585d1001a001434186fb00ee10fc01791671a551bee35f85d1001a057400286fb0e360afc5a2d29f1afd1c6e347868d0d061a1438d4797801a4a6a3b2c26d1689174605d80b50d7e003400286830d0a1d942e8830f169a49bc8bd86db0f2d2d3600687650ba20c3c35f8cff1699174606080b5001a05740028c8923be11dc2e885d31b712d3606080b5000a1a0c3428797230e0584016826d168a44ac6b483131a192d16006815d168a2d742e98b4c96bb344c1898d72968b356c1898d048f2f034c23380c1016a00340ae80550d061a146938d2f2256489c694926d1a7a09a40378d17199a09bc0528039088a477404145c98812034c23380c1016a015412b85c919ee01b401b8b448ecb1afc3b2806301761a0c34280b5000a1b6a031c685018202d4341800502c200b41369187001a05743cb847700c61db60d18d131a1e174c6824063a2f600340ae8b5d0eda018c2b683131a252d76069846704ae2d366b583131a1d1e5e8c38796967735148d68ce48f2f35b41898d108edb360c2b68d5a8ecb00340ae8d2f0eca49bc3b64765801a34bc0ae8d190eca1db691384771a551d960068d028df7003469546bf801a0014347868d0d061a1416286bf058a18443b2800d08fa02ec05a8d27230e343437d83131ad11d9623f84791b861d94937800d08fe0c3c23380bb016a034c16280050d061a143b68161005a) (q (ReplayFast.packedGroup 6 0x15c43df87d89a1f06fc687807e9aa3012c04c4d4f885605141d891009a9b013410d4d4b89f206526a3c03b08060fc4335c66b00c935166a29073082a41aa6a2c403081641b26a1c4f109ee056c00c80988a4717dc231451d8a461a4c28e4d4185860baa69fc07f1a1e07022c5c0cd0082111c041458781560baa1ddc5870b16194a1dcc3bb0772194a1ccc06d056a468a1c8cccf07b90dfe1cc83910d450bb61bf82ec9a77125c26b4d2381be348a69bc5570b8d335e0268cd70fc50e361c686a29a6b00d4209844700ca34ce93380809a6345641bb4d2b858a0baa691c38905dd34861c18d1f85860bba68ec365018534360db8d0c9a2f0ea41f74d1381da0472688c1c10102343e8f5870e99e311fc6784d0d85a2442a684c47b07f1341e1d78d0588f6447a681c2f706453406223808099ff00c410d4cfd860e1cac3a6837699f715f41fd4cf98aae334a14dc29b05321a8a67bd1f50fed33d61d7911e99e71dac8ce4cf185a2184a677c4a3021133b68978214802706dc281400d801a004a675c023042907d60fa821c99cf1af43944ce587520fc2150c47d01850a76150869f0539338e2f387aa99bf0d2c0c74cdb8306025a66cd1150a95335e016811099a70ebc1ef4cd18d0e1d541bc4ccf876a0ecc3294ccd80920a6c22c809a99870b441b74cc1860e0c5439a8728997b1b243524cbb8cee171265cc01d22051b7603486dc84af11bc12b43f5876e0fd265bc06d24c9201e0698d469007039c939480180d249a23ffc59d22511fee342912c8ff3037c87d47f583364b023f9c46b1a7d1fae0348d4c8fc7013410a47dd883644823ebc05d22391f36341910e80cb015403245498cae15222a5c6570a95051e0358146810701a4041408780d2021a12cc06d04b105260358148829b01ac0a643f180b60fc203fc06900fd10a6037842887df016c1f7414b80d6052a08dc0570235109e0378426810301a4040408580d20212185c65b06150c2632d8308861b196c18644a98cb212a2256c659095912ae32c84aa894f196425343078cb60c1a12ec06d04b910b6037842c894b1964252454d8cae15322a2c6570a89151e32b85468f8f1fac3ee47bd8fd61ef23c8c7eb0f211ce63f587388e2f1fac38b47b18fd61ec23d5c7fb0ff11c8e3fd87228e071fec38146bb8fc61aea376c7e30dd91dae3f9928c8d6b1fcc35a47578fe61daa3aac7570ea91d1e3ab87468e671d5c39947278eae1c9a385c7570e151ea63d587a88f3b1eac3ce47938f561e4a3c4c7ab0f111dde3d587768e131eac38447c18fae1f1a3dfc7d70f7d1dd63eb87748f671f5c3d946bd900e1af23dcc8070f811dfe40387b88e931d243bf475f8e921d7a389c7cd0e251ade3fa86b68eb71fd43ad468790061a1a3fec8010d0d1fe63fc86868fc31ffc34347df8ffa1a1a31ac7e10c691f663ef86348d7b1f6431a40138d7a004a35dc6bb00251ade35b80128d6b1ad4009471b83321c6a658c05f230932be32d9230995b01d489f4ca980ea44e2653c07522751a0632e86808cff197433f4ca58cba441221bc077086d027e038809e813701c404d455b8cbe156a21cc077087110f603b843c845f017c117422d80be08b2136c07504d9099603a826484cf01d4133426b80ea09aa19dc685067519e632e867889d31a0c27444eb8d0613aa276c68309d9139e34184e6823b017408e409980e2026204bc071012d156632f85588ac3197c2b0455d8cbe15722afc65f0abd19ee32e867a8cfb197433e43418d0a0d0219ec68506790ce6342833882b701cc0ad415980e605620afc07302bd13be34184ee87ef01841fb43f980c20fe2650c41f0ba1327e0029200993b0edc888423380be08ca64dc005197532560028cb6992300146584c8f800a3292645c005193d32260028c9a964f001464a4773800a3302392c5f30d451c6e03580e702ca051a37dc72f031b1f5c392418b831a1a840c546f98bee0a7a371c6e302ce059476546e39de605a479f46df8bee116a36dc16702d23f240938f4e87f701841fd46d78a2e0e8e0d5850887370e8c34a839a834b06940ae45d1813a46d464341a58d0636643008c6c82c31d243b940a58fe61be204ec161013a00140528cb9195e01bc0d2919b02ea058c8d69187000a32a464d9209192232541578057034600f42e8807f0dae1fd436f86fa8ba300141378273245a329a052c005195e001465c81610ba249bc38d80a5013908ae02f802d045502968c38005195247cc64d8c9f03460dd45938005230e326c02b806f0d06466c0b181bf0e261f3437180a508ce142c65e41618ba2017c04e80730d061a140b081a50db505862e8809d02c2368c09d805f24de35e40ae91850ba600b46c99167017e469a5a2c2a501ba0bba0b0c09d027605742e8926f013a001465c8ca702c2174c6614b3b805e0f820b0c005193e067403782c124de017c03986830d0a2cec0f58b450ac6185411680bf005a0582643c005195917462e485d101392d7610690dc8ba3461c2e84b27836232f20dcc05f22ed0276370809d03722c9c59b4b4d83de237a593c005236232f246fc2cf2379027604e81b901be0b041778005072632b20f5c2c10afe183204ec005195e1a24347809d074206e4937868503d6362c6a08d7d06ea0c845938dc3236217fc6e341eb8d121a3c04e83a103d6) (ReplayFast.packedGroup 6 0x17c48ff4edd9fbe3dcc1898fd0934316c42a3498b8be21a1a4bec497094d25167968eb502ce3cba3f1c8e71f2e3b743f1885705f602cc058807112fa258c91788bf02060c243988789135626840ed837106be3bba3f1c0b300523f848de8f6f06960bec038807500e61a7427d89630cb21f8c44482a30726062c91880ff22a222fa3f1c4f5131613ec4a2807700e201d4014807304de1f8c0c58385136e09442118f7f20a53f8679888891ede13ec27a8945131601dc03a88bf136e082412884231fc13dfe7bf831320193e8e21185da9f430c247cfc7330f153b6e038807500e63b6c7d082731f453dbe1a5807100e6073c0c84f31869601c403a8073053a0a941c9869d03213b7676e8f3122a622fa76ecf31016600a40398f6f237a3b7410488be9edf09bc7b6c01700520852798c2fb016600a44448349242646f445f865b1eda080c18387331e6226da7b6c07100ea01cc15285f51352083476ecf9f06263dba769cedd06263cb47b6816b1da5484e1a4807100ea22fc9098203041a0a942fa89a89f2f02c4013811c9e63177c34345758aea194a76ec07100e63e5c798816b1db90ca62f282510652175c3e087428fab1f543f04f998fc21ecc2a24f3380e201d40398edf1f3205ac799523f854648e605992389e7b14ac79e5239814e0bba91ac0170052086a918c5df0bd225028f9c143130d3e6e2ef85eb11093cf62d685469e6f01c40398f371ddf47cc79e81691ddd3cde79b8f9aa3ef1ccc8fb522f804e005c08847eb806a019493387eaa44f24e4264892aa44b2574264899aa447073c1cf522180e201cc27c921583a20642908c6c5094d482e3e3880aa41302cc05382eaa4031b0c3f051ff8992125c6d8cdb10fbd47f688784a4a3f31a841d251f78fe219a279bcf3702d63b8a8f9c16502ce3b128f6c62f0969477e2f2860722d10c8e2f282510fee47d419151dd83fa07fc32951db80da0aac37251d981d205028e7c1af066a05628e6c0df239306a406151c781be47160d580c2a387104c84451bf88fa0fe28ddc2bf05d5415e82b82bf20d946e62f389aea367125c26c51b18a56152a8d7c2dd21dd46b631486c30fd919ae33583eea34f491426c51a5806a11140404147833e03a40a351a3892e43a28d0c7550f3d467e3d487fc99df0114677519d80ea0b2406146eb882a128c03286eb0211466e07d9164a32f0ebc0258459013617d41f0414180ae05028c9c0e502d2067c0a391a1023546162ab821aa30702bc0568610813f157c2f985f5013d45fe0d680f5023945d623a9174a21706bc19a8daea203175c1a8824f067141563ce880f1f7f17fc3524fb3852e0bc606e809a85d30bc405682e88e9f450c3a74d9984a217fc82a4d8f89f602540ca4d8ba19e1a926c1c31b0d5e076c1cf83a505860dc40d98d830d03133c3404d8383b60c6c33781369a5b0d446b74ccb837614424d7c5290a8d26ae24a84bb094d260e2b8877f0f59255e24a895692e31aa428887a9101d255e25d86a9094e23fe3c2880a91b71abc351484d8bfe1a9a39ed10b0f921c24034873d109a01ac6c5473d8e7a260c035806f00da26ac79f87c90f3a360a43fc5e70fed1cf64b889af09ea21fc32e868312ae1a8c47f873d11b523fe4b889af0d5e23fc035806d13270d5c193874710221aa239ec971135e13d443f865d0d06255c35186ad13261cf4696806b00d2055c665806f00da363c88087e092771f0479f48b185920dba43fc06b00da0d341a3887f1162236c17b83290e8606342f58d988e7b13d43418971135e1974035806d12ae1a8c357893b11fe064c0ca81570376236c1ab873d064d255e2ee806f00da26ac79f87c112ae360632c87e0927725c44d786ad1326360443f8095091a24ea6c0c971135e1abc47f806900da17ac16e827d0e4e3602696c06b00de01b40bd89ab0bbe3cfc2ff87c1091a24ec7d984310c1634b43f04fb39f663efc165860ca2f71abc8bbc31b0cf945d61db83faa27f1c2c0b8513b8a8a44e63d887c4a2031f0488043e38cb61f821edc3db003a0f8a896c7cb0e4e4312894c04b08a244861d883dca23b19e4320855aa2230bd43998306a21f1e243fe510b80de01b488051058f061ebc2a2862f0949440e24a8783094925c6037806d12e21f9c3e1910193563cfe2ef8f3ea1f70d5c19350e18bd21f7a866c157032517662f287f70f72176218bc2f506b60c5a839c7e10f82176a7e4c64d0ab6156402883b307b925c68658957097e25c27a7c741228648ea79fc5ff0bb13bce0eb839e9b9f0d4419d4dc989ea371e0ab84e89b8714dc0194dc18c361a926dfc7891b771fbc8654db9892e36de3cc8db18f0a129a6d7c2c906d936ae3f390ca9b4f14dc29a80329b47132425283c108c93686034806d05b609f26cfc3450d4507560ea81cb01853666034806d06960d3447f887f1b2f0b7413e4d95820605c26c8c4bf1ae5363e2ef89aa9b1b1f043f04d8b82e222c408189569b131fdc17b91f50651361e6d286669b0735a44ab4d818d0e19644ab4d7b85ee0ca26bcc1f104cd35de037806d1ad535d623f860e9ae73694865416f80d601a40de816e9adb35b43cc4d6f83760e7a6b6c7e9219535ae29585da9ad3125c26e4d5d85920cd49114d5b80e2036c0614d59803208520e9c4fb03a60d2c06180710321355627984ec8fb3))))) (q (q (q (ReplayFast.packedGroup 6 0x26dc15288bf0bbe080c32d884a90bf1984428c6af0cf51f8e47185df0fc63cbc473484b8fbe450c18345cd8b9a212c4738f2d0caa217c76d8da4909717343f1c7e311aa123c46348338f1a12da3f1c4cf0dc6262c7cb8027002e076c08881328b9b1b8c3f186b10b9a20cc267867d110a02d405980b10cc2220430a83710c0e0d7c84248338dc6262c05980b100ea20cc428825106e20d7c82548338dc602d405880731066134c0a1850b1f7120ce37186b106be20cc128807700e63c1c4c34833816602c403a8371209517362e680b5016602c403a888906e2184446c89b68fc717343f1888912c620cc4db48438a5a438a419c6591da9208e13b8f048fc7208c3f188430fc61b8c42580b5016201cc4b485031065212e37180710056005c438894b1226212c498807d078e0f7478b484b89e6212a434c2270fb1219e32b90e28fc71f8c411c34b0dc61abc05980b106e2488a3f1c6e30fc6208c41e80b50162140c7cb886910ce4092434c07500e63dc47c082511ddd219e05980b106260dc4840483d816620de01491bc904702d4058850300e6208c43a883382863ee23f1c6e300ee01cc277883709da124c42587e310f6123443447e38d5e19ec33e884b0fc625444958489121d1f8e42587e3106620f2425c07700e200ac00b884b00ee01c42f98460907b196425c82fb123620f4433899522c21e3c3ed852d1335219e03b80710056005c2de884b87be117241ec91b0cb21f8c49c83c723f920de038802b002e01d427983dd106e246c43d884b12a224e41e3807d1e1209444cd483789e61b8c35784ef0cfa12e441b886f10d2196424a889f0ffa1e2425283c710cd20de27986e300e201d43f18837106620f44ae807d04a23c12419c659221e20ca41bc4f30fc624ac32c87fd0f1220dc4d544ef816a02c403b80730c861424277483789e620dc08188989067125425d89ab094a22540818837078e20ca44ac899078e225278dd19f0a213c4688789aa9e0f13c427686431def133c33e4eed892e36663fb879509b117362e686551b323b5617d832386be0c8a6ccc95d0caa3e6c3d587e72196132c49248d986be3662453c635111b1e24252485b8f1218d2413c4fb08c11f8e2f888a68b9b1b8c43787e310460bec0388027002e01cc2e6887b10b6044408181db1e763cd40b38ec28b9b195403b80750992432c3f387ab113e21a441387db110a172c2e6904c904f01dc0398493092e355443a47e38696262c43d87e3092e3bb427a88748fc7132403b807100e6432c3f38783094e129407f819309f621a422384431e351b8e7cb831b0fc6209c371888d11b23b52776c07700e6124c24b84ed10e93b5617d886f10463b5425f88709dab216c0818ed386121ccc3f890ca91b30d2c4c5887b10de132486587e70f06073c03880730322062c27a80ff12fa21d244fc5e31109223644680b3005246f41c9838300e201cc46c818b113e3b4a46cc8d9245d3b4e42889458bbe3cba46cc0b5016602c400f807303a648c4797489f9dda3cdc190889e911b0d24038807505460a742fa923490571ecc39746e386361f8c37187e71e591b8e413885f1da63e5c18d87e3111a20ac1a480b300e201d401480730f5e46f42db8f2d0fda1c6436186e30406236415182d307060e4c1258f37113e0c4c4a2816502d23b5246cc5dd0bea238c79e88d88dc72234415834900ee01c403a829d054a0b4c1c183930bba3bb444f88e30dc616dc2e986289da70c6c3f1882710be223491748d185ea0c22446c98b1e6223541018ed301fe223417a830b0e661fc44684ed3869201c403a80730316064c1c9869d0545209e18d87e3104e3b4a4c5c34b00e201cc4c54edd81fe064a468d0cb0986234276dc5e511c53b4e4468941841222e617a8fd1060d209e7cb8827005209bc00b821511723f6c03a80b3005246f41c18edc917302cc01491bd04de029c03a88b91c8a09041759008917301d411b88b91c120e0c1898e5e904f02cc13780a705d6209a457d13f0d0d227e03880731da63cda413c8270d421a4c18d87e3115e0e841a8889f05f63dcc192489f913e094432a8eef09e213cc91289410be235ca457c26f00e2005c01483851db60c8445782151ded3b6e137801700523b6a413cf9706361f8c7b78f33113e076c41348b9846e08d472d48af84ea09c47884827871e0e5c1c28393016600a48de8827117222ba76bd113195d22be13780170052085403880751dba22bc32f86a30be63dfc03e8efb1dae0c4c7834fdb80ea0b6c7ed48b984a23f7c10488b89fbf489486588b91dc31f9c3958cae9db73b8410a8eda9dc301c4039827504e23b82413c26f002e00a410a80b3237a01c403a882704123b6c76e83211def3bdc1398fe49e670c6c3f1889f1e66209c1048caf1fa31ccc3f88f2c9e670c6c3f1889f245e3cca457c209041622ba7bfc20911313dce3a087e91e593ce629585469e6702cc058837106be3cda776c0751e663bb40b381691e713bb6799807100ea3afc0b28eec9edf02cc058807706e20272797c6551b4a3cb62db86689ddf47cc428498b89f2075c0c849358caa22ae2648d72914f17944a0489f869602d405980b1003e01c403981cf2442062c0c881d301fe13d444f923b0e621ccc3c488a7244e24ac4be8934914f19544c5489f8caa22ac44c889f114e) (ReplayFast.packedGroup 6 0x205e0b581651ba91f7610785ef0a990926034806f102e377c2288e7a840b1f744c682050cee092405c80a900c2017c48b901f05de3c1a48bc0b90152017c012801508120ff47248e7707be155c1778f3a902b19dc47c80b90152018417782df1cce102482e4719a0aa39e2124c7dd131a0814488890d092a196425c89170cee23a4124866f017202dc054806100be017417782df20263e0c8068311062618d42e090590a4e330c2cd467180c237fc2038df8882f018402e8e1b080e384a1f6c0611c66101c7174205840a3f7c8264359841217944254205931a02ec05c80b7040a0dbc7d888e8849301743c487a91356144407f81bb025d08164c687dd097219c44748917121a2444448865905ea125410283ed060e1cc43c487a9094a144439480d711220bd4183872f0e322054030805f00a61cd43c684b5096e11ac08c8249123e165c29386bc8493089c18a835906ea1dac86182490d96105a1f6c203041a082448e8f3310c90816486849505ea205425c8053004a00541e083df094a3cc43c0878b0f06247c39a878d0e661e9411384b5096e0c1c1848511062a11ac1f68119022e010c10280d706b21e827b2c3471ee1263618d86af131a19ec3308fdf209a247c7dc805f20a6409279ac03b00ca0f4c3ad86cc931b263405d80b700be403428490249e2312548b0498d804a00543ee8f3507be03fc2ce84b91e22245c4a7898d0796179c4b5849509521e1c3c087b30f1a15148f684091ced3c4607f848f121a247432c85e71e22244279acf35004a00547b28df707be16f4247806112d626441f58f5c9ecb3cd43ee84b900ba245c486812f122206ec3d34f359eca017409781cf00c2009400a8f350b7a0f7c82a8fd09e6b3d9480a8061004a005480683df20aa3cd280ac05d025e073c030805f203e10247e8cfd112193d9602e8f65121a04bc0e78fd09ecb017c01280151eca392480a8e769ecb01841fe8e789bef01846fb840908263d926fbc0611bf20ff46fb50558812104c8434553804a00542a983dea0a715a484e504f8b723a92826c061209a42fc20e8ea2a09b10242038eb2a05b17d43515015a01a0f7a3eecfdf0fb93f863c48f89892a12923eec7dd00be00540118ead207e08dc11f90052182403410d47dd80c2017c02e87dd0d5e0c6c7ef90250cfa42447c4866109623f8267ec2f519f91f7680a80b90152018400a80230fba086c8168405083638fc11a82ef1cd940b63ee88e91122245c48e850f05ea0834183872b0e9a1f8a3eec061201a1f74113891f0cc23cc2806c5bd205a123c8065015a06641326a3c3a91a8d3f5e030805f1c9e3f5c1209014a09b2434825c06100be101420d8e4ea06740cc48b84bd12d540ce25d84c7122140b62de8f34a05746e4808c82b060d403611389909c33018402e8ead1c3212c4751500986de0d6c8174fe1844e25ba7efc0bb016e14227edc6110b313f46417810311213ee603090909f630d6c28490809f3718043524f8186b61aa47bfc3771eef1d544084f73846a39ca6c7c34d1b1d3dc627a8157031d3dbe27d83dc9eb302e405482ee9e7b13d43514df19eb237c411f8f489e7738e411a8e669e6f08ec11b8fe29e6b089c48f4f338bea1582798c06100be3c5e29985969e13018473c82371fe13c1e0308e7904764172782c0150046086a664c6d10ece10246644eef868a0cea76dc4f503293b5e1d483ff07dd1d763ae876e9dab11f41fd4da588a2360e1d8843683f707ec8de4b3b812e026c4cdc34721d5265606d8177012d261e1df865292ef138c87843e1809e0f824b4c0f902390b8603785d303ce0b6c12c91e105c249d20eac1d51249258e3f087c10ba925763e0879a92a31ee4394453f8cae1ca439986bd0fe214fc333494b8d0a0d0c35149398d62448a498c3cb125714ac2a2492589f21482490c1a92339243e2ef890f0c5e246e2ea8913a3121a92487d05509ad23662f3820d06161cbc39887b30f12151c31784a6894318bc250854a91ab1a7c34e8191031e011c04d48c78ab615640289120913f179c2ff852b2276175244cc5fd0a5a1752442c34d0bee0254151487580322cea3f1c35b06f11f661ce82d30c5115462e687e3069201c403a85510fb217d44d682a51166177c101886f8cb63b5a3ecc87501661f8c2e683490dc602d405888851b060dc4284835f210115463f182fb0dc6173443788750cba02cc01491bd06923dbc05a80710056009c03a8227113e17d43078899054a0c1442885570aa20fec3298493118e17f42968d710fb1231e4928e49203a100c80f489f844e1b8c43a8885113302d4059860f0fc621bc43a8029237a3e5c058802b07f60dc444c866f06be3ddc819902b205a17f42588976913301d403990111f620c8481848858b82214243ac86f01661f8c2e683490dc602d4038807510ea16fc2fa860f05460a9416982031109225680590210ba640a2442c0b3005246f444289b1136e089c2fe9028910b19a43f387ed0e561c6465790c3116521d643786e3016a02cc03b807510ea413c84b860f135a174c850487590de1b8c0598029237a21d243dc7b10fa521d6113902690e3169c4d8486f90de16e42d3892090df1f8c37180b5016602c4437866106e216dc1af89b70c2217fc842486f8b6e1b8c2ce88510fc617341a4807100ea0bec2d889a90bea)) (q (ReplayFast.packedGroup 6 0x1434030805d1c26066c072811b23961c4465a8c95016e02a400a80d7038237e40b1816b02ca37947108099012e350c2fb83110d450e3e030805d1c26092473c81e902f238bc0cd80e50236472c38880d7091e07040b1816b1bca035c030805d1c26066c072811b0dee017c72780a900a6005404b826f071e398c143848f090a39b440d82ad0ec90e3e06b806100ba384c0cd80e50236472c38886f323c2017c72780b7004201b415981e70282497c241831f038205640b28e20852b05ac14a432d815200541458096852b0324040417980c2021c0968ea0810f018405b80a9004a00544a384c70946132c74983dd078605e404384f703ba0c6c4ce417980ba12e407f8130810f19c40308cb5192a021c351839721fe1ab44bc408780c20174709805f1c9e0e3c19680871c4205e440f408780c2017470980e502361bcc8f58025002a0f74220805f1c9e02a403580871bca44a404b8e9f051a0a542348e6d1cb603648ec4087807a464c0b48087063e09bc1a743c3928e009400a806109463a4c1ee84c700ba384c07284fb07861aec0308de501fe38bc0ca80c91bf11aee0e890328787009400a83dd09f619c402f80611c9e01747098cb5192a44a404a8e9f00de11a41ca8e6d055a03640a0819b033e38bc4ca8e2083d30924030805d1c26017c7278e7901fe412c0f48ea1097a103c7518e931c561aec29283c30dda207e1898e868f1f44241ee46ed871e018405c80b702f238841b3869f00c2017470980e5196a32540548015063e0d1459d8de5007a05a40a381090dda1bf20bcc0b7004205e2196c06100ba384c05b80210346067c7438e2102f305e41968158878738ac0308cb5192a0f0a35dc05d0a3204c21e1c6710d4507a625c8061209639e4267812d078607a42898ea28787018482583118a2a3a8a0f4c24900c239e4825850d1c5e035c6fc8cb5192a02a400a86a3209a19c42ce8e9303d2058c0b58de5013217dc04b41e98492011403080d700ba384c0cd904b0a1a039402f8e4f1966014c0e087110dda042424a83c3062212d43c787930fb61fbc0f48667103e1aea6fcc06100ba384c0cd805f1c9e02e405b8df903821c3c8d583131d0e0df41b3831f065a1c6c7104df980c205ac6f280b701520184010801502c605946fc80969a2305ac688504f802a008c14d8214a09b0184827504b80c2412c70d8ea0a09713042629015840a2672716c0611c5a0ff4717500d80c2403474984111d49403620383fd1d35378e1fe8de2a0030ff47354e5b855a396a7dcc05d07fa384272dc2b31cb5020e13b80829f6314cc2ac4f9d80be035c7134f859d7a3e0e11d8ec09ee735341cacf59071b0e541c64f718c0215ba362c6c50ccd3dae3008f4386b61a9a784c0b7004245941a3815a9c7b1ccc1864dfb9bf639e420a90869bf7102c1ff8e769b5b08ec7c24c938cd2458c18447ff9ce208f4757459980c237ec2048c928aa7104c6d642498b32102412444a990561532124c553095209242cc87ff0836018484784131c7a42c274ac23b20693906169823b1fad32ae11b8fe68fff102403087ff1927106c84747ff8d5a1ac418e4599849212a42a9806100461ffc6fd8cab1d422c9c752840f1d26166471f8e3d0d623d646494cab9bf601843ff80b900be008c2028e531d5e0ff474b8e2b0b32390474a852521ea32aa74ac05f1ca61ac47ac8caa9cbb46a43344e3d9c56049c2924e2b804a005427b83dc9bf7018473c84051cf937e67108df5868a0562655c2351ce1324e11a8e6c85db47dc4684285804a005432f83de8493324c2a98249025639fa124c5530952324c6fa8407091e02e4054805f0a2e144c28a83fd0256321c7248cab1cee38ac33886a304920acc15c82ad1cba39d4733828505d909261fe8e77004a00541ee84410492017c7248e811de238e406b805d1c1a066c23580b90152014c3b5870d038a0dcc11a82ef1ccd155623580531bf2398403682b30ed61b542e380bb0152009400a85f30bea155404d84391c7a378c74a8275088a020a6fcc0b90046099c2fa85c69bef02e405482ea9beb324c2a98061025639e2649c55300c204ac82a806100be10246494671804a00541ef85f307b912a670d8671091e08144ce894f099637d425483fd1d2d12a62478205133a253c2658df500ba385c338806107821ffc33387e70f0612a4259896a9beb1024338c48f040a26740308671129e132c70d8ded9d42104c8584deb869a21da338c48f0aa608144ce80610046253c2658deb0ce22c9a6f5c06100be04ac73c8c93a03e10748498ef11e1126363f3872b11a119c675086710b3208dc4c64b2780c2017c8259038931b106c80046718836107485e45538aa601846fc841d1ed637dc02f8f4d1de208dc7a14553881237cc2a98ded025a10146fd455380be37bc6fe805d1bd6324c6f98b27037604c470d85130a2a37dc33885530d4626341898df49e7714ac2f085469e6714cc2ad4f079ee6395a782c5c70b8a14cc2af4d4d817202a42e385f505d516662ab8d4c8b2b166432085949de3155c782422580d200d404086d5044a1daa772cee51f3a05a47784ee582d605947724e7b852a0b9a719c5f7012a119270dc20509a1377e1d684269bab02dc010815b133645924c6c0b9016e0df41b7491f8fce245e3958306902f205c6eb81691c39) (ReplayFast.packedGroup 6 0x9400a832d09060f742208249010e05e422786711c561184267850d080e11ac2cc8285097203940a083e709661b741f4885300de01ac7558e230a2a0f0c351485381ae066c07280530f1e207e16f81c487d30924043838f02f2155422780d7033611ac2cc828501ca014c40f806f07d21e3c37a81c503820c4c213816506ee468426c481f872a39ba36ec0870492039419684b90aaa113c23584070906133c0a084b30ce238ac14283c105720ab415d8087080e166436e895f103e177c4d9481f8c521f443c191328dbb199c3f387ed0fe21e0c36187550c5217ac1bb84a510d624e4477414181ae066c286881912f2046c8e5831302821c4415681c50d82199a227c555004a00541ee8555004a02ec39d8285071e113422783950aaa11440bc808700be1b740348ddb1bba101c6f48ef1046a376236ec55508a21134220832d02f20e3c0968087049203fc05b8021103e38a46eb846b07da036436e819f1c6238742718f09032a056a36ec03d00be389c15680530dba09dc7788e24903f15542288441065a05e41c7812d0492039404380b700be014c010819b103e376c6ee80d7091e0ab43c781c11bce058c40b883989c6056a40fc19b049200f4064848f1a21205634d86950d3e02a400a834516751bce0cd80d502811bb610a855e8b3302e405b919101390fa637983e924e9155604381790b321bb480082ad065a0e3c0968e2d01aa403433b819b0492039402988151bc6207c1fe848f038a1e3c03680011cc2155493c8f04903f05e4376808705be400240dd25f0e3e476a40ac08702f216643769001055a0cb41c7812d1c5a03540cd824901ca014c034816b0f1e123c0e0478f8e221c348e5876b07d30fa408d46ed82f20cb41c7812d010e0924716900d033619dc6a68df71eb23c1413783730522378c01e816b0192343a2ccc05f07fa39322a9c65f1271120e70d832d810e102404384050659115e0818946865b092407f805d02620e3c22b805f1ca602dc1898e8b19860cb42418e70865b0cb41c744838c3e3ac222bc05f1ca60e141898e8a871f120c0bc8087080e166473f8517091e08144ce805d1c1a017c72483131cb90c46012801508ae0f720bcc409010f0184043817920aa021c030817906221074849431180c205e4043805f203e00540118237230a3fc20bcc38f010e05e419685531de20c422a9c32d00c2017c20e903d047641d21c7c08702f20cb4030805f025a35141c7823b20710e3e030805f082a3a52196c3931eb108960c186a282f3021c0bc806100be3f1c11b823f1f823f3c77884131f9507a62f3868682f305e4043806100be104c20e831103d208ec81a8ef1207907a6030906b1de241d20bcc483091e021c20e841b082605e412480ff017202a40308025002a07a41c182e71b1e0f7418e90b12166133c40a41e9810e104c20e8179044a106c0f4832c844b018464a805f004a00545938d67206a089481e432d80c2325402e8025002a342c7c68f8f1f26089633b8f6f1ee507a60308313046e428c8548ef11ff505e60bc824901fe0174098838f0d7505e6124816b02c6021c0308c950152017c02e80150826106c20e81791a163e1c7bc8ed91f1a3e3c7c9809908ae19dc7b98dac82f300840b180b70492021c209841d03d2056c0b5817900c23254054805f002a08945938d67203e3c0481a903d0cee121404c80971ee611642a9832d0621154e030805f192a12146b386771ee634dc14f4225849202dc0b18021010e104c20e81e902b6106c0b58061192a089478c8f211e4e33747928677090a3dcc3764485804a005427983dc844b02dc010815b010e092407f80a900ba005404c80970bee089409784f300c232542428285072912160308c950aa60e52112c2250152005404c841300c2114411d906a844b1e3c05b802102b20c7c030881b090a089240dc06f047641c23c7c06100420ab415c82b320ca473c82442258152005404b826f0336033c030805324ea478411d831104460cb492f904883d305940b18061192a02a402f80151a4a3b947d58fb71f76026422b8459072a08ec7da4179810e09240308c950152005434f86950d361a840bc8521044a07a40b1816508261e3c772809705323edc1ca831083d3021c0bc86a10d2a14941c7834b069a02e405481e88f1f1a7c0308025002a3c241e184e30f1e3c82112c6a10d2a05e429085250d3e021c12480ff016e0094010801500f205ac1c7834703164594271910908260f740b580cf00c2017c02e8053206a3e34857819b088a11a4112438f8972133c41c883f10a6125425a87931b7505e62418179049203fc030838f03163b9435dc48f108d0e3e350869b0d2a1a7c0438061192a413c188838d071d05e6043806100be0f0c0bc8f010d761bb611d8f128d77017c0308f010d421a6c34f8c95017202a41c682e7046e0a3c77c4483849203fc02e812e82f309240b583c302f2021c01b848f0336033c05c80a91a7e211c137834b03d30b9c0f4831082f30924030805d1f0e3b642478178878702dc0548021002a05f46fa809682f31a7c05c806100ba008c0b58847068e0d3413288771efa09cc13a86a10d36018464a81e902f23f9a1c7c0b9015239ea188ce4100c232ac7eb41e9802a33aa0bcc0b901520e34173408780c2092473c81e9010e3a840bc8e2f071e))) (q (q (ReplayFast.packedGroup 6 0x1cac3c18d0e9cc33e7c2534e5b84060f042af472d8e5a234272bce3318e136de69d8497099236da715c5bd0a6638aa69acd35094d39062de8fb09c67439469d4e319a7649147cd4e2f8a561dd2716c9950c5208d42b84e2b8cc21642714c6011761389e30f8f629c4b18046234e23a2860c3270ec35b1559386e8638c2a9c2f130c2668bc49c2712941fe84b49a4b349425e8aee9c1b125c6b4914b0949382e867892296bb16cc5ae4e09a38639f2703c01d043519c633881369c0b0b9415348db8cba236a701d1a9219538060f8855e9bf312ec1ab81bd12e137de1e591329beb447c2cd4deb80a211926f4c4c709762f6a6eac65b18be179c6ea498d931a432a3c5c78b0e6623426f3cf3f1bcb17fc6f1c7c1101a1a9a6eec3d90426157a6edc103092a282a6ecc6550cb22baa6ebc6010d4d37563ef914311a1374e1ec84649b8f080c1864dbb8b5a44da6d6c4bb18c5363602188909aef131c2648bf29acf3cfc2ef8d8c9a9b132425d89789a8b0afc1774d438fce199a417c043105d34fe2568d359f3e0c32697c043121934a632b8d009a4f16bc4984d25898e12ec5624d1b81de044268cc4c7099212ec5ee4d13891e2b3a685c5df1a1534460f8821a9a0317846804d0f894e18cc1844d0b8bce2872680c52b20e522be32c8103115d33ae2f38c8299bb131c2648ad0908712544214cdb8bce177c5864cc98b3e40aa1ccc1a1073105062cf8140996f034c664425781a6095a3bac5e70ee91e3e327878e8c1b17843064083807e020a487c5ff121d24c62f08930996b03346804cad85864732655c49909bd32a60668d3499330ad465b4801806a200264bc65521a5260e27a8982967707e4117438f88d20e3a142c1b105092c9e0d88838852b00f414a49b389f638ca4d7c5e1236126862ef8898932b167c8dc492386b61aa23e6c1b71985001600287cc8d7301ac341806f1a5244ac693806d1a3649bc68c86b91a5e191c31f892282bf1a0c342815f005e466405f8145035e02723b6c0b70d0602ec3b6494f929e265404d426b885610e401883bd1b8e09aa4cac01b003a099c0608438930b18bc26e498382ae13aa4bac15709d21944893496b80d601b46bd494f815a02bc13380310871248e2b6859b0e79211e42385d891df05c4081895a916f01bc4ba90c7130921ae107827e908f21ac423848b1245220e2d1866890f7075c492486b80de01b44358f3e90ef16f42c98591059a11ec67a81b90ab921ae2ee865b1b19211e32d85dd00de01b442385f3127e363479f4847908e196c2ee89a51b1a214e037806d1e7d211e2ee886b10a617dc423893e90d717740368069041e09fc393865b0d0d214e2ee8883108f35dc29587c50f621dd610689a08bb321ac45685dd00de01a42ec889710ee1dd442945d9908e187c32b806f00da17dc42c85d9116d21de40688470c3e1a92435c8470bea0b6c42c485390d6112a423c8b70bfe211c429885890d70f3444e48538bba01bc034806d04fa1c843dc8f3e908f17742fa88ad116e35dc2d887c30fa218a22d0c5a1041617bc4d74817858208c240ac02d0032086a3c7c33b06820d1465646dd81b6336a35dc1ef045d1a6e32785968ce3344c09c4625809a0442306c3cd2361182e2ef85e90bce30622ccc5eb14e9155606f851c8a7718042ff8bee8a0f449c14187fa890b16e42db8bec890731241e68c1e889f21ec314421983e2086220bc653199e0f0e29d8032872b45bc352438f8756110c213432f86e20dbc1a19126862315f476a428d83ee32a2142c47709c6141a124c1b306dd078630580c10c1905e630086a710161ce43de83150c6215c20a0c529237218044c140a98bda1512043c087129e130c4a34087899212fc4b5404380860504043840900ba101470b404380ba05041c78087008610240968e028087021c2048141010e009400a804307ba113a021c249028201740548dd302d606ec021817901fe1aec0c1c4fb032902a60a0805d192e32640bc84b919120e3c043844f0622101c20b848f0cee3dcc4ce8e0b0cce1f9c31287aa8087050404380430782100c7dc4043871e05e4096805d0282021c2048e031c22050402e805f1c0e0e3c043824908d6105c24780d71de2381402181e10306382c15682851ba60f0c0548e01069a05944234285891e09240b582771bd61aea0c1c6a10d361a7c02e8c89072902a614280a900ba014c00a83c30136025c70084510306039c70a8e03075a06643d0428581720174011806d00d201ac7048dd31c020a34197826482f305040bc838f010e113c20b8e2b050a017464486711de2381424183951c15120e02e805f046a381a227c4091f710fb60bb809887d3125c25243e78d4a0df686890ca865b179c2a64141865a09241c78025002a04b40bc8555050a113c2cc814100f20df434e86931c5612141ee8dd509f6205c35d437d889e15540a0807906db009400a83dd0ce211820a0c08704920e3c19681790aaa113c2038599050a04b402f81411f3a39446ed8e57091e01bc188867706da3dcc723436d8622017c0968e27050a02ec05c80b71caa0f9c1578e4b0a12145433886a3102a0df41b643e78336039405c80b700be014c3c781c506e60dd41b78e4a82830e3c19681790aaa113c2cc8285025a120c715867102820fb477883951c4a08d471441418aaa) (ReplayFast.packedGroup 6 0x83c2d891169bd3473432d8a751886083c6fa84f512ea37a41354df5883e386c61a4de989f6256453a834702ae25d421884e9049e194419d83510d5240ac404919d0e460d948628b8a9bb711348e68a93234231d23d3c66109f6055c4ba8433086213a414686090c9a37d2226c44d0f4e0f047558ea31c6237a432d87df0f0a0f0481a8ddb09593aae32d8c3d1526286c2f58f9c9aef0824680444d8f4e0ec454d85f3209e11346bb8ea38bd6123c52e4d778cbe17cc4cd84510cb6107c7188eab0d5e35dc72b8ea31b0e16d45f04eab883e3b547558e329dab123c5b84eab88a20f0432d841f05ba3aac07f87df0fee1e143ca84ad1a76131c5f04eab868e060c0dd865b0f561d341bd4e31891e2f3a226c7a707622a6c32d844c953710f427a826b12e9113654985eb187a0d1c1e0841f0be61134228904f18ca125c3ef87f70f0a1e5476a84aa8f4f38c475587a71416299c32d87df228636dc24689fc941712345fc47a79d562a6c718868509e617cc5058599200217ac54f8fc11386040c52681bd150212ec3d350018b3213242f58fb51385282e7188a9b1d5613cc2f991db217e196c34287df0f0a282c1a188db1446040c8004a0b9d5638c454d84f323b642fc32d87fd0e121fdc86787df0f0a17cc8068e4121ce26ac5058b97037a05cc03c8464a1cf040c7cd8a1ea01b288c081900ca17f17cc32d8c4b1c821fdc62390cf1f353aae7188c3d1436196c54985eb0fbe450c6dbc10311a12a6e7188a9b085610f453380af08f200bc00e8097022236dc8dc90be9b6f30f45498a1b182a040c03e8ecc9537107c2f990e70b3236dc2f58a8b153e34ec720879d1d562a6a6dbc5990bd6270c0818db6a1cf17cc20f91db0cb6439c9098e56a1cf484c6254e1b8fee1e5470d4e319c62434627a897504d617cc8274e31a1a238c42158a6708f242fe895841f0cb61fdc86790bf1cae38ac8ff50bf989638ac8fe4e31a1ce0d1c32f86850be613ec35190bf0b3238c435792258bd62a7a718c6b31c82107c2f58a8b1c622a6a85fc41f244a1abc62590bf18e1489620f86b3242739048ffc65b0fee433c3ca91fd1a763e6c63651fd9f36311a868d0e721a246e632d8a67237143468ed85990bd6434454551db8cb617cc8ed9136a37346e46b950e78cb6107c6328a930bd6439a8f9c347039e45bc0c744178d0a00cc1808416a3db16b448b51db8b3a16d42d185590a662fba873d0e718b147661d8843c94cf17a42f58a66a39f1e443cc50e78932439a8e6c5eb0bce2a5a86ecba1151631a467ec2dd041e33f248bc66921ba1f9c3188916a397011c04b51c3841e3eea8dcc4c3099a2f6a8d8cfcf151946a61ad8ba2a343083c8b04b0b91322c2a8cfd12706760b2413351998caa361a8c9c13b23230d4419e4ce999d2432a8b7c0ff11a1458e0de87e29b9f1aa409d8dcea2c3196c7dd515386b643ba44cc6071bc62262700ce0104cd452e3228596a27f196c3d5513b893229aa360c6c10cd1448e8638c2c9fcf0b4c7f35121893230b2888d0c715bd443e8c49096a213083467e493187961ed63da892a911b0f2c49887b5911a1ed287fc6590f5543ae0bf82a49c6719647198a8aa1cb19647198c0ca1a719647198c689c0314dc70050d1883e35b285fc6591ada395a857c3cd206942a626383cb0949428e8de859693371a144cd50978c0e1a92848c497206936ae17a87db1b55420610590dca0eb1284871472d837a1cb26dbca8b1b6e2a4a839c24f1ad53e867d084ac9cc312f424a8e60a0e3089c2b9506b8efe1f92832c5e10bca28ba6e1c5610ab60f646e1505390560c32709cf7f1e851e4e3c98789092a384a827c34709e610c40ab897509d2193432887fb0676157c164845104ce064481580231241413632787faa097080c2ad50498f1626aa81ec495207339844684bd5897e132c5ea50358cb247f2819c20f123f247c865502b811607340c8500d8cb231f43ef8785200326ac6314ffb8bde444a7f3c1bb06f53f5e3038b049f9f083c680c2f5060d18361e685e30cb21ff43ef8d010eee1ec422582750c1925d627a834712e9261e1de89869c7b38f43434fcb8fc21f0444c4fc18686236a531c4bf09923152514c5e114c5253e2f285e3145109ae4a7807704d60d1c0ab8191018202fc8a381cf06dd3eee88886869f733ee42f785ed14cd3ee654b85f11831298e2f285e314c53ede2648fb5820639b27d8c2d3053d1cb61ad872c9f3b040c7c9c7fd22260c243c48f8f8c6612aa7c6c203060d3e1e32d8d729efb0edc23a84389ef30c740974f738a56178488a8546923f0bd448f49638a5617844b14d9f8d0a367a7b7c6610b353d8e2ff83949e4f00bc0a24f218692236a587c6550cae2c3a78cc043124d23a602188e89e0b3c142b04f13857e09b2784c02d005e09b406081449d4302f405f8ea09d57203c7cd4d7b827635ea012c0251d553be632e86ad0d453bc62618c269ad717846b54ee581fe363a76cc1c901853b566b480ff0276064a755c0bb0289368e27d87e70f06368a751c49709f634ec3cc87851b4526163c487b4877f0efc315862d0bb6257426e43bf8fee41cc3ca898483ff0efc1d8855883e307fc0f8855a9d4309b401881449d3f2b844878ae89adb13246b68d3a9d2b12fc62c4e7b8b6a199a737c3c10ab139b68658d0f8fce)) (q (ReplayFast.packedGroup 6 0xd445ea4a698cb61ff43ce813b14d235a420f8d98932317fc27d834722020b745428533132244ba6ccc4fb0be619cc33a846102f605dc09c4bab82ae04ec32d8c651526125c2f58d98950b17ac2f986290b3a11842ad807904060a0252fc65b14de30f45c2859905ba17fc9008a5e94d32a145cd82dd0b7a19d417481e120c5297e31485b9179100960128a6914be2b742468b0896ff0d1c20b88d5153702bc2844a6989aa13d40ab802514ce29a432d87df228647ca534c02514be2eac534848d16fd29a6012834709aa055c52f8bab09ea1234826865b153629a2874c36f228d2eae52f8025209a196c26a815709ea0d1c54a8a9b1755434623b843895370bd416e87ab22a21d3454d4e57878e44ca52fc4d5004a231c52f835114ce47a252fc34702ae105c19e807522be451a463c15709ea434427548ab918e3f2427644d5804a13546ec894f11562c045708d9115d922ae26a88ab15d6009456e8dd9092e43a458a48ab804a13546ec8a5f1156395c26492669caf253c56984230ffa1e7488848ab929e22ac5744dad85fa00340834a618bfe32f252fcae3129e364457744d5804a297c82684d50cb649a454644d58cb6298424b84d51b5a43a472b4e9585ea454272bc65b209a1f7c8a18d7714d136b66d68c7c89ab298432d904d0ffa1fdc867879d068e395c8d991ff09a9395e8488c210886395a530c65b209a1ff43ce8c4b17f6108c8914a5f804a297c5338a6124ca3a52935ca4522022e7a74aca670cb649a45364a61985e196c6c88c4c94bf00945308a5e9cb71ad43ac83d294c329842648e5b1f0d298674a8a610cb6468a530c65b233a298274ad19d1d2a3e1a530c7df228635dc5305249897e2ffa880d1df0c0e14b48804a5f94be4924936842324d549b632d926914e949ae32d834709ad297e924865b14be49a63ef91431aed499e4a78d729cb7177472d44d58cb6308426b82f509aa173e2e786a49cb7125c32d82f521961f9c39587830fb60c1c1f485271cb549962648f869b7f36fc1f45249a49217c42f18a74a4932fe42f28a5ea3ff108c69d494f929e47fc5184e9f95d2108c74f5213803600c41ee47fb8d661fec2ad519da33a178c2f28a60a33b30542f88a92a25f14dc29a91b8a1cb0d1c35985f30ab2156c1eb912f2371413e5718e17891e2b0a2ccc5df0b31374e27d85f30122374a5ead277042a0c0419c46ed85ea0c52359c64f0a6e467a1c3c34706760cf45ea830124250c0e27d85f30cbe1a1432990e50606446c0a2846100e246b405b80b906dd0a3616c837683e333742668ac2804b0d1c012815706da105c27d85f30a1202d405d843108f611fc1c38d5507ae0f64321864d0ca212740199127051a07c42cd85c4882f02c471943878862116a1b6c5f3209e260a100c07100ee11820e9c4952069009637684d11c621acc9328201004a0e1c0e9402587b20f5c27d85f3068e2f541cb8339067a46b40bd802506d9074e0e781d300ba04da0e9c1cf082e01cc05880b3016a074a20bc3d907ae17cc1a38397235a105c89346b38a021bb424084d107b20f5c71884fb0be60d1c32f86850aae1acc8029099070e0e345ea926720ee08d481f4d198a0242625eac073003e47c2240cbd51a32385c9244417a2fe04da100c5f30dda0f5c1ec834709f64674100839724ca38c420b83870672193c18082150ab5105e27d834724d10e5e0f8921284030d1c27d919d24ca140437683d907ae38c42a7855724d60e5c1c3818f032a499c0a7808b2252105c32286630af6160419c84810402484a20bc54f082e1712935c34709f64994934c4d124d1105e93591b90042127c20b526b805a127c872526780be0a3462dd1ad06710806011820104c6030a20bc65f21ca105c88d805f00c202e4308859a97ab499c5ea8c5aa4d3073c0c7917f0265484e90991b8a4cf309461f84c5179149963598e30a49701cc014919e98b72fa425e8c5aa49330b42608bd09c03009422d46ed8be63804018801d0a6a1bb2700ce310d66134427d85f308b617cc27d8465012201c47188347004a05148dc91ad018202fc0168e01023a0ce4893838702f604d291ac48d2463123c560522f8a5a17f42eb5227891e2b1a912c4770a11484e05c8266a3ff17c456d51f186760cf403a91aca3b701cc03a833ca3730d1c8d6803302a6467a8d6c301060600ca8cec07300e2064a8c8c1cd0261454632d9150a1cf0b7454f50e58cbe1a1418085370ca5437e211890ea1a714b430391010d4d43162ef85eb151542fe2ef9224a09b41342f185e514d1413654f85f11841299e2ef8a66a01b04ec19d50018bfe108c86f884d0baa093c1a8862f067a04ec86a4f9d8ab241342b04edda35a19a276ac209060d371e07f8dc69d57165c2c98ea388fa447a719c0bd036e451a718c65f0be6266a70dc2dd1beb3d0c1ad8f7e89af1fdc3ca87e10f82136c26b813b0c5e176c8f3824f23210e5626183949bd3080c8f84dd58cb61f7c3f09143031a0c2c6ea827e9bb706343a883769bab01e476e4a9b86f625d607f81bb031d11362268de912ea2a6c1de8dc9089a473420f8df521a60f34872497589f6376c2268de9068e386c0ab8975086213a4328833b233e0d44011902b1242063c07f89571ba9386e20f844d239a37a4719865b2386434a6fac44d239a107c719841f21a6) (q (ReplayFast.packedGroup 6 0x404479c4985879616bc24b87b492bb14b42fe88db844e15c2463d1cf096d140e23b8502916b35a44ae85d48543018415048b1841e212a454cb7f2365210e52e91c3159d1e1e1e590908a9b108c1e683e91c1a1e1c09d87c120e6449a0e9c3cd03a50f665148fb8872f1a148cf9127005a00c424f91dc870f26142a643018ab2014410a4025804a0c048274025872e055c1808659108600945838a2d11520e1c71883d90d5e16f455b88b11609210e32c839702ae0c044218025116a28c42f588c71c620f64357912291ab12345be4843872e055c1808025118e38c4357820507b2167433a85bd0ce6078442184c70bfe426a463c397070f0d1c0ab84f5118e105c1c388c7004a13d4342834711b6055c20b8509015e073c46a48778a6621da4c8c47f0a05135623b842a872f0e5c26a489185b618a226bc5ff1db90e5e18083970d5e38c45c78ad709162b221cbc4d70b7a167418083971c6219cc4488b07156e2b8c51685df1fae19644a7c2dd0fa9224670b82e903c222445188acf157a2c4426382dd0c0241ea448c48f108719645138aad0bca48048ce439789ae16f42ce8301068e0e5c5838ae30cb236621cbca67244e30945578ad315b619641cb44d786022f5426b84fb1ba617cc100884307ae22445838ab715c628b44548af90bbe19641ec91ad0fee1eac343813b0f2a1ee43e887271ad2107c4c848918602385c26b85f309f6080442183c10602489c24b8891098e12943c087952366081409d83d8912319641808891144e2b3c1ec85e502763bb226bc4d706022b4c32c84d717aa0c044a78a69155d135e18083470882253c5fa8b0715c6135c57c4bf58882253c5fa8c259d3e11044a7848909ae2b3a5facae1158e196426387fd0f262bb25eac301068e1abc718894f171e2b2456b8ae315f20f1c6928b0707d21e1c3c087c1219e1e548004b8fa4622e3c24490df159d2e3e2448ac689af108c32c84d696ff1e643c283e891f3433c7df48ab8cc21fee18d88508603009418088f90d5e38c4533865b0f5620242468fbf091e2f02359c04b03250e5e3d587d1091a0e5c2478a4e872f0b74314848f0bfa2efa180c025068e0c041cb84f502ae231c20b820507b20c0c32288ab0d222dfc33d812d0cf10e5e18086b3072e2f543fd4b8394da2e0c4bac5ff1c351fee32d8a6714c10e5e35983970cb6299c3fb87b90f5620241a38975171e181c29686a70bae0d44127833d02761fea5c7cb9f150b17fc7a1497589ae108c84b892316f50e5e35983011ba62a142ef807310860f5c0a9814f0be60e5c32789750ab50e5e2f98dd3072e0d1c19c836f0172370c4bac20322c1210e6e984fb0be6380489785588ff7196c3fe879d0f5620243fd897505ea248c5cf8843171d25d65368c33170622c61ad91de8ff7135c8d9842312462dca359c30111f200946128bd514ce196c3fe879d0d0e1ccc3d588090e9a198429983470d6622c409d87fb17422fd454547fb8cb61f7c3c286870e660d1c24b87fb0d221a7433c84b9094e25d478d47fb8ff6156c1798f8c97ab00943308f310a660d1c2f984fb1ba60f642ad85590402053c1eb91b917aa07bc6618592984b196c6128a6722212fd616e8bf4984b374c542813b184a166486291b3248a4392542c5f3068e2a12612c7ab0ffa1f44404879d23fa46cc6368ba117c22a2c2d2919c91631acc8d9892317411ace4918b8a870f0c0c328836da44a13b2180c025060216f42ce88f90cb6299c3d587d1091a123c5b1919d149d0c061a385f309f60804180815706da1acc20b8fdf1ba633b42af83d7235a0c0e89388b106750c061808dd3004a38c433a866d0ce617cc1a386b319da157c1eb8387184a19441814c25868e449c164836f049206a409b430191f2374c01284fb0be6080486a85bd0b3a0d1c09d8c250c9e0c0410a855f07ae08148d64c258bbe196c88087fd0f3a30948d9848f14a9309632d8c24a33b0b74314848f0a7530963fb87b90ffa1e743d587d1236649ac2ff8c24a203196c3d587d1220229042ff82df0c5144063fb87b90f561f4488085ff184a2e2286ac02521aa299c2de865b2221435601282e90b7a23e432d8e310ce619d486a91230bd6293452e84c705be417a891c5bd22231eac40490e5924638a435250d583c20ba45c58a75188e0b7430090629f3b196c93448f9804a23e43578e311f3a4674826c65b14c13e768ce865b24d22a4a5fac2f51a020dec1848203037603fc2ad869d031d23e647c919d0cb629845fa48ab8d6622aa6ccd19d004a16742de85ff0f561f444049097174e2a44612c2d90c512fd647c919d0cb62ea4534c7ab1012248a47cc0250cb623e45348bab8bbe2982542cf9d07b20f5c05b80b906de0e1a534ca93132e2ea416e83d90bd616742de87ab18f21f44300862887b313ec2f983471f3a0f6410090e4948f0b6c16f8a4694bf0b647c048f9804a0d1c09d815711f21abc718919d14be1abc32d87ab10120c6c2ff86a706a2488a52fc65b14bd23e60ab813b0cb623e48ce87fd0f3a29a4542865b0d0e1ccc3d5873717562e6c17a835b1a0244d411a90ee9757196c7764a85985e2fd486a8499184929a632d919d14bf1ff43ce8c3d2366319247cc157004a38c452f8bab0bbe17fc53485ff0cb60d1c2f985df0f5620246e980731e8623e489786a70ab6) (ReplayFast.packedGroup 6 0x172e611802503e2045c29c86551162179483285cb14e122c60f880251846045c29c86c91f0e0d1c5728af1092a373a364cf8715f5172e53e8a87092a35b42e58daa8a73298c77841f183e214e48008b068a73337408b81f10d9228b20f8c1f1022e3ee42648ae9118e468453a41f183e2045c2f08a8105e614e454c8f868a73178432b88b083e3045c2f0865704d607c46b943c38a720f0a673c5ff185d1ff624c87fd23ce1e741a8900d09b12a066738a811fbe4006549820f0bde47b408b4fdf99ce337608b85e119b9339e5408b07150228b43648a8104d62c2256cd23d096d2a061a3811715b2339c7dc84c320022a0432b85ef1fbd400608b8fb919ce2b641a38a990bc2195c7efc20f23ce1f7c3fe835122861e7419d830702763f5e31984d89f73339c08b80251b323e1a6e7d0cb0fce1f9492190cf1b9e13627c6c24f0f8613aa364c52b0bc21b22673c11719ce09ac0f84ce7822e195c6738a310bde35ca673c5e11ee6045a56cc1171846339c56c8f8d20662a2a7c6cad90bc23dce32b8d7299cf2bfc56c837d86fa3efa611c117068e055c611833a99bb14ac5ae4c23804a36641a891e895b3130c2648c229533130c2648a6a906720cc3f24a95841e0bd467346c98b66420208bc26b004a045c54c8c451906179432c87ab10123efc641411784d63ce408b8a9523422c2208bc26b1e72337432b811714662a7c29586c90ca2380454684971c351b2613583470d922a3424b8ad9027646cc74f879895b30cec1a882f50f4f482c35446c9868e055c70084930d91045e66e811705e619441358f390cae22c41358657162a14ac7008b01092e2b6208bccdd04d63ce432b83471ee6045c63887ab0fee20243ca8dcf2365045e295826b1e72195c08b820f0d0e1f8439987b305ea41d4185411784d63ce41a381630f4e04ec08b4f739e72195c1a3815719860cea6d6c52b02ae0d1c893824f1b593ce62f785e1153d3cc68d98eeda48a1aa26d6c5ff1f7e46242eb4cdd84d622ee5758a77041e231c8b048a99f0e2bc2425c5ef0cae1eac3fb8f730fa21ee4314827109d5206e0f387c78556206a29fc65705ea1af4453853f0fca0c1c2a18666822f195c57b8b01117a22ec58a8cdd092a498c29588a910961e641e283cf022e1e143e38dad135533b651784ec918f17bc2f08a749097231c26c426b909609ac0128c39109609ac0128a8f18ea179432c87df228635dc5814a2986b617fc709484b84d628a45838a93041e17bc17a8657109530be2f086570fba258a53dc5e10b620b7c2278f38945328a4295865704d630bc46a8a7b1459235610588d4985f14ac2f08af9189a0bd432b90e3092a30ba53dcced14f523562f088d49a2712648d386a8913314ac2f088090f5e1c8c3e189af050222642ea4ced8932386a673cce71a01323617a8ce697ab02440c14b0b80ee3232517c4f502ae0d1c2198ced235928a60ab85e1068e380432887a78676449c1a8824f0f4d26563d889948d931eac40486a921c60d44585426b84d61abc32e8025068e1b246898a2f0cb628a46348c5f1dda2f52514c347004a09ac3648a2f0cba1abc82685dd133628a2517c6af145e2c342f2831b039e0e7c57283510cb2479a689c6c91a253bb62ee899b1f712f563d588090d520d443fb87950d5e498c5ea813b00ea451c15f831b07393a7e17a87c68d9309ac01286570d5e0d1c6cc91e706a21b22719c13b031d23662d888d89c370bd456c4d13804a09ac357834702ae13d470084930c86194419d83510636073c33e818f097203fc35488090f06129c2478bca95b3482c7df48d58bfe16c435291e51e711b2618d922284d709ac01286c911aa0f646898e1b15b229a432d90df16192b661ec8e1715b1386e57d8e178cb629a2689cbaf16f2437c5ce4b0b85e60cea306c4230c19235601286c907b22c2c46a4cc386a2479a5ead26323261aa25c0c8091e8523561ec8b8111a91b260128d990d912e0632b8a608fbb107c16e86570d0e1c9c14080790fc21ecc4d783c108b91b26364826b0fba04ec5c0802517aa317c8268af097ab498c3ce880f0ffa1a9432d85ff16192e060128c69209a2bea364c7dd027609ac3648b0b8cae29a244cc0790782107c22e46c98cae1b243fb879524c646cc5c046c98d923efc5d047dd804a366401287dd1132196c5348a61175d226658685ff0d4a20245ea87aa8fbb00943ee826b1a260d1c27d8b0b06a20cec19e82f3049e0d6c32b8899148629146618a4c9bc7083c6eac92322aa3402689c34716160d4419d82f306b6195c55a8abd1566330e2958fbf0932482a585c65723cd22661078dd48f4f17fc6f184eb8a56175a226c20d171d09ae1358157068e330c3288e17068e055c6618651233e13d4815833b06a2449c127802309260094275841f0f4e10c4490818f01fe11342ef8d131616226426384bb17ad344e27a815709d6107c6944b0b9616196c6d8889991323102226c44d1a2509ae0ab83471c021944893826b1c2f105c181426b89ea055c13584ea9c0313d40ab83471b9213b420b92249b33177c8e64d258cb6479a3eec5e1239909fe10787dd04fe1c9c3db4ced821e02440c94c2589ea055c1a3924b060607247198c249987055c1a38d551b9210c420b8508984b13ac5fac45503212f5632c8ae4971f34044158f3896ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28be32d8dd889cf0d5c1bc443989ea12740aa843921a213b221cc4f509ce13a421c8155223522ee1ad88ba935f00dc03245f18be20a02421c8431c723cdc7ea49858412092a4c1c4cd165923561048cae916b06d409b4843916a210a463c2cf04590b8615d82e091770d7c59448b5848208d472448b19d022266830823b204d219e04a88269097196c6c44843a0263cdc73347fd860a333a3eec35f16351e1e39c880a8d9313e477c463581e203cc32941cd839a3b6228ec51d202608fc733452389f6148a273c4f509cd183677086688a9b089c89a454385be3e0228ec23d048e392228cc6551b2110be1af8aa0882f36148614365891e12345dd436385be1f52135c3631a39045e08b84b904d6009427c86b103ae1492181c4611a9e10bc886426b84d6366432b8dba84d7366408b860d09720c0c28c852b068e09ac2a682f506c909ae32b8af7160209ac17987fc8607009427c834702ae105c18186510bf201dc87480b90a85105e0128347082e072c28e460d804a0e5e0e88396895312a418345f982ae13b22ead05f0c3e426a28ccbb506b614622e5c0ad01560dba29cca9d041e2c4a28cca9f162a33f45da44ff8a56175222ac47916150b76161836e822f045c6cc8f7284c70d6c1bb41f18bfe18a20e9c3cd118d045e08b81d31e7218f41798657004a13e41a3868503e217e435186b108aa22ec27f82dd092e42441e68263184113fe56e8b15146618345804455804a1ac432884f9068e055c6e484ed09fe13f428c807708720644874801d015a026a16ecba3151a46a467e41f19e7218f41798651004a13e41a3868508aa075c35886a30b961b243c381f1153e318c10784950a720f2c5f941f1804a075c32b84f9068e14ac16e81f10d7a18d43c0879d0f6b129c07f818f027613623c3c34702ae2fd427646c9804a262c27c895f1896150c61b81f10f0d150e32885428b97195c5758b1515ee14ac24a86bd0f5a349c56844559e720bcc22a854d0b960d942958a9f14be2ed21b2c65706ca07c487145cb8ca2009427c834702ae372427684ff00ee43a405c8a2e8a9b29dc6f18b8c88ab195c55f8aeb162a2bdc29585ff092a15321b2cc53092a22c2135c65716022c540f882638a56438a0e9c5cb004a19145408263004a0d1c27c86851df217741b2826b08aa074c5d0835b21b9150e0ab8cec86cb2e2c53a8de315d1074e24b81d284d72bd424a81d284c700943228a81004a0d1c27c86851df21774179826b06ca1b2429586570a86468453c8263092a1ed2364c4970a56219a2a1c52b0cae2bb456384952316349a135c52b004a0d1c27c86851df21774179865708aa2e0c364854304d629043dace9f0bfe202c7a145438cae14ac5c186c90f6a16bc2a147b5841e2e3a364cadf156217fc24c854da4163d0a2a1c52b178a12644d74455804a0d961a384f90d0a3be4328815709da115490a4263948a261451e41d38cae40d41e58842822f045c1ec85cb068e098c1b281d303e2195c2a1854d0d91150e3fe8c0686cb098c6d68c63092a1b22131c657068e30b413187fd186d098e6d68c4a822f045c13183651e72195c1a3854318c61ff4638454384c63ce42a181f10fba30b43da8bdc8fbb3ce432b83470ff91e1e29586571c362baa2a1c36505bb2354546427d95b21a92131cf390cae0d1c16e8c63176a1ff463890e7153e3ce401284f9068e055c19d919f224e0d44131824f14c6072c0c880791bb609f216ecf39004a13e41a387870fba0b740f885ff14e22a0c2a18b9885bb3ce401284f9068e2e8c54682dd0bfe2c0410788990d4e0d4419c824f225a13aa2a1cc2f206a150c42547dd804a0d1c0ab833b224e0d4412782c914c613fc4c1841f1bca35aa3c3c02509f229dc5c6820b19cd045e08b80250adf075c1cbc6ad09f2133c29241178ade366408b83470cae0e5c32b87870ffa2f6a1cbc7fd1855045e6cc856f14aa125c1a387b5072e19842ff8a7114a6195c08b8a6917290e5e52a84970f6a14ac269865d004a13e41a38397027617fc45a893116ce294c3ee884b0a8642423dac3cb0b5e1ed252ac34714aa19842ff8a7114d6045c6144a7192621a9409d88091f1a449a52ac4d30cba0d1c1cb813b0bfe24c4535884b0b5e2f12498c499234e1a922b7cd9914e20d94545866112622f846288c3518da0f2c2d783eb0a52180488287bb0add24c654a88d514f22a2452a84950b3e24c254ac8d514d92a2e0128a818d5a133c8bb4365868e055c19d836306ca298a538c025068e13e43428ef9184a366432b8a7115022a2c1ad91ae95030094342834709f23be46128a710cae1eac4048a8494e32e8446a8a4494c70d1c925802502ae467c8a08023018610c427e8982935f195c54a48c787962f0a458c657191a46c2454c1d10a491b2662590af1841074e62981d3181d173e7f087308b970d1c01284f90d0a17e477c45398cae1f843d99035135e312a135c497227507c624b9120822f167c2fe884a804b14e40f88025022e09ac63b8a63187114e60f88025022e31d454785e504d631dc7c38b02822f07c41358025022e320c29c84c318bd14e6012826b03e2045c6418a97161a082448f4117804a36640f880250b96194470081170a721b2417988b11152125432a90cb1ada1f9c3f287db219e173a458cf8715c91b2654385e50d91) (ReplayFast.packedGroup 6 0x33768828d42999317d42ad4c2388fe308a56cc1b115b132d665a8f071c8532d665a823b046e3faa65acfd904824062646c69d0d3e064262dc0310052008c00d834718b51d761d584290eba0f4a63bca33076202725aec4c91b7d2ca623f921e8ac317cc2b04b2586be2c92587c22718ed1f8e7bb87e2961716dc2d885a7190120de41b80c2952b00e40324a59806a01fa4bcc34b032109968ee826492e711dc2718d8292df134c0ad49658af2194a4afc15f0dc125661d6846f07e1255601a806492a717ac2f38a58925b0bec19247fd806200bc3fe403f82ce00fc04049278d5a1492482c227143123ce29985bd0ab50b1e0fb82c7237923366eb82df1efd22861628d4921e5226e1d890d091330b3c118426b868613a42768477076209ac8f8483f8cb636aa10ec051043920ce3488e409033125425f8c8c886f11dc21b47d986a21f443ec4813909a0d4458547a38f7e20323c6c34907391dc632a91368dd717fc54a83a105a63b722b5c8091b8112de25f8b0f2195109e28e8898867701748f880f5006508961a3833b0c7a0cf403a899b0bee451a0b0c185044902161d6846f00b601bc0cf86cf24ea05848f091eb084e497c0a1808489471c7c3b84493806e039c0b280cf02922ca4032445787f600c411743ef88d612c476b43e788de0eb41f7438b81ce06640a4438181ea2c9a102c0370dd502ee1c583810d4502e61d483ff09460f4205bcd4f0e99021e1068cc880a702e44cb80bb016e14240438927040a12e486587e5219e1aa41f382bd10261e343f3878300be014c44d84951f1232d425b84b50336035c23591d7240620cc67440b98172021c49382050972265c86587e5219e195405d80b70a12018402e82f50d52248c1f385fb08ae124c189856d1f21124e030805f00ba40ec7bd856b09661af222bc4b91a3a018402f89550b3614cc293895912a6177c5ae4205924e021c25c88a1040a03fc4c64205810e249c10284b911e6432c70587e4840b02e40438927114220644cb84b9017602dc2848053004200541b98205128e259486583e71c061f9c3f787830f520fa41e08cdc840b12e44a387a30926432c73687e708ae1cfc41f820509ea073c66f449380c2017c249864d0b2e25bc32a8dab0a5a25ca3d1c59d0cce1f9c39f87830f46124c2538457107e13d40e7834b031e04ec0ab922911991e8e2ce86670fce1cfc32a8d87040a13a42798904840b04ec9148e6d08ae35ca043c0bb016e1424102808721961f948678d590d51021e0438205932e1e8c49684bb040a257a496c20512f11e8e49680bb016e14244cb805f00ba40fc7ca8131037614443d190cf19cd35360ab8651067524b605d80b70a12017c0108015004604440b1892d1c3208144ce903f008608ec11b9077200a0854137829110023caa496c0ff1142251c4cb82051a9a39b44bc49058bd224b205cc2050172021c05c899d12f1198e7bb84e6817335b43318905017602dc2848d89017202dc02f90089b1302ec05b85091ada198c48280b906de0d6c7c0823b1d19241610289049ae720fc6e488cc9adb265c86587ef0f5236243f387830cc635b444d866500ba35cc4d54d6d932e198c86587ef0f52263407f866500ba35b26c4c9970cc6432c3f787a90cca017445082f51da635ce07f8d6d8a2206ec7bc4d6b82ae0d1c19d4663924e021c3314d5980be017481f83131f29353e39f8cfc8cc736344cb89271a5e198c693c0431221198e33286630ac60dcc8658d1d892a1f9c3f287ef0f06433c3c687a90f2626ac7c486a90d4a12d428881030752067423980d7037e46dc1f840eb81d603942534cfd85ee0c92419ce03062620cc8654ced819e06fc902806499d3003c72a4927840a25e44af899d017602dc28484d100be017481f8f9519ce203c3c9892699cf0c4c3544cdd857a144423680d7033a1d943b587130d9606fc0b18103022237f40078f66996f04ec91440a9a22a02a265ac4c919d1325e7a1878722693236908866698ef0bec1a98314961f440c3f34b0b85a60e724cbc99720291b0e29485e71012202c40687af0f7a1b0c7164997928a265a4cec08712be12ec4ce4523812a148a27fc5e109fd17e627a85f889d71784275487b8d6221ea52ac5f71bb924ae2f0892a8107032c04148778bea2c2a3fac65b161d19ae3428a5488bf198443b445d88be1a7422e400f882600ec0324003996e102437b87f5001e000c3354c6d8e9a1d2a617c103247530b602783dc984b451491d4c23858a471a603c1bd0a212fd62ef85e918412eee15382a505c609b25d0c0891c092e3e038807708c52e0e039807709d92cfe8ba845a965b190c32280fc965346ac3664b0d8696075c6a541a99b5e06a40d78190961714dc108855a95ef406c11b8e7495d702fc215809c84f7094413d495192a2175a56fd2190ef12afe17b8abe95bb1a540ca4823a08e208c7ee4a6b80ee29aa56cc1b706752afe1ab832495431de490c809c95331a8c92e8190952b0d4464b4a8ba0b23c5413b8fec950701442ac4041808232d2180c64f03e60c0253cc1af22c929de0168d5894e31db40c8819500e62954077921d009e0274535c3b10065260e4c18b3109962cfa4c1c4c9130510f621e85350762157a08dc0e50235298e164826c84b3174c12c4a55806200b43419165231e02fc519c73b0139)) (q (ReplayFast.packedGroup 6 0xeac2144b2385823b044dbc2cf11c526c61898ec485c311c417049ad9ba215fc1228ece845b26b46e882371d7a02b44db8ec9136208b24dbc0df1d7237440cd806d00aa03142048a951d9a1b2c901876b04520adc7628cf11da126c601880af07f526b6234846b13473b2c8ba8ec88f9b0e0c3e6496385060ba2480c19d055e1daa114c06d056a475a0f5c22903f207dc0f7829d068a0ce469181f7005a3ae41378ebf063e077c23580d703d63b4415b890083d707dc0f7829d1d7607ac76782451ba124261c18ec29203016c036925f23c249d40cd88e7823a3ad2471c61f1da10ef623b83bc91bb3afc8858eb6918708ec6e848bf89c644aa458c8b11d8522ce1208eba9163048c75c819922fe3ada2bdcf4f19f915d62bd857491130ff42048e9691030d6c1af8b2290e30d6c592485786b60d7c51a483d86be2c8240ec44708863b2a3f5c1810f1d1f8e06387ea8f1f011c08846db809e044234dc4bf17ad18560258d1c847308e47fb9027046e3a0211cc615047e08e471c46159faa09147244613899e19e2180c51d116108f61808216805737c40158dff04763d4a015c02b047a37ba09eccb50c2a04f43098cb50c2a04f471b4615996a090c12282391c8d184e11e8e348b9b133c280421d87be00c410e4551803600c41ef44ef82063e3c8a8442786ae43ba1b8c347244200921a0c495097e129a173c10322a1005e2db801684ab1f8c49142538bea412a05ac07100ea1a4434a82a4805708fc1238f48802f005c05a802b223d04fe32b8962819717dc87640b1a37a164a042c02b07f501ee322864f0b21007e2f591ae802f01ec065801f016202d405380b3106e021400b802906de094c6f182e7027d094e04280b30162091c00f80b5014e20dc2ce82531bb613bc2d38de51f022402129c23f003e02c405a80a7016620dc04280b301620dbc03a8073201e40bc4618fae810b167404286e310be1542042c01f016202d405380b30b3a20dc00b8075005201cc6ee832f0c8a21441c18085027f085409ec23f048e09147e9408580e2005c03a8029053a021410d40cb816a02cc058801f014e01d4039859d019604f44c5813f11ce009419f88370d3621c209fc9b700f609142ef886f117d04f62ce807b003e02c405a80a7016604fa065c07b047e091406588e7027a02d405980b1003e029c2ce813f906e0c741778426827b22fc6ee835105ea3302065c9b700f608fc0598029237a0c7c42b807b00aa02cc058807100ce01cc065813f068211bc1d6837104a60954371836712120d4c77f8fa9018e00d409e437180e201d40398fa51df6059c0b48fc3024e3d1a1a0c07700e201cc78186db1f5904fe03880731e023eac0b381691f8e049c7a6413d827a04fc3d040cb80aa01dc038806700ea01cc8108efd1f4e407c80580c7006a04f409f846f075a094c12a87a080f71674440807b241201ec03a80730b3a032c2a88de3067e0e0c309864510a226c2065d23900f5021603880750bea20f203dc08500f602cc058807500e616741b7832f0c2619143fd89b0810b01ec05980290b3a46f405980b100ea01cc34d832e80f70dc403b807100ce01d4039859d0b9a185440e89b712120d043c78f9711ce23741a98e1f1cbe37847448e691c1e094c1288255019611bc1d6819f01d202143b287a108461bfc03d81488f1f02cc03a8073067a1e3c34f88b286830dc44db8909016601d401480730b3a26c411688e31346239c1a0833d1bc622fc327869f1112156c2f282031f75268e46e83530ad2392a30ac3710b9a167430a89a30c2624024d1c0b3005214cc33090a291c732cc2b48ca28c2b0dc447189a30c2702cc05a8615005208b43098dc2934702cc05a8615135a17fc1ad8e9091c702d405986111c55237603a80731cc6376471046138ad2184a459c1b91e65173603880751bba17342fa834905452206053801f016202d405988370c22165241ec34505451a6e322869a8f1f165403a807306821e3c8a544ef80ee01cc32184ef09e213b21b8c83d1b8202cc058859d11c6184c2b489a3136226b42f0837111021fec1b748819166378c8d0888086e302cc058837111b938061af91e68c2702cc05a86131c01230e190835b118538060598029045a01dc72880751c0a39642b289ac91c719140598029045a02c403a8073065e0d0446e89ad11c615a41af8e4a91bb3e5c0598029045a02d403a86151c02380c702856906be2372702ce450ba63962701ce5f0ba63a42700c0b3005208b403b8e891c2a0c4c7284de5816a02cc7ed49a982ce070241ec9a90b3a198405a80b3107a3f6a6eec07500e637726f1c07500e60d1419e4ddd86860cf24d4c5b11351376e05a80b10a1537661908e869b9f0bbc14e4dc1816600a48de8e4f002e37026e1cea70ace393a6e0c239043638fa6dfc5f31b8536ee8ba8460860b00c401783049b5f17cc2ac4dad8bc61eaa226c5e10899227e23284610782107c44f4b4f8d0a1a0c5a74dab891e2b126c8c4e3220d36266a985929b0747dc6804d739606082c5164cff80a233fc1ef4d6d841a08245474d598c620c1a6a7c65f0cba171a48bc5ef122d350e069800e9a3b197c6694ce9822604d205cc0450171339e8138f8b0626420a4c2cd851309337e3bf872889c30d4c8648377049e3ec21dec3bd09c2051248bc20f122d) (ReplayFast.packedGroup 6 0x37440f58ecb08e2017c75e82b303da095c4588eb480bf056408a805f058220da238c1eb1d963b2423892471d7911c60428dd11a721d8c8f081e70566095c1f98ec31da2370c12c82c3251107ae0ac8027022a01dc6a98ebd03d60bbc1c9c2c31d8a0c4c4734293822a3d6421d41eb82b2045403b8d531d7a3b240f58ed1058a030c02e8eb503db3b0c1c189b083d711ac6e884090f2e021402a82bb046e3aec761839307063ae4762819d03be3afc6ec822923a633c20accec901820564177808503d63af40f68de4845b242476241ed9ba20aec76183831b86095c11641eb83da1a8434e81e3858e498415241599d92030417584670182374402a8027022a09bc238869f05de0a241498ebf1d7601b40f182371d7a3b0c87a83831d72065476280cf033a0ad4372881719621c7c0f58c9902b111c606082ef198e33141c68ec286df0dbc7624085810a35142c78ecf010a0fcc76886cf1d7a15b4764856322ea3b2c6e88ebf08e245b476344718ba611c401d8413103a1d7429e85c0810b1b3c75e8563010a34ac1758ed1018215b476485051d8e3744209853a810b158c08a82e30dfe3b240308ecd08f6021406146ff8d9e3af42b1856d03c23b42367c563102d0a8616282a08b1f374411f824519463af21b7c3891d710c467608ebb03bf0afc0ef42e585d609bc12c422d99663b2a0acc1591d6d08ae23583fd19c9088e40b847b1d820fec01888c711c505361d78310823317dc175407b837222ca013c02f06de3b2403d8eb7004e119c23786cf1d99009e3cb811906de3b240138eb5029a26b475c414d844608b476080271d6a08ac0a68ebc845b08ac2c4422384563af4013822d1d6904663cb80271d6a04641158ebd0dfe3b1411182c31a45088e2c780271d6a08ac75e8ec30dfe3b1403d8eb700ae0b9408a927523c2088c4618ec10706442c1b38ebf063e497c13782e88dff009c75a822b065d163e766807b1d6e00bc0378ecb08ee163a367cecb0b1f138c0a2422b964608aa2bac4771b2105361898ec51d860e0c927407b80f615d4760407b829a3b4403d8ebd004e3ad47618ecd06261f34762457580f616220a6c07b1d7a009c75a814d045b374418986ff1d8905363cb807b1d7a348c0138eb500f63af476183131d8a0dbc7648473033e0b9403580570d9e1da493a91ab0ada038c017811507060d9c18f814d09a6374417780af028a34e4765407b80f600b4117407b805a4704762807b1d9e15fc1b78ec91da211cc0138eb5033e01ac02b82e501c600b408a85751d8208b48de82c724ea030475f91ab06420534269850b1d9901ee013836f0276167403d82cf045501ee596807b0b22193407e436f804e3ad42c78ebd1d860c4c7628dd1022a1bfc4618ec107060dba37fc2c31f05163e2c7802d0b1a16146588d1c8b1f00bc6f04575858208aa013c575004e3b441628ec1059e16264618ebc804f009c2ba80f51d6e01ac07c80f705ca331c66285891d820b0475e86ff0b1e374411f8ecf12ca15dc76449659d7a0164239879724e9163e37f85750b123b041608ebd00b203d475b802700d60b942c792751d8637440678dc08dff03d475b85750b123b041618ec5057e3afc19082c11d7a079c01380c105ca038c01791e1235609740a685d309a60514765458991863af46e8802d01ee03e46638cc5048e3b3c117858312c9009e2ba80c101ea3adc01080270332068475c8ec5195a0b347c28dd08aeb009c01081150b12030c2ba8ec504563af46e8823b1d863b041c185ca8b1302bc2ba8ec504563af44618ec112120bba2bac5891bc616241158ebd01f203dc6638cc50dfe15d4767871d847e374237fc60f0b131e5c2c4458f88e611c44d145899da203d475b81a106a208ac75e805901ee00b42c48ebf03ce0c842c78c9904de374411b8a771d75163e03582e501c61c748f086ff24ea0534239847109a63b248958eca8b1309b47778266865716242c7865285cb0aa401691bd005e006401080271d7a0ae415682b31d8a3b0475f8dd105ca46b419a832b0a0e08dc75d42e59d7a0ab47608115004e0aa46f782b91d8a008406182b31d7e00b465382e506cd37be75e82bb1bcb3b446f1c47f1d9937861fd8ddb88f63b32667c797198e33140078ec7199e0194204841d1d923b3c2c283f69bb3016475f806d0d961dac7618dc39d8a068c75a819d1b83048c75c4d2391863b0215bc0cf00c9096615b82589a3b3b04767861d1da1345e3a484908f2f034c6e84115822a1e5a678c065000e0fc2660c3fd1a2d045608a8ebd1d9a06dc4d849ad800637423cbceb5036a3b32197c3131d790a0e8ee826c845b03446e841159ba202ac05e91bd03de3aec1208ec105de374476182411d820e4c1c181151d71065e8de8ebc822b04547678dd1019e3b140cb80bd00aa06e416382311d763afc2c2857f1d923b4423982292406102454a4115822a37420efc28305d50456943824503de3aea011c1f71d7e01b40f78ebb1d6a08b41668ecd036e077c2b18023065e0454765432f83ee07e416681b70f2e138c19740239d763ad476681df0052008c06184771d96374408ac3ad00b600e469c82570ec6045435b422d83ee3afc0f78ebb0052008c15b8ed1045a3434766422d856e3b441558ec1135a08b265ac1b3023932ce23b8ecc9947498475d4b2588d2))) (q (q (ReplayFast.packedGroup 6 0x36141264bbb836211dc8b3802f0e752e86322864f0b251b962f386e4895308342d884a896ff17a43fb40b7827602da372c5b10dc92d367cf897c961f0d4c6988b0e965b0b7c88440b7816e0de2594c1bb04a90dae350869506d52c962ef815c8223179c8ab402184063cca00ac015004204420b6c143020605b2591c05119f11afe1af86be8223044409a4b15a2621b6a07ec0fd078524b61a9892c89cf06f42734b11a0b2187c8424a6985ee08345344b078bbe2fe20b6cc2502d927764ee815c85732d046db89da853b09b414e42b585720ad48054aff82ca139a185cf9f061518f6322863d0c9619441414af581ee32d2574c35f0d5126a60cc89a88f2712f43c944938332124a13dc5e504f500fe064803e887300b421c4add86962e8252cc68514b1045e29e811695b711bc6ef463b88862c92227c63b089d231e35788c6810b13dc0424ad988d63302567c28b22b525560638954957b11e4304438b82ca0e2a0d6c1ad22f92aae31f864703c2165c23e86832256487c04e48a78cb2229a538c349177529a62f08b7e8873006421c4a598d1e29c2435c65b1d3d09fe2f7827e85c317bc435405980b20b82518cc9d08c1036e06d8d5093a3195432d8b0087db036c1f649b7809a45724d4c0c9135126c61398a5885970b2c6bc48899362101444449b19bda103c20d8e92889f19043278647089d26b6166823093470f342648cdc92cb12546d14963804a252e2fb899a82bb057456749138a5214c472d48e78caa1eaa46ec6611c563c5c5a68f329187063414045538c3e0dea0aec15d091e2c1a181c1bd04a90576181815d162a2a042a18abc860723740ae8b150cc22bd45888f9b0c02202c3de8acf07d641c20aec5b70caa19a472e87e711ce2aac1ab8abd02ba44dc27c88c30bba17ac2f4855314622b6c34180950605057632a815d0aa61eaa473ce5d11ce0d6c55e47b5892e1ed2484c0ff1c65239e32a86850aa644da461c8c30d5a2c545678ae9099639ec3f8875511861ac455e88e385be098a2a9c5e90aa613dc56d48dd8b722b3a466c5b70725231e33091769187230c27b88c715b5230e46181db157a146c25c84cf159e2c5451785b51b0e17742f5861719b628c48b8865f1b3e0d5c55548c79186076c55e85e915d2196453448c38a4213dc567848b15b522ce2fb8d9e916317ac3ef48678cbe40b22a9c5dd0bd6336c2a98a3082bb2744342868302ba2aac0a18afe82db040c0b64837959a1bfc556482ba0a23c74139906288c717fc3008c84886713cc2f9843307ae118a40ec52d0c0e15c21f9c2db07e5206632b865917951f36036920e8f2f013c1ef4763860a0ee23aec6011bae1e8c2b8471f8b4e257238ec6591b611bfe1ad88cc8dcb08342a346c39f36180436145478cb61f8434387b30e6635642a346e38986432a367c5ff12251aae1ab86a88c6f45cc355400388d6000a2d0c19b038112a617b84a88aff15fc44c43258e7e490c7eb83248b1f01e413988228b1b0ee488f4589805a00c49098dbf07bd160e56083cd158515d67df91e51255117623284f3028a11722b6c6b1129515262ff84ea8a0b0644023818e894b09441164471808e0262227c3b907ed10ee6d58aee810b18dc31f808485cb0834172830c87e716c42f58601089e16821c9c5e90ee10dbe32d90ee865f16cc40c4311869a063a172c82b0a910ace03b847723890ab6348869f07390a4e350839e851b1ac41a58ef284bb2ca46ce425784f21bec183422d8bbe48ba114c5f50abd088e1068aa683470d1c0d141f986b60a320f5c4bf03d507b60868d8e83d712541e684a4834737242fc8ad92449065e2fb802482b317dc433411585a24722051c45123b101ee1a583a080bf1a4c56e4027809629aa011c00f01ba0a1c8dd400f801e37440118ebd055a0ae415982371d823b1475f8ebb1d860e0c4b14023801e028c0118ec5055e04547604023801e028c011400f801e11ac764805f015e11b47688469004e3b2c75e83b70e3a33ec767402788d63b242368ecd1da21634111400f80f6003c75e8023804e3ad402f80c5015a37448de823122f23aec12082451d823b3c06f85851d723b240118002801f01ec0138eb500be03140578dd100aa08ec7608ec301be0e0c75c819b03461dac8eb86cb23a6003c0cb8ec7000e089c3f98158834701b403588dc832f017c06280af1ba2003c0328ec70812056667a8ec880f7009c75a8ec5065e01ec7608ec5022b37449308ebb0072017c40b80271d6a068c0628055048a32c41638ecf03f23afc2c182292406333a03dcdd1048208ec03d8ebb03de3af203dc05f015a374411d819680c3145c2ba4027804e045408e405f80be162402f89b700be01ec6e8405f9d82163c767805f00c23af42c2881680c33b0402f8061022a07b40ac846d08d23b4476582c500ee030a0acc1ed1d863b0402f8061022a056476882c507e6030c37183831bb9056676081ed00be0184013811502b23b2c03b83930185056676081591d7e0acc3cb8dd100aa08b403686e50e3e079c0f585d3058609741af8ec4845b3b0c7608d211b8507b67608ddb00bd07ae03686e50e3e0b920accdd1046e0c42042c5f71271017e0ac8ec9010a04540f58ecb00be3afc03a843b1aa63af4149805d1d6a37440f68257057208b20f6c19b03460dba02fcec9010a) (ReplayFast.packedGroup 6 0xd042db86690fce1cac006894502ba0f142708a1d1b6e310a270c5b70cd21f9c3958917138636dc53a43c5878a16dc33487e70e561fa470f8655022e0f643ef43cf9526270c7db8a74878b16dc33487e70e561f9439a8e0a868325145d78945001a29342db891702b90bfe03a8071247d00364a2815d001a16dc33487e50e6a1f9c395835b0d8104c631784aa801b00344a289ed02ba0bd42db9241192500364a285b7026219a43f387f10e561d540068cad02b907ae2f38c74801b2514466800d026216dc33487e70e56361c326873f027624b459e8157181a490c3c184f903a20d346028bf9097e1ed2006c9450262259400681eb05fe30520f5c5e903d50bfe2fa85b70cd21f9c3958d870fe21d543f787a90f061cfc1a684c902ba360c10184e1107e0bfc5a58def18a10bfe24a82ff1f1107ae4b28945126a316425f8518801b25942db86690fce1e0c0b189450caa07ac49f8c19180a36fc49e84951f120f3c1e285190a8214fc1a0800d0fb514667c3815c83d725942db86690fce1e0c4a281eb0a52317c305851883d731640f58c7492cb25145058c3c826325142db8b9712ca2ea40e88b5d0262363a5aec945172e16dc5be8b8b097e199c3f387831cae2dc24b2c9450b6e130c333848d16fa17dc04a8965171520fe264849716ba0bfe41f83c10a4e157a006c2ff05fa0032719c3530e953766533877086831e0c32a849506821f6c17f81068d37376434d4e2d8bbe1eaa098c13102b938862ef87709c1716dc3608d771c15387e6bb8a969c37083468046c19a021b0411a86ec9c33244c02187b69c2b0a9478982a69c1f08ec82c4daf936629ac0ac4dad841a082c5124cc1891e30425c1c6012135075605e81d49363196c6d64589818e26c2014c0290b11000e06780028b53177c2d4499d8a6a2672029c4f500a510e6017843894b31a3452c45358a6a36ba198c06b19810b2619882c884d72e0c13546138d5a184a46ec5bd11b91b0e2d886c2920317cc232458f85a6163a2c4c01b0b11035606a89008677476c19d45a98b521dc2705c353147538162f9855a9c07024c02784649bff13c427b8c0c902717fc3e88809102618a26f8c1d709f22c3407789789bdf332c7b24ded8f0e21326f4c6910d2a0a7a6f2c1b700c50bc614882f09bbf04dc6ef8cb48a7f12fc24a853e9bc7076c09c4de195e20d045724ddf827203b409b4ba18ca219140fd8ba09bbb0bd41734d918cca36426edc5df0bd629726ecc4c50996309a1e1c3c30b2504ae094812b073d375e1a688669b5f0f5c6d74b078bd22c1a6e8c049009a06526e4c5331e2e0ebc7554a658bd617a45324dc389f21ac489e4dc18bea24e260ec5df0bd23072290c37f0a412b7e56f809c9b7f132492441dd815e02fc0ee4db18bc6108c7e54dab82061c726d3c4f10d4531ce62e8c731356310254dc0ab15352b7e2e88ade9947440c404474f853e328c1514621995e1d3c92b456b8caa15ac31087aa86171254081830b094d20be4178bb69b1b0b4c6c64da385ea37a26c8c4851a721dc26c6c35100f5361e07f88d102b91a6e34d8bca9b0b13dc2924d73869a35b604a84fb0321356e0b2922880f71ac40eb807a9a9b179c3b84d4586b60d7c58b4d418cae3e62275c7ad0f7213aa69cc5e711d134c605690f89a5f17a42f38bbc9a5735041cf4d278c3e3a0a686d16512f132b668088d1040603fc6c78fe712251ede1a687b6968b2d1414f449b860a163200ac015093503f600a80fc936f00544db42b3802a0aca2c4c0150b110f0e00a83c2804f00540134115802a0452611c0151b4d09ae00a826a97d7005461141cd802a0732535c01514d5267600a8dbe924300544904997802a471a48ec0151959244600a8d5a921b005468640c3802a030a019c0150065075600a80bf03a9242e1bb824f05a62212474c5df17d521962fb8f208e4f1c9c79d47b78bee025415247278e4e1eda417c48d17911db62f3884a8bf30d1c6a685f88dc719442fc41d397a2074c5f64053868e4332021c0df1a89005647480430636010c00a8052865f0ea41e8413185ea03fc649405d892a1c72021cf1900ba24340218d2f1222432c3f387830e56010c47481db0d621db46c68fb51aee20bc432834b09f2219c48e81eb065e3b94485405d91d201744cb8d27133a134402186e31a5e1f9c24a8783094e03fc09881cf1fa1348e0819048838f089c2d381788387071c05081c2802b133c00a45a38b46177c2fe8edc92270d3469148e9922623a2691c0950bee0a9a4d1c34d0bea1b22474cf8111d1251e050806492270b7c47445298bda268a054c5ed0a5202a200ac05d026e074400a490d921a132c2628946921b244425f890c8d67198433e452f8a5e244a31ec04f0d650996329833704c90b26164863c9657123c2468b2a9a433f8c33b8fe89a3b19e4320855c99f714dc0f7855a99f324ac89c84fe99cb28747da8c4299bb35b46b947278e4e09ea242c5b10909333e10f809c84e309c477a4cc787be0f742f98f32998b42dc1fe90bc998301a40378ee699670d1419c449d8ba618ea239c05b08e6475224dc49d093519360e884f90621126e24d803281fb193407e425d84ba0272653c6250db6157a651c0490435326632d81031c7930961a18338835b062c76d81ac855701b415591d691531a7434888a8849b)) (q (ReplayFast.packedGroup 6 0xb7c562865b22a5135e2ef85b709ad09ee104827b0df623522e5c5cb1a3d003e204800e9bd70b7c16d8a4884c71d54399874704c5376610982110065003e00780649b9f016c037846f23ad36b66d68ab9041229226dfc5bd199126562f389948c430b7c310449b8936447a6c3c65f1b0d337e38f8cdf11a136e62be91be9b4f11a42218806848b0d6c5bc424384863ff483482411d1d090e1218e69048a3f92121c243048e38ea6a4c0c11a9104e63428369013a107c2e48139193d1ed600c87b49b0f17cc86c4d4d99ea423a1b6c4f506d91a4e34991f89a5b14040f0853b213d343e2df8b0b0ee514de2de867a80870a9402182a683db14d40f688770066084c4ce43958bea14dc108855e862f0c5c30b8394977b1a0c2798864907f20fc2468bbc87bf040c6dc83de99d317ac2d3860119d134368b583f699d717ac674d2011121338e32c865b158533663c9880e998b177c2f58a4c998313ec2f98a98996f196432d8ae4994f288c0818c4a994731240818a20991308341058a2685e317fc17843cf841a0f3a63bd0350c5e350262fcf1b1a5a479a62cc6910d3e0e92569c3cb15a502a632b80a8911b125425e888c878b179c1e24bd58696073c5ea4c5199461a92623c60119790a4e3498292988b17fc0ae4c1b84c2316a60bc72b0e7e2cf2048c4fb012237aa60ad0591fda090473a418389f60d2c0c18979021a29e2606cf2722c930168ca839e97fb447c23d887a97f7389c7ab4bd5821e2f525e1c0311c0d2cf691d890919f907560d881d4960f34040ae43df828646ca049c09307bd16b62d68d4c86170bd418549c393862fe453a4add8cae338a4fecda30c1524d60818c26919b08d489a431985ea234418c80ff19d1148635885208dd7177c3754265a45a0992254c5e709511fb61068d828c1716dc00a860b0ee11cd616d82808ddb34b4288463d935a04f2182c305130d175e1a5893486f30d341bc44818bd617a451f444f8bbe135a21ec44f22da157a1c1c09d0706321a1f4c635194d0c4632f855b0c8e1a8a176c43d013909ae0eb84f91be2343205ac5df0169005600a89fd001a2fec2fa865f178610f479687e50e6a09ac6e182ed0cca1202176cbfb05da08a429985270b6e199c3f687bf0fce1f0c2fa89fd069a0c4458385d7127a093c7d88edc862316dc33387e70caa2f0c17a8bfb05da08a429387db0a66005424b88cd181a16a460542ed85da2c1c79742ed878200542db86670fce1e0c7c483e9119a2ff2135c09d06a21bb46439207236a1de200acbfb13fa2f0c2db866509ea19a43f3872b0e7e30140068015039e09ac4c1923b01fe32dc188426b978616dc4fe8bfb09ea00343328015039e19a43f3873f05da03fc188813b24523cbc1be80b58bd22cf200ac4f50bea2b741a68379016a055c78292130c7a00541354c0593fa13d434185f50cbe24e40064bfb94ce3cba5fcc1031a1e199a4fec5b713fa2c1c3b849fd8b6e19a43f3872b178636dc79785df0bd227f25f4c6550fbd2f0e4a2815c91b73d8c0ae48c391861cba09cc92d1a8a0fac4384135827204d40d3811c8baf24f458385d711b6311a3f0c6b10fc12d7626583e895ef2bdc7f64b4b847e405a272c4e502b113ae03a8071014e02cc6e742f189d63cea024c04905e121a617d8868963308d418a40fd8c9e03f24d0d10f134102a61e680a8946b0b7c16d8a34878b16bc1e24a8f8bce2a3a4a7c5eb129d2bfe2ef8cea932b26543ef40978036025a41fc48b1981074e41f81d2957f195c66c477f8efe1fda547c5eb151d2a4e2f68686907b0d6c41e48ff91fe25f250ec5ff18410dae1b583f8941722d4338496586be0d6c58c493d8bfe389249ac6831e7924b61af835b1639245e48b8419081e10148594917998a104420390b0907f20fc48b8c448fbb0d6c3ee4917878e0f2c60d483f87920f2c5fd46b3982e1aca3f0c6831b4d0db61b684e88c9b1a34341868b013a31dc32645f18332066c3709187191101f603e85f08e331f8420c87188fc31c64207841b1d351ed601783de8e331c6420884131d5d1ace5e1848d17d115a63da8e488acf1abc35944b79bf612da2b2c5650ace15a484a4565a03e159481447b58812407a38cd0b7083a3a5a10ec55704391bce7ea8efd04ea402a360cddf073d1936232842a8b0316042c645998772446c2c6458785a2485a007c037006a003a0e2c0cf0389151664883fd192914fe29f841d082239da29fce8108264232270c4e10e3114a620d8e7e896f12dc84445198b7a217a270d05507fa39da261cc430976317a25bce7d0806423a1e7c3cb070e37da1e2c6590fc21ecc1e585450c5e40d2031c3a5073e018c161858686f31a0c27a886686e341ac334434182aa00ca18bc4c32331098e55f8aff247500364a2815d0b6e360c104894502ba0bd42db800d1926098c158c9c3020629d2131c94502ba00341e283410b6e0f3c27086690fce1f9439587351c1616dc33487f10eaa1f9439a90cf0fce490c17a8c9301fe360c10185f309f207441b883471eca063c5ea813b02a6308c3b8855f218a16641e084971ad20d6c7a1831704c612dc86b810100de0de415886f289c3250452643cf8b6e00346ec43c5878a2514006815d0b6e19a43f3872b0fca1cd47058d7714990f164a2800d02ba16dc33487e70e5600946bb83ce8683) (q (ReplayFast.packedGroup 6 0x5546ce41f78be2322a0f6c68305a211520aac6830d1a155c22d912b0c8e18fc2fd859b02a9069605f81a5005e28cc0db8010834b17d43468557171e01646ec41558bfe0692039c65f069a02540aa8d8f1ada03bc039894b01960de46608a79017e1932039c1551b1e0d346b680ef00e61edc10981ec80e707dc34481551b1e0d346b680ef00e6025432f82011bb20f5c2198523130e0cdc750919a840305546c7834d1ada03bc0398151122608046e98c2304520f5c01982610621080648982bf069a05546b681f70d12197c0ab84e5050507de0aa8d8f069a35b4077807302a2190452a820104222674114866d07ae00cc13081f71aba003445d831d15ed0c469299164842308040aa8d8f069a35b40778073012a37641eb84330a4608447509164842305546c7834d1ada03bc27782018c8229540aa8d8f069a35b407787b703db08446d7415582a2025427d834d0bea07246e989b3104e08041eb8311032638641088dd902a605540f68f090182493c44243118bea26cc1eb84fb040204340a88dd91c3107b66068433068105460a881ed0aae26ca0acc6851d42459a0a8c15909f6197c04a834d0bea1edc48981cf1b1e35b40778bd51846157c1eb8a590066370c432838d04c205448b28ea1104d05460a884d10ce107b60f6815980ee05620f6c1cf03d9026e282809b1626328c74a409b96260c4404d835b17650c461888c1f0bd23492188c65b01362ecc00f8a9d0a0a196c668836f0d0e06ec16987331b1e371c48940b7816e03fc91d87290e5647d43a6890b1a0502de27d8095069a363c0c981bb016d0a060a18324844b19647c9409b9626026c51082f50a0a0a0204dc46309062d7c5f88225029e026c2478c7a844b3214211831106da075c29c82251b1d0db6231848316be243c6378d6b02ae19441b6453997e2122c60f442388c6120c5af8311083e17e46428c6f0846056460f446386a2321423185df1626196c8b445058bbe3212241cb130cb632142ef8482895317ac25441318f1204c2254cd7704121cbc0c6873489070d7c231916886232a7464285e51f3a2c4a140c2e71891089664280ff03ae1ac427c8095044a32046eb8a5912010896589852b041a2c4c8298774813701ec58981d70d6213e41a5850503220374241828116be0c4419e809b057e0892241c07b03ae13e41a5818f01fe064406e80790a0a0b4c3588311153a026c2f584831902083c461830c890738c46c38b5f0dc234f41908424862301ec0eb84f9069606443588291052e120c2e283108907320458585bf1a1e08346ab8dc285032c4c0eb84f90696063c07f923b0e5e063403d819101ba141416986b10b920a0443380951902120c254428180f22a7404d85eb0502361c29c8c808df7033c67946e78cbe157c34586528d57155c1ed46638bbe17a45e0461d8cae32da200c4d30a010e167fc906304ee3c72187cdd1042901666438059003a1a140178031070a10040f08aab0b0e15f4187809c88030e1402c801d0d06191c31f802f006218742e88ca1225629ac64f859b19221004331461d870a01643bc8aa104d21a0c323863f003a00bc018841f225629ac64f859b19221874331c3ff0ee632ec64d438580b20074341802f0062470404e912b061f29ac2a240598062198c02c857f19622cda02ccc870d1e1a0c3448685191e01642c391fb2306172404e84551a8a0b141d08123061d01666478c870d06191c31f8685005e00c4134853b0b360f941db8c9f013a17441b48a6314f20e1465a8779084a47bc02c46638c8e18fc3b98663155609a42c9853a8cc732c48de8779059e187413445a98d5a3bda29bc5eb112113be1308dd31b5d0d8e3308536862b0c543c386a8865314cc2de86611d5606e406082cf223e38aa171c6630d5505060a08ac484a3080c30542218b4e0b6c11389851aed050627785a90dce294c0a08bdb004a0b8a0a0c4f906c62d9c0eb8a530d5e0d2c1108bd90c0205045eb865b17b614b41288b2f1c622ee46d88bd31eca03fc66f425185ee094448483288dcf16a4277822117b218040a08bd70dce268c34281e1165e0d7c6c946e786c62d9c2d486af02822f5c277837917a608845ec86010cbe14043738bb921be2f6a373c6af019607846e545a984422f645ee85a917b513be5e289f104422f640818cdf17b509462f2825112a248ea1b1cbdb0bbe08845ec85fd0cb6169c1b14141841a08845ec8227028108861108bd70dca2b12171cb2f04f70b6c13d42218442294c2f58f9d1589088627785bd17ba3cb43f3872b0442080c6808ac4844313bc2de8bdd1e5a1fc43aa87e70e5617d41108015158a2f146db89f1195a244c04a8b6705c61b9c41344ef8bea14cc1108cc90ab221dc1018ac511722f7433088df1b91135e31887748497381400a422197b62b1468f822105a60b6c529824b089a2f5a125c24b17ba14cc2ef8ac50cd21f9c3c18da3002a08a448983c1178a13bc4f8424b8bea14cc3308e2b0b7a36fc72085930372030467a42219a3e2f6c2ef8ac5044217fc26b862917ba1f4433087af1c5e2f5c299924c8443347c37d8b67158a088416382f517b6177c2ff84d711aa18a45ee835106be1f443e98b2f0f5e1cac38b8c251c5e35dc125864f17ae294c1018dbe9a3f1bec5b3859d0b6e22ac5ee48d59bda0c5237dcbdb0bbe) (ReplayFast.packedGroup 6 0x1d848f58039204244a41428efd007e3e9a01ccdcf12b2180c07040039c9204a47e280cf02423dd426884b901aa407c02d804f078203fc6b08d63185a0e9c1d8902100de11bc2b480030966409441784ad0f021e5407886ab0cde3f541c88039152a0bcc36586cd114e1d843ab81e50fe61adc29680e909b210b2078d0270c4e186c8099181205103be29d80e183c240a2044c0f301e20ebc6b08d630111035668390248053033c02a806b004e3f540148241029a404c81482eb08da0aa43b240c59a0a409205dc31d1a8502be2588140815739240698d611ac602ac05d837f20360e6480583011086155c56740ab8096009c66684591f66210a046c6032051022e2ab8842811315dc1fb404d824a3dd2020c46d20522fac8124027a04a023416880c5009a3f1406a8027203a39246a1803b0d961b3436880a523d61c4c0558fa70112010467681c11dfa143406e91252026134c1ba8149203603a4057408981163bf40268fc501563e9c0b28f4b011a03c4044878e8157009c80e8e491a861b2c3ab8089011a02ac07d815b164e0c92045c027203a01347248d430d961d5c0448fc5011a02ac0b380e11f4e408407d815b09a60e3a044c0891f4e058c013901d011a01347e280d505a203147248d43007632a436586d119da3bf4052871301ba0704809850d06ea449480d84d315ea05240748f748113058c013901d011a01347e280d50c9e191432880c5015a358472480551a8632a49018efd01ba0e34044808b202609944bb900b204211a41554027804e392206ac19d0336406c057caf51ee9009e0268fc5015e052c7ba80272046035419040e182d603ba06ac4b10005009e0268fc502963dd40cd8055011a0314683901f08d6038406e804b202606fc90182ab201607f406a806f00d640847d380fb004d0356046804d1f8a341c80f80e101ba404c02a814b1eea066c23580c5009606fc90182ab20160354164901a837f023442181bf03e6461206ac04d1f8a341c80f80e101ba404c235814b1eea066c02a837501aa1c341eb81c48297023405580a781ee0472026c04d203a029c05780ad132e404c05589111dfa39240fa8441029507d61688218809b029c05780ad132e404c05589111dfa392404686450ca20b440628d611ac6111c1398fa719521f8c0b4826f04ee3d2c7ea80f1009a26dc0fa83a70a7a3cd2139c0ab015a02bc4888efd088e029c4cb90131c920b4413987e2864b134c19b4273811a193c3228651015a3584137827306490cde1c79020864b099480541bf9c920b444aa8efd01ba0c02046c1bf011a3bf2068c055033a0354068431d8da61d246d38295993a40820dfc295014e02bc81280ad037e3f144cb90131c920b4419287e284331f8c137827704e63f5480580510432155c1b6431188d2408214ac441066d06fe72480350682408c81282d10a1e0adc36686d10da647ac389874913523e9c18e901d052a110422281be852b0b4406280ab052a02042488f4b08d20c4218ece490682408c01a82d1056e1b4c3a486cd23d6143c81280ab088e01046d38295063903be0778f4a868302341a0901f204a02bc07086d71f890cde223901d204a052e222889b2041038677e8e49006a11ac25c82d1018a06ec19b80e10db21bf4388876f0efa0b4c4aa86cb00ba40740a5849113521104222821d9f4e06fe4b99020829701a4235805b018a357c286912509a6087422284492042138c7d38167033206fc0a5876b06aa43ba10ec0c501560a540408adb063901764aa86cd0eb61b2c3b08035088e162c56c8295065e17ac02e408d868203747249013071a40740258843048e409c355808d04390e3606e90131c92407c23580c5015e02b46a385630c3e183c8144341a04a02bc6b08d63071a409c1a08efd01ba189c80943419ac635840579025071a409c6838395202639241a0861b205243cc80e8447204a0b440628d611ac60eec1de902108d212441ebc50d15350e568128d631ac202bc1b6838d8b0234221b6c627204d0d4e08f8f7486831df419bc2d12406255210fc21f1df90c96137827704e63f546bc900a864333d480f431d9e960c46077902085a315a405782cb19ea4072165c4131c9109a62ab8cfe81df058c0b38fa701de20e2041c7e3010609bc1398fd50596402a10fc9551c91084632b887e81a31c34068850f103d080623580d309221df48e9920319e107de04a889e83db0d6c3008e12834b0b6c10585b10e4d064e0f090a082ab064c1278d7a816f0d4c05b4145a4260e5206cc5930b2e11f4304409f8cc219e203ac4bd1e21001600285350d06191c31f877315be107c8958145193e11e420385910a7609a2002c68d0bea027c002855705161192002c09f0d1e192c323863f0c9217d437383d700ea0a9c00285d080eb01d434180a3011a0a1c04e87790c3e09a44868010813f191c52a868f0d0601cc2fa80d9054a027c37c80a30ba1036634685f50aae11940aa808d00e6478c2fa868d0aae2e3c137845b034a0804341912b23a2107c4af84250ef2327c06c8c8f04d211ac0f38479022a172419081a10f8d069603981ec82ab07dc03991e30bea0694046826f02aa1a0c346855708b644ac20f81ed040247443bc895f084a172421f8c9f191e0c84235881a8403108413441eda3c6274a0aac68d0aae116c8f181ed043e))))) (q (q (q (ReplayFast.packedGroup 6 0xfbc45f901e80bb409407a87d6809305ac0074041800e3d2c0208fa702d2003a020c00f02c6409401ec4e3164e00bc886400f800e3d2c00780e51eea039c01f400f8092001c7a5803d001e408c02083b100ba392407488010882020402883dc810309bc03c8027108646ec379405d880a011e64e901e8083003c81180071e9600f481084451c92106c074400f8092001c7a5803d1c92003c810844501d203542b4400f9c9212e402480cd000e3d2c01e8079193a407c2b4800f01d21b2c36680a5231a042402e8fc5091a409400380cd00f2327480f800f0da61d2423583b100ee145c0238285008101760038f4b007a03a4224804907820204812850d050a42441c58fa68083134c7d380071e9605a407386cb0d9a02948f58041029101267248ca9203901060038f4b02d2009c0d09025203611dc490891d02b5005e01483af223e02fc0208017204d01060148b23075e327481080411d4640a48b6911f08f603040138d611ac6187c809804900ba0f6c00a85bd1439017627b8119146101261d7804b232e0f7427b852105dd0106220844507ba012c77e4017802e009c313861b20260a84814403b800e3d2c0da81ab03623dd47e28fa702ca1682019cd431a2a369a014d01d0a1a02ec72440078052001c80e80331eea03b401d8e490082012201fd17f1f4d00ce019901f007e00bc062403f8226017401f813680bb001c80e80290076392402087eb1df901263c78efc806700a40198efd009203847ba4049807e408c003901d07fe02ba019c03f2046001c80e83ff0066001c01f9023203a0ffc0248e492042031c2378d470ac603ba024c03f2046001c80e80291c9240941c080f2806702bc7ba400781aa407c01f90230052009c20280330efa480c0039021043e1144238403381aa407c019803f2046101423580030a1a39240698491088230b2019c03f2046101423583b12042001c3be8e4900061434069803301a21242003c03f2046101401480030a1a474c90183e7096240947ba8e49023e25547e280071df9011e23b84371b4a110477e80cd0921010601f90230836255436987490da21c4c36691eb018e00a4001850d092211b4234902520524084593807701063e9c80989a900823f12019c029004e11c401f902300061434069841b006500fe001803f008e012480e804f075e334c61684f70be628c2024c03f1c9201242348294808f000c013802908e213dc8e5803f008e327436f404780ba00a4023803f075e1b6c8b68089198d017600180270052472c6b08d6301f6409201fc027000600a4724850d1ac6407c2b4846b01a6012480e805d0882080424885630efa480c01f8955152a3bf47ea91cb08b213dc2ab82991df2170a07dc5130a2a0a6a02ec049203a034c01480030a1a009c6a88c2d1dfa0ec44aa90210da6111468b40498052000c286803b1a8634544034029800614340b180fb1dfa06040bd8fc51f4e0664014901d01ae070402e8710805303ec77e81811f8a05ec7d3819900d6058c001850d01ae0704388871524061d24014901f00b611ac6798e490ad22a5401982d51faa012480940299c9203ec77e81811f8a05ec7d38199000614340b180d703821c543a487112406061c27c80271ac600a454a8fd5199a3be401980491a6e0c02019c44108a20c442484029875e03ec77e81811f8a05ec7d38199000614340b180d703821c4c0c3804700e210748138c2d164602246b68029006503ee00184f902c6143403c80fb203a39240a58fc5010205342b48691075e28c46164081810240920add00b0b12404a0a6c9251a0e15a20a5c163000605d40e581d71f4e0d4c72480c700aa01a40a5812108d611a414a901e8297392406386d50d9646944aa9021028f32742b44121833e02943b5814705520d7418f8367203503ee0b18ca91c9103ce7d380030a1a10544aa86d10e2626a408f8fc481e307447e240e992aa031c69940e181da1e3a068c4451df9001e06b802700e2472c238844108a24084037846909221df43bd92030dea0adc54a80071faa10a48f1828b112a404c48680d12035020606b803512aa1b3436891eb0e2602048d289a90882087202ece492406350a01fd02707ca39248e9920312aa019477e8007060208e43f98565058a494201dc0270882111c2388efc800700fc00181291f89000e01f80e102423dd465c80271c92000c80e803b00aa12e407f8d5f0596350c0a086cb0d9a1d6c02e804708e21e3c68d844101c63e9c03580e92042327480f83a9065e12cc1e985e70e3903a63ab83ab0c760e3c1e983d10d6a14ac24b897d05fa216a02ed01d1a861b348f586cb0eae3bf402e901f193a3a8c81090290bfe18ea070ce49000640740b180e119523bf2070c2cb02c605ec7d3806b0332035c0138e4900aa00ec6a18ced0d961b441b987130382121c3b582a905ae0bbc809403f8006407481280398a02134c7248d430d961d5c1c7902108ee0e8c45a850880074094001902301aa407c1e080ff080a050425884af1c923dd4069811f036a3f14284850f08ee11fc5e48919204240a425583ad0f02433c30086050d5206742394003800611040948fc502423dd40cd8e4909a203542b4902500721e5c1d983b5076217346aa81b10a1211fc8148f6f0a7500e680f80cf09a203c42ab85bd1faa2a5436586cd2406) (ReplayFast.packedGroup 6 0x36e41fc8d4917f5039e01085f5041228e2072c20313b2035c5ac802101ca14cc2de8f330aba17cc58a40e5807227640818b5519be2d5a071c03900422cc407183c1078e158459c40e380720bd47d040d78072260c2db8bf9154d033673386771ce500865a980210b5a2d62010c0d70cba0084066831b0c86191432090f71949035e5a980d581ae0352070c00d1e5a1f9c3958d7714722cc401c8db713b2054406dc48b1671035e5ab85ff003e2d4c5908b57044629ea00fc5bd003d03565aa8aa701a30bd4043401f8cc2007c010c0cd22f5007e590883d004212e401c8b31003e0f145a9401f80721964299801f154e28e41298dd48043198433c8691154e2cb46ea802116a503365a38039092a2a9c25c80c701fe40e2063c31b018e2d1c5988039154e03345aa80cf935a0172063cb4716620c6c01c8aa7018e0336357836310be2d4c2ce85e7079d031e0638aa700720c6c5aa8227000e205c118839b01821b5c0e78f5f02062762063c31b118e2d541138aa7000e205c11889ad073603040e783a313b23d7c062c103007102ee16f8426813f16f404f40b98d0e1d541bd81bb124d02be27b88b2815b0b1c8bc829e8157040c11240a5878e0502050ca830ab5026632c8cbc812f0a3c0028866811b418c7fc82411d0502267078e748107425c3d1881c8103055c2ff854909fe093c20f86e3224d01de27d85f703ed01c666c892280cb197c6e040618be61a0c32f8073004a370c006405d844e001a02dcf451ea208dc6fe404b801a36642f383490d36012c27d8095039e065486580ff0fce26343c18de08097179c34d804b164901360818a168097177c2f38ce4809313ec1a6809502aa1eda023c3710ae100ee27b8ef880732b8c17a803b187600e40438c38807700ec61e40459c8223cc46e8051246d00ee5e485b9008a00ec5718661089a30e42de87fb007501160228c39007300e453785f5007630f42ef8ae30cb61eac3ef87bb22861c7c6808c3b040623ca022cb8506b62e145968ae28083177c3ea403f828648a201dc03b1e5e30fa01dc5df187900e657180378bd63e72014cf411eae09046f940278d3e1a446958c58802f1ffc729400f815a0b146c44007801e4084003901d1c92350c01986cd0a1a00a4812400781aa15a401d800f2042001c80f83e70ed21b4c0134007a03e01048118039002e3f1401f8e490816001c7a58037034e12bc0079021075a11bc02d806f1abe034c022806509761b2c3668761231a256408e80e30d6a042c29882f90d7a1f6c39487370631011600b8fc5001e40840038f4b006e034c0198065203a1b4c3a484910882111406d8efc8083005c7e28125007100fe01f80171f8a00e40d3800f12d245fc02084f509d901062809024807f005c078403d866a298a01ccf75203e003c81080071e96392401b80390ad200f41f340399c9200e47ba901f096240948118569002e3f1428b81ab000e3d2c01b800f2042407c1d6846f01a6019436587610eae256456d84290bfa134c4c89028807300e47ba403d8ece1da437b86d3128e046a01cc441001e408400b8fc5088a110c77e901d0096036c1f68163030a3e9c01c803b81a6392201cc0071e9603940079021203e11bc02d80171f8a01bc81281ab1c9215a401b8065015604843654027800e3d2c4d78e48803b1d7c3784017a04a005c2b480071e9640947248037019e019436580a5001e408400b901f08de016c037801d1dfa00e47ba819b0ed6009c0d881b71f4e406c1ae871a8073409400e8efd002e407c0038f4b1c9200dc06780650d9606d40138199007d009e038800f204211bc1d6876107e2016c03780270ed60aa4061847f011900a637a8401071d005e0dd801708f6001c09781b50a11003e00780411df9007600380491e95003e023801d1f8a00a422080071e96003c80e8d5f00763e9c03580e70332059401e8045204a00e403b80270552030c0db901b056a0abc8098287012e099a022c0071e9600747e2803b1f4e05940cc80e700d6409401c802908a61104007901d00ee009c6af89b3031e0d1c01e82a9018606dc80d82bd056a096c814403d87fa11ac1d4805b01ae01143b591d70f421ba43ac91d3020e0f4c1158207132900ee01c90250362138c285403988ee4092014c01d1f8a003c80e80d70052119c23a8479203e40a472486011a8d00a6812801d1f8a001c7a581470052407c878897709a63e9c2498e4880533924235800f203a0ea402d8147204a00747e280d7000e3d2c022841f1abe350c6a386cb0ec2029456c80290a1a0a147d3806b01ce06640b2880302921c6c35a90c709320bdc29891488053003c80e8d430da21c4c235805b204a00747e280d700ee001c7a580270076030c15480291f4e138c215402980d606640b286fa803b011c00e804d08d60074007901d1c92350c90180d300aa009c8128517050a0acc7d382a900d6067c8eb400f803a001c7a591291dfa003c0b581691f8a3e9c0309024803b40940038f4b00823bf4811801d0882114480e8e491a861b343ad80b9203e00a401c401d807a0074868403d9136407423b80071e9600f47d380e700823bf481180270132058c67786e9014a10ac269814901420814724403da04a01740b1803c80bb408c0208efd204a11dc2718da5203a001c7a5805d1eea039467786e90ec2)) (q (ReplayFast.packedGroup 6 0x6c5de809880b71abc87e83490ace033c042801b0aae04040838bbd0a02016a083d131026904060808501000504063578379177a2c52001c0031fea08dc73f40998a023d7a042c0570036159c357867d0cba02642ee85e90bd602140808c0314ca0d245df87e1097a051c605408597ee0214539410183b613dc084409980ae006c74a407d85b601f202bc0570ace2b9a02bc56715e6006c2b386af00ae011425d89ab12ae1e0c1a8835f0f4a2aa428883431add015e35781db020e159c35790fd0b3a0a4c34984f706a20b4c60e8c450c6d006e00d856701322b3400d80ff0ace02645738057097a12546f18045188a040204cc0990036159c099816b007212345fb416b820604cc04c801b0ace05ac062848d13f504ce07f8de28133006c357856702d6026406284f703b6041a04cc50d013103160628a18813303fc0b580570036159c04c8103092a12ec08085ff143d02662b3801b00ae05ac2208a0101322d0c2b3801b00ae1b9462085f3179a048426084f31a31015e00d85671852159c00d8af3020605ac504401b8266015c357867d0c8a43f42b3816300ba15fc11989ad0d7608bc40b80cf184a006c1cd83490dba05d43039085070a0d7c51b417582ba2774158835f151504ce02b86af0ace43f4099805d0afe08cc4d6822f102e033c00d839b06921b744dd8a030c0e20aa099c6af0ace0d2c089c05d019f26b440b839c80af015c2b381db0212033c149405780ae10ec08180570282044c263816b1409044e35790fd044e001c2bf8b82820304043524057892a03fc3008057008a12ec7cd810184fa203c08987a9199604ca02bc6af21fa159c0818101020a05ac17a859d0d5e015c113822102f2001c4df8351102e1e3202bc601092a196425d8f9b091e314413e8809091a015c3ed88310a5d05ae1a580d7039e377a0b4c0591465059e0b384bf098a25145e741678b6e059c7108c2a82cf132c0a04165841229f20aac2db05be29320a1c2f51baa0d6c7c08235062903ce3438abf0e663562078c48d01e6055407880f302ca179c63481430c2e24c20b2c61d1c0103c6078815b8cae179c65e85ff02a31b940ae40f181e603c40ac815102aa310c26184951bf22ebc5de8d991b5605720aac5df0bfe187465e415199062bfc3fa8a608133054407981551882026463f41558cae179c70041519f3620243c1873f0d86203c3d4815501e6310c2ef861d188d02662ef85ff013103ce078835f02b21aa4404880f0e561cfc3e182810f5203cc6038971091e05445568ad1158e1abc18d8bbd06c6289c0ae84a51599054667e8165247503ce35488110eaa20241408159097613042738b6515862f1c5e8913f177a17ac52840f182a203cc0784151891e2b0437280e281e3056c0b180f1091e2d8a078c0f102a1056e0ac850d0d6505662b5831682ab12ec24a84a71ab614420a8c151091e2efc7cd88090e562b046178bb682a3123c4f7414d869a1a74875414b8a6a2f0a098c103041a0c3417281310e6105261af86a680bf1f7c39c80e122a5010e348804300bd051e5a688d0828b13ec0c7917f025d04fe3418158826f14cc6df41218d0a3f0208fc3b708ea1cec1fa40978c72057c345868f0d1a1a24335830f05222a640d7868324b2086c04b8aea8237177c40941198bd6365a084c6ad020f133c505851e81f71e9c40485412205035e18d80d681e706f417140ed8cb622c41048e2281c72b2c17a80e313e62f2c47482e681c7038c5f1854316da36445f680ed06a20c6c14640ed9796038c5f184f90a862db40eb834b15961aa4404872b2486305c599916f1eca063c5ef813b2365038e565881901c62ccc57488090e561cfc4688d0101fe080c3d58953009234ba071c50d0a862db46c88bed0d5e19744b1883e81c30bd4466916081730b7c05c40db86b62e9a022c15d008a2514584404581b603b458185f501c6011458285fd01c203b458180db01c6051411385a7045e03ca070c0e315ae00e40708ac90f760f1c3c1913315dd038e01c865901c603b458180db177a2be424b80fb0b3a16f40708b050f7614b42fe822710d21f0c3ed8021045a0bcc1278c2506a21d7207dc0db01da2c0c43b80e3159216e40788b05045e17f407ac22701e7078482240f18d5e03be18d836281c303b458185bd01c103b65778039159216bc44640e381c62ada074c2df14520572073c5e31f45036e0738b0901c62adc074866101b616743fd40db988a28b416d815d0bca036a074cb050b4e31140ae8a2d0e3e1ef43e9853681c7311407140e7945a16dc0ae85e50ee1011e11a804681cb04fc2218d4081c700e40ae85df21fe2e02070c71f1609036e31487d121fe00e206bc6af244503562fa82a4818f0b6c104824d1da9007e00f8b53018e03545ac401f96420b7c55380e116b2007c0f68b54818f2a9c2d987ec804300e40108b31018e2d644c185b5154e2fe44ec8f870bd217ac59c80731471031e063801f0041031e06b80391662036c5908aa7018e2d1c07f84bd092a34d206dc2df16aa036c06b8aa7082e340206dc5b91661035e55380d700422cc41048a3900e6036a06bcaa700722cc406b84bd168d035e01c89d90206080c071820313b2035c5ac80210072040c07280e711e603a433b8b5500422cc45a383eb087a3da2074cb5516622d1c1f580c71eba) (q (ReplayFast.packedGroup 6 0x1ac02788c124524954574404f807a014c027816480a701ac036816a809f0d5c035806d064e1d0c0c680690231010e2ed862b0d0d00f60bc806900de00f40218f28807b00f4034817900da010c786403d807a014c0af804302f201ac0348ee88087014c280403d80a605e401e8067009e140c021404f829e07246b9404382f201ac0348ee9007a010c19a82dd1109010e60d815302f200f41a6865d12c6065c4d98daf0122013c0214067832e209a01ec06700de01a40bc806d1e160984198803d1e3e014c0c2835b11f5019e029817900d601a426a8ee9025605d2029c179069a019c035806900da13d40be815700a60cc40c88edf04c2097c0c08439039a043c21a911a830313d41a68157032210c40e6417d82fa01cc30e817d00e60604035806d134a23843b6815c830301bc0368d6682fb13d40bc834d00d601a4036817d0332066c76f81a91dc612340c0419b82fa04ac0ccc06b00da24dc00f80390bd243ec32c8cf6831f23044b5888e830b01bc2468933121e24fa0bcc175012a05e20c0c357119105f6035806d11da23042f4884b111d05e60bc848d11d905e6037806d091a04d449f412b891a04aa0bac06f00da23ec4cc81359e7e1f044068a84825701ac037806d11da24fc79f890f0f9624cc3a3815721f6232203ac075026a0d34095415f9d423c248b2413580de01a403686850d061ae40af8cd5026a33820afc6b90cd61a0c342809502be00f4136809d018210aa0afc6b900de01b46be8bbb1afd01d6356806f00d201b403a86b9245a33546be922b1776249203ac02300ea223c42c8149113901d626780750255029604f8dea80eb1ab4034806d068e05d403a88cb118a233c25e815f0cc2027c33c88d70b3a0f2c13f40758d5a01a4036896b0e821d0c3c8818d05c2029447a88fd11d623c403a809f0e790296034806d014905d6035806d10c205ae4c9885c82cb297c460415f868e2314467806b00d21cf41b583eb1e4a05f47de41498cb201a403681190bd6436a052c96b0e86063408c40238046029409fc4cf000504d6784813e8267057c35c412b908e1b22052c0a5026a2152052c9b5014a0d44037806d1bcd029645e802309f201b405288e50d0a04ac03289a70b62083417889b482570294472802300f60b4c035806f00d201b4443820904f2095c390863305e61e546b584df131102964b587430f8201b40378f3f1369008e035806f00d204cc0a48023131225846b487990f3e450c3c2870b117a365442a8d77110e029407f89ab12f5029609981490046073c6c7848d1285008e42380a5114a000c4a6891512ce0c6c357865d00d201b428084890f2624cc3a2880f12d61aa446983510686266c1ce812b108a040c0118f54814b000c423831b09721abc32e806b00de01a40b2879f0e161d1c0b5896b02ea05e44a48e0d1b2a02944cd884082f30c6c357800302ca1e7c3a3896b02ea0d0c92187a5097201ac3768d1282d705943cc87910f0a228c449889d093242a403a816b115905d60b287990f221e1446588cf118a125c854807511ae05ae1b1873c82cb01ac0378d69218e25220a4c13300d601bc4cf897f12da12640a48045108e1374090879f00421d1c4b5414992da1a7400184b900d601bc24c8cab0f321e143c884b5123200e41f591331bee1cf41e08e41131d04ce035806902921974357813302ca01144b689190072211c09085d709e6212449b8d95229a395a0b2c1330d5e19740b288470242175c2798835091220c20b2c343000612e43578847024213cc0b2865b02d624a418d8c5f0bc6256a0b5c003097201ac03481031b2a1c143c284ad13560296052892e82cb225c244889282671abc32e813302ca232c445806b00d222bc42385d7105105962f585e910ba2ef446441338d5e19740b288470bae04cc0b58044826701ac034806d12d61d143848d951092123442585eb02650596037806d02ca05d4357865d02d505d64b587430f823cfc4ad416580de01b40228165133105ae2ec88a30bae03c4412414980de01b445e89b5029223940b2c96b12761d0a0a4c9b5026a21541a5899f004a055c035806f00d201b42ff848d1bce250c1a880950bf20cf455e8eea826b22f44b0806b00d222bc2ef89b4826720d45de88208213140484e4107a5060a9a080caff17ea01cc85f40038636000a06fc2310182115a063c2c7102e0a7a04cc233167626b4659408d86be071a02dc5ff0291006e10681648007006c00180579f36202c3de871f02b9006e001860100ae159c35790fd0036155c11380070afe205c046401b8006006c357805a810b45a43d587d880b7159c17a82270442001c067834919be021c54b40578d5e19f432090fd0ace000c11385c1000e26b435d8817055a157a001c567010a000c02b8be5096e34242948e0880af123c35785670036000c02b867d0c8219140a0809906a20d7c02d8b348133255c5e6405b868630941ce839f057e037c17581df0451015e02d86e500ad016e02b80850036159c3c58c728007000c04280570d5e43f42ce856722da17042ab809917ca016c54840998ace000c02b801b091e03b452d405b85ea08240638ff108163fca001c349010a1abc33e863f0ace1974067805b013204041f08bbd0196140436d8815000504063578cb9039e1b0204cc05b013221d409a4099810a) (ReplayFast.packedGroup 6 0x30a4081815f172a026c3968c56813706143568167013506160708c5d031e01cc5048c290206057c5ca865f030a064c62b84f711662d2491d872b0e9a38ca0c9c4c7028106160708c5d031e01cc5048c29020606142798147189d06160708c5d031e01cc5048c290206197c4598b4905ee064a070c15f172a2bcc0c780e118ae002c60185f70b5a13dc04d865d0d5a367c5a480b71412098c00e400b8bd2057c5ca8af3030a002c614418586b60bd43aa87330d8e0ddc4668d0081c3057c5ca835b15e6061460180430bda0dbc36380e0830b057c5ca8af3030a2a14630418582be2e540c7880910221cac3aa8cad22c628220afc15f0309064e0239150830b2bcc6308199031e06142268c5c831f31840c98af30cb60d6453f41859852061462b8c6103262bcc35783490336219c0c78b49032e300c2f182e7141213d486f8c4e832f0614579800309721abc32e8963177a065a0c7cc2915e6061400184b9031e13ec5de8a0907be313a0cdcaf30cb61a0c0028c4f2346300a0ccc13f0309065e5048c4f0206051a0c9c2f515e5061604d81850b5a31720c2c09b15e6250453f818518ae16dc0ba839318050616579809b1852061462e894114fe3edc5048073031f123460141858b5a026a023c5df18c100ee5b280871712011c5c6865d00762e1c0c286ad031e122c5b984f711660fcc520403b80762dcc2458b64830b06145b2403b810e2e2401d8a4104422ac201dc5f3008e2e345b28005031e0d1401d8184831f021c5c4808d1635011e55882f5010e2e243328046810f021c0068b8c824b083c0924087810e2d940c08185891e00e20c0c5bd0cc2184a043cb870dca2ac2023c087170e2d942d58563171a171444187e70e560c1c101824b0a4e2e2c2fe80470b4505f61a88b3c80d34544319871c802f01a400b417997f20df4615417589ee001403241718cbe0fa20b7c4cd007105ae1af8aa280030004297416596560082063c6bb018d057e2dc814082a70b34160839a829f17fc8b44083844e020a0a4c5f5000a0bb209ac335035903ee1af82fb0cae125435484bb01f63802099c58307922b4a03ec20900f904ae1b1869111e504962f78546823336dc0818e60821330c450780d58206324a066cc6514263edc61a409198d616c42268c7080eb0b6c16f8a4480df0334738406d868e1b22035c8230b1e09d47f1406980d208ec123904080d32d2c83c40678b62038a030c06106921abc42f80cf000e078403385b90a75019e11f8e8280c32144322800310be1abc1a48061024a45fc1d2839f102e06cc60285070471018634088510c8a190c42f86af069201841d2839f025e019c0848193177a068c29d8b150a7d019e6f2909c80c3217c3578349019e01841c48ce680c30d24357885f019e0c02029c4f30e49013e1a480d48093075c27c86b112f20754135403d812a2c32011c0ff0091002e32c8686801325743dd87bf0f862034869400180023cb43f3800b000216b44d280090fce002c0ae87e7007a1c0c03580690bd2008c477884e807b1fa45f48000804701cc49f400b8bbe239c000400980d600042d687e724861cfc381806f00d2002443e800b002a2164436896b1b2a35a442e882100c221ca005c7e70e56080c6808858801317ac3f387231b4100060048023111e0004430806909510026000800b10b20024000800b007a024443c403d80ce1ab426782df001600040338dd503da083439e809f10f9002e033800b04060824105806f0bb222b4479873d13420572005c2d900d201b413c818d0ea207e2004c001007a008c410882d029220ea000c00b0002013c004803912fe01ac03780691ad21e7c3858d9500890006004806b00de01b402987c90f3a22dc0008075001201bc0368d2913010006004804f00ce1ab402987c90f3a22dc3bb87cb0e8e1c2c3e0803d0266008c035806d023223dc87d800111a624cc1a28d868233002402987c90f3a22dc3dc806b00de137431685df0fed014e004806f00da014c79f88b680a701bc036879500a63cfc10889a480a71e7c3a3879500ce1ab401e8133004601ac0368853120643ec47083451b0e24fc029895a809f00f4037806d009e1e6c3e08f3f109d013e004803d108a01ac0378cab1081002e004803d0046002c416804f1089002e004806b00de002c0b787010f2a136c452894d0217040c396400b8012008c035806f00d2223c47b84db0f3e1c2c00540438cae2a4a00ec65703d1002e6ca88f08013002c00e806f00da3cfc3e587470012008c0c7401d8046002c01e806b00d201b442788e1120643ec3a2870911de0572005c067007a04cc1a281190256010c004899909e2211c77c400980de01b409a40018bbe002c004800100d601bc034806d089636041f18d2902e2122c1ea801d0215010e0a785df091a010c41a414f891a24fa021c06f00da05bc383870b0f82010a095c119068a008c48188ed004600f42f18067026601bc2ff848d11f61ab4278886711fa14ac48d4119804601bc03681191206177c79f87c107c6223a08cc06709e600f409983450bee3be401e806f00da04643678f3e8233213c4cc8091837a05bc3808709219e1d4c2a986a480eb177c1df403d807a019e01189b510a61f044068923120d014e32c8b7e807b008c03a803c809f0d6c035806f1dda136a01ec03d004a)))) (q (q (ReplayFast.packedGroup 6 0x2c0203bc0010b7200cc03a807718d601cc2f980cd0d0a00946e18ba3186e196463885ff129e2a32066ca8d18e22d4413d8b0080ef16c403a8077151a0494580407780ee31c2046c48b000101d604680d500ea385a046c0cd156a0bd44f2807505ce00ea03ac08d00ea179c2f58a8680eb03ac0468105099e1ab4066809f00ea17ac52281ed1511041608285eb1519023608280eb011a1ab408b41138e5631b2046c03301d602342ee8d9f0bbe17a46ff408d820a03ac066811317462c7c26785e7173a027c0468b9e8227044c08281178bbe31c2089c1130bce177c634411381d6133c04f82df022e044c5528b0f15f9045e4eb8b0f1421044e07584cf013e07b40738c3282130f2c0004105819a003207dc5df00d103560668543156902be01980ae819b033407d80d518d61b9458040d581f603345808a1501aa2a342f58ddd186d035607d80cd1602285406a80fb019a041460785e91d2a2c02082c0fb019a2c0450a80d502ea319c61b904918a503560818c36819b041406a80cd13962b840848175030a0112066c0cd021316dc08440cd81aa04140ba85b70ee2177c06641098c16080c3b885e91b062b5206ac5b701aa17ac07d89d1226d035651589bd14da0bd42b580d4820b16b42db8afb05ea042207dc003099e03ae07580ef891e0002075c001008a283401c81191899010e32b85ed008643bc6a091170d8e18c458c40e380ee045a043c40f0001019e20e80008067353c019865f0cba121465f4033810e327434c86970066019c51840339a9e021c64e80010cbe19741ed871909a214342428dc5006636ca043c0010cbe1974040841d0b8e36f2040c4090001019e30a845a80bf21bc01040538bfe31fa000c193010204fc000805300ce340402f91430002196c04387de80cf019c0c98203041a23cc071405f8002196c02f80531a7202040c0819281cf040c072c35b05ea0c24042c8050e51000656180851c3a19640008acd0326020435684cf013e34e48f3408580022b340c98661150202060c9808501020c6c28c80e30dca064c04280810636146407185e719c6000c25c86af008a03943508c5e81cb019c0c9812102d6479a040c0eb0102038c32b85e7197a17fc5b8408180ce064c04288f3040603ac04089df00762ab464c80878bbe2dc2040c0eb010a021c0758aad01de03ec07185e7020a0bd404091430235020608983470cb61e643e2808116d2125c0728d3b23661af41a8841f02761eb419e820d049e2dc42a580e70782148c5b14081868e02045b8411b82261ec4435820d09420c32089c52b16e1041632d8a3d1ff63f3a07dc0eb155a196c0428067032623cc10180fb1f7503be0758aad010a019c0c98b1701de038c479820310de03ee2f585e9147a01cc5b140ef81d62c5c5b580fb0281039632c80e481d702141ad819300ce0b7c3a58a290e9a1cac56e80e311e6080c5834085810a014c0008acd02822f945e680eb1a4627d2075c1930636019c32e85d71a59014e0008052810b00040c986af00a72dbc0a18acc8003338c00080059c5a1eec38f4001800203bc1a481930d5e158c0ae865b0a76169c002866306360212002c19302a2038c077815d01d627dc00184b900020d24357865d000a014c5f08bcf020623fc7cd40ef8ac620dc17a80ef0e6e1eec2a6871f16e103be32d81c71c5a0412075c001069a158c03380c701d603bc0e3810586b62dc2077c607044e158c0f085df0e3e35c43bf40eb8002064c357834d0ac60c6c08940e5892e1e9a036c68500da0092000c6ff19c600046748a26800303942b185a70002196c29d8cea800329440c9860110c6000c25c84cf0282295c24a8f9b18a209f4404880b091a1e0c4d580eb10d6041400040e5955a088451e406781ca05740728067155a1a7c34e86910d1603bc071886712ea289a077c0e500ce38742ff86570bba45a2072c06701de1b94071869f0d221a2c34e886701ca28f2077c5dd1c2d03962ee8f9c80fb14ac072406780ce17d408d80e280cf019c348819300fa046c0718a5d044203bc5f7411b8dca01f60ae80678bfe064c18d80670d3e1a74348868b0326046c071886706c607846cd807d011a019a08dc0670326000c08d85f700c216743378a690332065a08dc0670cae14f408d81e100fa167c2e090a08237064c42f859d034a29a4513407d85f60c8c52d4067823604cc2d38b35031a01f42fa8066831b17cc033407d94b62b346bb872f031a064c0018bbf00fa27d426780248267046c0c9859d1155046e09980e30d3e1a44345869d10ce17fc08d8a270a6e23e43e7411b8266038c2f9869f0d221a2c34e886702361cac6bb89b1149d046e34f869103260c6c08d4133826617fc2fb8c891e761ebc3e88537089a289a099c44d158204cc2218574826717fc0998cf8833316a40c94197a46a01120c9c1931e5e064c0cb85ad0332038c33181750019065e0c98197033316dc6ed8770832f065c0718193128a2f9c2db87710cc601cc4fb8185179d065e2d6819395a22fcc2ef904c831f1d2c8ac914e830b16dc2648fb711b5012e32a804b0f5505be265816e82bf17ac2ef8a3a81c3012c1ec409b98c6329c824406b904601ac1388f0e808f0a44305400b808e002c601404795e6038462e818f00e6282461481030136011c034409b81c231740c780731412) (ReplayFast.packedGroup 6 0x1abc01e41c5801a1abc00880ca837f03740c6c0ef0089058e6f980811eb90006000806702c606347494001837e3a6c0008ea4838307040e1c06702c63a620e0ceb302f242ea0dfc179010242ca0d0c1a11cf206840339092837b135c46c40fb81f631d20dbc00d0cc216f41b18dc9106506d6118822f017a1bba072c00d037246f4095855080f70034330807b01ca05420d7c1a1212501d600381a100e906b637289c4835701143728a16835302f48af41198cb2125435e40c9823204240d540718bea06a403881ff0191064e0818192835701fc63b41a98bea3f220d3d08b02f239fa0d2c6771936061464a41a38e9e07bc6f441a1831a0204740419f800205e473c407181924344038419da0fa060c83f419b82ae38da0ccc1571cf1065e3008a1e8327125425540dd827e0032013c3a50096037414b802681e7195c07941918fee433c62286a680030ff4000418d880e00020c2c4050001060e201800082fb102c0004179882600020bac40d0001059e20c800082c71044000415987fe00020abc41b000105161f580008233131c000410189a6142a072c4d3093d01c62748070819313b403840c589fa01c2059c15700e1028e27a8070813713c403840978d0601c2007c0bd0166003a049c64b028900360068a2f175501fe2d78000809303140224023922e000200fc045003e3374437400d804601240ae807f001a039203fc07f0046057470b8048801b00346534049801a2ed2011c00d18960034049809718fa032404d8b610046288c32c87df2286012204bc00d012e008e0ae800d012600d463e810101362d8432d87df0d0e450c3a3802301450326006815902ea2bfa04bca230136025c5b0409b801a026c04980350191026e0068c4b0d0a024c08c815902f231f404d815c8233003408c4159801a2fd208cc15d194e3a52064c0ef18f9028e2468c20812f03c4631409382ba003401b8a9e80ff003408040538c02014a03bc2c7045e26b462d4065926a281a006c945001a059c101891f02b9016638c8000809330bc0ae403f8bee1184049845a807b05640384013878e0002008c03506961a1434486830022073c0094011869600fc0e78049012a00f400840498d1a1a2c3428e150cd6064201fc68d0696073c01f8689039e1a0c34280350696004e1d0920d0026004201fc291012e064201ec68309aa0e0a01ac56f009200f401a803f03a500d6024803d07b61ac42b781d709f21434137816306e612142e38fcd1b6a070c051870f23d6016479180c900fe00d474d40599b6a01dc14b8e9b1ffe0904837404980021ac44c584f90bea0194039837902320124047805907ba2ff42a2417b897a00020bcc5f709ee028a0b7c54f002905ae444800080db2acc03686e5172501b60368b7502d612345c8416b82d62acc32d8b97000a0604005406d956601b40b789e280db17cc5cb816b00e601b4521827b163905be01d810302dd008e657923b0406008a0b5c16b1e5e2e620b7ce9502d7177c5cb403380660c120b0c0330ec5047e019811e82bf00cc24d41598066175a0a8c0330aed05260198598828b00cc5d0414180660a0a099c03312c5049601988b2824300cc4a5411b8066163208cc0330ad9045e019832a820b00cc3fe40cb8066032a070c03302c1035e0198390819b00cc31a40bb8066367a051c0331271027601981fa80f700cc1dc407780660a6a025c0330d4500560198652801b00fc00a804b09f601cc2db800100ee00940b786670fce00341a59199164a057c0e7835f182d01de019800d0696005427d85f30b6e15b46e181d70fc2192431f86470c9601c437383c114b201dc051887b013a097468385871bca24f4667859a80ef132c3628b5c809700fc0008945001a00542db815d0cd21f9c395804b140635dc53a817502de00e40ac8178809716dc33487e70e56003400a84cb17f235dc4e18175091e286a023c4f300e100fe00685ad0d3600fc00080e10b6a466201fc077019a00fc000816f2196012c3f3403f807e16dc01e81d7069202ec07f8d4b008e01ec1a88e5c817700fc2db86690fce1cac01e807704a20c3201ec03309f2075c35883490bee02bc01e80cb012a35cc701866b0436385201fc0330b6e1ac41a480770b5a02ec06685f7015e1f8403886690fce1cac39f803f057103362db89fc817716dc2d686690fca433c4fe86b1015e2ba44ed4077800216b457285bb0cd21fbc3c98af080eb424c11f8e7880e302ec038807700ea03bc1cb8b9a8177023403b80750ade033405d807700ea1abc1a581cf0636035c0a2818300c605ec6b940d589c20002066c03300ea01dc3578963017501c60a18aed000201c457040918b4a000203bc091001a01da048c0770b5a024403b85b70cd21fa40668655218a1f7a066c07700ea01cc00a82030b6e035430680cc81ab01dc2db86690fca433c03a815d15aa1234227884d1b1a0112066c0770b6e17d403a80cd00660d2c35881d71b861bac5a740cd80ea01cc04680bb86ca3022048c0771e5a1f948678fbf18d101de58080910066033403a80bb00ee303c2fa868501aa370c2468c6681d716e400040d5974631c42ff82df1be902ee03b8c0f0bd200cc5a88b0113a203342fa8075069a01dc60787f70fbe21bc8fa9143040602ec5d1848d18ce13e449c81d702fa0522066ca8d006e)) (q (ReplayFast.packedGroup 6 0x9ae0a1827083c70614118818d844604ba07dc185031a061407d807f00c103ee04084b900d203ec081819d8a86059207dc19d01f6042e824810b00c906765039049142d0186030820d0333042488c418583ae02020bad08d210e05d473b40f1833a39d2040c19901e2093c040818519ea09aa0d4c1e3034503c60e680f103a206a20f2c2df032906a60cc81e5035209dc2be827502ae349a13bc26b035306a42ea824f010302046a68184835306a40f2857d0102423a0d4d099153606a413b81490ba909e607780da838b03bc0e24277835235d20ccc185010245b40cc908e830b061404381571ced061684481791cf902060c280811cf909d60ab8e6684e709cc0ab81851d0d09ce7458081214d09c601d81030379065e32d8a670f56202435285ff032d09b632c865b006909ae0ab81851cf1007e547801e84cf34140b542658be61702131c1fd0212082a130c03b0212004c0bf40038006291a0d6c003035906960018b44801b0694006401f8006007a05cc0b900190976001923280df01bc006412b8256003212dc0032471027e04f800c82ab000c0aa4257800628d2129c6130019036e00180da826f04dc006425186520032127c0031a9109160018244849b000c929424b9a3a003209cc003027109261b1800c8483000c662423f8006120211bc00309d508b600182fe8457000c41e4229800624b2112c00312c9077600181dc8447000c698421f872e003210ecd21001908664d1800c8423000c35f420f91ba0032105c003110108260018870840f000c42b4205800636b2100c003114107fe479800c83fb000c3ee41fb9c5600320fcce41001907de0018e2883eb000c12441f38006493a0f6d11d001907a690d800c83cb19fc00641df80061fe20edc003069d075e267800c83ab19e400641d38cea00320e8c6ad0019073e337800c839b198400641cb8006279a0e2c003174d06fe0018bae837b000c4f541b380062ec201dc003007506560018b768317000c4f0418980062aba0c0c00316f505fe0018b7882fb000c4e24165800627a20b0c0031371054e0018368829b000c5d2414980060bba0a3c003157505060018ab8827f000c5d44135800627b2094c003175904962de800c8223000c174410f8cee0032086c67b001903c633e800c81c3000c51240dd8006292206bc0031495033e0018a3e819b000c52640b38ce60032052c0030b95025e0068003014901ee00185e90bbe2df2036c00d0bba342c4798a1e80d300444ff4065800601b2031cf31016501760b08d04809f00343568b291b090136001835b085d00f6001835b007500d600889c8805311640704027801a19bc2a780cc8037401c721817d20050046001803b00160c0c01c400b8016000c32b803b06b60442005c00d000600ec1ad800b15ca06040e38ae68017000c0a1803a8007003418d800d004e004409f801b037e000c25c805d001603bc81e8038804f0034008801b00061aec40b8027025200a2008c00d0022006c01e813f006a0d2435780cf000e03bc482403d801a04fc0df810300c100d60df8035020600f201ac00d027e00440df8035044203bc4df403d801a04fc0304035803600440df80371381006e00685190022006c01a80ef01ba06fc0268038806b1b940df401b801a006c28c801101de00d401e881519fe18947ad8109009d00f6006851900223d0465c87971c7205e47f74035801a03bc027800d037e006c28c830d0e621e2400184b912fa025c25684a70026125406e80690bba00d47908047180100d60778a8e8037003400d8519002206fc1068035007a03bc09f800d037e000c25c80fa807b2d044ff80dd007203c46134035801a06fc106801b0a32004406e8035007a040c01c80f1168100f60068011037e083428c80dd01de285a00dc00d0a3200440df865b000612e43578343007a083400d80dd00c2040c50b8d0b18bd018607780388037003401e80ef009e00340df820d0a321a1400184b90d5e0bd446881471f421cc40098789094e125400d8cdd00c2304200dc00d037e083404d801b10ca300201ec0ef007901860238124807b003428c8011037e000c25c803d027e00e462a830b142d00f601e81bf20a6003401e81bf000612e40de804f827e00e201ec00d10be167428c8011037e000c25c80dd01de00e40818a17140a179c08483871f1100d603281be804f054c1184011839e00340e28011004e0f6c2ab806100c5009e006834b0d5e00441cf80d5004e003442f80611a19009e00680d51b72069c6848d0508be2f0a008c00d00c60d2c35783a500220e7c01a8287004e05fc0c4812f03662bd419f8c04806b00340e2806306961abc1d2839f026a03fc086804f006a0a2401e921314e100f6006834b0d5e0e940318289007a00441cf82c30006035403081cb0cde01ec3288140806b00340e28063006a0d2c357839f06a206fc1528c8d027615ec0b2404f801a0d2c357839f00c604d408681c50022035c152804f191a0f6c059833301aa018403d85c081af0034031800306961abc1cf8135021a043c0e28011058e0b2413082390cde035c0a480d4826b06540c5812f026a0532031c00d027e0094006834b0d5e018a0e5c1cb034d043e00680190d5e0d2c1cf810f196a04ba0e2c00d0d5e0d2c0e283a5256e04fc0998c048397342406a403d801a) (q (ReplayFast.packedGroup 6 0x19401b81652092058409b826b010604d2013c26d17560572010c2df0281007e0ae80198bfe010200bc10302150056077808d0329003e0a28064801b0144688400783d2001a005c1d3000d000e08780068003001c0058003024a043c1ed816b0b0a003400780150002005c12d824f123a055c74283130246384200bc1571cd500560ab8e4c80030034001812500160f6c000823b0c3e3a72007c007001a000c087812500160f6c0b585851d2e40dc007823b20d9003e0038003001604941ed8001001a043c85c816b0b0a40dc15d8e9701a6015423682d3022243d412d824f123a415c13790a503ce3df485a85d306c21f32006c0070006043c092800b07b605ac2c28001004e021c0bc8e711ca63ac408890f5057e09bc7328f7d03ce3aa424e84a304b1002e001800b0c92192c006811f15bd002e003801f0016000c0e9810f039a008427b851b001e054c026805d04e5003e0038003024a007c0058021001e043c27b81d30a3616740e681bb02a600642fb802908ee00cc00b801504e60f041088131041500660038125001e074c087859d003200b404b804a805b0424680872f0f660cb2007c069006a08340074021803e002c00181250376077c0ee8223009200b409281cd01de17dc0228021035630bc081816d0e62011c384802902e600cc03c845d19fe154414e400b80060494005802d00b203bc02281031d2a177c0f5405981de06aa024c0030092013c092805901de337202cc007024a074c087859d0096066404b404f802226ea024c0030376049430e802d000e04940e9810f0bd61eac3a6925b040a012c02480c9012d002e0038003024a074c0dd80af0032002c16d804b842e0444025400b800e043c027800b0c3a0162027c04f02c1016627b8d99000e043c05c8c9901c1007e003800303a6007c10f8132803f001c00181d30196087c09280ef003d012e0cd821c804f0b7c130401782a605a40af400d801a001a001c007025a000a007c011006a00ec31089d4800707340ea81d10006003c0ee82230c22005c0e681d503a2000c013800f0446077434486110126046c2ca4049808a32640d54017839a21dc29980b0801f001c00181cd03aa1a54348822d024e048c8c881c9002e093c0f98d53001e0b143278595039a0754344811a802f07340ea869500061a440e8804902ee005c01382c7015a33ec0ff833d237a080c06083a3009608ac02c90670c4642aa025c05f00964304756824720ed005e0038127000607340ea86950d2208b4091804902ee023c07e8095039246440e885930b2e11f408a8509039a075434a8691045a03f406c833d1bd2080c2c985fb03a2005c59280b5195e019e6c58728802f016402f804b002d017e83386272155016602f8044809307340ea869500061a4415182c701b214cc0e681d50d2a000c34882a7020e086c02880490045012e0fe84bb045101260e681d50d2a1a4400182a7020e086c0288bc303a226cc0248d0501de00e40f28013038642ea001c1cd03aa0744088804901de000a024c04902ae059c73940499ce2019c83c40018afa000201fc03f009200ec0c581650bda0f3407940499baa00fa021c043007f05f401a80eb06b600fa021c20d011a27e201fc9c7139a004c021402f83ae0162016c0350dca01a200cc255040900560eb81d104ce146a000c00702d6043c0004007800e005400c8049005a170401f808b01a900b600380190092068200cc015000e06dc00c802d0b2a47ec08e87b5000100b600381cd003204343448015036e012c3eb811d017e00b200cc00700321f5c0d3800700320474126801504d2210a00ccc87002a06dc00380f701f21ed40a880d4802b001c00a82cd03e90056003806b039a00642bc8585190e00544b480bd01ca035200ac09d002a02f40534019800e00643eb811d017e0684016ccf503810066003806b039a043434a8689005a006401780f701f20cec08b80150a661ed40ba826301e101ae0da8006809700bc07b80f90f6a34140a881c080930fdc1fc802f017e047201fc0810272001c126824f023a25a41fc80f7034203540e7816e8063040c008402988b6041401f40278d2a1a4416381a3058249840d2400781de001c0138185006209242998125005206dc348855901820b3c67a81fa8063020401c804509720124025808d17fe00c4608404b89f602041a685f7012a321c0258a31016601d416381a88093044410b8cdd00063f8a018c1090b9e386a014c12b037206da003c027030a00a40248007135a205c44c807701f500a60138185010200a40998077016608e403a83010296093c1fd4029804e13ec643808102a601bc119881704621aec11788850182305401883fb0412081c06a809100d611640d780b30052012c0c3812e80df13ec643808100de032c04a85f7016636ec03a406f800e054c04084b90222022428e83011086081c2e082650aae2cfc16d806f20ba060c82d40fb81de08ac5884049811a03bc1138c12804f061407d80eb009205c40b18cb902720fdc0758171010212e4077819f01aa011401c8d3f0db6080c0168027045e08e20b1c0fb030a03ac0248171025e07741fc816282e307341248533024a1a4434481711ec101260c280fb01fe01241248533024a06dc3488559031a0392024c18501fe078c0038227009209ac0a38303139d) (ReplayFast.packedGroup 6 0x1000a049400480070a8600ec17a8003037a002c1734003843e000a005c5df0365000e0018001000a049400382df0389000e0008005024a001c00481c504f20dbc30b8df48003002c0ad800f000a16740008003011a004400680091b32385a008c00d05be03fc004865b1b1e006460c400b82b600142ce80030012003416f808d01da004432d80191832002c05b8b5a8023196c00c8a968007000c00980108017002c09040118022005a009c01500d2000c0068009002e006c00985e90155006e12281131b6d005e021803e8007000c0ce800300d2003407380088007003c0058017000a000c0008d84802f00142ce8061001100360ad800c802b0424004820d000a167488c400d8016001c0948001001a00140018d8501de0532006c08d02fd001e00a8017001a0d340ad8563044e006c342868b000e082c0638d648037003410f800b002a056c37f8017001a032c0bf848d0299005637f8017001a01cc2fa834d0ac6089c0638c8f04320052006c021002e002437f8601001a000c113803b0ac6007404c81e10036410a00ec03b0c0200342ce8227038e084400f81031b6e1eec7cf801c8043056c37f8009007605940818cdf037d007e008872b1b6d00762b885730c5e129c0ac84aa802f00241108017009e002437f81610206337c066401b82f6019200bc60102b6002417a8227192e005c11080dc802f0024110800b0012071c30082f5044e325c1038e31011a033a005c00b0009003e2e08004801303a40048017001a167409281470c0205742ef852d0c521f4c3de800f1ee1005e0a08009007605742f0807f021224ac3d787d103e1002600b8009028d005e2b182df00ae051a004c2df00760014092802102121674622800912560572004cd8b0f590016004800d000a080c6ea80170bfe00ca00bc0050012080c0338d00801b006c00f80050012080c01b8dd50076005c00680050012080c12080251932058200dc017000a0024101801d006e37540e3803b01ae06cc2ef8c99037a006c039818121be028c038401d801a0014004820306b600dc01d801d01b6035c0d985df193206f4039848d0301007600486bb0b4e180407a4017800a196c00482031f76001400482030bce177c00b8dd5037d005e0148023004e00140048203002e0074680401780e6005a014c027000a0024101821714ee3db40148d010e52007486781cd0a66028410a81ef078617ec35340298cb617748f34027800a009c01b8206804f003400286e5041608ac0118073091a0892011c00d000a196c00482031a021ccc39586870e9a177c011822b0422458c12e40238012080c0138004803b1ca486786a7000a196c39986870bbe1cac3a6861906ee07da006c005001a007427b865b0012080c1ad8d0100f6444a00ec253039a003427b80350009003601182530c7e0744002865b0012080c00e83450176219c2ee8cc30019007600e8027810a340200ec2530c8207f4114821f1a020844398873319321e2400e81930bba39bc10540238012080c0118005043e3404395874d22861ccc0e882530c7e085c0ed8d870cb61a1c870823f044a1d2a011c0230012094c1a88005040634040e687290e56433c3a686a7109a1d2c0fb40238012009c93b821518b6002466b811104a6073435d8005040600ac01880371baa0582002c00901de01140eb802306a200f40268659000a0032013c051005d00361298645042e32cc006802e804703bc0118044800b009c00f8029000a0572013c351004e00a4674835b01c1009e299809f0d221a5411e80a124ee0ce200fc0090bea07e410783af04a1006e09d8062802f084c2fa81f9246e083a004c0eb002e074412981cd0036009c01e804d00520024054835b03120fcc05780e08013005c12981cd0036009c014804d0c8a075c0e8801f028207b40ae8b250d3e002200fc01b004e00f432c82df003d00a61ad8146804f006c00b802384a607340e38543028d006e0148027002e094c0e6801b04160344104401b80520d44013801704a619140e681d703a2006c11b80af1dde32cc04c825f043e008c09e85550291008e0eb81b1005a031423d896f10ea008a016c1d703a2030c08081d90136149200dc029004e005c0888253039a075c09e80df00360d6c1024029804e005c12981cd00523ff41068039206208d48348201005900e644c802d80a642b2014c253039a029431e8242804f005c0e881d7049607b42f9869d0bba094c3208cc90cb602e401d83c10bba02ac12981cd032e075c4544017802e009c014865b05ea00b409b8cc900e600d41ad807b0076149c3fb811900c900d632d81c7183a385c60e814f036500b6014802d1c2e4134019c6e5037d00b601485e70bbe050c0df4029964a00b4014861d032100b60148017009a0d6c0a08cdb02ba17fc071807d031100a60138137164a07846228dcd1979009e00b8027004a05745928153009a17fc6d49168804f009c0a18240804f196c08880170f5620240128153006e081c834825700b6055200bc017008a009c01681ca804f00e402281031b6e3a54394872b0bba179c2ef90cf0e9a009c471814c804f07fc09f8f6b18f1005e0138017007600440164017804e005c014802d86b6385c2ef818f00d900a60138017035a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34457 : (runProg 6 (evenMask 217) (s34457,get4 s34457 0) p34457).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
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
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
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
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 54] [57] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h40 h46 h47 h56 h63 h64 h68 h76 h84 h90 h91 h100 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u104 := (R u40 Z2030 40)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s34457 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3878,Z7548,(R u1 Z4 1)⟩,⟨Z859,(R Z5016 u106 106),Z859,Z859⟩,⟨Z1821,(R Z5719 u107 107),Z1821,Z1821⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6748 u68 68),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z269,Z4236,(R (R Z7738 u28 28) u47 47),Z269⟩,⟨(R Z1102 u30 30),(R (R Z5281 u107 107) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2024 u104 104),Z5855,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3123,(R (R Z6846 u28 28) u68 68),Z3123,Z3123⟩⟩,⟨⟨Z450,Z4452,Z450,Z450⟩,⟨(R u121 Z1279 121),(R Z5395 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6180,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3451,Z6964,Z3451,Z3451⟩⟩,⟨⟨Z689,Z4627,Z689,Z689⟩,⟨Z1635,(R (R Z5608 u106 106) u107 107),Z1635,Z1635⟩,⟨Z2647,Z6488,Z2647,Z2647⟩,⟨Z3707,(R Z7235 u47 47),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4055,(R Z7591 u28 28),(R u65 Z25 65)⟩,⟨Z917,Z5049,Z917,Z917⟩,⟨Z1876,(R Z5748 u117 117),Z1876,Z1876⟩,⟨(R u56 (R u40 Z2890 40) 56),(R Z6772 u68 68),(R u56 (R u40 Z2890 40) 56),(R u56 (R u40 Z2890 40) 56)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4278 u90 90) u107 107),(R Z7768 u28 28),(R u7 Z304 7)⟩,⟨Z1125,(R Z5327 u90 90),Z1125,Z1125⟩,⟨Z2145,(R Z5976 u68 68),Z2145,Z2145⟩,⟨(R u126 Z3209 126),(R Z6865 u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4496 u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1461,Z5514,Z1461,Z1461⟩,⟨(R Z2504 u104 104),Z6260,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3527,Z7009,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z719 7),Z4668,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1656,(R Z5628 u117 117),Z1656,Z1656⟩,⟨(R u20 Z2670 20),Z6576,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3756,Z7308,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4087 u107 107),Z7628,(R u1 Z42 1)⟩,⟨(R u20 Z982 20),(R Z5237 u106 106),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1924,(R Z5774 u106 106),Z1924,Z1924⟩,⟨(R u121 Z2955 121),(R Z6802 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4371,(R Z7849 u47 47),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),(R (R Z5352 u90 90) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2247,(R Z6024 u68 68),Z2247,Z2247⟩,⟨Z3333,Z6890,Z3333,Z3333⟩⟩,⟨⟨Z606,(R Z4540 u117 117),Z606,Z606⟩,⟨Z1499,(R Z5545 u106 106),Z1499,Z1499⟩,⟨Z2566,Z6328,Z2566,Z2566⟩,⟨Z3593,(R Z7085 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R Z780 u12 12),Z4932,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1712,(R (R Z5659 u100 100) u117 117),Z1712,Z1712⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6652,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3801,Z7404,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4203,(R Z7695 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1054,Z5261,Z1054,Z1054⟩,⟨(R Z1974 u104 104),(R (R Z5807 u107 107) u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z3046 121),(R Z6821 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R Z4407 u117 117),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R (R Z5374 u90 90) u106 106),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨Z2332,Z6080,Z2332,Z2332⟩,⟨Z3385,Z6921,Z3385,Z3385⟩⟩,⟨⟨Z651,(R Z4583 u106 106),Z651,Z651⟩,⟨(R u63 (R u27 Z1572 27) 63),(R Z5582 u117 117),(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,⟨Z2612,(R Z6410 u28 28),Z2612,Z2612⟩,⟨Z3642,(R Z7135 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z814 1),Z4980,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1763 u106 106),(R (R Z5683 u100 100) u117 117),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u62 Z2777 62),(R Z6722 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3840,Z7506,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3882,Z7567,(R u1 Z12 1)⟩,⟨(R u20 Z875 20),(R Z5024 u107 107),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u40 Z1825 40),Z5725,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u63 Z2839 63),(R Z6752 u68 68),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z287,Z4248,(R Z7744 u28 28),Z287⟩,⟨Z1106,Z5287,Z1106,Z1106⟩,⟨(R u40 Z2041 40),Z5898,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u126 Z3195 126),(R Z6850 u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4464,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5401 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6200,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3456,Z6974,Z3456,Z3456⟩⟩,⟨⟨Z696,Z4643,Z696,Z696⟩,⟨Z1640,(R Z5612 u106 106),Z1640,Z1640⟩,⟨Z2655,Z6508,Z2655,Z2655⟩,⟨Z3713,(R (R Z7254 u28 28) u47 47),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4067,(R Z7596 u28 28),(R u65 Z29 65)⟩,⟨Z956,(R Z5197 u90 90),Z956,Z956⟩,⟨Z1894,(R (R Z5756 u106 106) u107 107),Z1894,Z1894⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6782 u68 68),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4286 u90 90),Z7780,(R u71 Z319 71)⟩,⟨Z1129,(R Z5335 u90 90),Z1129,Z1129⟩,⟨Z2160,(R Z5988 u68 68),Z2160,Z2160⟩,⟨(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64),(R Z6870 u68 68),(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4515 u106 106),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5519,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z6272,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3563,(R Z7024 u47 47),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z739 71),Z4688,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1663 1),(R Z5634 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u20 Z2675 20),Z6593,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3762,Z7323,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4095,Z7636,(R u65 Z67 65)⟩,⟨(R (R u20 Z991 20) u28 28),Z5241,(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨(R u40 Z1940 40),(R Z5781 u106 106),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u121 Z2959 121),(R (R Z6808 u28 28) u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4379,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),(R (R Z5356 u90 90) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2254,Z6036,Z2254,Z2254⟩,⟨Z3341,Z6894,Z3341,Z3341⟩⟩,⟨⟨Z621,(R (R Z4555 u106 106) u107 107),Z621,Z621⟩,⟨(R u126 Z1541 126),(R Z5554 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2584,Z6356,Z2584,Z2584⟩,⟨Z3613,Z7096,Z3613,Z3613⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z4942 u90 90) u106 106),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1724,(R (R Z5665 u100 100) u106 106),Z1724,Z1724⟩,⟨Z2723,(R Z6704 u47 47),Z2723,Z2723⟩,⟨Z3808,Z7417,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4212,Z7703,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1073 u117 117),Z5266,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5824 u117 117),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R (R (R Z3093 u28 28) u59 59) u64 64),(R Z6830 u68 68),(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4422 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5378 u90 90) u106 106) u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2344,Z6108,Z2344,Z2344⟩,⟨Z3412,(R Z6929 u47 47),Z3412,Z3412⟩⟩,⟨⟨Z657,(R Z4592 u107 107),Z657,Z657⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5590 u100 100),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2623,Z6424,Z2623,Z2623⟩,⟨Z3651,Z7154,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z827 1),Z4985,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1770,(R Z5691 u100 100),Z1770,Z1770⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6729 u68 68),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3860,Z7518,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3886,Z7576,(R u1 Z17 1)⟩,⟨Z897,Z5031,Z897,Z897⟩,⟨(R u40 Z1830 40),Z5732,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6756 u68 68),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z291,(R (R Z4266 u90 90) u100 100),(R (R Z7751 u28 28) u47 47),Z291⟩,⟨Z1114,Z5293,Z1114,Z1114⟩,⟨(R u40 Z2052 40),(R Z5956 u68 68),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u126 Z3201 126),(R Z6855 u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4478 u100 100) u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u27 Z1355 27),(R (R Z5408 u90 90) u117 117),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6224 u47 47),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3471,Z6983,Z3471,Z3471⟩⟩,⟨⟨Z702,Z4654,Z702,Z702⟩,⟨Z1646,(R Z5618 u107 107),Z1646,Z1646⟩,⟨Z2660,Z6532,Z2660,Z2660⟩,⟨Z3719,(R Z7275 u47 47),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4075 u100 100),Z7603,(R u65 Z33 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5204 u90 90) u117 117),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1899,(R Z5762 u106 106),Z1899,Z1899⟩,⟨(R u57 Z2946 57),(R (R Z6790 u47 47) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4295 u90 90),Z7799,(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),(R (R Z5342 u90 90) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2198,(R Z6000 u68 68),Z2198,Z2198⟩,⟨(R u126 Z3306 126),(R Z6880 u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z4520 u107 107),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1484,(R Z5525 u100 100),Z1484,Z1484⟩,⟨(R u57 Z2522 57),Z6296,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3569,Z7055,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z746 71),Z4704,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),(R Z5643 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z6620 u47 47),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3778,Z7330,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4108 u117 117),(R Z7651 u28 28),(R u65 Z71 65)⟩,⟨Z1032,(R (R Z5248 u100 100) u106 106),Z1032,Z1032⟩,⟨Z1957,(R (R Z5792 u107 107) u117 117),Z1957,Z1957⟩,⟨(R u121 Z2963 121),(R Z6812 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4388 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),(R (R Z5361 u90 90) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),Z6048,(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,⟨Z3355,Z6900,Z3355,Z3355⟩⟩,⟨⟨Z629,(R Z4564 u106 106),Z629,Z629⟩,⟨Z1553,Z5564,Z1553,Z1553⟩,⟨Z2590,Z6376,Z2590,Z2590⟩,⟨Z3617,(R Z7104 u47 47),Z3617,Z3617⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z4948 u90 90) u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1734,(R (R Z5670 u100 100) u106 106),Z1734,Z1734⟩,⟨Z2732,(R Z6713 u68 68),Z2732,Z2732⟩,⟨Z3827,Z7489,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4220 u107 107),Z7712,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,(R Z5271 u106 106),Z1077,Z1077⟩,⟨(R u7 Z1993 7),(R Z5833 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3107,(R Z6835 u68 68),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z421 65),(R Z4431 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5384 u90 90) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u126 Z2377 126),Z6128,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3420,Z6939,Z3420,Z3420⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4603 u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5594 u100 100) u117 117),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R Z2635 u59 59),Z6445,(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3668,(R Z7185 u47 47),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4993 u100 100) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,(R Z5700 u100 100),Z1788,Z1788⟩,⟨(R u62 Z2792 62),(R Z6737 u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3864,(R Z7524 u28 28),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3939 u107 107),Z7586,(R u65 Z21 65)⟩,⟨(R Z913 u84 84),Z5037,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u40 Z1835 40),(R Z5739 u117 117),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u56 Z2882 56),(R (R Z6761 u47 47) u68 68),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z295,(R Z4272 u90 90),(R (R Z7763 u28 28) u47 47),Z295⟩,⟨Z1119,Z5301,Z1119,Z1119⟩,⟨(R u57 Z2095 57),(R Z5962 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3205 126),(R (R Z6860 u47 47) u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u27 Z512 27),(R Z4487 u100 100),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z5510,(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨Z2490,Z6244,Z2490,Z2490⟩,⟨Z3512,(R Z6994 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z707 7),(R Z4659 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1652,(R Z5623 u107 107),Z1652,Z1652⟩,⟨Z2664,(R (R Z6560 u28 28) u47 47),Z2664,Z2664⟩,⟨Z3737,Z7295,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4082 u106 106),Z7614,(R u1 Z38 1)⟩,⟨(R u20 Z974 20),Z5228,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1920 u117 117),(R Z5768 u106 106),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2950 121),(R (R Z6796 u28 28) u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4300 u90 90) u117 117),Z7814,(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),(R Z5346 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2242,(R Z6008 u68 68),Z2242,Z2242⟩,⟨Z3320,Z6886,Z3320,Z3320⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z4528,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1495,Z5535,Z1495,Z1495⟩,⟨(R u121 Z2547 121),(R Z6312 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3575,Z7070,Z3575,Z3575⟩⟩,⟨⟨Z754,Z4924,Z754,Z754⟩,⟨(R u65 Z1700 65),(R (R Z5654 u100 100) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6632,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3784,(R (R Z7359 u28 28) u47 47),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4191 u90 90),(R Z7688 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,(R Z5252 u100 100),Z1046,Z1046⟩,⟨Z1969,(R (R Z5798 u107 107) u117 117),Z1969,Z1969⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6817 u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4400,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u20 Z1193 20),(R Z5367 u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6068,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3375,Z6910,Z3375,Z3375⟩⟩,⟨⟨Z646,(R (R Z4574 u106 106) u117 117),Z646,Z646⟩,⟨(R u27 Z1558 27),Z5570,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2607,Z6400,Z2607,Z2607⟩,⟨Z3632,Z7126,Z3632,Z3632⟩⟩,⟨⟨(R u76 Z802 76),Z4972,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1757,(R (R Z5675 u100 100) u107 107),Z1757,Z1757⟩,⟨(R Z2743 u61 61),(R Z6717 u68 68),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3833,Z7499,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z247,Z4227,Z7728,Z247⟩,⟨(R Z1097 u30 30),(R Z5277 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2019 71),(R Z5843 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3118,(R (R Z6841 u28 28) u68 68),Z3118,Z3118⟩⟩,⟨⟨(R u65 Z428 65),Z4442,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1244 57),(R Z5390 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2390 126),(R Z6160 u47 47),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3441,Z6952,Z3441,Z3441⟩⟩,⟨⟨Z681,(R Z4614 u107 107),Z681,Z681⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5602,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2643,Z6460,Z2643,Z2643⟩,⟨Z3689,Z7220,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z851 65),Z5006,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5713 u106 106) u117 117),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6741 u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3874,(R Z7530 u28 28),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,Z7550,(R u1 Z5 1)⟩,⟨Z864,(R (R Z5017 u106 106) u117 117),Z864,Z864⟩,⟨Z1822,(R Z5720 u107 107),Z1822,Z1822⟩,⟨(R u56 Z2832 56),(R Z6749 u68 68),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z270,(R Z4239 u117 117),(R Z7739 u28 28),Z270⟩,⟨Z1103,(R Z5283 u107 107),Z1103,Z1103⟩,⟨(R u40 Z2035 40),(R Z5858 u117 117),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6847 u28 28) u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z459,(R Z4455 u117 117),Z459,Z459⟩,⟨(R u121 Z1280 121),(R Z5397 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2449 u107 107),Z6184,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3452,Z6965,Z3452,Z3452⟩⟩,⟨⟨Z692,Z4631,Z692,Z692⟩,⟨Z1637,(R Z5609 u106 106),Z1637,Z1637⟩,⟨Z2648,Z6492,Z2648,Z2648⟩,⟨Z3708,(R Z7238 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4056,(R Z7593 u28 28),(R u65 Z26 65)⟩,⟨(R u27 (R u20 Z919 20) 27),(R Z5052 u117 117),(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,⟨Z1879,(R (R Z5753 u106 106) u107 107),Z1879,Z1879⟩,⟨(R u56 Z2891 56),(R Z6773 u68 68),(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4279 u90 90) u107 107),Z7769,(R u7 Z316 7)⟩,⟨Z1126,(R (R Z5328 u90 90) u100 100),Z1126,Z1126⟩,⟨Z2151,(R Z5977 u68 68),Z2151,Z2151⟩,⟨(R u126 Z3210 126),(R (R Z6866 u47 47) u68 68),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4499 u100 100) u117 117),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5515,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2505 u104 104),Z6264,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3528,Z7014,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z722 7),Z4676,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1657,Z5630,Z1657,Z1657⟩,⟨(R u56 Z2671 56),Z6580,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3758,Z7309,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4088 u107 107),Z7629,(R u1 Z43 1)⟩,⟨(R u20 Z983 20),(R Z5238 u107 107),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u40 Z1925 40),(R (R Z5775 u106 106) u117 117),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u121 Z2956 121),(R Z6804 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4372,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5353 u90 90) u100 100) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2248,(R Z6028 u68 68),Z2248,Z2248⟩,⟨Z3335,(R Z6891 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z609,Z4547,Z609,Z609⟩,⟨(R u126 Z1530 126),(R Z5546 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2576,(R Z6340 u47 47),Z2576,Z2576⟩,⟨Z3594,Z7088,Z3594,Z3594⟩⟩,⟨⟨(R Z781 u12 12),(R Z4933 u117 117),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1714,(R Z5661 u100 100),Z1714,Z1714⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z6664 u47 47),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3803,Z7411,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4205 u100 100),(R Z7696 u28 28),(R u20 Z160 20)⟩,⟨Z1060,Z5262,Z1060,Z1060⟩,⟨Z1975,(R (R Z5812 u107 107) u117 117),Z1975,Z1975⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z6822 u68 68),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨Z387,(R Z4408 u117 117),Z387,Z387⟩,⟨Z1210,(R (R Z5375 u90 90) u106 106),Z1210,Z1210⟩,⟨Z2336,(R Z6092 u47 47),Z2336,Z2336⟩,⟨Z3386,Z6923,Z3386,Z3386⟩⟩,⟨⟨Z652,(R Z4584 u106 106),Z652,Z652⟩,⟨Z1581,(R Z5587 u100 100),Z1581,Z1581⟩,⟨Z2613,(R Z6412 u28 28),Z2613,Z2613⟩,⟨Z3644,(R Z7136 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z817 1),(R Z4982 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1764 u100 100) u106 106),(R Z5687 u100 100),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨(R u62 Z2780 62),(R Z6723 u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3854,(R Z7512 u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3883,(R Z7568 u28 28),(R u1 Z14 1)⟩,⟨(R u20 Z877 20),(R (R Z5025 u107 107) u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1827,Z5727,Z1827,Z1827⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6753 u68 68),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z288,(R Z4259 u90 90),(R (R Z7745 u28 28) u47 47),Z288⟩,⟨Z1108,(R Z5288 u117 117),Z1108,Z1108⟩,⟨(R u56 (R u40 Z2042 40) 56),Z5902,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u126 Z3197 126),(R Z6852 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4470 u100 100),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1312 u28 28),(R Z5403 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6206,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3458,Z6976,Z3458,Z3458⟩⟩,⟨⟨Z699,Z4644,Z699,Z699⟩,⟨Z1642,(R (R Z5613 u106 106) u117 117),Z1642,Z1642⟩,⟨Z2656,Z6512,Z2656,Z2656⟩,⟨Z3715,(R Z7255 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4068,Z7598,(R u65 Z30 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5200 u90 90),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1895,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1895,Z1895⟩,⟨(R u57 Z2935 57),(R (R Z6783 u28 28) u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4288 u90 90),(R Z7794 u47 47),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),(R (R Z5336 u90 90) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2161 u46 46),(R (R Z5990 u28 28) u68 68),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z6871 u47 47) u68 68),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4516 u106 106),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1475,(R Z5521 u100 100),Z1475,Z1475⟩,⟨(R u57 Z2512 57),(R Z6284 u47 47),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3564,(R Z7031 u47 47),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z740 71),(R Z4695 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1666 1),Z5636,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u20 Z2676 20),Z6600,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3763,Z7325,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4096,(R Z7643 u28 28),(R u65 Z68 65)⟩,⟨(R (R u20 Z992 20) u28 28),Z5242,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R Z1949 u46 46),(R (R Z5784 u106 106) u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2960 121),(R Z6809 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4383 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),(R (R Z5357 u90 90) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2256,Z6037,Z2256,Z2256⟩,⟨Z3351,Z6895,Z3351,Z3351⟩⟩,⟨⟨Z623,(R (R Z4556 u106 106) u107 107),Z623,Z623⟩,⟨(R u126 Z1542 126),(R (R Z5555 u107 107) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2585,Z6360,Z2585,Z2585⟩,⟨Z3614,(R Z7097 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z788,(R Z4944 u90 90),Z788,Z788⟩,⟨Z1726,(R (R Z5666 u100 100) u106 106),Z1726,Z1726⟩,⟨Z2725,(R Z6708 u47 47),Z2725,Z2725⟩,⟨Z3809,Z7461,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4214 u106 106),Z7705,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1074 u117 117),(R (R Z5268 u106 106) u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5826,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),(R Z6831 u68 68),(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4423 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5380 u90 90) u106 106),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2345,Z6116,Z2345,Z2345⟩,⟨Z3413,Z6931,Z3413,Z3413⟩⟩,⟨⟨Z663,(R Z4594 u107 107),Z663,Z663⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5591 u100 100),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2625,Z6428,Z2625,Z2625⟩,⟨Z3661,Z7156,Z3661,Z3661⟩⟩,⟨⟨(R u1 Z828 1),Z4986,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1773,(R (R Z5694 u100 100) u117 117),Z1773,Z1773⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6731 u68 68),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3861,Z7520,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3911 u90 90),(R Z7578 u28 28),(R u1 Z18 1)⟩,⟨Z909,(R Z5032 u117 117),Z909,Z909⟩,⟨(R u40 Z1831 40),Z5733,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6757 u68 68),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z292,(R (R Z4267 u90 90) u100 100),(R Z7752 u28 28),Z292⟩,⟨Z1115,(R Z5294 u117 117),Z1115,Z1115⟩,⟨Z2083,(R Z5958 u68 68),Z2083,Z2083⟩,⟨(R u126 Z3202 126),(R Z6856 u68 68),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z493,(R (R Z4480 u100 100) u107 107),Z493,Z493⟩,⟨(R u27 Z1358 27),(R Z5410 u90 90),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2481,Z6232,Z2481,Z2481⟩,⟨Z3472,Z6985,Z3472,Z3472⟩⟩,⟨⟨Z703,Z4655,Z703,Z703⟩,⟨Z1649,(R Z5619 u107 107),Z1649,Z1649⟩,⟨Z2661,(R Z6536 u28 28),Z2661,Z2661⟩,⟨Z3722,Z7276,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4076 u100 100),Z7604,(R u65 Z34 65)⟩,⟨(R Z969 u91 91),(R Z5206 u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1902,(R Z5763 u106 106),Z1902,Z1902⟩,⟨(R u57 Z2947 57),(R Z6791 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4296 u90 90),Z7801,(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R (R Z5343 u90 90) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2204,(R Z6001 u68 68),Z2204,Z2204⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z6881 u47 47) u68 68),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z595 76),Z4523,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1485,(R Z5526 u100 100),Z1485,Z1485⟩,⟨(R u121 Z2535 121),Z6300,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3570,Z7056,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z748 71),(R Z4714 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1694 65),Z5645,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u20 Z2681 20),Z6622,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3780,Z7337,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z88,Z4114,Z7654,Z88⟩,⟨Z1038,(R (R Z5249 u100 100) u107 107),Z1038,Z1038⟩,⟨Z1959,(R Z5794 u107 107),Z1959,Z1959⟩,⟨(R u121 Z2964 121),(R Z6814 u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4391,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1182,(R (R Z5363 u90 90) u106 106),Z1182,Z1182⟩,⟨Z2295,Z6052,Z2295,Z2295⟩,⟨Z3359,Z6901,Z3359,Z3359⟩⟩,⟨⟨Z631,(R Z4566 u106 106),Z631,Z631⟩,⟨(R u27 Z1554 27),Z5566,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2598,Z6380,Z2598,Z2598⟩,⟨Z3618,Z7105,Z3618,Z3618⟩⟩,⟨⟨Z798,Z4966,Z798,Z798⟩,⟨Z1735,(R (R Z5672 u100 100) u107 107),Z1735,Z1735⟩,⟨Z2735,(R Z6714 u68 68),Z2735,Z2735⟩,⟨Z3828,Z7490,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4223,Z7714,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R Z5272 u106 106),Z1079,Z1079⟩,⟨(R u7 Z1996 7),Z5838,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3114,(R Z6837 u68 68),Z3114,Z3114⟩⟩,⟨⟨(R u65 Z422 65),(R Z4434 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R (R Z5385 u90 90) u107 107),Z1235,Z1235⟩,⟨(R u126 Z2382 126),Z6136,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3424,Z6940,Z3424,Z3424⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4606 u107 107) u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1606,(R Z5598 u106 106),Z1606,Z1606⟩,⟨(R Z2638 u59 59),Z6448,(R Z2638 u59 59),(R Z2638 u59 59)⟩,⟨Z3670,Z7203,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z845 65),(R Z4996 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5703 u100 100) u117 117),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u126 Z2815 126),(R (R Z6738 u28 28) u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3866,(R Z7527 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3947,(R Z7588 u28 28),(R u65 Z22 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5038 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u40 Z1836 40),Z5741,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u56 (R u40 Z2884 40) 56),(R Z6762 u68 68),(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩⟩,⟨⟨Z296,(R (R Z4274 u90 90) u106 106),(R Z7765 u28 28),Z296⟩,⟨Z1121,(R Z5303 u117 117),Z1121,Z1121⟩,⟨(R u121 Z2126 121),(R Z5964 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3206 126),(R Z6861 u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4488 u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u76 Z1439 76),(R Z5511 u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2501 u104 104),Z6248,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3519,(R Z6995 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z710 7),(R Z4660 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1653,Z5625,Z1653,Z1653⟩,⟨Z2665,(R Z6565 u28 28),Z2665,Z2665⟩,⟨Z3738,Z7298,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4083 u106 106),(R Z7615 u47 47),(R u1 Z39 1)⟩,⟨(R u20 Z976 20),(R Z5231 u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1921 u117 117),(R Z5769 u106 106),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2951 121),(R Z6797 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4305 u90 90),(R Z7815 u47 47),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),(R Z5347 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2243,(R Z6016 u68 68),Z2243,Z2243⟩,⟨Z3321,Z6887,Z3321,Z3321⟩⟩,⟨⟨Z599,Z4535,Z599,Z599⟩,⟨Z1496,Z5537,Z1496,Z1496⟩,⟨(R u121 Z2548 121),Z6316,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3579,(R Z7072 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z758,(R Z4927 u106 106),Z758,Z758⟩,⟨(R u65 Z1701 65),(R Z5655 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u20 Z2686 20),(R Z6644 u47 47),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3786,Z7370,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4192 u90 90),(R Z7689 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1047,(R Z5253 u100 100),Z1047,Z1047⟩,⟨(R Z1971 u104 104),(R Z5800 u107 107),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6818 u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4403,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5369 u90 90) u117 117),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6072,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3376,Z6918,Z3376,Z3376⟩⟩,⟨⟨Z647,(R (R Z4575 u106 106) u117 117),Z647,Z647⟩,⟨(R u63 (R u27 Z1560 27) 63),(R Z5573 u117 117),(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨Z2608,Z6404,Z2608,Z2608⟩,⟨Z3633,(R Z7129 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u76 Z803 76),Z4973,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R (R Z5676 u100 100) u107 107) u117 117),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R Z2744 u61 61),(R Z6718 u68 68),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3835,Z7501,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z265,Z4228,Z7729,Z265⟩,⟨(R Z1098 u30 30),(R Z5278 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2021 71),Z5845,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3119,(R (R Z6842 u28 28) u68 68),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z430 65),Z4443,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5391 u90 90),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u126 Z2394 126),Z6168,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3443,Z6959,Z3443,Z3443⟩⟩,⟨⟨Z683,(R Z4615 u107 107),Z683,Z683⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5603,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2644,Z6468,Z2644,Z2644⟩,⟨Z3690,(R Z7224 u47 47),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z853 65),Z5007,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1817 u107 107),(R Z5715 u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2825,(R Z6744 u68 68),Z2825,Z2825⟩,⟨Z3875,Z7532,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,(R Z7561 u47 47),(R u1 Z6 1)⟩,⟨(R u20 Z866 20),(R Z5022 u107 107),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u40 Z1823 40),(R (R Z5721 u107 107) u117 117),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z6750 u68 68),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z271,(R Z4240 u117 117),(R Z7740 u28 28),Z271⟩,⟨Z1104,Z5285,Z1104,Z1104⟩,⟨(R u56 (R u40 Z2036 40) 56),(R Z5864 u117 117),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6848 u68 68),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z460,Z4462,Z460,Z460⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5398 u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6188,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3454,(R Z6972 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z693,(R Z4635 u117 117),Z693,Z693⟩,⟨Z1638,(R Z5610 u106 106),Z1638,Z1638⟩,⟨Z2649,(R Z6496 u28 28),Z2649,Z2649⟩,⟨Z3710,Z7241,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4059 u90 90),(R (R Z7594 u28 28) u47 47),(R u65 Z27 65)⟩,⟨(R u27 (R u20 Z922 20) 27),(R Z5195 u90 90),(R u27 (R u20 Z922 20) 27),(R u27 (R u20 Z922 20) 27)⟩,⟨Z1888,(R (R Z5754 u106 106) u107 107),Z1888,Z1888⟩,⟨(R u56 (R u40 Z2894 40) 56),(R Z6779 u68 68),(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4283 u90 90),Z7772,(R u7 Z317 7)⟩,⟨Z1127,(R Z5332 u90 90),Z1127,Z1127⟩,⟨(R Z2157 u46 46),(R Z5980 u68 68),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64),(R Z6867 u68 68),(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4500 u100 100) u117 117),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5516,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2506 u104 104),Z6266,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3531,Z7018,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z733 71),(R Z4679 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1658,Z5632,Z1658,Z1658⟩,⟨(R u56 Z2672 56),Z6588,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3759,Z7320,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4091,Z7632,(R u1 Z44 1)⟩,⟨(R u20 Z986 20),Z5239,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u40 Z1928 40),(R Z5777 u106 106),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u121 Z2957 121),(R Z6806 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z334,(R Z4375 u100 100),Z334,Z334⟩,⟨(R u71 Z1165 71),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2250,Z6030,Z2250,Z2250⟩,⟨Z3337,Z6892,Z3337,Z3337⟩⟩,⟨⟨Z615,Z4548,Z615,Z615⟩,⟨(R u126 Z1535 126),(R (R Z5547 u106 106) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2581,Z6348,Z2581,Z2581⟩,⟨Z3595,(R Z7092 u47 47),Z3595,Z3595⟩⟩,⟨⟨(R Z783 u12 12),(R Z4939 u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1720,(R (R (R Z5663 u100 100) u106 106) u107 107),Z1720,Z1720⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6666,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3805,(R Z7413 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4206 u100 100),Z7698,(R Z163 u12 12)⟩,⟨Z1070,Z5263,Z1070,Z1070⟩,⟨(R Z1976 u104 104),(R Z5819 u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3071,(R Z6825 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z389 1),Z4415,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1222,(R (R Z5376 u90 90) u106 106),Z1222,Z1222⟩,⟨Z2339,Z6100,Z2339,Z2339⟩,⟨Z3388,Z6925,Z3388,Z3388⟩⟩,⟨⟨Z653,(R Z4590 u107 107),Z653,Z653⟩,⟨Z1582,(R (R Z5588 u100 100) u106 106),Z1582,Z1582⟩,⟨Z2619,Z6416,Z2619,Z2619⟩,⟨Z3645,Z7145,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z821 1),Z4983,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1765,(R Z5688 u100 100),Z1765,Z1765⟩,⟨(R u62 Z2781 62),(R Z6724 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3858,Z7513,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3884,Z7572,(R u1 Z15 1)⟩,⟨(R u20 Z879 20),Z5029,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1828,(R Z5728 u117 117),Z1828,Z1828⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z6754 u28 28) u68 68),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z289,(R Z4260 u90 90),(R Z7746 u28 28),Z289⟩,⟨Z1110,Z5290,Z1110,Z1110⟩,⟨(R u56 (R u40 Z2044 40) 56),Z5930,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u126 Z3198 126),(R (R Z6853 u47 47) u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4474 u100 100) u106 106),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5404 u90 90) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2454,Z6208,Z2454,Z2454⟩,⟨Z3469,(R Z6979 u47 47),Z3469,Z3469⟩⟩,⟨⟨Z700,Z4650,Z700,Z700⟩,⟨Z1643,(R Z5615 u106 106),Z1643,Z1643⟩,⟨Z2658,(R Z6524 u47 47),Z2658,Z2658⟩,⟨Z3716,Z7265,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4071,Z7601,(R u65 Z31 65)⟩,⟨(R Z966 u84 84),(R Z5201 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1897,(R (R Z5759 u106 106) u107 107),Z1897,Z1897⟩,⟨(R u57 Z2936 57),(R Z6785 u68 68),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4291 u90 90),Z7796,(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),(R (R Z5340 u90 90) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2162 u46 46),(R (R Z5992 u28 28) u68 68),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3302 126),(R (R Z6878 u47 47) u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4518 u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1476,(R (R Z5522 u100 100) u106 106),Z1476,Z1476⟩,⟨(R u57 Z2518 57),Z6289,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3566,Z7037,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z742 71),(R Z4696 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),Z5638,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2677 56),Z6602,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3775,Z7326,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4103,(R Z7646 u28 28),(R u65 Z69 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5243 u117 117),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1955,(R Z5789 u107 107),Z1955,Z1955⟩,⟨(R u121 Z2961 121),(R Z6810 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4386 u107 107),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u71 Z1172 71),(R (R Z5358 u90 90) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2259,Z6040,Z2259,Z2259⟩,⟨Z3352,(R Z6898 u47 47),Z3352,Z3352⟩⟩,⟨⟨Z625,(R Z4559 u106 106),Z625,Z625⟩,⟨(R u126 Z1546 126),Z5561,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2586,(R Z6364 u28 28),Z2586,Z2586⟩,⟨Z3615,Z7100,Z3615,Z3615⟩⟩,⟨⟨(R u76 Z795 76),(R Z4946 u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1729,(R (R Z5667 u100 100) u106 106),Z1729,Z1729⟩,⟨Z2726,Z6709,Z2726,Z2726⟩,⟨Z3823,Z7466,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4215 u106 106),Z7708,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1075 u117 117),(R Z5269 u106 106),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5828 u117 117),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z3102,(R Z6832 u68 68),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z415 65),Z4427,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1232 u120 120),(R (R Z5382 u90 90) u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2346,Z6120,Z2346,Z2346⟩,⟨Z3415,Z6934,Z3415,Z3415⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4595 u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1603 u127 127),(R Z5592 u100 100),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2632,(R Z6440 u47 47),Z2632,Z2632⟩,⟨Z3663,Z7173,Z3663,Z3663⟩⟩,⟨⟨(R u1 Z830 1),(R Z4987 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1779,(R Z5696 u100 100),Z1779,Z1779⟩,⟨(R u62 Z2789 62),(R Z6733 u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3862,(R Z7522 u28 28),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3927 u100 100),Z7581,(R u65 Z19 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5034,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1833,(R Z5734 u117 117),Z1833,Z1833⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6758 u68 68),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z293,(R (R Z4268 u90 90) u100 100),(R Z7753 u28 28),Z293⟩,⟨Z1116,Z5296,Z1116,Z1116⟩,⟨(R u57 Z2086 57),(R Z5960 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3203 126),(R Z6857 u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z506,(R Z4483 u100 100),Z506,Z506⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R Z5413 u90 90) u117 117),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨Z2486,Z6236,Z2486,Z2486⟩,⟨Z3475,(R Z6992 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z704,Z4656,Z704,Z704⟩,⟨Z1650,(R Z5620 u107 107),Z1650,Z1650⟩,⟨Z2662,(R Z6544 u28 28),Z2662,Z2662⟩,⟨Z3733,(R Z7287 u47 47),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4079,Z7605,(R u1 Z36 1)⟩,⟨(R u20 Z971 20),Z5222,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1908,(R (R Z5764 u106 106) u117 117),Z1908,Z1908⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),(R Z6793 u68 68),(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4298 u90 90) u117 117),Z7804,(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),(R Z5344 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2210 u47 47) u59 59),(R Z6002 u68 68),(R (R Z2210 u47 47) u59 59),(R (R Z2210 u47 47) u59 59)⟩,⟨Z3317,Z6884,Z3317,Z3317⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z4524,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1487,(R Z5527 u100 100),Z1487,Z1487⟩,⟨(R u121 Z2541 121),Z6304,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3572,(R Z7058 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z749 71),(R Z4715 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),(R Z5648 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2683 56),Z6624,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3782,Z7346,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4115,Z7659,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1041,(R Z5250 u100 100),Z1041,Z1041⟩,⟨Z1960,(R Z5796 u107 107),Z1960,Z1960⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6815 u47 47) u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4396,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5365 u90 90),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2313,Z6056,Z2313,Z2313⟩,⟨Z3372,Z6902,Z3372,Z3372⟩⟩,⟨⟨Z632,(R Z4570 u106 106),Z632,Z632⟩,⟨Z1555,Z5567,Z1555,Z1555⟩,⟨Z2599,(R Z6392 u47 47),Z2599,Z2599⟩,⟨Z3619,(R Z7115 u47 47),Z3619,Z3619⟩⟩,⟨⟨Z799,(R Z4969 u106 106),Z799,Z799⟩,⟨Z1736,(R (R Z5673 u100 100) u107 107),Z1736,Z1736⟩,⟨(R Z2740 u61 61),(R Z6715 u68 68),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3829,(R Z7491 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4224,Z7716,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R (R Z5273 u106 106) u117 117),Z1082,Z1082⟩,⟨(R u71 Z2016 71),(R Z5839 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3115,(R (R Z6839 u28 28) u68 68),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z424 65),(R Z4435 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u126 Z2384 126),Z6144,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3425,(R Z6949 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z679,(R (R Z4607 u107 107) u117 117),Z679,Z679⟩,⟨Z1614,(R Z5599 u107 107),Z1614,Z1614⟩,⟨Z2640,Z6452,Z2640,Z2640⟩,⟨Z3675,(R Z7217 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z847 65),(R Z4997 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1814 u100 100),(R Z5710 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 Z2816 126),(R Z6739 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3868,(R (R Z7528 u28 28) u47 47),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3966,(R Z7589 u28 28),(R u65 Z23 65)⟩,⟨(R Z915 u90 90),(R Z5043 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u40 Z1837 40),(R Z5743 u117 117),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u56 Z2885 56),(R Z6764 u68 68),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z297,(R (R Z4275 u90 90) u106 106),(R (R Z7766 u28 28) u47 47),Z297⟩,⟨Z1123,Z5305,Z1123,Z1123⟩,⟨(R u121 Z2128 121),(R Z5968 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3207 126),(R Z6862 u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4490 u100 100),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5512 u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2502 u104 104),Z6252,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3522,(R Z7000 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z713 7),Z4666,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1654,Z5626,Z1654,Z1654⟩,⟨Z2666,(R Z6568 u28 28),Z2666,Z2666⟩,⟨Z3739,Z7300,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4084 u106 106),Z7616,(R u1 Z40 1)⟩,⟨(R u20 Z977 20),(R Z5235 u100 100),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1922 u117 117),(R (R Z5770 u106 106) u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2953 121),(R Z6798 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4307 u90 90),Z7828,(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),(R (R Z5348 u90 90) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2244,(R (R Z6020 u47 47) u68 68),Z2244,Z2244⟩,⟨Z3323,Z6888,Z3323,Z3323⟩⟩,⟨⟨Z602,(R Z4537 u117 117),Z602,Z602⟩,⟨Z1497,(R Z5538 u117 117),Z1497,Z1497⟩,⟨Z2560,Z6320,Z2560,Z2560⟩,⟨Z3589,Z7073,Z3589,Z3589⟩⟩,⟨⟨Z774,Z4929,Z774,Z774⟩,⟨(R u65 Z1703 65),(R Z5657 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2694,Z6646,Z2694,Z2694⟩,⟨Z3787,Z7379,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4199,(R Z7690 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,(R (R Z5254 u100 100) u117 117),Z1049,Z1049⟩,⟨(R Z1972 u104 104),(R Z5802 u107 107),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6819 u28 28) u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4404,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u56 Z1197 56),(R Z5371 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6074,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3382,Z6919,Z3382,Z3382⟩⟩,⟨⟨Z649,(R (R Z4576 u106 106) u117 117),Z649,Z649⟩,⟨(R u27 Z1564 27),(R Z5577 u117 117),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2610,Z6408,Z2610,Z2610⟩,⟨Z3635,(R Z7130 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z808,(R Z4975 u117 117),Z808,Z808⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5678 u100 100) u107 107),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2772,(R Z6720 u68 68),Z2772,Z2772⟩,⟨Z3837,(R Z7502 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z267,Z4231,(R Z7733 u28 28),Z267⟩,⟨(R Z1100 u30 30),(R Z5279 u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2022 71),(R Z5848 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3120,(R (R Z6844 u28 28) u68 68),Z3120,Z3120⟩⟩,⟨⟨Z436,Z4447,Z436,Z436⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z5392 u90 90),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2429,Z6172,Z2429,Z2429⟩,⟨Z3445,(R Z6961 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z686,(R Z4616 u107 107),Z686,Z686⟩,⟨Z1633,(R Z5604 u117 117),Z1633,Z1633⟩,⟨Z2645,Z6472,Z2645,Z2645⟩,⟨Z3691,Z7231,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z854 65),(R Z5008 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u40 Z1819 40),(R Z5717 u107 107),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u56 Z2826 56),(R (R Z6745 u47 47) u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3876,Z7537,Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3881,Z7562,(R u1 Z7 1)⟩,⟨Z873,(R Z5023 u107 107),Z873,Z873⟩,⟨(R u40 Z1824 40),(R Z5723 u107 107),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u63 Z2836 63),(R Z6751 u68 68),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z272,Z4247,(R Z7741 u28 28),Z272⟩,⟨Z1105,Z5286,Z1105,Z1105⟩,⟨(R u56 (R u40 Z2038 40) 56),Z5878,(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z6849 u68 68),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),Z4463,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5399 u90 90) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2451 u127 127),Z6192,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3455,Z6973,Z3455,Z3455⟩⟩,⟨⟨Z695,(R Z4636 u117 117),Z695,Z695⟩,⟨Z1639,(R Z5611 u106 106),Z1639,Z1639⟩,⟨Z2651,Z6500,Z2651,Z2651⟩,⟨Z3712,(R Z7250 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4060 u90 90),(R Z7595 u28 28),(R u65 Z28 65)⟩,⟨(R u27 (R u20 Z926 20) 27),(R (R Z5196 u90 90) u100 100),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨Z1893,(R (R Z5755 u106 106) u107 107),Z1893,Z1893⟩,⟨(R u56 (R u40 Z2897 40) 56),(R Z6780 u68 68),(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4284 u90 90),Z7778,(R u71 Z318 71)⟩,⟨Z1128,(R Z5333 u90 90),Z1128,Z1128⟩,⟨(R Z2159 u46 46),(R Z5984 u68 68),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z6868 u68 68),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4506 u100 100),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5517 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2507,Z6268,Z2507,Z2507⟩,⟨Z3534,Z7020,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z736 71),Z4687,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1659,Z5633,Z1659,Z1659⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z6592 u47 47),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3760,(R Z7322 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4094,(R Z7633 u28 28),(R u65 Z66 65)⟩,⟨(R u20 Z989 20),Z5240,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u40 Z1937 40),(R (R Z5779 u106 106) u117 117),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u121 Z2958 121),(R Z6807 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4376 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),(R (R Z5355 u90 90) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2253,Z6032,Z2253,Z2253⟩,⟨Z3339,Z6893,Z3339,Z3339⟩⟩,⟨⟨Z620,(R (R Z4554 u106 106) u107 107),Z620,Z620⟩,⟨(R u126 Z1536 126),(R Z5552 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2582,Z6352,Z2582,Z2582⟩,⟨Z3596,Z7095,Z3596,Z3596⟩⟩,⟨⟨(R Z784 u12 12),(R Z4941 u90 90),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1723,(R (R Z5664 u100 100) u106 106),Z1723,Z1723⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z6672,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3806,Z7416,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z194,(R Z4208 u100 100),(R Z7702 u47 47),Z194⟩,⟨(R Z1072 u117 117),(R Z5264 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1977,Z5821,Z1977,Z1977⟩,⟨(R (R Z3092 u59 59) u64 64),(R (R Z6829 u28 28) u68 68),(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4416,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1229 u84 84),(R (R Z5377 u90 90) u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2342,Z6104,Z2342,Z2342⟩,⟨Z3390,Z6926,Z3390,Z3390⟩⟩,⟨⟨Z654,(R Z4591 u107 107),Z654,Z654⟩,⟨(R Z1600 u91 91),(R (R Z5589 u100 100) u107 107),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2620,Z6422,Z2620,Z2620⟩,⟨Z3647,(R Z7149 u47 47),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z823 1),Z4984,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1767,(R (R Z5689 u100 100) u117 117),Z1767,Z1767⟩,⟨(R u62 (R u56 Z2783 56) 62),(R (R Z6728 u47 47) u68 68),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3859,Z7515,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3885,(R Z7575 u47 47),(R u1 Z16 1)⟩,⟨Z882,Z5030,Z882,Z882⟩,⟨(R u40 Z1829 40),Z5730,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6755 u68 68),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z290,(R Z4263 u90 90),(R Z7750 u28 28),Z290⟩,⟨Z1113,Z5292,Z1113,Z1113⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z5942 u47 47),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u126 Z3199 126),(R Z6854 u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4476 u100 100) u106 106),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u27 Z1353 27),(R Z5406 u90 90),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R u40 Z2472 40),Z6212,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3470,(R Z6982 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z701,Z4651,Z701,Z701⟩,⟨Z1644,(R Z5617 u107 107),Z1644,Z1644⟩,⟨Z2659,Z6528,Z2659,Z2659⟩,⟨Z3718,Z7274,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4074 u100 100),(R Z7602 u47 47),(R u65 Z32 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5202 u90 90),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1898,(R Z5761 u106 106),Z1898,Z1898⟩,⟨(R u57 Z2945 57),(R Z6786 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4292 u90 90),Z7797,(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),(R Z5341 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2191,(R Z5996 u68 68),Z2191,Z2191⟩,⟨(R u126 Z3303 126),(R Z6879 u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z4519 u107 107),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1481,(R (R Z5523 u100 100) u107 107),Z1481,Z1481⟩,⟨(R u57 Z2521 57),Z6292,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3568,Z7038,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z745 71),Z4703,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1689 65),(R Z5639 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 Z2678 56),Z6604,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3776,(R Z7329 u47 47),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4107 u117 117),(R Z7650 u28 28),(R u65 Z70 65)⟩,⟨Z1023,(R Z5247 u100 100),Z1023,Z1023⟩,⟨Z1956,(R Z5791 u107 107),Z1956,Z1956⟩,⟨(R u121 Z2962 121),(R Z6811 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4387 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5359 u90 90) u100 100) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u76 Z2287 76),Z6044,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3353,Z6899,Z3353,Z3353⟩⟩,⟨⟨Z628,(R Z4562 u106 106),Z628,Z628⟩,⟨(R Z1547 u90 90),(R Z5562 u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2589,Z6368,Z2589,Z2589⟩,⟨Z3616,Z7101,Z3616,Z3616⟩⟩,⟨⟨(R u76 Z796 76),(R Z4947 u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1732,(R (R (R Z5668 u100 100) u106 106) u117 117),Z1732,Z1732⟩,⟨Z2731,Z6712,Z2731,Z2731⟩,⟨Z3826,Z7472,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4216 u106 106),Z7710,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R Z5270 u106 106),Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z5830,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3105,(R Z6833 u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z418 65),(R Z4430 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5383 u90 90) u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2347,Z6124,Z2347,Z2347⟩,⟨Z3417,Z6937,Z3417,Z3417⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4602 u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5593 u100 100),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R Z2634 u59 59),Z6444,(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3665,Z7174,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z840 65),(R Z4991 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,(R (R Z5698 u100 100) u117 117),Z1787,Z1787⟩,⟨(R u62 Z2790 62),(R Z6735 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3863,(R Z7523 u28 28),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3931,Z7584,(R u65 Z20 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5036,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1834,Z5736,Z1834,Z1834⟩,⟨(R u56 (R u40 Z2881 40) 56),(R Z6760 u68 68),(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩⟩,⟨⟨Z294,(R Z4271 u90 90),(R Z7757 u28 28),Z294⟩,⟨Z1118,(R Z5299 u117 117),Z1118,Z1118⟩,⟨(R u57 Z2089 57),(R Z5961 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3204 126),(R Z6859 u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u27 Z509 27),(R Z4486 u100 100),(R u27 Z509 27),(R u27 Z509 27)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R Z5509 u100 100),(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨Z2487,Z6240,Z2487,Z2487⟩,⟨Z3510,(R Z6993 u28 28),Z3510,Z3510⟩⟩,⟨⟨Z705,(R Z4658 u117 117),Z705,Z705⟩,⟨Z1651,(R (R Z5621 u107 107) u117 117),Z1651,Z1651⟩,⟨Z2663,(R Z6548 u28 28),Z2663,Z2663⟩,⟨Z3735,Z7294,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4080,Z7608,(R u1 Z37 1)⟩,⟨(R u20 Z973 20),(R Z5225 u106 106),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1919,(R Z5766 u106 106),Z1919,Z1919⟩,⟨(R u121 Z2949 121),(R Z6795 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4299 u90 90) u117 117),Z7813,(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),(R Z5345 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2212 u47 47) u59 59),(R Z6004 u68 68),(R (R Z2212 u47 47) u59 59),(R (R Z2212 u47 47) u59 59)⟩,⟨Z3319,Z6885,Z3319,Z3319⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z4527,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1490,(R (R Z5528 u100 100) u117 117),Z1490,Z1490⟩,⟨(R u121 Z2542 121),Z6308,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3574,Z7059,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z751 71),(R Z4716 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),(R (R Z5653 u100 100) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6628,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3783,(R Z7355 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4116,Z7663,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,(R Z5251 u100 100),Z1044,Z1044⟩,⟨Z1968,(R Z5797 u107 107),Z1968,Z1968⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6816 u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4399,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u56 Z1191 56),(R Z5366 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6060,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3373,Z6905,Z3373,Z3373⟩⟩,⟨⟨Z635,(R Z4571 u106 106),Z635,Z635⟩,⟨(R u63 Z1557 63),(R Z5568 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2602,Z6394,Z2602,Z2602⟩,⟨Z3620,(R Z7118 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z800,Z4971,Z800,Z800⟩,⟨Z1744,(R (R Z5674 u100 100) u107 107),Z1744,Z1744⟩,⟨(R Z2741 u61 61),(R Z6716 u68 68),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3830,Z7494,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4226,(R Z7727 u47 47),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R Z5275 u106 106),Z1088,Z1088⟩,⟨(R u71 Z2018 71),Z5841,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3117,(R (R Z6840 u28 28) u68 68),Z3117,Z3117⟩⟩,⟨⟨(R u65 Z427 65),Z4439,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R (R Z5388 u90 90) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2388 126),Z6148,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3427,Z6950,Z3427,Z3427⟩⟩,⟨⟨Z680,(R (R Z4608 u107 107) u117 117),Z680,Z680⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5601,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2642,(R Z6456 u28 28),Z2642,Z2642⟩,⟨Z3677,Z7218,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4998 u100 100) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5712 u106 106),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u126 Z2818 126),(R Z6740 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3873,(R Z7529 u28 28),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3967,(R Z7590 u28 28),(R u65 Z24 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5047 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1871,Z5745,Z1871,Z1871⟩,⟨(R u56 (R u40 Z2888 40) 56),(R Z6770 u68 68),(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨Z298,(R (R Z4276 u90 90) u106 106),(R (R Z7767 u28 28) u47 47),Z298⟩,⟨Z1124,(R Z5308 u117 117),Z1124,Z1124⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5972 u68 68),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3208 126),(R Z6863 u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4494 u100 100),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1447,Z5513,Z1447,Z1447⟩,⟨Z2503,(R Z6256 u28 28),Z2503,Z2503⟩,⟨Z3524,Z7003,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z716 7),Z4667,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1655,Z5627,Z1655,Z1655⟩,⟨(R u56 Z2667 56),Z6572,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3741,Z7307,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4086 u107 107),(R Z7627 u47 47),(R u1 Z41 1)⟩,⟨(R u20 Z980 20),Z5236,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1923 u117 117),(R Z5772 u106 106),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2954 121),(R Z6799 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4308 u90 90),(R Z7830 u47 47),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),(R Z5350 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2245,(R Z6022 u68 68),Z2245,Z2245⟩,⟨Z3328,Z6889,Z3328,Z3328⟩⟩,⟨⟨Z605,(R Z4539 u117 117),Z605,Z605⟩,⟨Z1498,(R Z5544 u106 106),Z1498,Z1498⟩,⟨Z2563,Z6324,Z2563,Z2563⟩,⟨Z3591,Z7076,Z3591,Z3591⟩⟩,⟨⟨(R Z779 u12 12),Z4930,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1704 65),(R Z5658 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6648,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3789,Z7387,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4200,(R Z7693 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1051,(R Z5258 u106 106),Z1051,Z1051⟩,⟨(R Z1973 u104 104),(R (R Z5803 u107 107) u117 117),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6820 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4405 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R (R Z2321 u47 47) u61 61),Z6076,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3384,Z6920,Z3384,Z3384⟩⟩,⟨⟨Z650,(R Z4582 u106 106),Z650,Z650⟩,⟨(R u63 (R u27 Z1566 27) 63),Z5579,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨Z2611,(R Z6409 u28 28),Z2611,Z2611⟩,⟨Z3641,(R (R Z7134 u28 28) u47 47),Z3641,Z3641⟩⟩,⟨⟨Z811,(R Z4979 u100 100),Z811,Z811⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5681 u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R (R Z6721 u28 28) u68 68),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3839,Z7503,Z3839,Z3839⟩⟩⟩,⟨⟨⟨Z268,Z4235,(R Z7734 u28 28),Z268⟩,⟨(R Z1101 u30 30),(R Z5280 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2023 71),(R Z5853 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3121,(R (R (R Z6845 u28 28) u47 47) u68 68),Z3121,Z3121⟩⟩,⟨⟨Z440,Z4451,Z440,Z440⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R Z5393 u90 90) u117 117),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z2431,Z6176,Z2431,Z2431⟩,⟨Z3446,Z6962,Z3446,Z3446⟩⟩,⟨⟨Z687,Z4623,Z687,Z687⟩,⟨Z1634,Z5606,Z1634,Z1634⟩,⟨Z2646,(R Z6484 u47 47),Z2646,Z2646⟩,⟨Z3696,Z7232,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z856 65),(R Z5015 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,(R Z5718 u107 107),Z1820,Z1820⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6746 u68 68),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3877,Z7544,Z3877,Z3877⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34457 ok34457)
