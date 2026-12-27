import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s41165 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473789) (lf 855780692129726512) (lf 90117)) (node (lf 94569074278532) (lf 918834384642424884) (lf 94569074278532) (lf 94569074278532)) (node (lf 981896882577490058) (lf 138001058430984) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 111830139851395718072385586) (lf 747672310840082440) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 614411) (lf 12214919222) (lf 614411) (lf 614411)) (node (lf 103915460010125) (lf 7527136373262611120182) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 12349038614) (lf 1728595) (lf 1728595)) (node (lf 1941725) (lf 7010456379322219577356) (lf 1941725) (lf 1941725))) (node (node (lf 10403094675) (lf 8264916049926136627228) (lf 10403094675) (lf 10403094675)) (node (lf 16711688377) (lf 1035930175990972474) (lf 16711688377) (lf 16711688377)) (node (lf 14832738461) (lf 138004279902246) (lf 14832738461) (lf 14832738461)) (node (lf 3227943) (lf 8781587009179482718228) (lf 3227943) (lf 3227943))) (node (node (lf 103914386137229) (lf 123155772080156) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161633475) (lf 1117004865827848268) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777095) (lf 16443572292) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424597) (lf 7305703376888051138596) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597573) (lf 1116978478823964700) (lf 127556101013566) (lf 1597573)) (node (lf 1035927981061849222) (lf 981890277923356724) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062970472298815690) (lf 1130534357481406472) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 9224480056518695862450) (lf 127555697967112) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112711552868493) (lf 12885426187) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 9150503894947532996662) (lf 7449468967) (lf 7449468967)) (node (lf 12544308434414017740820) (lf 1130500273828397082) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3350935) (lf 1044931879968833548) (lf 3350935) (lf 3350935))) (node (node (lf 117108525670547) (lf 7084369465202851627036) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559227) (lf 116561118134336) (lf 12953559227) (lf 12953559227)) (node (lf 1843297) (lf 138001058758704) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 891809487940616214) (lf 3391797) (lf 3391797))) (node (node (lf 4228112407) (lf 1116987273641361452) (lf 4228112407) (lf 4228112407)) (node (lf 12027736542807803314182) (lf 8412724223781565628506) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136904835915977) (lf 1130525565817438282) (lf 136904835915977) (lf 136904835915977)) (node (lf 3277151) (lf 8191291207615796346916) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630585349) (lf 100064618266676) (lf 936853182003937342) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 1008918473160097844) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 1130512367516958732) (lf 7449862223) (lf 7449862223)) (node (lf 2023655) (lf 8781587002582412951560) (lf 2023655) (lf 2023655))) (node (node (lf 1187979) (lf 119856096428122) (lf 1187979) (lf 1187979)) (node (lf 3691421747) (lf 123157516910646) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769429) (lf 792723702625468452) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326221) (lf 792714901499068436) (lf 3326221) (lf 3326221))) (node (node (lf 1507464) (lf 9150422815860589019164) (lf 1507464) (lf 1507464)) (node (lf 106115691405495) (lf 1116998268758081600) (lf 106115691405495) (lf 106115691405495)) (node (lf 7181475939) (lf 134705745100848) (lf 7181475939) (lf 7181475939)) (node (lf 3277119) (lf 738675007189975066) (lf 3277119) (lf 3277119))) (node (node (lf 1335331) (lf 864785693569187884) (lf 1335331) (lf 1335331)) (node (lf 44535120453641) (lf 126458870415456) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307430383788) (lf 6051162634893771505672) (lf 130307430383788) (lf 130307430383788)) (node (lf 3457383) (lf 936849888703545382) (lf 3457383) (lf 3457383)))) (node (node (node (lf 319495) (lf 425995) (lf 8191291228506517274698) (lf 319495)) (node (lf 1351106279510458380) (lf 1117015860944044084) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6510223433) (lf 1130512368053829652) (lf 6510223433) (lf 6510223433)) (node (lf 1007707) (lf 1044916486805815308) (lf 1007707) (lf 1007707))) (node (node (lf 3288473609) (lf 1117019160485757030) (lf 3288473609) (lf 3288473609)) (node (lf 34638307680279) (lf 7822320309438543102010) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610245001371) (lf 1130500274633703462) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162395) (lf 792714902841458708) (lf 3162395) (lf 3162395))) (node (node (lf 120407060603027) (lf 9150503880653881835548) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115557171377) (lf 1117002666804592712) (lf 106115557171377) (lf 106115557171377)) (node (lf 13134604253569890156580) (lf 1130512370872401982) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3342663) (lf 7674755346455666966554) (lf 3342663) (lf 3342663))) (node (node (lf 15235113123) (lf 8265123224305089069100) (lf 15235113123) (lf 15235113123)) (node (lf 58829174317131) (lf 16443572347) (lf 58829174317131) (lf 58829174317131)) (node (lf 24696963152) (lf 6272631650169745866760) (lf 24696963152) (lf 24696963152)) (node (lf 3391859) (lf 8781587019075087368230) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548871) (lf 100064886702087) (lf 96762929381424) (lf 548871)) (node (lf 1026915284114751620) (lf 1026920777309929524) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921869) (lf 1103490769484300296) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007251) (lf 765686709349597192) (lf 2007251) (lf 2007251))) (node (node (lf 1663115) (lf 981886982677020730) (lf 1663115) (lf 1663115)) (node (lf 8707655931444491223180) (lf 105565330604086) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916739) (lf 138001997414422) (lf 14295916739) (lf 14295916739)) (node (lf 17249018081) (lf 7674584201973245181964) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161240211) (lf 819740897712701468) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909034) (lf 7822320312737077985344) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12913153249393756454942) (lf 138001058709546) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3457321) (lf 855768595756695574) (lf 3457321) (lf 3457321))) (node (node (lf 990895282651873428) (lf 1035913683316555804) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 55531042021443) (lf 981901274113589332) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143526567) (lf 1130514570432561222) (lf 131407143526567) (lf 131407143526567)) (node (lf 3178841) (lf 1044931881579446308) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597575) (lf 94567328546860) (lf 936857586492899398) (lf 1597575)) (node (lf 3288653833) (lf 105560230330420) (lf 3288653833) (lf 3288653833)) (node (lf 1062970472097464460) (lf 137998104707084) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 958549) (lf 891787497708224520) (lf 958549) (lf 958549))) (node (node (lf 112711552966797) (lf 13422362635) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362477615) (lf 8486457137089800208438) (lf 4362477615) (lf 4362477615)) (node (lf 134154714497172) (lf 137999044608026) (lf 134154714497172) (lf 134154714497172)) (node (lf 3547567) (lf 101164465717260) (lf 3547567) (lf 3547567))) (node (node (lf 117108525670533) (lf 8412535038512355262492) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953559197) (lf 9150566950839874437184) (lf 12953559197) (lf 12953559197)) (node (lf 6510288977) (lf 96765278191664) (lf 6510288977) (lf 6510288977)) (node (lf 3522869) (lf 1071953475719790614) (lf 3522869) (lf 3522869))) (node (node (lf 14966579355) (lf 7822239236948668891180) (lf 14966579355) (lf 14966579355)) (node (lf 127007083520195) (lf 123159932829786) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108541542600) (lf 138002668650576) (lf 128108541542600) (lf 128108541542600)) (node (lf 3440993) (lf 828759099599880230) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483200005) (lf 119855827861556) (lf 999907975236206660) (lf 2483200005)) (node (lf 837764100167843978) (lf 1026937269984591924) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16040730831) (lf 1130525561656688652) (lf 16040730831) (lf 16040730831)) (node (lf 1693419988264583256) (lf 6051198665889813790732) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1302667) (lf 123154631311456) (lf 1302667) (lf 1302667)) (node (lf 3959840787) (lf 126456051843126) (lf 3959840787) (lf 3959840787)) (node (lf 1549304248956297288) (lf 137999715696676) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3260687) (lf 6272586620770541846548) (lf 3260687) (lf 3260687))) (node (node (lf 50029725442067) (lf 8265006121918684200988) (lf 50029725442067) (lf 50029725442067)) (node (lf 864796144299327646) (lf 9150503904843137646664) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6913024035) (lf 1103512762401538096) (lf 6913024035) (lf 6913024035)) (node (lf 3408193) (lf 6494019610548032061466) (lf 3408193) (lf 3408193))) (node (node (lf 2886000675) (lf 8043681230626878980140) (lf 2886000675) (lf 2886000675)) (node (lf 48933166948361) (lf 1035953265735155812) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960495) (lf 7453115184498247565320) (lf 7449960495) (lf 7449960495)) (node (lf 3457387) (lf 1071957877524906022) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1630343) (lf 900819990092513334) (lf 127557308186704) (lf 1630343)) (node (lf 103915728511147) (lf 15301640244) (lf 103915728511147) (lf 103915728511147)) (node (lf 123709085573325) (lf 137998642118676) (lf 123709085573325) (lf 123709085573325)) (node (lf 25502367860) (lf 765688905285681164) (lf 25502367860) (lf 25502367860))) (node (node (lf 5436219409) (lf 15436177510) (lf 5436219409) (lf 5436219409)) (node (lf 11437512780695877238806) (lf 9150503897146556252218) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224371956933029609626) (lf 1130507971215212582) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293467) (lf 936849887495585812) (lf 3293467) (lf 3293467))) (node (node (lf 8043492070650799079562) (lf 9150539909450900865052) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1153027620231151800) (lf 954875278302806092) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1099008067021611234) (lf 1130525565012131902) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3293515) (lf 1071941381092212762) (lf 3293515) (lf 3293515))) (node (node (lf 6778298403) (lf 1008900881645305900) (lf 6778298403) (lf 6778298403)) (node (lf 58829979639883) (lf 1130484879457419272) (lf 58829979639883) (lf 58829979639883)) (node (lf 958563) (lf 738665110243147784) (lf 958563) (lf 958563)) (node (lf 3408249) (lf 936849888971980842) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 286739) (lf 819740903416971292) (lf 8191246178216592326704) (lf 286739)) (node (lf 6912532515) (lf 12214255668) (lf 6912532515) (lf 6912532515)) (node (lf 1495239061920104460) (lf 936823497538797576) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023635) (lf 7453277314084833198088) (lf 2023635) (lf 2023635))) (node (node (lf 24740957888517) (lf 102263641948218) (lf 24740957888517) (lf 24740957888517)) (node (lf 3288719403) (lf 8265042165009354391606) (lf 3288719403) (lf 3288719403)) (node (lf 1728659) (lf 138003608223766) (lf 1728659) (lf 1728659)) (node (lf 3187075) (lf 7674593209172499939340) (lf 3187075) (lf 3187075))) (node (node (lf 46731190509587) (lf 981870486713958428) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015911276715) (lf 8265060184905422045248) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101321435) (lf 1130514568553513002) (lf 15101321435) (lf 15101321435)) (node (lf 3244331) (lf 101166075904022) (lf 3244331) (lf 3244331))) (node (node (lf 1302559) (lf 10469851164) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 1008922871877861460) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 138001997561926) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359067) (lf 127555698196516) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335443) (lf 954857688331354156) (lf 127556906319946) (lf 1335443)) (node (lf 162730942431240) (lf 954873077803057204) (lf 162730942431240) (lf 162730942431240)) (node (lf 5436465223) (lf 1103473177566429196) (lf 5436465223) (lf 5436465223)) (node (lf 2007253) (lf 127552476184584) (lf 2007253) (lf 2007253))) (node (node (lf 7527046286980976582794) (lf 112159515033676) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 532529) (lf 8265123229802647207990) (lf 532529) (lf 532529)) (node (lf 16577716423) (lf 137999044771866) (lf 16577716423) (lf 16577716423)) (node (lf 3227913) (lf 891789696731480076) (lf 3227913) (lf 3227913))) (node (node (lf 1252030384766599174) (lf 100066027552796) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 35738356244527) (lf 1008911876761583680) (lf 35738356244527) (lf 35738356244527)) (node (lf 1153045214564942032) (lf 1130512369932877872) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522871) (lf 111055641018390) (lf 3522871) (lf 3522871))) (node (node (lf 6510092317) (lf 9150404810258172526636) (lf 6510092317) (lf 6510092317)) (node (lf 15503777987) (lf 126458467762266) (lf 15503777987) (lf 15503777987)) (node (lf 61030076604459) (lf 1130534362313244752) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391845) (lf 7674638259462424887334) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074084997) (lf 125351036878859) (lf 999913472794427460) (lf 11074084997)) (node (lf 102266058326154) (lf 1008926169741606964) (lf 102266058326154) (lf 102266058326154)) (node (lf 14966972615) (lf 1130534357749841932) (lf 14966972615) (lf 14966972615)) (node (lf 141303956300009) (lf 828743704692031500) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1695903) (lf 1035953267681312868) (lf 1695903) (lf 1695903)) (node (lf 12550824099) (lf 7822284280641524072506) (lf 12550824099) (lf 12550824099)) (node (lf 12765696389844703002698) (lf 1130517866685792292) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195157) (lf 693635712381304852) (lf 3195157) (lf 3195157))) (node (node (lf 85231410240267290920763402) (lf 9150449837458353291292) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015844192414) (lf 116561655005256) (lf 105015844192414) (lf 105015844192414)) (node (lf 15369789635) (lf 138002266783818) (lf 15369789635) (lf 15369789635)) (node (lf 3178821) (lf 792718202718519322) (lf 3178821) (lf 3178821))) (node (node (lf 11208532131) (lf 109962706092076) (lf 11208532131) (lf 11208532131)) (node (lf 128106595147913) (lf 15435907174) (lf 128106595147913) (lf 128106595147913)) (node (lf 13503516619794991923246) (lf 792708304429301768) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3285391) (lf 936839987327434790) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9731907717) (lf 1008906381418037302) (lf 9731907717) (lf 9731907717)) (node (lf 130303739125925) (lf 16643981364) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085556881) (lf 1130534358286712852) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056381) (lf 936825693675896844) (lf 2056381) (lf 2056381))) (node (node (lf 11879456905) (lf 1138794) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651925158) (lf 116560715481146) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853205) (lf 1130512369261789222) (lf 14832853205) (lf 14832853205)) (node (lf 3490077) (lf 81369766592532) (lf 3490077) (lf 3490077))) (node (node (lf 1286173) (lf 8486484144393913319452) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 119860458373196) (lf 1597507) (lf 1597507)) (node (lf 1099008067021611172) (lf 138001997414468) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3490125) (lf 7674593222366639472676) (lf 3490125) (lf 3490125))) (node (node (lf 6778363941) (lf 9150611975841031946284) (lf 6778363941) (lf 6778363941)) (node (lf 99740291233317385855918090) (lf 1103472077786349576) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974931) (lf 738665111585325064) (lf 974931) (lf 974931)) (node (lf 3506553) (lf 101166881472560) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1106053) (lf 1008892084880637959) (lf 999895880608448560) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 12482723892) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306155323595) (lf 1130525561388253192) (lf 130306155323595) (lf 130306155323595)) (node (lf 2056371) (lf 8781442887394336833544) (lf 2056371) (lf 2056371))) (node (node (lf 81000834017446539126980612) (lf 12482723851) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 7822338321638029361206) (lf 3154468903) (lf 3154468903)) (node (lf 46734814781461) (lf 1130493676758532122) (lf 46734814781461) (lf 46734814781461)) (node (lf 3252619) (lf 765688908372852748) (lf 3252619) (lf 3252619))) (node (node (lf 46732801122309) (lf 85769020932124) (lf 46732801122309) (lf 46732801122309)) (node (lf 9224227824150620029098) (lf 8265096213702441074752) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101321375) (lf 1130534359763107882) (lf 15101321375) (lf 15101321375)) (node (lf 3440941) (lf 91265370996758) (lf 3440941) (lf 3440941))) (node (node (lf 778271) (lf 900814488306352172) (lf 778271) (lf 778271)) (node (lf 97926681079912863791333380) (lf 126458065109076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266164902) (lf 1103512763877933126) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490139) (lf 127554355232804) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1089541) (lf 94565113888779) (lf 1071971072872398928) (lf 1089541)) (node (lf 58826892337187) (lf 1117002666804314164) (lf 58826892337187) (lf 58826892337187)) (node (lf 6375989323) (lf 1130500272888872972) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 909801897425715208) (lf 7986798647) (lf 7986798647))) (node (node (lf 385055) (lf 1117009264881107028) (lf 385055) (lf 385055)) (node (lf 11879678096) (lf 8412724203990356328502) (lf 11879678096) (lf 11879678096)) (node (lf 16510501062) (lf 1103473179177041956) (lf 16510501062) (lf 16510501062)) (node (lf 3195149) (lf 936825694213242892) (lf 3195149) (lf 3195149))) (node (node (lf 12349243528) (lf 7822257242551085383708) (lf 12349243528) (lf 12349243528)) (node (lf 96111964126363120197550110) (lf 9150611986836148224064) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140752589668560) (lf 1130517867491098672) (lf 140752589668560) (lf 140752589668560)) (node (lf 3506491) (lf 114355115524118) (lf 3506491) (lf 3506491))) (node (node (lf 1297089473536049180) (lf 9150422824656682041388) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 44535120453701) (lf 8486529217773582450784) (lf 44535120453701) (lf 44535120453701)) (node (lf 13355992207350703931434) (lf 1130534363252768862) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3539301) (lf 855785095410728998) (lf 3539301) (lf 3539301)))) (node (node (node (lf 738671712145571973) (lf 136347495333899) (lf 127558247759940) (lf 738671712145571973)) (node (lf 24741897609229) (lf 14630469684) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 1130496974890811412) (lf 1712209) (lf 1712209)) (node (lf 1153058410315284664) (lf 7453151215494289850380) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 139277) (lf 15301640199) (lf 139277) (lf 139277)) (node (lf 1387172460461703188) (lf 8486367067296275890234) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610379350171) (lf 1130534359360454692) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227927) (lf 7674593213570546450452) (lf 3227927) (lf 3227927))) (node (node (lf 87421711769747) (lf 9150485866255372320796) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115691421881) (lf 123158724870216) (lf 106115691421881) (lf 106115691421881)) (node (lf 1035953273856082082) (lf 16443572408) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3162439) (lf 855768596159643674) (lf 3162439) (lf 3162439))) (node (node (lf 11476983971) (lf 8412670155297269645356) (lf 11476983971) (lf 11476983971)) (node (lf 127556839325832) (lf 134701181263908) (lf 127556839325832) (lf 127556839325832)) (node (lf 1958094) (lf 6125012661583527231496) (lf 1958094) (lf 1958094)) (node (lf 3441009) (lf 8191246172719034187814) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1138699) (lf 100064887128118) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 8486340043499488362550) (lf 97318390243469) (lf 97318390243469)) (node (lf 941365585509941392) (lf 137999849668630) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2105533) (lf 6125012663782550487052) (lf 2105533) (lf 2105533))) (node (node (lf 1204243) (lf 6715389547731715719196) (lf 1204243) (lf 1204243)) (node (lf 1107989974220161190) (lf 119859250413626) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101305037) (lf 137999850078246) (lf 15101305037) (lf 15101305037)) (node (lf 3244321) (lf 909808494495481876) (lf 3244321) (lf 3244321))) (node (node (lf 1946329101) (lf 8412724189696705167388) (lf 1946329101) (lf 1946329101)) (node (lf 5570617411) (lf 1026932872340865100) (lf 5570617411) (lf 5570617411)) (node (lf 13208400242012121219110) (lf 138002668585028) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3260753) (lf 1044928583044513828) (lf 3260753) (lf 3260753))) (node (node (lf 55528894341157) (lf 11543593004) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410282221763) (lf 1103475376321282056) (lf 120410282221763) (lf 120410282221763)) (node (lf 1007667) (lf 828753600028393480) (lf 1007667) (lf 1007667)) (node (lf 3375485) (lf 127555698294832) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 1044939578966261808) (lf 155653)) (node (lf 125355869642914) (lf 954863182198259764) (lf 125355869642914) (lf 125355869642914)) (node (lf 981897982089117834) (lf 1130507969201946632) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023669) (lf 1044926382142177288) (lf 2023669) (lf 2023669))) (node (node (lf 1155211) (lf 12214951990) (lf 1155211) (lf 1155211)) (node (lf 130303739076749) (lf 7822284278442500816950) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107603027) (lf 16845832214) (lf 6107603027) (lf 6107603027)) (node (lf 1941693) (lf 693631314334793740) (lf 1941693) (lf 1941693))) (node (node (lf 12013707411) (lf 774704904928591900) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 126456320278586) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826911) (lf 1130534359494672422) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 127553281654804) (lf 3260711) (lf 3260711))) (node (node (lf 121506572181645) (lf 1026906484061798428) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235375299) (lf 13691076684) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777063) (lf 16846225476) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473749) (lf 7453277329477995986980) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1138823) (lf 10469212171) (lf 111063023042628) (lf 1138823)) (node (lf 126456052375686) (lf 1008911876090232884) (lf 126456052375686) (lf 126456052375686)) (node (lf 990906280989769868) (lf 1103463281961631756) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2007157) (lf 1071957875511640072) (lf 2007157) (lf 2007157))) (node (node (lf 95118293049477) (lf 918844280247222279) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449600047) (lf 112162400469046) (lf 7449600047) (lf 7449600047)) (node (lf 12544308436063486509076) (lf 101165405528090) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3449251) (lf 101164465553420) (lf 3449251) (lf 3449251))) (node (node (lf 10537312389) (lf 7527091322972686172188) (lf 10537312389) (lf 10537312389)) (node (lf 12685107373) (lf 8265123235300205346880) (lf 12685107373) (lf 12685107373)) (node (lf 53332690018385) (lf 1103486374122078256) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424565) (lf 936845484885409814) (lf 3424565) (lf 3424565))) (node (node (lf 6375596055) (lf 11543150636) (lf 6375596055) (lf 6375596055)) (node (lf 12027736546106405347334) (lf 8486511200076538052698) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 136904835899593) (lf 138004280197194) (lf 136904835899593) (lf 136904835899593)) (node (lf 3318163) (lf 1044949473765752868) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 100064886702132) (lf 127556100227134) (lf 1409392645)) (node (lf 90068884532267570048622602) (lf 1117004865827602484) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027448523) (lf 1130514566540247052) (lf 14027448523) (lf 14027448523)) (node (lf 16577781943) (lf 127552476348424) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187975) (lf 14630838362) (lf 1187975) (lf 1187975)) (node (lf 3959857203) (lf 9150611981338590085174) (lf 3959857203) (lf 3959857203)) (node (lf 66526426865737) (lf 1130500274499485732) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162383) (lf 936830091722407956) (lf 3162383) (lf 3162383))) (node (node (lf 12349243528) (lf 102265050841116) (lf 12349243528) (lf 12349243528)) (node (lf 106115691405471) (lf 12885770304) (lf 106115691405471) (lf 106115691405471)) (node (lf 6778806339) (lf 127555160989744) (lf 6778806339) (lf 6778806339)) (node (lf 3309887) (lf 828753601236353050) (lf 3309887) (lf 3309887))) (node (node (lf 2617548835) (lf 9150449846254446313516) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964745) (lf 1117015860944126048) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 6272523563778688778248) (lf 1957999) (lf 1957999)) (node (lf 3359083) (lf 101166210547750) (lf 3359083) (lf 3359083)))) (node (node (node (lf 581639) (lf 1138740) (lf 8781587038866296668234) (lf 581639)) (node (lf 1351104630041640972) (lf 15033172020) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436416017) (lf 1130514567077117972) (lf 5436416017) (lf 5436416017)) (node (lf 1007675) (lf 8781316788803793485836) (lf 1007675) (lf 1007675))) (node (node (lf 5435957257) (lf 15435874311) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 8265042167208377647162) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410684874907) (lf 134702523793446) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195163) (lf 7305703368091958116372) (lf 3195163) (lf 3195163))) (node (node (lf 120409073885339) (lf 112160655638556) (lf 120409073885339) (lf 120409073885339)) (node (lf 141300197695665) (lf 13422641224) (lf 141300197695665) (lf 141300197695665)) (node (lf 1603345245796859940) (lf 1130514569895690302) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3162443) (lf 909811793030365210) (lf 3162443) (lf 3162443))) (node (node (lf 8338730055520019054755) (lf 8486484153190006341676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 50032947060803) (lf 138004682154094) (lf 50032947060803) (lf 50032947060803)) (node (lf 24696963120) (lf 6493992579054663139336) (lf 24696963120) (lf 24696963120)) (node (lf 3424627) (lf 999890383050309670) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 155659) (lf 774704907143184412) (lf 127555160539184) (lf 155659)) (node (lf 125355869642884) (lf 1035927976698888244) (lf 125355869642884) (lf 125355869642884)) (node (lf 42336231399437) (lf 1130512367248523272) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007219) (lf 828759097586614280) (lf 2007219) (lf 2007219))) (node (node (lf 1155085) (lf 1008908577555300359) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486540) (lf 7527172402059630149686) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295916691) (lf 138002265882646) (lf 14295916691) (lf 14295916691)) (node (lf 17249018049) (lf 738667310608580620) (lf 17249018049) (lf 17249018049))) (node (node (lf 945853788618653843) (lf 837755296490618908) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 11585104751532957909018) (lf 8265042170506912530496) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12913153249393756454942) (lf 1130507971483648042) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522857) (lf 84668301131798) (lf 3522857) (lf 3522857))) (node (node (lf 990895282651873420) (lf 9150620974244193681436) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 46734412161093) (lf 119860995244116) (lf 46734412161093) (lf 46734412161093)) (node (lf 127008828350631) (lf 1103496271203270726) (lf 127008828350631) (lf 127008828350631)) (node (lf 3227993) (lf 855785095276511268) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1204363) (lf 819749699241558060) (lf 108863999901766) (lf 1204363)) (node (lf 3288637449) (lf 1116998268757737524) (lf 3288637449) (lf 3288637449)) (node (lf 1062970472298815628) (lf 1130488178260787212) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 958517) (lf 909801896486141960) (lf 958517) (lf 958517))) (node (node (lf 6346382602072256233604) (lf 981896878281670732) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362477613) (lf 954863183674900534) (lf 4362477613) (lf 4362477613)) (node (lf 1098999269653364884) (lf 1130512368456482842) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3383707) (lf 127555697999884) (lf 3383707) (lf 3383707))) (node (node (lf 954848892909928580) (lf 8486322014807327686684) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12684992669) (lf 119859653066816) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457315920) (lf 138000521003056) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359031) (lf 114361557975062) (lf 3359031) (lf 3359031))) (node (node (lf 14966841503) (lf 8264961094718503436332) (lf 14966841503) (lf 14966841503)) (node (lf 13893181639) (lf 1026940568922259546) (lf 13893181639) (lf 13893181639)) (node (lf 136355080093896) (lf 1130525566220091472) (lf 136355080093896) (lf 136355080093896)) (node (lf 3490145) (lf 7010555472807673069606) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630814725) (lf 119856096297012) (lf 936859778536783940) (lf 4630814725)) (node (lf 94569476931722) (lf 1035944469373550644) (lf 94569476931722) (lf 94569476931722)) (node (lf 13893198023) (lf 134705744805900) (lf 13893198023) (lf 13893198023)) (node (lf 206716307161204) (lf 6124985642184786214924) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1695883) (lf 15033171975) (lf 1695883) (lf 1695883)) (node (lf 12550856883) (lf 12214681654) (lf 12550856883) (lf 12550856883)) (node (lf 1794139) (lf 1130512369127571492) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 828747003763834900) (lf 3293455) (lf 3293455))) (node (node (lf 50031738724379) (lf 8412580074508629049372) (lf 50031738724379) (lf 50031738724379)) (node (lf 105565935583414) (lf 112163608428616) (lf 105565935583414) (lf 105565935583414)) (node (lf 7181459523) (lf 1130534360165761072) (lf 7181459523) (lf 7181459523)) (node (lf 3440961) (lf 828755800259641370) (lf 3440961) (lf 3440961))) (node (node (lf 3422871587) (lf 8265042159511796252716) (lf 3422871587) (lf 3422871587)) (node (lf 48933703852041) (lf 126459138850916) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927759) (lf 7674476113383164837896) (lf 7449927759) (lf 7449927759)) (node (lf 3506539) (lf 7674701309857208188966) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1122313) (lf 918834388870463542) (lf 1071984268622544976) (lf 1122313)) (node (lf 97318390292621) (lf 15435874356) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085573321) (lf 1130525562193559572) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105595) (lf 792710503452557324) (lf 2105595) (lf 2105595))) (node (node (lf 9731940489) (lf 136348502524010) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091751) (lf 112162668904506) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224362949183415074970) (lf 134701315031078) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326235) (lf 127555698065428) (lf 3326235) (lf 3326235))) (node (node (lf 8043618172539944263818) (lf 116558702215196) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1153027620231151792) (lf 9150539935839179931724) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 9003074085041039229092) (lf 138004280098878) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3342667) (lf 6272640672762163413028) (lf 3342667) (lf 3342667))) (node (node (lf 29140078338083) (lf 9150593961442522431532) (lf 29140078338083) (lf 29140078338083)) (node (lf 58829979607107) (lf 134699301388296) (lf 58829979607107) (lf 58829979607107)) (node (lf 958547) (lf 7305649318299359805448) (lf 958547) (lf 958547)) (node (lf 3424633) (lf 101166478983210) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548883) (lf 837755301926486044) (lf 7674755358550294872112) (lf 548883)) (node (lf 3691372583) (lf 864793387331960884) (lf 3691372583) (lf 3691372583)) (node (lf 1495237412451287052) (lf 1130517864806744072) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023603) (lf 7674638242969750470664) (lf 2023603) (lf 2023603))) (node (node (lf 42334217805837) (lf 102263910383674) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719399) (lf 900819988146356278) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 16443572246) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 747674509863337996) (lf 3195139) (lf 3195139))) (node (node (lf 46732801122323) (lf 1008892084880834588) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015911276699) (lf 8486421113790339317824) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025195727) (lf 1130517867088445482) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260715) (lf 792724797103849494) (lf 3260715) (lf 3260715))) (node (node (lf 253979) (lf 136349911810076) (lf 253979) (lf 253979)) (node (lf 46734412128261) (lf 123159530176596) (lf 46734412128261) (lf 46734412128261)) (node (lf 9076870068535266394310) (lf 1130525565549002822) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391835) (lf 891802890871013412) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597587) (lf 981879286095626284) (lf 114361558040656) (lf 1597587)) (node (lf 1400875) (lf 981894675969933364) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 1130494775330652172) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 7674737322161552801800) (lf 2023543) (lf 2023543))) (node (node (lf 7527046286980775231620) (lf 1117004867103031372) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106114751766673) (lf 8486484158687564480566) (lf 106114751766673) (lf 106114751766673)) (node (lf 135254830104774) (lf 1130525562596212762) (lf 135254830104774) (lf 135254830104774)) (node (lf 3260681) (lf 909804095509397516) (lf 3260681) (lf 3260681))) (node (node (lf 1252030385236402182) (lf 7084387479601361141788) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 35738356211759) (lf 9150593972437638709312) (lf 35738356211759) (lf 35738356211759)) (node (lf 123709958095056) (lf 1130514568956166192) (lf 123709958095056) (lf 123709958095056)) (node (lf 3359035) (lf 114354578554902) (lf 3359035) (lf 3359035))) (node (node (lf 6510092305) (lf 100067101294636) (lf 6510092305) (lf 6510092305)) (node (lf 15503843527) (lf 1117012562409242714) (lf 15503843527) (lf 15503843527)) (node (lf 13355992209000575549514) (lf 16443572312) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 3424613) (lf 792724799788285990) (lf 3424613) (lf 3424613)))) (node (node (node (lf 10000375941) (lf 9329000500) (lf 127557308121156) (lf 10000375941)) (node (lf 1417261) (lf 1035947767908483124) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 137998641578004) (lf 16040714439) (lf 16040714439)) (node (lf 136905775456441) (lf 7010429357724455305228) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 927828394321723526) (lf 1117018059967332359) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 12550824083) (lf 8043645209526441345082) (lf 12550824083) (lf 12550824083)) (node (lf 12765696389844703002650) (lf 1130525563267301412) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3227925) (lf 7674584206371291693076) (lf 3227925) (lf 3227925))) (node (node (lf 85232590831888008332066826) (lf 105563585773596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581121) (lf 119860189937736) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 138002669437008) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 936849887898239002) (lf 3195205) (lf 3195205))) (node (node (lf 11476967587) (lf 8265060173910305767468) (lf 11476967587) (lf 11476967587)) (node (lf 128107132035209) (lf 136354877866086) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040902862) (lf 74771354271752) (lf 16040902862) (lf 16040902862)) (node (lf 3309935) (lf 91265371242534) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13490004101) (lf 1026920779659116598) (lf 13490004101) (lf 13490004101)) (node (lf 103915460059277) (lf 7084387493895012302902) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085524113) (lf 137999044263958) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105589) (lf 76971719704588) (lf 2105589) (lf 2105589))) (node (node (lf 14026940553) (lf 16644104312) (lf 14026940553) (lf 14026940553)) (node (lf 1107989974287311026) (lf 8265123232001670463546) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 14832853197) (lf 1130514568285077542) (lf 14832853197) (lf 14832853197)) (node (lf 3522845) (lf 127553281490964) (lf 3522845) (lf 3522845))) (node (node (lf 1946378261) (lf 981870487788011548) (lf 1946378261) (lf 1946378261)) (node (lf 4765294659) (lf 1008918473831350348) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 138002265882692) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 747687704002871332) (lf 3178833) (lf 3178833))) (node (node (lf 3557072901) (lf 125355869110316) (lf 3557072901) (lf 3557072901)) (node (lf 99740291233317385788735498) (lf 1130493675550572552) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974899) (lf 1044925282630533128) (lf 974899) (lf 974899)) (node (lf 3539321) (lf 891813893100847152) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1138821) (lf 1008892084880637963) (lf 127555160703024) (lf 1138821)) (node (lf 127005875298467) (lf 900825483422728244) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082829) (lf 134705744773128) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859795) (lf 891813890416492552) (lf 1859795) (lf 1859795))) (node (node (lf 81000834017453136398098442) (lf 12483387450) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4228243499) (lf 8265060179407863906358) (lf 4228243499) (lf 4228243499)) (node (lf 48933972254741) (lf 1130494776270176282) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260675) (lf 1044928581433901068) (lf 3260675) (lf 3260675))) (node (node (lf 10182981046450943836164) (lf 1116978477548339228) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227824150620029082) (lf 8412670166292385923136) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967070927) (lf 101166881873968) (lf 14967070927) (lf 14967070927)) (node (lf 3457325) (lf 792726996127137814) (lf 3457325) (lf 3457325))) (node (node (lf 2080595991) (lf 954857684640104492) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 1117009263874359380) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 1130534361642156102) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539291) (lf 891802892078989348) (lf 3539291) (lf 3539291)))) (node (node (node (lf 872488965) (lf 1116987274916986924) (lf 15570763864) (lf 872488965)) (node (lf 58827831877675) (lf 13422362676) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 138001058463756) (lf 7449731147) (lf 7449731147)) (node (lf 16712130791) (lf 936823495189987336) (lf 16712130791) (lf 16712130791))) (node (node (lf 647199) (lf 14227767303) (lf 647199) (lf 647199)) (node (lf 105564995944592) (lf 8486511180285328752694) (lf 105564995944592) (lf 105564995944592)) (node (lf 16510599366) (lf 1130494776941264932) (lf 16510599366) (lf 16510599366)) (node (lf 3244301) (lf 127552744783884) (lf 3244301) (lf 3244301))) (node (node (lf 1212552) (lf 8043618171436002656284) (lf 1212552) (lf 1212552)) (node (lf 11732417495893935505438) (lf 125357211287616) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 140752589652176) (lf 96764875702320) (lf 140752589652176) (lf 140752589652176)) (node (lf 3522875) (lf 6272631660065350516762) (lf 3522875) (lf 3522875))) (node (node (lf 10625756967207314882576) (lf 102266124582956) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 48933166964805) (lf 1026943867457142880) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676941) (lf 134706148212846) (lf 15906676941) (lf 15906676941)) (node (lf 3359079) (lf 101166210383910) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1105927) (lf 136348770959412) (lf 130857453862980) (lf 1105927)) (node (lf 26941055082509) (lf 1026943867054456884) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750395977) (lf 1130500273425743892) (lf 53331750395977) (lf 53331750395977)) (node (lf 1121531563521933496) (lf 7674512144379207122956) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3288473613) (lf 15301927012) (lf 3288473613) (lf 3288473613)) (node (lf 11363716796102272647188) (lf 864793390150582330) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 121510733439131) (lf 1130496976098770982) (lf 121510733439131) (lf 121510733439131)) (node (lf 3277079) (lf 7674611227969055965204) (lf 3277079) (lf 3277079))) (node (node (lf 102815008792731) (lf 109961632350236) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691421873) (lf 9150611991234194735176) (lf 106115691421873) (lf 106115691421873)) (node (lf 1876069) (lf 16846225592) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 855768597501820954) (lf 3211591) (lf 3211591))) (node (node (lf 12013854883) (lf 954857686116761644) (lf 12013854883) (lf 12013854883)) (node (lf 127557309112456) (lf 137999850315814) (lf 127557309112456) (lf 127557309112456)) (node (lf 16040902862) (lf 7674539163777948139528) (lf 16040902862) (lf 16040902862)) (node (lf 3457393) (lf 7674755353052736733222) (lf 3457393) (lf 3457393)))) (node (node (node (lf 106507) (lf 1116992772206690358) (lf 106507) (lf 106507)) (node (lf 130304007577765) (lf 837769593363054646) (lf 130304007577765) (lf 130304007577765)) (node (lf 1008921229322190992) (lf 138000118136854) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007277) (lf 6272586616372495335436) (lf 2007277) (lf 2007277))) (node (node (lf 1543675923) (lf 7084324429206577840156) (lf 1543675923) (lf 1543675923)) (node (lf 12953526455) (lf 8412724206189379584058) (lf 12953526455) (lf 12953526455)) (node (lf 15101304989) (lf 1130525563401519142) (lf 15101304989) (lf 15101304989)) (node (lf 3277089) (lf 936830092259754004) (lf 3277089) (lf 3277089))) (node (node (lf 1279038238836817932) (lf 8486511165991677591580) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624729795) (lf 9150611993433217990732) (lf 13624729795) (lf 13624729795)) (node (lf 13208400238163494748198) (lf 16442392644) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3342673) (lf 828759099465662500) (lf 3342673) (lf 3342673))) (node (node (lf 55528357404677) (lf 136350985551916) (lf 55528357404677) (lf 55528357404677)) (node (lf 8043708269824413548682) (lf 1130496974085505032) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811091) (lf 747672309497905160) (lf 811091) (lf 811091)) (node (lf 3391869) (lf 1071957878195994672) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 286725) (lf 3539325) (lf 891809487940780080) (lf 286725)) (node (lf 1026915284114751620) (lf 981884780365135924) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 134699301765128) (lf 1679437) (lf 1679437)) (node (lf 2056437) (lf 6494019600652427411464) (lf 2056437) (lf 2056437))) (node (node (lf 1269899) (lf 864793387331960839) (lf 1269899) (lf 1269899)) (node (lf 6936768500368374268044) (lf 8043645207327418089526) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1745107) (lf 138001460477974) (lf 1745107) (lf 1745107)) (node (lf 1810621) (lf 1044919785340747788) (lf 1810621) (lf 1810621))) (node (node (lf 14161191059) (lf 9150359765465805717532) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 12483117114) (lf 1531963) (lf 1531963)) (node (lf 53332690034767) (lf 1130500274902138922) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309863) (lf 765696601867108374) (lf 3309863) (lf 3309863))) (node (node (lf 846763051944411276) (lf 9150611967044938924060) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1017928978064261315) (lf 136353133035596) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 135805324288199) (lf 134706147213380) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490133) (lf 7674638258362913259556) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1204359) (lf 10470121500) (lf 114361557975108) (lf 1204359)) (node (lf 3288653861) (lf 1026926274868150324) (lf 3288653861) (lf 3288653861)) (node (lf 1062963875027697804) (lf 666609718919331852) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 991349) (lf 7674701293364533772296) (lf 991349) (lf 991349))) (node (node (lf 112710479093893) (lf 954873081225707592) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450033) (lf 8265096208204882935862) (lf 1450033) (lf 1450033)) (node (lf 134155184283858) (lf 138001058578458) (lf 134155184283858) (lf 134155184283858)) (node (lf 3482023) (lf 909828289194442764) (lf 3482023) (lf 3482023))) (node (node (lf 14295474325) (lf 8043600157037493141532) (lf 14295474325) (lf 14295474325)) (node (lf 12685107357) (lf 8412697187890150195264) (lf 12685107357) (lf 12685107357)) (node (lf 6510338137) (lf 1130507971886301232) (lf 6510338137) (lf 6510338137)) (node (lf 3473717) (lf 96762929217558) (lf 3473717) (lf 3473717))) (node (node (lf 6375858207) (lf 7084369473998944649260) (lf 6375858207) (lf 6375858207)) (node (lf 12027736546106338197510) (lf 1008926170412744794) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1117020816129425608) (lf 1130534361910591562) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3342687) (lf 828755801064947750) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2483134469) (lf 102263909990452) (lf 936857579513495620) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 13690830900) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448519) (lf 1130517865075179532) (lf 14027448519) (lf 14027448519)) (node (lf 2023607) (lf 666609712141336588) (lf 2023607) (lf 2023607))) (node (node (lf 1302673) (lf 14630469643) (lf 1302673) (lf 1302673)) (node (lf 3959873587) (lf 125356540198966) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769417) (lf 138001058660388) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211535) (lf 81369766215700) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 7379562406379015110684) (lf 1269787) (lf 1269787)) (node (lf 106115691372703) (lf 136352327729216) (lf 106115691372703) (lf 106115691372703)) (node (lf 7181492323) (lf 138004279984176) (lf 7181492323) (lf 7181492323)) (node (lf 3350935) (lf 7674593216869081333786) (lf 3350935) (lf 3350935))) (node (node (lf 2885984291) (lf 105564659515436) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852101) (lf 15033253984) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449960551) (lf 6493884492663606050824) (lf 7449960551) (lf 7449960551)) (node (lf 3391851) (lf 999900283486847014) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1122439) (lf 837769590141796359) (lf 1071984268219891786) (lf 1122439)) (node (lf 1351106279510409228) (lf 1035953265466703924) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 101553310987325458780586000) (lf 936830094608564244) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056411) (lf 693631310174011404) (lf 2056411) (lf 2056411))) (node (node (lf 401425) (lf 15436144742) (lf 401425) (lf 401425)) (node (lf 65425170161687) (lf 109963645616186) (lf 65425170161687) (lf 65425170161687)) (node (lf 9224371956933029675210) (lf 101166210834470) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244315) (lf 7674638249566820237332) (lf 3244315) (lf 3244315))) (node (node (lf 120409073868947) (lf 8265096193911231774748) (lf 120409073868947) (lf 120409073868947)) (node (lf 869299194305118384) (lf 136352864600136) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 128108474425509) (lf 1130517868430622782) (lf 128108474425509) (lf 128108474425509)) (node (lf 3195211) (lf 936833390794637338) (lf 3195211) (lf 3195211))) (node (node (lf 1351717) (lf 981879283881033772) (lf 1351717) (lf 1351717)) (node (lf 58829040083011) (lf 1103458883646619656) (lf 58829040083011) (lf 58829040083011)) (node (lf 202317522141232) (lf 828752500516749320) (lf 202317522141232) (lf 202317522141232)) (node (lf 3252619) (lf 1071984265803972646) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286731) (lf 85771235524636) (lf 7674737344151785357360) (lf 286731)) (node (lf 1368103) (lf 100062672109620) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 1130514566271811592) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056439) (lf 792708305771692040) (lf 2056439) (lf 2056439))) (node (node (lf 24740152582149) (lf 1026922978950807610) (lf 24740152582149) (lf 24740152582149)) (node (lf 8707709974640019669132) (lf 7822320307239519846454) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1794259) (lf 138002668584982) (lf 1794259) (lf 1794259)) (node (lf 17248821441) (lf 1044925282898968588) (lf 17248821441) (lf 17248821441))) (node (node (lf 1220629) (lf 864776894657495068) (lf 1220629) (lf 1220629)) (node (lf 11585104749883086422042) (lf 9150485886046581620800) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1576312652513787934) (lf 138000118349866) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3162411) (lf 765702099425329174) (lf 3162411) (lf 3162411))) (node (node (lf 8117414155484147122316) (lf 126454307012636) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 55530505183301) (lf 8412724220483030745172) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726941351) (lf 1130517868967493702) (lf 135805726941351) (lf 135805726941351)) (node (lf 3277145) (lf 936849888569327652) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1335435) (lf 819749699509993516) (lf 127556637884486) (lf 1335435)) (node (lf 162730942447652) (lf 12885426228) (lf 162730942447652) (lf 162730942447652)) (node (lf 1695823) (lf 1103472078054785036) (lf 1695823) (lf 1695823)) (node (lf 2040053) (lf 936823494653018120) (lf 2040053) (lf 2040053))) (node (node (lf 7526974222789667537028) (lf 1008918476045942860) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 401453) (lf 9150539923744552026166) (lf 401453) (lf 401453)) (node (lf 134155184283796) (lf 1130514567479771162) (lf 134155184283796) (lf 134155184283796)) (node (lf 3178761) (lf 855760900920426508) (lf 3178761) (lf 3178761))) (node (node (lf 10256632915856606773254) (lf 819740901202378780) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564735) (lf 8412724209487914467392) (lf 1564735) (lf 1564735)) (node (lf 123710025212113) (lf 1103490772168654896) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408183) (lf 12348751894) (lf 3408183) (lf 3408183))) (node (node (lf 122058542669978) (lf 8412535047308448284716) (lf 122058542669978) (lf 122058542669978)) (node (lf 127007486189767) (lf 125358956118106) (lf 127007486189767) (lf 127007486189767)) (node (lf 136355080077512) (lf 134705745363024) (lf 136355080077512) (lf 136355080077512)) (node (lf 3514795) (lf 7305703377987562766374) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 123154631229492) (lf 127556905418820) (lf 9463472261)) (node (lf 102266125508746) (lf 1117009263874179124) (lf 102266125508746) (lf 102266125508746)) (node (lf 14966972619) (lf 127552745070604) (lf 14966972619) (lf 14966972619)) (node (lf 1693419988264583256) (lf 6272559594774731063308) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1302663) (lf 15033491552) (lf 1302663) (lf 1302663)) (node (lf 12282388643) (lf 136351656640566) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 1130514568150859812) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 7010456383720266088468) (lf 3326223) (lf 3326223))) (node (node (lf 50031738740763) (lf 8486367050803601473564) (lf 50031738740763) (lf 50031738740763)) (node (lf 105565935583390) (lf 954873079279550536) (lf 105565935583390) (lf 105565935583390)) (node (lf 7181459491) (lf 138001461477438) (lf 7181459491) (lf 7181459491)) (node (lf 3522881) (lf 7674611231267590848538) (lf 3522881) (lf 3522881))) (node (node (lf 6644097059) (lf 900814490588217388) (lf 6644097059) (lf 6644097059)) (node (lf 128107132035271) (lf 15301689444) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927727) (lf 630578720528236552) (lf 7449927727) (lf 7449927727)) (node (lf 3539307) (lf 1044939578295173158) (lf 3539307) (lf 3539307)))) (node (node (node (lf 4899086345) (lf 954863185889493046) (lf 4899086345) (lf 4899086345)) (node (lf 130304007577771) (lf 136347495776308) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085556937) (lf 134705744871444) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056429) (lf 76970377527308) (lf 2056429) (lf 2056429))) (node (node (lf 11879456909) (lf 1106026) (lf 11879456909) (lf 11879456909)) (node (lf 135802102669479) (lf 8265096210403906191418) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 137999849914406) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3375389) (lf 909808493555908628) (lf 3375389) (lf 3375389))) (node (node (lf 8043618171440365453450) (lf 8265123215508996046876) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1153027620231119024) (lf 116561923440716) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1099005867797004452) (lf 1130534361105285182) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3375437) (lf 828753601907441700) (lf 3375437) (lf 3375437))) (node (node (lf 3557138469) (lf 123156845821996) (lf 3557138469) (lf 3557138469)) (node (lf 99739700883462732043010058) (lf 137997836271624) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007735) (lf 7453223270889304653832) (lf 1007735) (lf 1007735)) (node (lf 3449251) (lf 127555698245674) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548899) (lf 954848892238331932) (lf 936845485422542896) (lf 548899)) (node (lf 6912598055) (lf 1008908577555300404) (lf 6912598055) (lf 6912598055)) (node (lf 1495239061920055308) (lf 134699301928968) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2056419) (lf 792708307113869320) (lf 2056419) (lf 2056419))) (node (node (lf 80999653353768227677749252) (lf 1116994971498381370) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 9150485880549023481910) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 16846225430) (lf 14698569875) (lf 14698569875)) (node (lf 3219847) (lf 1044926382410612748) (lf 3219847) (lf 3219847))) (node (node (lf 29139004465157) (lf 1026906483658752028) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015911211163) (lf 9150503900445091135552) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025195679) (lf 1130525563669954602) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309867) (lf 101166210138134) (lf 3309867) (lf 3309867))) (node (node (lf 253975) (lf 819749693805723692) (lf 253975) (lf 253975)) (node (lf 55531042021381) (lf 9150611997831264501844) (lf 55531042021381) (lf 55531042021381)) (node (lf 9076870068535266394278) (lf 134705745281094) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440987) (lf 909817289648930852) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597603) (lf 1008900883859898412) (lf 999913478834339920) (lf 1597603)) (node (lf 32438747504683) (lf 1008916274136809524) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449747535) (lf 1130496974353940492) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 891787498916200456) (lf 8121147495) (lf 8121147495))) (node (node (lf 253969) (lf 13690830859) (lf 253969) (lf 253969)) (node (lf 105564995944592) (lf 981884781439172662) (lf 105564995944592) (lf 105564995944592)) (node (lf 14899888326) (lf 138004279803930) (lf 14899888326) (lf 14899888326)) (node (lf 3326217) (lf 127552744620044) (lf 3326217) (lf 3326217))) (node (node (lf 10256632915856606773254) (lf 7379535384781250838556) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356211743) (lf 123158187999296) (lf 35738356211743) (lf 35738356211743)) (node (lf 140752589668572) (lf 1103496269726875696) (lf 140752589668572) (lf 140752589668572)) (node (lf 3391803) (lf 15569813526) (lf 3391803) (lf 3391803))) (node (node (lf 1297071879068286992) (lf 7084387488397454164012) (lf 1297071879068286992) (lf 1297071879068286992)) (node (lf 8486430125394151096454) (lf 14630600794) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13355992209000575549482) (lf 138004682096728) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 3457381) (lf 1044931881713664038) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074117765) (lf 136347495333895) (lf 122052099637316) (lf 11074117765)) (node (lf 26941055131685) (lf 119853881704500) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 1130488178797658132) (lf 16040845519) (lf 16040845519)) (node (lf 141303956185273) (lf 666609715228344332) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1187857) (lf 1117018059967332363) (lf 1187857) (lf 1187857)) (node (lf 837769598262853778) (lf 8265006138411358617658) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12765696389844702937114) (lf 134705745002532) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3162391) (lf 738671708655091732) (lf 3162391) (lf 3162391))) (node (node (lf 85232590957989897477251082) (lf 8043681221830785957916) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362592305) (lf 1008916274808094792) (lf 4362592305) (lf 4362592305)) (node (lf 15504007363) (lf 12349038680) (lf 15504007363) (lf 15504007363)) (node (lf 3227973) (lf 101165405241370) (lf 3227973) (lf 3227973))) (node (node (lf 12013838499) (lf 112161729380396) (lf 12013838499) (lf 12013838499)) (node (lf 114362699792520) (lf 16643981418) (lf 114362699792520) (lf 114362699792520)) (node (lf 1958118) (lf 936823494652641288) (lf 1958118) (lf 1958118)) (node (lf 3375473) (lf 7674737338654227218470) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13490069641) (lf 1035927978913873974) (lf 13490069641) (lf 13490069641)) (node (lf 130303739125901) (lf 7527109351664846848054) (lf 130303739125901) (lf 130303739125901)) (node (lf 1008921229322191048) (lf 134701180551190) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2105581) (lf 127552744243212) (lf 2105581) (lf 2105581))) (node (node (lf 14027202705) (lf 16643981323) (lf 14027202705) (lf 14027202705)) (node (lf 1107986675685277862) (lf 8486484160886587736122) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14832853149) (lf 1103496269055787046) (lf 14832853149) (lf 14832853149)) (node (lf 3178785) (lf 7674737328758622568468) (lf 3178785) (lf 3178785))) (node (node (lf 1946378253) (lf 9150566931048665137180) (lf 1946378253) (lf 1946378253)) (node (lf 5033730115) (lf 9150593979034708475980) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 134704133701700) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211601) (lf 1044926384021225508) (lf 3211601) (lf 3211601))) (node (node (lf 6778429477) (lf 126455380754476) (lf 6778429477) (lf 6778429477)) (node (lf 113813212455107) (lf 1103473177297993736) (lf 113813212455107) (lf 113813212455107)) (node (lf 1007715) (lf 6272640657369000624136) (lf 1007715) (lf 1007715)) (node (lf 3187075) (lf 936849889374634032) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 85769020735499) (lf 1071953475720118320) (lf 1204357)) (node (lf 100066766635142) (lf 918839882200645684) (lf 100066766635142) (lf 100066766635142)) (node (lf 121510062301325) (lf 138004279656456) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859763) (lf 936849886690279432) (lf 1859763) (lf 1859763))) (node (node (lf 95118293082253) (lf 105560230330375) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468971) (lf 8486421108292781178934) (lf 7449468971) (lf 7449468971)) (node (lf 12544308436063486623812) (lf 765696606900404250) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3285391) (lf 828759097855049740) (lf 3285391) (lf 3285391))) (node (node (lf 10537312403) (lf 10469408796) (lf 10537312403) (lf 10537312403)) (node (lf 9224227824150619963546) (lf 954868681233039424) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14967070879) (lf 134702523875376) (lf 14967070879) (lf 14967070879)) (node (lf 3522861) (lf 101166881308694) (lf 3522861) (lf 3522861))) (node (node (lf 4228112411) (lf 1008900880973856812) (lf 4228112411) (lf 4228112411)) (node (lf 12027628456416746422278) (lf 14227947604) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 136904835916005) (lf 1130517869235929162) (lf 136904835916005) (lf 136904835916005)) (node (lf 3162463) (lf 7674755351953225105444) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1409359877) (lf 11543085067) (lf 130854232637528) (lf 1409359877)) (node (lf 58827831894059) (lf 954875276826345524) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989319) (lf 1130507969470382092) (lf 6375989319) (lf 6375989319)) (node (lf 2040055) (lf 8191291192222633558024) (lf 2040055) (lf 2040055))) (node (node (lf 647215) (lf 14228185172) (lf 647215) (lf 647215)) (node (lf 12886352016) (lf 1008906379203444790) (lf 12886352016) (lf 12886352016)) (node (lf 135254830104774) (lf 1130496975964553252) (lf 135254830104774) (lf 135254830104774)) (node (lf 3260685) (lf 1071984264059142156) (lf 3260685) (lf 3260685))) (node (node (lf 1507476) (lf 8264979100320919928860) (lf 1507476) (lf 1507476)) (node (lf 11732417495893667069982) (lf 1035933474525855808) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1859683) (lf 96765278355504) (lf 1859683) (lf 1859683)) (node (lf 3162431) (lf 6493992588950267789338) (lf 3162431) (lf 3162431))) (node (node (lf 1297089473536049168) (lf 8265006130714777223212) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 40136939708425) (lf 9150612004428334268512) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676909) (lf 138004683096174) (lf 15906676909) (lf 15906676909)) (node (lf 3408231) (lf 891813892429758502) (lf 3408231) (lf 3408231)))) (node (node (node (lf 73735) (lf 425991) (lf 936857580050448454) (lf 73735)) (node (lf 11068262641749675245580) (lf 1035951066443415604) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436448841) (lf 1130507970007253012) (lf 5436448841) (lf 5436448841)) (node (lf 2056315) (lf 666609716570521612) (lf 2056315) (lf 2056315))) (node (node (lf 5435957261) (lf 15301640203) (lf 5435957261) (lf 5435957261)) (node (lf 1387172460461588500) (lf 9150449853951027707962) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610245066955) (lf 1103478676869480486) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293463) (lf 765693306419363860) (lf 3293463) (lf 3293463))) (node (node (lf 120407194837147) (lf 8412634117704157593628) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691389105) (lf 125357748158536) (lf 106115691389105) (lf 106115691389105)) (node (lf 1603345245797105732) (lf 138004682702958) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3227975) (lf 936833390257668122) (lf 3227975) (lf 3227975))) (node (node (lf 15235080355) (lf 9150539918246993887276) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 138000521404464) (lf 1663051) (lf 1663051)) (node (lf 16040902862) (lf 693629115311538184) (lf 16040902862) (lf 16040902862)) (node (lf 3482023) (lf 936839987864404006) (lf 3482023) (lf 3482023)))) (node (node (node (lf 221195) (lf 1116992772475125814) (lf 221195) (lf 221195)) (node (lf 103915728511117) (lf 9150422830154240180278) (lf 103915728511117) (lf 103915728511117)) (node (lf 1008921229322158224) (lf 134701985955862) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007261) (lf 6493947545257412608012) (lf 2007261) (lf 2007261))) (node (node (lf 1812111379) (lf 7822194192156302082076) (lf 1812111379) (lf 1812111379)) (node (lf 136902151184567) (lf 123157785346106) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832804045) (lf 134705745018918) (lf 14832804045) (lf 14832804045)) (node (lf 3326241) (lf 8191291198819703324692) (lf 3326241) (lf 3326241))) (node (node (lf 86322065875085) (lf 1008892085552283676) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161600707) (lf 125358016593996) (lf 14161600707) (lf 14161600707)) (node (lf 128108608643271) (lf 16845045828) (lf 128108608643271) (lf 128108608643271)) (node (lf 3375445) (lf 7010555471708161441828) (lf 3375445) (lf 3375445))) (node (node (lf 125905692565667) (lf 864791188308672564) (lf 125905692565667) (lf 125905692565667)) (node (lf 927853687049044106) (lf 1103478674856214536) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811059) (lf 7305658325498614562824) (lf 811059) (lf 811059)) (node (lf 3416479) (lf 855780690787549232) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 936845484885573680) (lf 548869)) (node (lf 125355399856260) (lf 1008906378532012084) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388921925) (lf 137997836648456) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007267) (lf 7674611221371986198536) (lf 2007267) (lf 2007267))) (node (node (lf 1400971) (lf 918836587893719098) (lf 1400971) (lf 1400971)) (node (lf 8707709976289488486564) (lf 8265006136212335362102) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698586323) (lf 16844881942) (lf 14698586323) (lf 14698586323)) (node (lf 9445858999802391134396) (lf 828752500785184780) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 12013756563) (lf 94568469331996) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 136351925076026) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034719) (lf 101166479269930) (lf 53332690034719) (lf 53332690034719)) (node (lf 3408169) (lf 101165404733462) (lf 3408169) (lf 3408169))) (node (node (lf 990878240020267148) (lf 125354795368476) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 46734412128323) (lf 8265123246295321624660) (lf 46734412128323) (lf 46734412128323)) (node (lf 128108608413863) (lf 138004682096708) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539285) (lf 792723700276658212) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1335431) (lf 94567060111404) (lf 12348751940) (lf 1335431)) (node (lf 2617548809) (lf 1035933474257109044) (lf 2617548809) (lf 2617548809)) (node (lf 8707854109071898132620) (lf 1130484879725854732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958565) (lf 1044939576281907208) (lf 958565) (lf 958565))) (node (node (lf 112711552835717) (lf 13422878792) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362477615) (lf 8412670160794827784246) (lf 4362477615) (lf 4362477615)) (node (lf 1098999269653364884) (lf 1130507970409906202) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3514795) (lf 936849886958714892) (lf 3514795) (lf 3514795))) (node (node (lf 14295408773) (lf 8264961085922410414108) (lf 14295408773) (lf 14295408773)) (node (lf 12953559213) (lf 981890278997311552) (lf 12953559213) (lf 12953559213)) (node (lf 6510338129) (lf 134701986119728) (lf 6510338129) (lf 6510338129)) (node (lf 3506485) (lf 127555160375318) (lf 3506485) (lf 3506485))) (node (node (lf 12819095707) (lf 7379517379178834346028) (lf 12819095707) (lf 12819095707)) (node (lf 13490512067) (lf 9150593986731289870426) (lf 13490512067) (lf 13490512067)) (node (lf 136355080093924) (lf 114357464399952) (lf 136355080093924) (lf 136355080093924)) (node (lf 3408225) (lf 7674611237864660615206) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630618117) (lf 116557561364532) (lf 108857557303364) (lf 4630618117)) (node (lf 102815948431523) (lf 1008922871206674484) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966989007) (lf 134699570364428) (lf 14966989007) (lf 14966989007)) (node (lf 2039929) (lf 5682263784414951669772) (lf 2039929) (lf 2039929))) (node (node (lf 1695889) (lf 14630871130) (lf 1695889) (lf 1695889)) (node (lf 3959840803) (lf 1035927976967716918) (lf 3959840803) (lf 3959840803)) (node (lf 1549291054346960968) (lf 1130507971080994852) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3244303) (lf 6125012668180596998164) (lf 3244303) (lf 3244303))) (node (node (lf 32437539397651) (lf 8043645193033766928412) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015911309471) (lf 8043699260418551283784) (lf 105015911309471) (lf 105015911309471)) (node (lf 6913024067) (lf 1071953476190060592) (lf 6913024067) (lf 6913024067)) (node (lf 3375425) (lf 747682206444732442) (lf 3375425) (lf 3375425))) (node (node (lf 6644080675) (lf 7822320301741961707564) (lf 6644080675) (lf 6644080675)) (node (lf 44535120437257) (lf 136354475212896) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960527) (lf 630578719186059272) (lf 7449960527) (lf 7449960527)) (node (lf 3441003) (lf 127555698212902) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1368199) (lf 837769595577647158) (lf 999913472794493008) (lf 1368199)) (node (lf 97318390292645) (lf 1117018059967332404) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858317001) (lf 1130517865612050452) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056379) (lf 738667307118805004) (lf 2056379) (lf 2056379))) (node (node (lf 663569) (lf 15435874315) (lf 663569) (lf 663569)) (node (lf 11437512784544503578662) (lf 918836585679126586) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224371956933029675162) (lf 138001058676774) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277083) (lf 792714904183635988) (lf 3277083) (lf 3277083))) (node (node (lf 6862900449933387776138) (lf 8412670146501176623132) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9445602264933595545776) (lf 8265096220299510841420) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 130307766132901) (lf 138001460691006) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260747) (lf 1044949473094664218) (lf 3260747) (lf 3260747))) (node (node (lf 3557072931) (lf 119858310889516) (lf 3557072931) (lf 3557072931)) (node (lf 58829979623499) (lf 1130480481410842632) (lf 58829979623499) (lf 58829979623499)) (node (lf 24696717360) (lf 7010501413119470108680) (lf 24696717360) (lf 24696717360)) (node (lf 3375481) (lf 1044931881982099498) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548875) (lf 819740903148535836) (lf 891809489148756016) (lf 548875)) (node (lf 3691307043) (lf 1116992771199516724) (lf 3691307043) (lf 3691307043)) (node (lf 1495239061920104516) (lf 1103496267042521096) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023651) (lf 7305703361494888349704) (lf 2023651) (lf 2023651))) (node (node (lf 24740957921293) (lf 102261695397895) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709976289488437388) (lf 8043681236124437119030) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728707) (lf 16845045782) (lf 1728707) (lf 1728707)) (node (lf 141303889002688) (lf 828753600296828940) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 29139004465171) (lf 954848888547082268) (lf 29139004465171) (lf 29139004465171)) (node (lf 103916399583387) (lf 109964048269376) (lf 103916399583387) (lf 103916399583387)) (node (lf 1576312102422429726) (lf 1130512369530224682) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3195179) (lf 792723697592205334) (lf 3195179) (lf 3195179))) (node (node (lf 990895282651824268) (lf 1116978477548781596) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 55531042054213) (lf 8486511196778003169364) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 134703462678598) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342681) (lf 101166076330020) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1597579) (lf 837764098019508268) (lf 936859785516154954) (lf 1597579)) (node (lf 162730942447624) (lf 918844280247222324) (lf 162730942447624) (lf 162730942447624)) (node (lf 5436465227) (lf 1130493675819008012) (lf 5436465227) (lf 5436465227)) (node (lf 2007269) (lf 74772696825864) (lf 2007269) (lf 2007269))) (node (node (lf 7527046280383705464964) (lf 112157300195339) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362477613) (lf 116560447045686) (lf 4362477613) (lf 4362477613)) (node (lf 14967005383) (lf 1130517866014703642) (lf 14967005383) (lf 14967005383)) (node (lf 3211529) (lf 1044939576550342668) (lf 3211529) (lf 3211529))) (node (node (lf 1252017190627065862) (lf 9150404801462079504412) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 35738356244535) (lf 8486511185782886891584) (lf 35738356244535) (lf 35738356244535)) (node (lf 141302345490641) (lf 891809491497566256) (lf 141302345490641) (lf 141302345490641)) (node (lf 3424567) (lf 15570763798) (lf 3424567) (lf 3424567))) (node (node (lf 4362330141) (lf 819749697295401004) (lf 4362330141) (lf 4362330141)) (node (lf 15503794375) (lf 1035947768177016922) (lf 15503794375) (lf 15503794375)) (node (lf 61030076801099) (lf 1103512764549021776) (lf 61030076801099) (lf 61030076801099)) (node (lf 3375461) (lf 7453277330577507614758) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10000343173) (lf 125353386082356) (lf 114355115524164) (lf 10000343173)) (node (lf 837764100167843978) (lf 14227767348) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16040714443) (lf 1103512759985618956) (lf 16040714443) (lf 16040714443)) (node (lf 206716307144792) (lf 6493920523659648335884) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1695879) (lf 15033171979) (lf 1695879) (lf 1695879)) (node (lf 12282388627) (lf 7379562422871689527354) (lf 12282388627) (lf 12282388627)) (node (lf 50033349713947) (lf 1103496268921569316) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178773) (lf 7674539170375017906196) (lf 3178773) (lf 3178773))) (node (node (lf 50031738707987) (lf 864776897476165660) (lf 50031738707987) (lf 50031738707987)) (node (lf 105565935550622) (lf 9150539933640156676168) (lf 105565935550622) (lf 105565935550622)) (node (lf 15504023779) (lf 138001998348358) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 765696604954247194) (lf 3547567) (lf 3547567))) (node (node (lf 87650737709102135901454371) (lf 9150485875051465343020) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 114912455614601) (lf 136354743648356) (lf 114912455614601) (lf 114912455614601)) (node (lf 61030076833871) (lf 7674512142180183867400) (lf 61030076833871) (lf 61030076833871)) (node (lf 3211631) (lf 891803990382641190) (lf 3211631) (lf 3211631)))) (node (node (node (lf 9740205138888510980100) (lf 981884783653765174) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 868404) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724066449) (lf 138004279754772) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056413) (lf 909804095509020684) (lf 2056413) (lf 2056413))) (node (node (lf 14026940557) (lf 868363) (lf 14026940557) (lf 14026940557)) (node (lf 855785096552530086) (lf 9150539925943575281722) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 15101305051) (lf 1103490771497566246) (lf 15101305051) (lf 15101305051)) (node (lf 3440925) (lf 936830091722784788) (lf 3440925) (lf 3440925))) (node (node (lf 8043618172539877081226) (lf 8412697168098940895260) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1153027620096901296) (lf 981896876067078220) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1099008066820260004) (lf 134703462531140) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3457357) (lf 7010510435711887654948) (lf 3457357) (lf 3457357))) (node (node (lf 3020201989) (lf 8486529189186280128556) (lf 3020201989) (lf 3020201989)) (node (lf 99740291179273090748661770) (lf 1130488177992351752) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974947) (lf 7674584199774221926408) (lf 974947) (lf 974947)) (node (lf 3473785) (lf 855785096081817648) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 77978150488493595035746308) (lf 981870490002604060) (lf 8191291214212866113584) (lf 77978150488493595035746308)) (node (lf 6912663591) (lf 1116994970222805044) (lf 6912663591) (lf 6912663591)) (node (lf 121510062301387) (lf 137997836812296) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056403) (lf 1044931879700398088) (lf 2056403) (lf 2056403))) (node (node (lf 81000833945388945089052676) (lf 12483354682) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 109963377180726) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 138004682096662) (lf 1744981) (lf 1744981)) (node (lf 3227907) (lf 828755799320117260) (lf 3227907) (lf 3227907))) (node (node (lf 46732801187861) (lf 1035913683047710748) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816351084699) (lf 112163071557696) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101321423) (lf 138004279935018) (lf 15101321423) (lf 15101321423)) (node (lf 3391789) (lf 936839987327189014) (lf 3391789) (lf 3391789))) (node (node (lf 516127) (lf 864785690750517292) (lf 516127) (lf 516127)) (node (lf 97926090784102505085681668) (lf 125358553464916) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076843046387410583718) (lf 138004280164422) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473755) (lf 936838887815807012) (lf 3473755) (lf 3473755)))) (node (node (node (lf 7158066364012550996100) (lf 1026915282100977708) (lf 127557308973136) (lf 7158066364012550996100)) (node (lf 58827026571307) (lf 109958276907060) (lf 58827026571307) (lf 58827026571307)) (node (lf 5302214727) (lf 1103478675124649996) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 7674755336560062316552) (lf 8121147447) (lf 8121147447))) (node (node (lf 647185) (lf 116557561544788) (lf 647185) (lf 647185)) (node (lf 12886352044) (lf 119858981978166) (lf 12886352044) (lf 12886352044)) (node (lf 16510599378) (lf 1130534358689366042) (lf 16510599378) (lf 16510599378)) (node (lf 3178765) (lf 7674755338759085572108) (lf 3178765) (lf 3178765))) (node (node (lf 12416360585) (lf 7527109337371195686940) (lf 12416360585) (lf 12416360585)) (node (lf 34638576148527) (lf 8486529200181396406336) (lf 34638576148527) (lf 34638576148527)) (node (lf 1153045214564942032) (lf 936845487771353136) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440955) (lf 936859778536783894) (lf 3440955) (lf 3440955))) (node (node (lf 1297089471254331408) (lf 837764095804915756) (lf 1297089471254331408) (lf 1297089471254331408)) (node (lf 1646665) (lf 136354072559706) (lf 1646665) (lf 1646665)) (node (lf 13355992209000575352874) (lf 138004280361054) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3506533) (lf 8781442903887011250214) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074183301) (lf 136348502523956) (lf 15569977412) (lf 11074183301)) (node (lf 26941055131661) (lf 1117012562409111604) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092566125297862) (lf 1130494775867523092) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153058410315284712) (lf 7305577262904345001996) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1140957193) (lf 1117018061242564708) (lf 1140957193) (lf 1140957193)) (node (lf 1387172460461703204) (lf 8412580091001303466042) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12765696388194831515674) (lf 1103512761596231716) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211543) (lf 828753600833699860) (lf 3211543) (lf 3211543))) (node (node (lf 85232590957989897410068490) (lf 8412616103305648078876) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926223028272) (lf 9150593976835685220424) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007331) (lf 138003608961118) (lf 15504007331) (lf 15504007331)) (node (lf 3342661) (lf 127555698114586) (lf 3342661) (lf 3342661))) (node (node (lf 15235063971) (lf 8265096202707324796972) (lf 15235063971) (lf 15235063971)) (node (lf 1044949476249747592) (lf 137999045009434) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040902862) (lf 74772696449032) (lf 16040902862) (lf 16040902862)) (node (lf 3408241) (lf 891803991590617126) (lf 3408241) (lf 3408241)))) (node (node (node (lf 900799099506311300) (lf 100064618692662) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915728511141) (lf 8043618185729653817398) (lf 103915728511141) (lf 103915728511141)) (node (lf 8265082710607389065360) (lf 137999715434518) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105565) (lf 6051225687487578062860) (lf 2105565) (lf 2105565))) (node (node (lf 936845489248239752) (lf 16644137080) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1107989974287311014) (lf 981886980462428218) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 15101305045) (lf 1130517866820010022) (lf 15101305045) (lf 15101305045)) (node (lf 3211553) (lf 7674755343157132083220) (lf 3211553) (lf 3211553))) (node (node (lf 15944730714125) (lf 119857237147676) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033746499) (lf 123158993305676) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012121219142) (lf 114357464334404) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3244369) (lf 7010528450110397169700) (lf 3244369) (lf 3244369))) (node (node (lf 6778298373) (lf 1116987273641803820) (lf 6778298373) (lf 6778298373)) (node (lf 120410416455883) (lf 1130494775062216712) (lf 120410416455883) (lf 120410416455883)) (node (lf 1007699) (lf 6494001586253917896712) (lf 1007699) (lf 1007699)) (node (lf 3219847) (lf 101166881636400) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 85771235967004) (lf 936853188446388286) (lf 1335429)) (node (lf 126455045701766) (lf 954868679756480564) (lf 126455045701766) (lf 126455045701766)) (node (lf 130306155323533) (lf 1103512759717183496) (lf 130306155323533) (lf 130306155323533)) (node (lf 1728691) (lf 101164197281800) (lf 1728691) (lf 1728691))) (node (node (lf 112710479126669) (lf 12886007872) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243495) (lf 918834386655871030) (lf 4228243495) (lf 4228243495)) (node (lf 12544308436063486623764) (lf 1130496975293464602) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3318163) (lf 792710506137124876) (lf 3318163) (lf 3318163))) (node (node (lf 14295408787) (lf 6863008536317934354460) (lf 14295408787) (lf 14295408787)) (node (lf 9224218816401005428890) (lf 9150539929242110165056) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1008928926708908190) (lf 101166881923120) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375413) (lf 96761587040278) (lf 3375413) (lf 3375413))) (node (node (lf 6375596059) (lf 1026915279751774252) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 136353669906516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608659657) (lf 138002265997386) (lf 128108608659657) (lf 128108608659657)) (node (lf 3211615) (lf 936838888352776228) (lf 3211615) (lf 3211615)))) (node (node (node (lf 2483101701) (lf 11543863340) (lf 936853181466968126) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 981896874993221684) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 137998105083916) (lf 7449731143) (lf 7449731143)) (node (lf 16712130743) (lf 1044949471886704648) (lf 16712130743) (lf 16712130743))) (node (node (lf 81605370723245044590002182) (lf 14227767307) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 9150593966940080570422) (lf 1466419) (lf 1466419)) (node (lf 53332287332425) (lf 1103478676735262756) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293453) (lf 693635708220522516) (lf 3293453) (lf 3293453))) (node (node (lf 12349243528) (lf 837755299711893532) (lf 12349243528) (lf 12349243528)) (node (lf 11732412989545260630046) (lf 126456722931776) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6913040483) (lf 1130525564072607792) (lf 6913040483) (lf 6913040483)) (node (lf 3244351) (lf 738675005847797786) (lf 3244351) (lf 3244351))) (node (node (lf 1297089473536032784) (lf 8412580083304722071596) (lf 1297089473536032784) (lf 1297089473536032784)) (node (lf 48933703852103) (lf 125359358771296) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906480301) (lf 5460866824533992112136) (lf 15906480301) (lf 15906480301)) (node (lf 3424615) (lf 909828290939273254) (lf 3424615) (lf 3424615)))) (node (node (node (lf 188423) (lf 1105972) (lf 999907975236354118) (lf 188423)) (node (lf 1351106279510458404) (lf 123152416636980) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6510223437) (lf 137998641954836) (lf 6510223437) (lf 6510223437)) (node (lf 1007723) (lf 8191020978444014092300) (lf 1007723) (lf 1007723))) (node (node (lf 139273) (lf 15301959780) (lf 139273) (lf 139273)) (node (lf 1499191) (lf 105565599039546) (lf 1499191) (lf 1499191)) (node (lf 122610245066907) (lf 792724802137096230) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326231) (lf 828759098391920660) (lf 3326231) (lf 3326231))) (node (node (lf 102814874558611) (lf 918820093004709916) (lf 102814874558611) (lf 102814874558611)) (node (lf 141300197744817) (lf 126457259802696) (lf 141300197744817) (lf 141300197744817)) (node (lf 1603345245797105700) (lf 138001460527166) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3260743) (lf 127553684144154) (lf 3260743) (lf 3260743))) (node (node (lf 12013887651) (lf 116559775957036) (lf 12013887651) (lf 12013887651)) (node (lf 50033081294923) (lf 138002266234954) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449747505) (lf 1044919785072312328) (lf 7449747505) (lf 7449747505)) (node (lf 3359091) (lf 8191291208715307974694) (lf 3359091) (lf 3359091)))) (node (node (node (lf 352267) (lf 12214255623) (lf 352267) (lf 352267)) (node (lf 130304007577741) (lf 102266795671606) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008921229187940496) (lf 138000520839190) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007229) (lf 828747003226963980) (lf 2007229) (lf 2007229))) (node (node (lf 1812127763) (lf 8043555121041219354652) (lf 1812127763) (lf 1812127763)) (node (lf 16711622839) (lf 125356808634426) (lf 16711622839) (lf 16711622839)) (node (lf 14832803997) (lf 127554489901094) (lf 14832803997) (lf 14832803997)) (node (lf 3424547) (lf 1044949472692011028) (lf 3424547) (lf 3424547))) (node (node (lf 121506572230805) (lf 9150593952646429409308) (lf 121506572230805) (lf 121506572230805)) (node (lf 15235342531) (lf 126457528238156) (lf 15235342531) (lf 15235342531)) (node (lf 135805726957799) (lf 138003608223812) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391829) (lf 792723698934480932) (lf 3391829) (lf 3391829))) (node (node (lf 125905692565637) (lf 900819985864507444) (lf 125905692565637) (lf 125905692565637)) (node (lf 981897982156300426) (lf 1130500272620437512) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 679987) (lf 7674593206973476683784) (lf 679987) (lf 679987)) (node (lf 3441021) (lf 7305766433879904206896) (lf 3441021) (lf 3441021)))))))
set_option maxRecDepth 524288 in
private def p41165 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45628a3c35305be0d2a480c19b02591d9e2cf82068d231a4436a812e8dc308f42bb82790ce219ac3338351069a0bec1b7423d847a03248a3423d98a2036403d86710cde1b8468c8767228e03340d581a71b72325c65b818b02ea03fc02f91331202455405f82991a06087416f812d0dae1a543718151047a26428a3c57722e6199c8a347678aee45cc3338767228f451c1a6476798a215dc0189149196e05d43708d190ce219b414681d11a060a64030803501b2240403d866501a206ac2018db9192e369489980ff099a1d9a8bac7f70dc51b86628857722e60364480807b04a6199c332826704a233640188035008a452465b8175012a1adc34886e122ea0d3406881ab080636e464b8da501fe13340a951758aee451c8b9c6710cda45c6333828b051e453e043914ea25b15dc338866d0cce0304062834d056644b4145916d851e453e0e98250a25b15dc33380c5069a0acc6a5912d0ce219ac075836f229e3082856c4050cca438c20d8d9b1b0e36c4031843106e60ee48b68db9089a147c29090aca2df1fd43ac516d8862018c0cf916b817e45a636391678d321d741ce476782a602fc371869d8fee1b12004c1530dc61b9c34a869d0d8a1d9c05f800907d915de2bb8d5c846f1b9c3e88766846b017c03f866722aa02fc11a82371609459634891638dea06da8aac0ff00be45528b0c0e522b94496338866b0cce44928afc667069a034c1a9842d22bb06d405f915ba2761bd28a8c6670cca452e042816aa26f44dc0ba808318a115de33385771a960d741a680c5056915de8a28d190aee095466c825718a2452c610805d01ca2404148807f22a206ac0d38db9192e32dc899915981fe455e05f91558d8e454e34c86d9025d45463338351229f0bac8a6c2291a05452e02a80830ce219bc0758201015600c409b81892293069c41f513d8db61f4438151398daa1fd4356512f8dee1c163fb86d08aef1c146ae835d1a9644bc2bb8667040633641128d0305d60d42382c705225f44f433288331202185c30680c50356069c6dc8c97196e03fc89c912ea28f0d746ae51458cce450e043824ca283039c6d8513f88360ffa863c089218d1c16333834c8d3f1a7c382513d8cca185c30681ab034e36e465b84cd225f36943e2d0e30979082e3fe87c48407080c00f820a9203065464b45778aee44bc480513b8fea1b0a89cccb7226e44cc03e86710cde199426688ff02a6062c0c486e700a602bc34e84050ece0fb41ba8d86a26f05c40b9817518e2314489ac053015544ce332843d087244c66cd90e31b4944be33380cd06a124062bb866706960d440d581a7120230846ae835d1a9608a41158d03224e3362480cd5d196e36e4338866f0cd604dc6da853518e206242928173120144b6333912b818a0d42894c067224f074410e47db8bc61a9635287daa24b03c4891c36f0699445633686150c0a01442b74577a22a15da890c021223f00d410045778aee27ea88ec0eb00ed1fe63fc8668a23719bc30b860509492f8e22c8420907f199c33286ab810a05ba2bbc66d0c2a18142b48be30c2e18344fc883f13a2167c4fa85450c6a192c3f386ab0f7615dc88cc39b097120fe33289e70cce26ec41f8db50cde185c30284c313be129c87e811f02da241c0a58cb6a22f185c30684b8a22b19ac306860505fe1962889c64505f60b3417947318c6213f425246a98d521cc2888c30b0e661aac3f3864aa1f743ec399510f8c6219620edc1db03ba1882886c32921e11a9e35387f0a21718d432451098fd21c863fe87208d471fac351874b06ad441e31f862d0d160bf432c5105a19200da881c6ab0e8d44063a3872b900e1caa87fc2171fb943f6318848509fe049425350fb900e1c7a865c2d90e4719a486587228fc71f8c30047818fda1e0287cc7990f5a1ce287bc77d0f23201c3c850f58cce0c6c18e82d1049543ce3f68722a1e3140487650ef83c2092a876c09f031511fe194868688eb11d4063847ea1d718bc2b48681094943a60ea81d321c1439e87090e5810e074c12550a786f6429a871c08908960dec201431f8cce0c8c18f50e18cce0c7a86fc0c5018e147a86ec63d0cb51cf63fa873ca1b70c9c34350d980d219041da50d78ebe43563e886daa1a70ed42c2c57d0b0a1882868c0cb019e00da867c6270ac6433633487b321971fb43ff50c983aa075c31044b58c8212d4034844b0769431e2268402a18b18f432b50c388aa034a860c4f9084d42fe307861b096d42f631d865a8f3b1fd43ce50bb89f210aa85cc9c306462b7285bc06507a601da85ac5bf0d0d42ce223847ca163199c58250af80ca03c403b50ad873a42ae232875921531fd43b950a78112112c1fd44bb8976184425a50a58cd619bc29d50a38a5e14b434350a1981a133460c509f80ca11141e783b4a13b19a41ab87fb0ffa1d2284dc50106561a1a84cc6170c120ca484bc5010d0d425633083e721271344848c6690f22423e40387f8a11b1894325855f21171fa43d8c7fd0f614226330908784be4216334871b0fba2002841c6170c1242062df84f90d0d41fe33083e709ad41f60828109031141ee235847301a541e60848168a0ef1894262864e8c9b189431b864c891312242458036a0eb0abc2f350738cc60b141978308a0e30abc12f506f842e08b2324c6250c9141b622e846116e9) (ReplayFast.packedGroup 6 0x1ccc4038747248b0ac41ab524385f60bca3f5c7ed0fd5490636580bea47f0bec1b4477f8ffa1dfa91ec62b05860b6291dc4031ac548e61288d0aa4630d4c91890b0a46f199c9188adaa46b326c65386190c1a199c63982f905c648c453d523386ba3292918cacb065e2d0a881c35722061cca917c5730ba548b616182d6a457358c21d8d6ca4530214333824ca44f069c1a85223810a19943339222a44b02143328667007600f461e8c5d244704040be816ca43b11242ec46d18da21fdc35751cb993e16c46564d5b8906423a690c2a5243a002411e91cb19ce08941148cc51802356c6909125818a4492690cd5d1a4148768e586190c1a199c90e835124460bd2850d0a117dd488e2ea860d0c2e163c910c4bd243f11542ec521da3960a94306861701a206ac2ee92152341486e22480d2a4330a441498cdaa42f48241a851df887a10e48ef52158b1e12f2909c22b1975484607591b4a41f04048a451cba3960a9434c9209240d44d606280c9226948369068c2702e630aa906c17902ea3152903c667240d476631591d8a417199c18082ff0695482606885d8a40f0d4417d834ca40b065464551d985864762901c195032631ca900c19518f547fe09680ff01f631528fec24123f702fc34e870e8e1b1fd438651cb8cce26ec11291fb13660d2c162830113f6268c3128637239547ee17d91ed856227128e3d1ed238e30d288ec43f087610d42168065239e46bc6218d9d079e013488e51f98cca34448718d0ea3ef19941ff91cf080a00ec04b51f5839215d410c51f38fca1c028f8c12d18f547be112822917e547b612d8257197947ae37c86b18fca1ac28f4c665181a438c6054699801246640728c79032a1a628f3c5df19ed4666333807900fa01fc64d8cdb034e466234cc00918f2017c11e91e1052e02fc36386990db2474c8f2c05f025d478e2d88cf2a3c3199421d843f23bf33cc8718cf0a3bb017c8ca51d381f203fc8e951db81d202fa8ecc2d721f60c2a8ebc8070e6547562ba8d96a3a7452464d51d181a20d428e7c6650112438c1ff8c41083636328e6c62b23970b5c8e4d1090c95471e12a8c2ea38b33cc2ba8d88a3871fdc35c51c18cca326c656857521c632aa847c6010cd2423c3ef51bf8b8a2ed28dec055015546ee3fb870ea373064c0ba80bf012e46de36187f50d6d46d6041804d015546ce3338b02a36319c4337804d009e063289fc443227d46be21d843f1b111a863b080bf0d421b328d6c6c7017d46ae2ef8d12a35302fc1cf86c7234f1f943ae51a580c2018c67851a38aea467a89fc0830cca44fa8d0c6710cd6199c30c860d05ea0dbc1a5519f86ee0e928ccc83f232300c4128518b8cca10ec21f88ff9a66438c6984695a1c6364a004c00922e6451411e86951a1208f400486950ce219ac333807f11fe0dbc1a5834d05be06440d581a72315448e65590e31959357602890b69a43177c6a948ff847a002434a8d208dc3022422180d28d2b45cc8a280670ce219bc333866505d60d4410e80c901a206440d581a7006a07040e8818b08061b8434a8ca11872330c6828d3f1a6605d4266825911fd1a5602f82371aba448c34a825504ae30ba891c297195a46446d04d5d8ce219bc0c58665186a32f464f8d111a2a096c0ba84cd11fd1b8606491451aba31ea004c06700120744370823d0ce219ac3339123032206ac0d3836f06960b7c8cc519da32e02fa8cdc7e50db146660418577046e34848c5c2971906329402f80ff01ca04b48c591978db21f9436351238ce219ac3339122a32b02fc36391938d321b6409a51898bbe304a8c3c5df195d0ea62d88c8a846f01f403f8c9e801319c433586670012462211acca1033631fa0f9c7f50da9002600486710cda020c2bb828700ce08f433786170c2a181406281910356069c11b807f053a464c10e821f05d6461c0268077015e02ac0c4811d006e0ea42b783850836329411a825503e6039c69c423593e607de0fa89a283e7095463f8d3f088208d20f7c1ef03ee07cc4cf5193998631dc64c8cd323230394220915980be45628c6c0bf227744ec356518b9906355c02f8441017d461603386e185d6087211bc067043a0bac68440098ce219b40418577050e08f43378665003e00c401a9149231603140688191035602bc0558403031210140b886e1006245240e0807f053a461402f8009231a328469f8d3301fe110426685b107e208dc0a9518f8fa21b9a8c6c22b04aa1a546a8813718191a5614e807f087616c4120870f0d2a1b1407280be8013330c64c8cd3199a03fc0728008a31719c4335866723130d341a882eb06dd461e690822b18014616338866d0aee0a1c3338d5d06a20bac6414d5d8062452401a866501a206ac2018c7f18ee31cc6458c9104aa16c426689e48dc31b8463d4cc999922fcc1de8cca8dc3341464f8d151a22039414b807d01fe002622084cd001115de3339184847b19c433686670aee08f404186e1225a3574143918583b209426aed12d22fe35728c1c1c500fe106c6c38da500960dd400b518186a606d28bfc66706ba0bac1a5512d8dc2336411e912d0c2e18346818227184236f4032804d22fb01dc8bdc3d1097145e633386190c1a45de1a8834d06ba0bd2370c23d0aee09bc13c8d191a9601fc14886e1032206ac0d38db9192e32dc899805f01ca)) (q (ReplayFast.packedGroup 6 0x4ae636d8191256f017409946cb844e037c95a81a903220344064805d0cce0d4c95b829f25724aec65e8cd32526094461781c100f61b2a95dc1a924fa345493e819101a2031415c85d904f2346461a844100f602fc19e86c90fa21d0295cc29f256a051439981a90322034402e85cf0fa21d0419e52ad8322032402e86650cce4ab295bd2b5028a1ccc0d481a703220344064805d0cca199c66380df24fa342c2e787d10db61bec956c12d036a03e495652b5828a1ccc0d481a703220344064805d0cca4ad41718d690452089c109821701be3494663927d1a1601fc2ec8d6d088216c405f8d630d8e438c20187e51ac20dc43ae83a4a2b702fc8ad81bca56b069c95a822924914ad68c08c29007606a464892af034e321414f80df0322017495880bf0d8a1fdc34986c30fea1bd435b81450e66031406486650cce083c1f2816d02e206d404a92b386a6094c15a43e581a20324332803301f20404201801718a6322c1f28179012d46060d48c91255e069c642829f01be064402e92b1017e1b0c3fa86f52446089c63b918111d94ac603f807b18f64a4c61452af8cca10e421e8c8b21c63222956c17102d94a9e0d3819100ba4a9c955cc5d01f604ba954c439017d4a9e0d380df035235a40c880d10192017433286672446040461e816d00f605c405f8439086610f48fb8d62a49334941718c7ea30305c40c88c77230249222e7c299039201fc3648703017e08642b985cf0bba44cc6dc52a581fe066c03f830705c6054493892a3a3361b928a7d23115b51a7600b80bf0d3a1a4a38ac7a30e29330e3338cc3229e3412365c33d0e7e1d0c3f287a30e021b2c10c80bf0ae611042ee9132a53f4a7c65b527d83a649f2950c40319994a7e1838d18a53b100c69947558fca1d5294dc1d305154a663a28760a52f03b49498cdb053633a494ac35d05794a4e041866704d60932948c42d23c24a3e2ec8d028dd31d0c3d186e8a51b46dc05f528b80aa09bc944c1d304014a1e36280bea15302fc23290a90d854a1607d8c78a50734141838d24a503021c2bb527f82e205d44768c3aa4fb199c0438267049d49ee0b881b4a30b07448c25279860e054293bc05d01ae025403792758d621aea938c0ff0259498e183823ea4ab069c1a6520f80fe08fa8ecd255017d05ae04286710cde199433382b5018a03b40b59103907e04040c747338cba0cdc48c806b0272199c58282fb168629bc88186190c1a483c17c820d058618ac1aa92630cba0cdc48c806b0272199c58282fb14de0b0c338866d03ca07b44fc91d9100e1ccc186823324df0a1c936c28d01da0af28ecc62b0e3e0b64086813aa2070b0c8ec830b0456440a907c1a7240d04e630c860d0272483c1795215a42a177239ac7fd0e69490e02e80df032a06d409691ffa3361be262ac7d10e252f5e06282bc92330cdc48c8c5523fe328416f8c732406017c09986d50fea1ab49218bef19622f5c0208ca8a48704dc65251ffa3fe48cc8ff83370c321834921526b8ef648d63a286c0a3ff47fc15e46bf8e2a1e8c35f51ff996219bc33580f5195e14ec2948bc4a37b3264888c0ed04f20ad25ebc0e100de0f246544919a406246465086710cde04340c48ca5066e0bec4c8920d11da3264076808305be444465391bd18e615dc15a805f23fe327c11b82530db60a6c0e287d117ad46f619b8ca505f648d2888c919194219c4337810d0312329419b82fb132248344768c9901da0b7c1758c9b18e60ad403081c323fe094c13586db193e08dc3e8829917af1c4c12049198ce219bc0868189066e329417d865d0cce2f5c48c894f127e0d548ec8ca7044a0bac64d4bd78cde043419b8ca505f6181430b84a7056228a408b8b1c91db020c076827923791f3e1de8ca8866f19c43378bd7066e06244c88c550c0a185c5378117094e2e7219bd11121622f5c565808511da199419b88ef24d649bc06881a9192249b463c82230aee449c10e857318f631dc01a81c114de07b4201824119161c3c21c85d90fee1f3c64b526da4d649bc06280850cd619c49189237065a0dac476866f0cca199c10b8bd124e205b40c7927518ee49b4113804d17d949d63358671246248dc196836b24e709e415c5271818a314c042801d02b249b44c88179185209e4055526fa4d602143358671246248dc196836b11da19bc332866702d620fc0c78031003a03b410e8c79042e2f44925926d98ee29bc11381f517da2f3464a859f00ed49ae3358671246248dc196836911da0b8c1729257107e00c410e865d17b60c045ea92698c96499e33487e90ffa1fea932c1b522a61be2931c2d7045a498639287098fba1c2292fc58709791f3e3e785d0a4bb183430b84bca27702fc89d806ea4b70074026818f02d92f5e5eb810124b320fc92bc1a9239149563e886c8a393183430b84b697af4444918923718e60434652830115962f5c8589111058a0b945378bd523920b62929c6710cd604dc1b452518bb2325a353c6a70f09444688890b0a49319c433780c524920ad2927c66706ba0d2a888d111159549368a98710a4970214332866702de05ac338866f006200740808201249309e40c752478d3233823c9c7fd0f254446162865d248e2f5431286372221491e9238b430cce0c046a692271949491e32e9249058a491a924c65d141a0b0c923c30b0e8f) (q (ReplayFast.packedGroup 6 0x35e4364873f06d602fc19c85d9060e052c35c92398b8e2ad290ac69107ca0cc40c8805d193633a407f9271242a490c36c8c3302e205cc3f28c570e7e44d491c8cdb0536493618383388d230f94198819100ba1a4464d8ce900fa03fc90a8c3324be05c40b98c57226a094c91c8cdb05360c1c93288ed19760714926823ea4cb0f9464d8ce919b60c1c338866b0cce0dac56f5239a52609bc91c525fa42a30cc1f28c9b0322032402e866722660c1c66d82512526074c91cd21319c148561f28c9b00fa0cc406f8191019201743338175036a44cc37d83070fa2336c35e824d04a600ec04a513381fe01f48994cc982e24992198c66706a60cc416f834b19921a46171915307ca329c07f80df0322017490a806f0d221ab290ac0411abd46f606486670382072491c51539ace0f246af4cc986a6199c19882df06960f940c8805d193633a403e80ff065e33240b8913382a2447e8a986e499930f9464d80c5019219bc3358667128605cc0ba81b118ae30cc57e8053015a33e429d846d19da0f24572433186a6037c1f28191018a01741988d79193601f493886d50db61fd43e886b70d924a4405f911f197600fc1158ce119ce0ad494b8253199230ca88fc3e5193601f41a980df018a0a9c67088ed056a30cc129803b199135e61f280c5045235e415e8ca09af3064411480df00ba01f493886db0fa21b243818bd7044e173a664c17501291ae668c927d19b1173e0c880d11986072414c80bf0432462c2b985dd1a950cc61a983e50ce219bc0c583310d7201f4338866f07ca062c02e81910d7249c411382290db21f9437280ff02e2173c0a98151099a33246618d3f046606ac9414cc9a52644446698cbd03564a9466346b987ca08a41138cc88b9f064402e85cf0fa21b6c09945cf81be1acc35c85ce999346f465046b98d9219c433783e50316037c0c880d101920174332866700821ae487183ff227e02a46b88d79049a10c46868299017d1ae601f8ccd04521ae22e7c6710cde0f940c5818900ba01ac0378229044e173c66686b9a22234ca2e7c05301a2032433290e307fe100c66480a9223d0cc6338866f07ca062c0b880df032201743328c9b00fa03fc93886d50db61b643fa87d10fca1ab436486e502a2054c1988cf321c644fc6788cf719da0f04020806e866301f40c886190c1a133467d81ab05f233a4918833107d202fa1f2c19101a203243328667034e06a41f285cf0d7244cc06f8ce919f64a9c92f8cdb245209441298031006a05b4201817119e6020490a835519c24ae494987d118661af404a5215a54e037c0da92430df64a143e88c570d7a488c04a8c32a26706a40689281255a1f1489992148f8b1994306861700fe02043e28d10a42b4a040d481a7032201749658d0b01be4b0494080d10c1a185c15192151a314b0696080bea59f0a6c1488d24a59706a40d3819101a20174306861701be4b0405f829b053a48546b652c18d72173c0c8805d0d8e1f9436c8132a55b4a0435c85cf0352069c0c880c50192017433286671ad2345406f807f05364b0405f86c30d8e1fd43f286b70dea1b64956812d06a60d5407c800301f634fc0b68c6b056a05c49118253012a3122960c1a901a219946db8da121c6364c21f85d91b7136de06884370876364c6dc87598b1e177235cc6b903520b7c1f28cfb250234540a2873301a203340648665043a36dc01a9181080636e42d88da08d730f940d3819101a2032402e86650cce1d6406f8ce923be4a9c92f8cdb245209441298031006a074c0b68403197605c4679808125821fdc35c809518664a4c1158ce0a5831b1437b80bf066606d292fc3e523be069c67480df028a1ccc0c880d100ba01fc14d80bf0d8e1f943ae925f19e616c494752a7807600f4619922318ad497e1f291df01a2032402e866521c6100c6788371073a0ef467651df8cca477a3acc0d10eb244ce22085d922651d6694085cf034e4b043ac875d0ebe1fd43f287d10d6e1b1c36d925f1a164a9c14e8d6d230235aa92fd2c10eba1f9436392810322017496580df24be345c0409181017e4b361518d18a5974b043ae87e50d8e064402e807f05364b2606f80bea58f0344064805d00d6199466690e30806332c1b88cc907394b1694092c319794b06960925f85be06a406880cd019219943068617043a088c01a840324be368a960d28105be051439980cd00ba4b042d882231a2e15cc2c3919f1a1d4b0e0669126a5830b7c066805d044615cc8cf92b51b36161c6de52b58b1e46046cb45cfa56a0b7c2e752bf8ae6087a95ac1a919224abc0d38c8507ca31e49408c7b0536037c0c8805d00fe02fc36487d10e824ad463f835506794ad60d48c91255e069c64283e518f24a0463d829b01be064402e807f017e1b243e887410322031419e92b186a60af28c0c0d10d97160c2ee45cf87ca31e49408c7b028a1ccc06880cd0192199410e8223006a100c64a8c8b0b0616c464b43e5828a1ccc0d481a70322032402e86650c321834333820d05f24ad42e78c851922037c14f92af0d964ac48c080bf18521b0c362803b0fea1fdc35b8693044e31dc93e8c7b03920f940b68171012a08ec53f46cb8b9e08a463f45cf81be1b2c95a81450e6606a40c880d100ba08a41138cc30b9e1f4495c52bd888244ca365c0c50d960af295dc665156d) (ReplayFast.packedGroup 6 0x1b143fb870f0296351436387e50d921f443a0927f02ea05240b886d9259a05cc9628c52a59b0f941079281046e064496292cb98f630a463b91350b9f07142e752c580ba04ba952c52715f930fe107928124124a5c9328d4507ca08dc0c880c5019a014c61a92b3187d49fe1079281252e064406280cd03a24b2a0f4c3e5041e4a0411b9265032201749049297017e1b1c3f286d90d861fd437a927f25724b1468892a525420ddc36287f70eca1a4c36187f50ea249946a283e5041e4a0411b80c5019201740b8817311da316465e8053007e02b46868405077a0fb41cc814903d2005a962d20924fe4ae41f2820f250208dc932819100ba4a5c05f86c50fee1c3c18392cd047e094c96252cda41249fc95c830707ca083c940823724ca064402e9297017e1b243e887411a8a031406681c125024a5c965c21d05be4ac419c52c59a8a4b0e06282b8a5830f941079281046e49940c8805d24124a5c05f86c90fa21d0436387e50eba351406280cd073e15cc95fc223056a0b7c1a98338a567017405f86c90fa21d0436387e50eba1b143fb870f077a0dcc1cf8573043e088c0e082df047e4acc19c52b9841e4a041f292af8e664ab68e58cb687e716c41f952a187ca083c9408c9f0322017495052a5841e4a041f28c9f0322017461a8175254331ec9389133065e06d294ec665099a25da94bc29b259949fe932920907ca083c94082370322034406680c900ba19941ff8403227e101493f8d191a1a0a8c94280bea4ff00d493f52918a064a3e1cd925ca50b1b1c3f2875d06e200d402e83bd257e0e7a93fc29b24ca0f941079281046e017493f8c87185231cc02091b8a4ff0f941079281046e49940c8805d053602fc36387e50db21b0c3fa86ad019a49fc6548041077a01ba93fd27105be0872932d2090736083c94083e50322017421f8431235e32dc68c823d1b6244fc6b68c51060e325c0ba9132a49f45fc6ab51dfa2fe320a6a2c20f23be493c692800923023512927d1df01a2493c8c585d91a9524d60ba8934a4bf16c4582525185360c1c009801502ae0fac122524f87ca083c940823723be341414d819100ba02fc36387e50db20f948ef8ca1041e4a04682830703220174338866d18fe03fc096913305be05c40b9817518b630e49618287226948ee35083a28f9f0c1c56f42e586e21f3c1ce42e185ca0b848475215a1c636828fbc20f2502342c1f2823701a2032402e8665007e071400b824106e216c491d51df8562083c06885d9001219ac338836b055a4a048cc83e50cda199c8ef91f7196e34648e0828703a2083c94083e5253e32dc0c880cd00ba087416f8339192e1cfc07f9192a3ef083c06880cd0192199411591f7043a4b1491b803503a216c495051f787ca083c9408237032201748fb80bf0d921f443a082df0679477e1f2820f250208dc0c8805d194e35b48fb91df017d47de2e38b42a3bf08ac3638cc70fca4b0c64286d905be49c28d7d1af1b3610dc6d251d38d8602fa8e0c355060e26d28ccd2cf052a342a891c665087210f489151558cca10e421e8d6321c635826bccd7905420a8c6744d799a060a7c6b646958d2a3682658c35516551f862d88af6841f083c064866718f21f8463d825103a6089c63b47e1841e0344928820f18f20a643f08c91255e0f9463986651962322c2668cc58b622ed2658c3e518e601f40c880d10192017433290e3080632241b88575190e0ef41cf875d0fca1b1c96447e1841e0f9430c860d0cce06ac17c8c8518e631e4114822718fe31dc93e8c7b060e1f8410b8a7e8fc3083c63c822918fe48241f28c73035632141138c7724fa31ec18387e100fa0a7c06f819100ba199c6628cb11605331664b86650c2a1834333824516021c3c2cd87f721c61b14645843b017d32c633286150c1a325c2cd85b121c6322a3f0c0c90cce07040e4825118f51c0e1838a7e8d3316c468546918ffa1f8430045cf84a608fa198c6650cce4aec1978af884271994595420f86621a4410782130b9e0b7c9278ce68b9f084c1988691041e06ac67d91df23a646641f28c9b01be0644068805d24e2490c36d81750fa230cc3649293017e336c14e928e84271a44198820f01a233842ec8698841f06ac06f83e503220344064805d0cca173c3818cb10df21bec3f287d10d2e1b643648cc50452084c1078ca11a7e01f407f80bf002e10e41b8929c998b064402e8003025d32c638185cf01be06440de8cb10db61f4436481ab01be0f940c8805d0452084c6508d3f00fa149c05f8d39231648746a54cb18322037c0de81ab07ca01746628cb30a4a32c2662c191187703fc09747038b9e0b7c0d5924f1aae1c0c1138cc48e070f94652807d01be064406880c900ba49f493f8d09036a455414c86fb017e1f442198439087a1af48fb8d508b9f0f9411485cf194232941ae8d788b9f064411480df00ba01f407f927124861b6c0b881750fa235e43648703044e173c1ae8c3b11da3312348c33101be0f940c8805d0d22485411491c1194e349407f927124861b540b881750fea454c61e86ad00de23b401f8cc6a383485434882270452186430682f906620f9406886650c2a497c3998ca1193249f464f85d9196e472c2d890e32382166c564525f8322037c14f822701a2017433886650cd601f407f927124861b6c36c87d10fca)))) (q (q (ReplayFast.packedGroup 6 0x6ac1d4814701a2199433392650b9e351487192b5245535166cd91af086a05d48e745cfa4ca4824068820f028e06b40d59279075235141f29281046e0644062805d0cca02fc36186c50fea1fdc35686e30e1e1d9489b85cf21c64b2c07f8157060e358c8a983f3259b001c03752cb990a322c959d25107e5173e6b083070b9d499690480d1041e051c0d681ab24f24a048ef9264835b083c94081ad241203440a39279047a0a746a291f7a2fe34220d6d209041e35140a391f707ca06b48bf823d07ca083c94082370322017405f86c50fee1d941d4866525964b3487192b3002603fc1f98c8aa5670f94959820ea59b051c6a752cb841e4b1e9408d08a583199433392b5860e2be289bcd6d226e0c1c1298157002208fa366c6cd017d497e18391478cce497a630cc91099a322a1d4c147041e06440688665228e06ac630927907524a8488f90e30eb244ce9158307226644d664b843b191544ce02e9132a23f06ac0a383e5041e4a0411b819100ba322489a80ff223d4a869408d0f0eb2477a93cd27905360a746b087591ad949e69408d0b1a1e1d6494b43a998c2451c0d5814707ca083c94082370322034402e8665017e1b143fb86e30e1e44d48718759230649e40a8801101fe09141d48c96a4f3451c63091830d8e1f9436c81ab0322053c18392cca3071b1c3f286d90d861fd437a81ab041e4a049508d0aa26b32246878d6101fe49e2630cc612412083c940814723be02f40a4814b02e235141f2823703220344062805d02e605d48c184350876473c6458c63188623b489a8ccd04a6071411f87110fca1b64962518382ea02f40a4814b0cce44c489b8c51085e0fa41ef825304f236c4573824319b2460c38892858fca1a5a8efd1f908763462630d1470356083c94091df18c249fe94b92d498c30f941079281046e064402e80bf0d8a1b1c3fb87e50e1e1b640a4814b02e235141f2820f250208dc0c8817302ea4b146298c2911da4b2a2e7c17102e605d46308c4111da44d42e78ccaa4cb0f941079281046e064402e80bf0d8e1f9436c8147019a343c63d927105be088c2c38d16a3bf051c10780d1256a17728a3c14707ca083c94082370322017433381e923ee06b4932823d053a02fc36186c70fea1f9437a86d923be49fc8a38c90a4ff083c940814703d20f940d69265047a0a748fb823703221994266927f21c64564645527f828e0f941079281046e06448ac8c88a3bf0f941079281046e051c8fb819100ba07a40d69265047a0a7405f86c50fee1c3c3328171029649fc8ef8d92a4ff052c0b883e5041e4a0411b8d45028e47dc0c8805d03d206b4932823d053a02fc36387e50db21d7436287f70e1e1994266928521c605cc0ba8c63188623b493f9134a50b05240c892c5191149966a2820f07ca06b48bf814701a21d646a751f781a219942ec92bd1b2636dc90a51dfa1c605cc0ba8da118d631242d8913504a6090a898c665226131663328d611ad2438c2668d6283d347e42668d14828f0f941079281046e064402e920924ca051c65b8c9f18b20a7405f414783d2482410792810cca199c0a391df15ee4a3c0d58d0b1ada4b1c2d88d62a3bf051c0f4819100ba477c8fb81ab226632128fbd26524120f941079281046e064402e81ad047a47dc05f829d25a603fc63d51f7a50a477e9329209029247dc0d592d32581051e0a381e924ca48241f2820f250208dc0c8805d25a2477c05f92d7251d477e0f48d4507ca083c940823703221b143fb86e302a603fc8ef8c84a5a3051c0f4926524120f941079281046e064402e814f25a202fc96992d783564b56685829d1ad94b4e107928107ca064406880c900ba19940d6823d053a31ec68a84cd258a344436d84030fa20dc43af8d0d873a0ef468652d183d2064436387e50db24a140d592cda58a3212942c6c70fca1b6436187f50dea0f940c8805d0cce06b49429147836a451c9385285a4ca083c06880cd0192199464884cd1916100c9428c86a58f0f941079281046e49940c8805d03d248246b68d0b053a02fc06880cd0192199420192851abd051e0a391f703564a3a960d1f71a8a083c8bf926507ca4ace94082370322017405f86c70fca1b649628c82a3ef05c40f49265241235141f2820f250208dc0c8805d1a1635b414e817302ea02fc62e8c3d0d8a23b489a87f7198e094c349870f23ed49fe12983e5041e4a0411b823f0486071466c85b1258d07a6107920907ca4a0411b92650322017494b80bf03d231669329209041e0f9406880cd0192199495c8403250a32a20f4c3e5041e4a0411b9265032201749049297017e1b1c3f286d90d861fd437a81e918b24a8262fc5270a1531660f483e5041e4a0411b9265032201749049297017e1b143fb870f0dc63514062830702a2004411f8253057130fe20283fe83d30f941079281046e49940c8805d24124a5c05f86c50fee1b8c6a280c5019a49fc0f48c3f060e4acc0ab80fd18bd30fe0b98c5883d349fc0b881e907ca083c940823724ca064402e9209252e02fc36287f70e1e1b8c06280c9259a0c1c0ab81750026004461f823f04a602ac96083c118894b360b881e907ca083c940823724ca064402e9209252e02fc36187f50d5a351468983c102ea30d44768cbd007e01ba93fc20f25020f9411b9209252e49940c8805d017e) (q (ReplayFast.packedGroup 6 0x42ea1efc05d073a0f0c1de8d7c86f33434183819d041e01f40a3805d0cca0de4216851f0a4230ec1ef8d8900d2322c07f812f0daa1b643fa87e50dea1b940a881bd02ea0d546218d33010630ba448c2e314fd0f7e1078d0d06f219940a3842d0a3e0c1c333843b085e0f7c1f48ae71122224c2ec8db108e2034a96fc35515b530ee1cd843708624b7c8d743799a1a0a6c0ce807d00ba02fc36387e50db20de492f8c3b19150de61bc8d0d053601f40ce805d017e1b1c3f286d9041e2f7c2ec909380ba30ec64b4d7f833a01f46bf4bdf88a211546cd43799a1a0a6c03e819d00ba02fc36387e50eba083c281865d2626497c5ef909306f20e72849c3c31b3d0de61bc9092a62b47148d95313841e4c4c90f8da4a627343414d807d033a017405f86c70fca1d7436287f70e1e1b8c107925123be0174987839d074a0f0c2b985dd1b694c3e22384551b61477e02e93149a1b0674107807d0cca199c8ef8089089a100c01a8d0d04a20f748fc843f25963462686c665089a022420180350cce0944332844d0112100c1b883dd00ba47e4686875d0fca1b1c05f92cb252d477e1078147243e4c3c989843f235e10ec8ef8069010e15dc8f08229185e34ca989d30f0546067403e805d017e1b1c3f286d926264a0498ecc3b18f54c6e94083771a1b0174686531587820e72989d30f0546067488f81492626083c0ce82a300fa017405f86c70fca1b6498a931980ba30ec63c531780ba49240998c7ea62b051c33786650cd64c54228851f257214ea98ac2291a614c4e151819d07c64c1667982291a650f8e03e83e319c2021c333825103a6484a1f1c37700ba02fc36387e50eba4c120a4c08700fa017405f820f028e199c93e9293049a094412980270382052461783e31b1130be33786650cd6114428f80d301ea14ea1f1c6c50fee1a4c36187f50d6e01f402e8ccb188200fc1f1414980fa017405f86c50fee1a4c36187f50d6e30bc01f822719e630cc1bb8148985f1b143fb86930d861fd435b807d00ba33346178377007605260a48094a23f0a8c03e819d223e336a988c05d23454c3e107921f065a186430686671a32369404385771a064c3c1f482f9192e48c407f82e314f6052c921530f9a32021c2bb8d03065a35e4981c19d00fa35fc64b52e19a32021c2bb8d03044e1ae296fd21d1b39493e14a829f19c1447e63d8d7f81fe0b8c8ee420fa5be083c98192e1067635a46abcd57249d0cee6bf807d033a0c1c19d4d7f81ae038c88f433b9b720a7433290e31b2610fc044805d017e1b0c3fa86b7067634fc2ef8dab227e110c61f8c48867719948718d7f1b72364c21f829d00ba02fc36387e50eba4c3c03386c90fa21d040a392f31b560cec974857304460b7c19f433b811219941b88403018e0cea987cdb91b2610fc02e8cfb0aea0e8a970c20f26064b8468a4d7f8cca438c6c983bd1afd4b8604492e0a607037c981530d99f636e430a860d0cce364c985c59b261315d45805303a5be083c6d093031ad24c24927ccfb249e0022984c20f1aaf4c1c0a386671aae0d32981d2df041e36e4981928124be3452981d2df041e36e421d807d033a017415180bf0d8a1fdc3878cfb260634542d8830703920912981c20f19f64b7c6dc843b00fa067402e82a3017e4c0c983c2291a7d4c162ba83a4a607021c36287f70d261b0c3fa86b7041e01f402e8667252609341288c4904a6070401d83e3a26e02541f181498292005a61fc257187d4c062e292d6987f30fc89b52ff9ac20d341ae8d4ea5fb051c33392e599d24b941a652fb85be0d42979c0890cca4bca97cc0ed08554bce22180f525a74b4c201420f8cca083c871925ca5cb0d746734d6d847a35b296dcd030452352a19dd281252e4ac419d51378076026244bc9910b8a2632107d2f325be13346d292bd033e01f40a3805d0cce44dc688829d041e225c6b1835105be037c05f86c70fca1b6497248979a22199c183889b112e034c07a92da841f13349798445041e362297bc0c705794bd66d286150c1a199c97a5137899a44da97ac59b238a2c0a979c4cd1b3a038c96f8da5257a067c03e814700ba199c89b8d11053a02fc36387e50db24bc46b1835105be4b92978c30725494bbe2ef8d32a54b3674337866b0cce14dc95251378cce44da976c2291aa20d7469952eb8d621c42973c42f00ba0ddc97352e980ba4b9e1e0839e9aaf0d746ab52e5a4e23182971c5730ba94b86333857704a233ec0e9822719a54b7e2ec92dd8c1a185c22984bca573199c0438251004e4ae296dcd331a220cb4338866b0cda199c077836b18860a2c96cc25723814ae6338866d0cce021c126825101a6074c95c52d780ba0f041d152d580260e72969c02901a54b4612a8d20a597113c2ec52b981de0a3a932c667010e094401a8665089e100a8c1c08901a5454e3338d11226f021c2bb825119e6074c899c2271999447e624913f1b550f96628913f1b61083e9488da0835b345461a8d13099a44fc688414781be083c1f280d10cca051c0d68cab21c61d6495c45cf998a358a1d4c30702ad06b61d4814707ca083c94082370322034402e8665035a06ac93c92090b9e447c871913722a61b8c3fb86c5226602fa8a9c15302aa03fc1838c84a26f03441078147035649e41f29281046e064402e91df230602fa2e7d209035a) (ReplayFast.packedGroup 6 0x35e405f86c70fca1d7488f8cf1048633ca88fc07d033a017405f86c50fee1d9436187f50d6e113422880cb0292199c88f83c117be362498f83f107da16c40039320a23f01f40ce805d017e1b143fb87650e1e1b8c22a8451089a052488f8d89263e48ec1f6511f80fa067402e80bf0d8e1f943ae86c50fee1b8c0a4911f060e4b540ab511f80fa067402e80bf0d8e1f943ae92e1223e15d493e92e722651d860a4807d00ba19943b0932726724ccc6b48d61033e438c6b185d91af235b405f86c50fee1d949969334a6731994219842f0d294cce0ce9327029201f402e85d91af202fc36487d10f424ccc62f8cfaa66701f40ce805d017e1b243e887a102924cca99bc6650c2a18346cd859b237e2ec2993c761029201f402e8665019610b49938d691ac2067c87184531ac635e46b680bf0d861b143fa87f70d6e1d9499a8007266e331468553378cce4a4c1268c3d04a6102404c533587e60fb46858409252630f2996c66521c6358c1ba8d5ea64f1d8402e8149264e10b403e819d1af202fc36487d10f424cb40ce842d266735fc2878c90a65b067421693298a1e33ea966c05d2599332e0a486650cce33c457c830719954c9e0ce842d019601f4333844f08a63624678829f017e1b0c36287f50fee1adc371870f0eca4c7c1f6800724a24c866879293049a31041298098a63f101c6b8523b833a01f49288ccb9a1e089c93e8cca8ec301f402e843107821d842ec8d79263e35a40cf923aa63f1d842ec8d79078210c403e805d033a48ee05f86c70fca1d74903523599b64a4c619520787360e741d1837106ee4bf48e28da48ec30f04218807d00ba1d846b48ce9033e481c6b68d790aea48ea903c431029201f402e844f1ac60ddc90392e325cd481e3ad875d0fee1f943b286c707da02fc2048299234330f49498d0a8ec310c403e805d033a1d846bc80bf0d8e1f943ae86c30fea1ab41e0843122a701749904761889e067406583c1086201f402e866706f202fc14d829f22a6336c1bb9293049a0e7461982530ec2102491a913686f3017436286c70fee1f94371875d073a083e0ce814900fa004c1bb8157060e454a0a4c0df041e46849038149243e00220a4d20723424a0498a814906f219946b08d2521c61d648cc922b264d481e8d0806b240e45fc0a0520782924c548d085d9028e1994107851f18760de4915932ca3434c7c994920723414cc637a81bca40f051c9035329a63e45e60a39178a63f4c7c2e1931506f219946b0932921c648aa98fc379263e35b2997c5d91ad94cb693c9326a657429428f53299af24c9e1bc807d00ba4c9664280ff0336455a991c0bf0d861b1c3fa87e50d5a1d74990c06f000e0e7298fc1490bb14c561cd9116a623051490152ff81da24d297ec665029f0224201414986f2083c22884551ada0524686814f25df177c698414f828e199c1bc820f08a24bfc0a4c379041e115422381491aca053c69c8009236708a467b414f828e199c1bc820f088e05246b2834d06ba354a0a4c379041e11546b6814f029200241f1c5df1a4905261078455029e0de46b68149053a1134216807d00ba199c98285b107c602fc0a68b04a2cf08a467943e38d8e1f943ae8243878201748d9414f86f2083c22683e3029e358c8bf8d50829f053c1f18379041e11546b68149053a0f0421680c7019e01f402e83770b62090c10f81c1048a459c38842438ae64b9c3ad82b90fee094c3878242829f083c2268379028e199c0a5814f25de358c1a8834d05be0d4c97dd24319154bbe216807d06f2083c22a8d6d02920a7402e814d25cb02fc36387e50eba0f048d9c37707390f8e1bc820f029211340a3866707c646cc6b1834d06ba35428d9c20f08aa183422886150b360de46b681470cce16c4580857525c90f8e1bc820f08aa35b40a4829d089a10b403e814700ba199c0a680bf0d8e1f943ae870125fa07242ba92e704324bec6b14149841e11541bc814907c64a040048d0a87c7083c22a844702920de46b6844d08a210b430a860d0b36477c1f1814d236615d42ef8ce087c747dc1f192eea3ef0a5c1508ce0a3bf46ac682414986f2052494091f71a1505261bc820f08aa35b42268451088e10b403e805d0c2a18342cd91df262a4c4c0a4929319b60a8498892010d4105260c98148a62719bc336808b0812109c3338aeaa3bf0de4216807d028e199c0a6814b2626477c0a492931a160d341ae8d0882930de410784551ada11342168c35029230ca989c379041e11546b6844d085a34446798149854205228efc03b06ee102404b86bb0fca1d748ef437981be0de2985c2e3239f16c453d4d0d888e11446c6493580ce034a1efcd9d1b6216c41ef43e59a324a4c62843df873618543068667261633da1bccd0d060e0de41ef83e5126942b62ec9130926b083c22685d90cca113487183dd028a19c43378667226210d48e7808b1a8a062c4a143e587be083c1bc8d0d060e0a6c21f843107ca11342ec43e581121994107844d028e147c1ff807d028a19c433786671b0e42b41f28db1077a11b40c5893487bf1994107814706f2113428f85210112100c1b883ff080a438c686829b033a01f402e80bf0d861b1c3fa87e50d6e1dcc3ae83df1ae2010461d8d311afa473c12b80989afb0f1c2324c3b81121994201802907fe19b497980d301da))) (q (ReplayFast.packedGroup 6 0x491a849cd09041e05248498229258233a2849d2c11a4935c66bc91f722593426107824315ee177c96d43a9a3be3462121c20f08aa090c0cf930719f5090e10783a90466090c61dd21905323382121c1470cce090c1a6844f18764bb46794c3b80fa017497243a98cce032c107807d075209440e98c3b1a120a4c9094d09841e2bda61dc44f00ba02fc36387e50eba2bdc2ea857304524b9c6794af799c2205e1138cc2875334141148cda8487113c107824319d20de61148d2484870f04107807d00ba493c1bc80be841f05240a386650486019c940820f085a205c61d92a10bb24af41d48d6d0876424c57b43a9a57a05240a386650cce0ea41838955111230ba61dc817085a0e6c21b843d15ee4bcc2ec91ae95ef19946d58d9d1876147a40bc42d0cca10c421a842f267244c428f875918763622107d311041e090c9408067029201f40a2814700ba19c433786650cce4c546b8834d06a20d4c16f8af70bb208f4684829d017e1b1c3f286d922fe03d497980d3010623040c585b1102e05d46214d09828e344c63d80f501fe034c921808302ea30d257bc07d00ba342457b829d017e1b1c3f286d922fe11148bb517f80ba49c46464d71a62a083c121928100ce05240a38d570bb235c4960917e9ae335946b680f525e635c28bfc6651a26424e07a93249aaf34249608d65088a358257bcaf71b6211146cd4d099a2611146874af78892114c6c6433b817e4b54362420fa6220cec12181470cce0d4416f917f065a083c9408d09265d0cee107824300ce052403e814700ba199419d9279017e1b1c3f286d91aae176457b8d6d1ad235848718c2f0d32358a57bd28100ce05240a386650cce0ea428f909318761f841838af7111216c46178d888fc3017498e43a98cca199c6c98d151b72438c18387e11b410cee10782432502052403e814700ba19941e08d570bb249fc05f86c50fee1d9419d8d0b1ada35a4963851f1876358a19dc6c70fca1d7436287f70eca1b8c1219281029201f40a3805d0cca0cec28f8c3b073a485400983a88677052403e8db91a2a0cec9638da09aaf090c940807d00ba355c93f80bf0d921f443d0814918bd355e10785d891571024455420f84864a040a38667041e0d448bf931105be355c6a78d09047945de9388c889a1301f402e8d09053a02fc36387e50db249c46414d4f88a6353a6abc20f028e199c1a882df262201f402e83c10b9e08f49488d57089a45dc14e80bf0d8e1f943ae86d9257d4b1e1bb83f2a57f0e740098377026a322a8bbc24322fe4b1a2e7c6170c1a0e6c22a84bc841f45dc107819d1a1a11446b0420fa2ee090c940820f0292199495f8d0b1ac235b487185cea57f090c940820f24fe01f402e80bf0d921f443d0917702921994333850f256a34542288d0ea2ef45dc91cc19d033632128bbc2432502083c93f814900fa017405f91770d8a1fdc3b292391ad235b42268d6306ee4cd291cc2432502083c93f807d00ba02fc36487d10e821b1c3f2875d0d8a1fdc38786e322ee031c033814924720c1c0ab801300224ba411f857304a64afa91cd2811a2a113490ac6c70fca1d74940931b1a2145de03e805d017e1b243e887a125c1083e121928102921994333845508a634341078d919ac24ad46874d0d833a067c6b44ccb88b219bc33585270a6e332a107c44f08aa11641219281029201f402e866f0cd614dc10780bf1996149c6b4829b1a29332e3328ba8841f4b8c36387e50eba1b143fb86e325ce4ba41078d628487051c30c860d0cce45dc12147618a4e2ea2121c2430ec2359407a8149028e199466585d91ada34346b0806921c635c66b180d30d3319940438699118134366b6932d19d1332e12187611aca33a40a486650c2a183422284491ac2166c9908d6c8ec3090c0a481470cca1864306819d0ec210b4665851f0bb21484686895521c60be489a83311ae2478417192389ae3424c6a2c6d50fea4cc24aac665085a051c28f8149028a19c433791af1b1a02241ff913f08da062c6b88d451b220f244aa4d0d828e0e6c21f91af25e636c2665c66511864af46dc843f0876485499b48c3885a17623b0c7610486230c0ce807d00ba051c0a485d91af202fc36187f50dea199428f85210c32183417c83310379230e0a486650c2a1834223845108aa4c3c686932719ed1d861218149028e19943b08ccb19ee03d44619325918e034a665c19d00fa017412187610bb235e405f86c90fa21e840a486650cce332c95a8069028e4c946d58d15265303d49035325833a4b860a4850ea53b05d494e4ccb8292199430a860d0b364b8499b47618486052433286670ec235e49928ccb088a33dc57c83071a2649f41138cd0a64b067403e805d017e1b243e887a102921854306839b0b364ca40a4866525c34b84990c57517614b860a486650cce4ad49704761833a090c03e805d089e11242298d9d19ee36341bb829f017e1b1c3f2875d25c60e92121d0ad048633a43b0807d00ba4c842ec8d7926494cb633286150c1a0e6c993c5750b362ec2990c14900fa114422a844d1ac235b46b1857506ee4b9c99a931f8eb64b563fb87648487090c856c42d086210d421790ac84871d8422c81470cde19943358243247714ec28f5207810e034a899c08907fd447e02e83c1240d090e0ce876100fa01742288455089a) (q (ReplayFast.packedGroup 6 0xc41288d1288af10b406780cb041e051c02e86650cce038c4f188ff0d2a2f7c9409297198605bc01880f9043e115c1ee90e323f2322403f80bf185f087436382df2325115e940814908b21ccc22b85871a2e36f42d88da297bf278c47f8695041e35e489648ff819e032c0a48733028e2f7c617844d11fe16c46c4512d81c610b4065814700ba19943338cc302de00c407c8251102e0f7487191f919e2322403f82e32329205e21681490e66017440b807f017e1b1c3f286d9223e16c467990ad1915447e02e8c97215a340a40bc42d0196017440b8cdb18f6020417180bf232e47c2661c0e3085a032c0a4873300ba19943338cab196e438c8e58cad24fa4a4c1268081193230ac12980bf007e10248db809893c7033c065820f02921ccc0a386650cce330c0b780310202094494b89e3043e15cc947844d223e0f04071842d019601741f8881718c601fc01e913a93c7199c0658665028e05bc018825101f2052439986190c1a0be4947844d13c6447e0d08c971916424e2d88c7a93c74a5c071842d02921ccc02e90931a9e01fc05f86c70fca1b644f1805d0aea325c856c2e30259424e1cd860d0c2a166c071842d07e233cc6c8cd091915353e68c857519b534261718ac89987038c21681490e66017465b82a319864a0411b91cb089a1a5405f86c70fca1d749804cc3829232dc3998c9b1a12472c2268cc29a130524662d27d044e3262661c149196e326c2ba839b0c1a18542cd82a301c610b402e869511ce30fe05f86c70fca1d7496b420f841e17625d7c66f0cca19b40428083011230ac21388ab19592bde14f8cda95eb02148a8816f004a040406980ed031d25568b786ac8fc305240a386650cce329c68580850fc123fe0a481470cca199c65587e11a1d205e0a481470cca199c6568d110fc346440b746958342069464843f180ba020435092e68293037c0a4424399d235b433286150c1a166c6b08575175d08d68ba875a841f115496e4149841e090c0a483f1047a00241f9822923c105260a486650cce1a5495a823486630d54569423584860fc495e82350cca48ac6b68d6921c610fc4aa42138662084a34ac243046a083c0a486710cca19ac1f892bd07e615dc21f843b0d2a25541b590e31ac61a661aa82128d2b199434a45779a32021c2bb914c87e7462c6a543f19186090e107881707e20fcc004824287e70fc411a81470cce0d4440b83f30522487416f807d191a03fc0cd91dc87e7205c11a921d1a26021c2bb91b287e3205c11a820f029201f402e8665247223fc9409199017e1b143fb86e30e1e1d9457a87e115ee4b046b28d6d1ac2438c6b186990b620fcc1f88013002a10140a9824102e2094c12b8c3d01de02c257bc7e115ea08d491c807d00ba205c10788ff2502466405f86c50fee1d9436187f50d6e05243328af71aca35b49638d63011244fc2218c3f18792bde3f0814925811f8691c807d00ba205c10788ff2502466405f86c70fca1b643f04af5846a48e403e805d102e083c47f9281233202fc36287f70e1e1b8c57a8af71aca11242ee85831ad52bde11a814900fa199433383071112055c0aa801101fa05c411f825304ae095490e8c67188a33442ec8057018e02aa57ad2811a2611242ee85831a2d278e8f18d0291ff48e403e805d11fe35e405f86c70fca1b6498c8229102d23fe90e8817046a46ca40bc235041e05240a386651a72205c47f8d4b13c634c41f184452572331468249e3801233846a586710cca1854306866d0cce0e6c2ba859b175e2bd41138cc3046616c411d8d3313c644fc14548ff902e0cb411a820f1a72170c224932e902f083c0a4807d00ba34940ce88171a960a8c05f86c50d8e1fdc3f286e30e1e1d9436c88ff07c62bdc94092b31a092bde692819d262e338247fc20f102e05248bb92811a11205e11a820f243a34e211ad0ad0469173e18382e314ed0f8e33288fe846b083c1f185cf001244b42ef8234848708a492342358486083c1f185cf001244b49778d7100fa051402e8ce1102e08d405f48178d8a1fdc3b288170cca438c699814900fa0fcc1ba8d2a8b9f173c2ef83e31a9e4a0493f807d00ba173c898819d017e1b143fb870f0dc6051457b4d4f87c6173c89885cf0bbe0f8c6bc93031a052bde68c929f2125173e10783e3029201f402e8d251a9634240ce82a3010e15dc05f8ce10d8e1f9436c931687c7090c0a386670b9e0d441f185d905d6353a2e7c2430292199433385cf250217642298d908b9f090c1f1c3e30bb2114c1148cf087c7083c69884530bb1090e10781490cca1854306839b0b9e090c004912d0b36177c9908ce08487083c2e7814904864a04684917f0b9e090c9408149041e2bda121c20f0b9e090c03e805d1af2447c05f819d07c635b288fc6c70fca1d7488f51778736183430a859b0cca33849908d4a8b9f1764121c20f0292090c94085cf001234248bb917f833a44c28bbc149041e090c94085cf00122bde684927f00fa017405f86c50fee1b8c3878af721260c1c898c5df1ad9424e0a4807d02ae0044156823e9a131994333928315f12bde68285df1a31090e1cd820f0292199430a860d0486166c684819d033e35b42ef8ce11a7e2bdc2ba844d175e16c49824d09841e090c6b8807d028e017433380bf1a121b1c3f2870121260d4489682df23ea) (ReplayFast.packedGroup 6 0x186430682f90cce0c1c0468cf31122322a046c6190c1a0be40a48307111203c404688c305c6497c64b4135899a31841718cfa811b0c1c332866710ca219c53b8a7b07d22bd42d883eb01fe340c0e48d7f026a1b6c36c87d10fca1a6c38986e5002e08fc0a88039011a094c0b880ab18a123fe33382e31912325c57a93089187497c68148898272199c5fb8bed261630820f4c5cf0e66186430682f9029204e45fd8d0b1a22336c63d8d1900ca03c4171843b110e0e6c0f48d7f11120f3c06c8c351157013403b48898cca114499541e98cca07a455b48878c2a1834687859b1a9e2b222e7c6190c1a0be409c866f0cda48742e78919194e32b45f78c9b18e632bc03280f105c6230c22980d3010623fc5d745cfa43a19bc332866b15ee230c034839b08a648ec90e86190c1a0be433786650cda173c07880d30106109c4438d6318b235944558c3c910f1994333830710ce2224449888718c20f9c1718cf28b9f186430682f9027219943338bf717da300c85085ce95ef487430c860d05f204e433786650cda2fec6858d1119b631ec03280f105c6230c22980d3010621e443788ff884e0f9c43548c38c1a185c91048179ad219bc332866b0a6e35942938ba48fc313349604733a55a2462367c6cf073611143998d6325e23682399c66b0cde14dc3998d6924be36e2399c665099a355c9608d6d0a4e16c45d246cf8d9e358c18392f48d9f1b3c6b48db9060e16c498646cf899a4b0412185b11ad9100e1e985a9222a01da1ffc0e71b390de60738d6485cb04e40738c128293052414d829919d1052657b8d0a828f133462f41398cce051c17283ff069a0d441a982df0272052490186cf089a23fa0a4c1390292205c172413985ca04e40a4c2e5028e1994333814901120de40b78033080611341a6835106a60b7c3674149828e19943338379010a05bc018825106f20b943f0823d07fe052439992010b6248123f0c2e5028e199c1a6835106a60b7c90f86cf8cca199c042814702de03e48a8817107fe490c0cc8c9087ff0b9436780df07fe1f8440bd2cb00111f8617286cf01be0ffc0a3866706a20b7c1a683532502022433287e122a205bc46188ff02e203e42278bdf053a08f23f0c14705ca037c3f083fe8d9f0b943678139828e199c1a882eb2502199c40b814705ca0d440358138902f083c40b48c38cca199c042814702de03e48a8817105ca0d4416f834d06a64a04033805d11fe2f7c063807f22bd1f86333835105d6052465246cf81be0ffe17281470cca1864306866707fe0d341a8835305be1b3c042915102de0bd40b8803101f20d741288c3b17bd1b3e33382e5028e0d340a48c9b052648cc65043ff87fe0b940a487330d9e171c11e46cf91860ffe1bc86650cce02140a3816f01f200c48a8817105ca01741a6835104a20d4c16f8bdf00fe45721f1c7f50dea06d21bccd7322f20b960a4814700ba199433383ff05ca329c6928c85010a05bc06f8031006603e41bc8d63080610b42278443089a1f84128927f1ada35a403f81a3198602fa1bcc14905ca321465386650cce02140a3816f01f2009401883ff01be1ccc040837919d24a0468584570b6235b42bb83e30346487c6b443e380ba0f8c05f4577885a10dc3ac8d6087c70174617437987fe0de4172c3ff07c61b3c94084572596065c33290e3011205240a3860d0cce185c172857719550b9633290e30112051c30686670c2e15dc1724cc380ba1b1c3f286d90bbe04bc64642e5829201746508237196e038421f80bf0d8e1f943ae8cc305ca4bf2661c149196e328422191868d9f0ffc1f1866521c602240a3860d0cce185c6b9857782de00cc201844d09790f8e10783e32502205c3328667010a051c0b7810100d604ea1f1c19707fe4c542bb916707c515de1078d7907fe35cc367823319860fcc21d8576998748a412980810cca199c042814702de03e48a8817101be017405f86c30d8e1fd43f286b70db2330c11492a7012a30cc13792129987017463f90ad19c11b3e3328667010a051c0b7810101f245440b88cc30d9d35ce0a48ca10452326a662c35503692bd68498c9693c734cc68285b11a95115e96791991a090ffe0a48733028e01743328667041e0ffc6538c851ada02140b792250066115c03f829d0b62358c87184031ac210b4221844d01be35946b483c1034644ea22bc7e107ff083c0a3866f0cca19b422b8af5250223fc4f1881708b202241ff92f912692bd622b8149028e1994333931515ea02248718403195600cc0b74af5841e115c0a388ff15e91b5624d8d728d9f325c63881a1007a447c6da86d50fea1b3c08d849b1b0d330e3328667010a051c0b780f902921ccc02e8081087616c466d8c7b05c604b436d87d10d924b2257ac1491936331440b48ff8ce219bc332866715e9205e0a492ae88af083c22b88ff0d2a205c9409297019e083c94089e30cca199c065814702de00c407c915102e210b410e82df19864bcc06f8c8d1a2601fc8ee4cc3818e052439982bd06a62f7c66185b125f5330e9218c9697bf490c63d49e382921ccc0a38caf196e4bcc8e548178292115c47f86950196083c0a386650cce35e494789e302de00c407c8251102e438c9798d8c902f037c40b49e3995e111465548ff8196052439981470cca199c223930f089a32bc6ce816f0b62))))) (q (q (q (ReplayFast.packedGroup 6 0x2fec5ff90a1060e0cc2107c20f19b60c1c0468ce10ce219bc332866b0cce0dac1aa8ad3099a225c67d48ff885e476a107c08d041e493c338866f0cca19ac1b5824302aa225e22a923a82ab03ac030819d00fa1c0c18381c911121b143fb86e30e1e08fc12991b502e205540a880ff18c122264438d391b5603949544887885e039c05f47038cd619bc29b86651a0a345468986b986aa173e26685271645090e30c860d05f21ae2107d24f033a01f409c8bf718262fec5ff806101d210bc05f86c90fa21d040ce813906aa49341718bec811b199c04680c90322083c6538cad19360204030829f24121ccc65b927d2526093421d8c991856094c022824301b207a2121c40b1951083e04680c90272199c10782431806173c6858d4f04a1173e12188ff245635b46bc808d19d246f46b181391806083c0c880c5019a16c42e783cf1156018409c8c0300fa30f406c80bf0d8a1fdc38780770482014412c8cc68b9f02341218ce91ac623fc6b685b1245635e48de80610272300c03e8191018a0324337866d06f202fc36287f70e1e090412985cf009a1b3e21080ae8b9f35946b186710cde19b461e8427031610240ba895e8487083c04680c90272186430686670486303467982f919160b8c2e78d1104a231646d145cf8cce1c0a121c8ff1af2083c04680c90ce219bc30c86150c1a199c17c824324fa4a4c128818b006a173c53a807d027219945fb8bed18422fcc5f3806105c610ec022817501b224b48dc83e71249173e333808d0192090c128824d04a619c43379293031649f411986190c1a0be447f820f00fa064430a866d0b9e109c62c85951b7a330c367888905c633dc98992348d9f19c4337818b112e052c90692530425090e04686190c1a0be447f8d79041e031406686cf04860f3c45586190c1a0be436786710cde199c0c58887060e247c2d89231127e2b6c929920c923f199c6818c51192e0b8c0ba891e910f336c61a8c7b05c605d44984243910e0c1c8a3866d0cde340c64b82e30842090a53acc590b2a427a4c4c1390ce219bc8508c1925822fec949818b253a2f9a47fd2090119221e6898cdb18f610bc0738d7e8d7319c4337866d0cce109c0c58887060e090c44482e319ee1ae461948898cce323435c8c28910f344c66d8c3518f610240ba82e312451ae60ba8409126d1a562938af2848719943338a7b14ee0f9c53a420f80fa023406891a50bb246bc1078d6319d235b46b091bd06ee15d464280ff048616c468591a124fa331c0228ac68487183467480d10bb235b46b085750272300c30a859b0ce219bc33382431602052c4c48d4d080704dc0c4420f8c1a023406885d90c2a166c30c86b9041e023406885d90c1a18542cd91a500fa031406680c90ce219bc30c866705f223fc443823324fa4a4c12682510316094c0e08889080633c463c923519760ddc07f8175008a036400b86950129100e09c82e317da100c64a4889827222245fb84031a01222653c88890806475253cc6650cce29e4559814b1255222609c8c0b17ce15d40ba892a910f183430a859b0d9e221c20188891a0123fe30686150b3604e461084031b79083e306808d01a2176430a859b0c32083c35cccf31b4a471417c8d90841f023406885d91af2183430a859b0322186417c820f01164a4c35c88871112497c91a488985c623fc1838c7a910f199c4438307239d1b3e09c8bfb060e222235cd1af00fa340c64b8db105c603fc1f2c0e723b9083e30686150b3646bc8d286710cde19b4213818b041e0f9467b8c33081205d44b143e58cda19bc2138baf15ee2a72107c6671a06325c6d88c51041e0b8c204830714e9083e03e8db107ca2f7c35c408d8272199c046808704a21b3c5f7820f18b232d2107c6cf041e32dc64d8ca70c321854306859b195615d417c8d0918e51b3e333808d010e094409c86cf180630ec6a7cc591ad530ee04682330d9e468493e8cc7008a33a4030820f245635b46b1807d0cce021c12881c11ac20ddc2ba8c8501fe2b1e00b86930fee1d6c8cf46cf80fa083c333808d010e0944013824d04a64a4c93e819d0d9e30bc5638c3a99872a74652c5c5159531660788027003e31061e88076987704e42e78c0c985f03d422280d2958f0234043866704a2009c367801f01e2034c1d580768b9f04e4610843b17ee01842e746cf841e35e4333808d010e094401392930c3218348d782f924ba22443678cf31916367462180dd1afd1b3e336866f2526109c043927d0cce0934129825100fa183430a859b235e46940e082330d9e2b1c5d7923519ee32ec5efc40901ba01148dc4baf8cda19bc21382e3191a30a464484090aea2dfa563d29304662a7457b9235158e33da54ec665153a2aca57bc5751b1a3104563c40915452a7656383e715391b3e03e8c971b620f9435c8d9b01fe1b3a448c0f510cb111c06946cf86ee011420480dd0132005c34ad2850d75173e09c8bf718262fcc5f3829f008a102406e81e9a51a0262046c08d03d248e439941e983d2329c90f869483d3487c686408d846e04e4338866f0cca19ac33685cf0e6607a488b8069011a300c6b18d6d01e216c436788170a3e14ec1e78077009e014402691b1241a0a346638c3d04b2240a40bc13918060e6c034866518b2205c1e78077009e01348d8920d12e51b3e22886ce811b) (q (ReplayFast.packedGroup 6 0x36e2107c0f11a1a4a0411b86710cd619b41b48135041e0f8c14682b887c703c403386150c1a013403b82fb07a60f3c2c98222841f0f8c073842f041d0f8e6d587e11a25083e335866f0a6e4a5c333820f07c636e468a83070b62071444791fb04890f8e335866f0a6e1994266876087bf0234198c24f24b90b86335866f0a6e199c0318d0f1b26363418385271115093e2298758841f19943338cbd19a60c1c2668694826b019c17d9126811b04d464d8cad011a329c9278ca10ce219ac1b5820f049e0b8465b91871941093e6538c9b1232093c1f48698849f03940cb8061010202fc36387e50eba11542e98cb50ae616048cf8caa841f023409a8ca71936493c65080e5195a02040cb80611966448c05f86c30fea1bd41aa813917de083c90e8733010e093c65a42e182722fbc07982251932357465a420f996603946578527037904d609a808d1ac601f40c9820f245635ac6a68d2501ca33a40308293017e1b143fb870f1ada04e46018065049a03cc1e982e100ee342c00d824e85c30a4c09c8c030ce219bc0e485b10482094c12b8c3d080646d2127c0f300ca19c4336866707a6357403b801f009a0a3c127424d9ada34942ef8d64841f33a490f820e847f01940288076841f48740c9807d1a4a039403082931ad210e405f86c90fa21e842668c5f1ac906ee09c9188826b023433886190c1a19ac1b5813519e634cc1aa82f919160b8c5444135826a03243358671011a0dac10786670376140c198824d047e09bc30c860d05f2084c267865d07c60d5491b83df0b5e173c5ed8c7905c22a222e7c22515120b8c63b43df87be340a1f1c6190c1a0be410984cf0cce33845ee9249151248c484a8a7f0426052c49880a915450cc630c860d05f219ac338836b249e0cc4109819d00fa0d54072923707d22bd402f80bf0d921f443a083e30b6235fc66d43e3833a340c68c82e324990cc633389e32506453a0ddc66b0ce202341b581bb14ed090e332866715a62b6c26685b11b7104d63358671011a0dac107924f033a01f409c8665026a30346798d331b4a01841aa80e50662090c6d083e3011629d428f88c30df61f44364911d017d0f8e338866f1886062c4424243833a01f43328667257a02fc5958adf0d86052c1f14135811a083c09a8243037608fc927819d00fa19941aa80e50b9e340c8f08a790a3e230c37d87d10d9202fc02f8c7894f3340c22391e68b9f03941aa819d00fa199403085cf087602fc36187f50dea29d4461851e94eb021c3338447049a09bc2ef822519a1257e07f90ac918714840de45cf810e199c126826f07bf089466c41bb8cd619c4046836b041e173c46183df037633ea1efc0eb009a19ac338836b12be067403e80e500c2493c21d80bf0d8e1f943ae866b0ce20dac0dd806514ea29e41ef4a75887601848d18d9292bf36e42668698918704e433290a11961173e335867106d619bc0c583550376221462443df8cd619c41b5866f0a6e0d541ef81bb0bbe36aa1efc6651b62173c6dc42438cd619c41b5924f033a01f409c866f0cca2ffc67083f31a9601940dd8d3f0486013407583df0a3e14ec35cca79222d0f7e030813917fe019422384511a7234c444383770aea1b1c3f2875d00ee0edc1cf4243987203646bf8c7e847f021c338866d0cce45b412641bb8c32183453a41358cd619c4046836b041e493c0ce807d0d7204d40aa80650376020c07580d3088e11448d28243060e0f7c47f86c50fee1c3c11f81c9118508fe075804d010619bc336823f04a61b3a121d1ab1a3106ee046820f0cd619c41b586b90cde19b4333828b03162a744af81350cd619c4046836b249e199412184470a3e14840dd43df87be363254ecc3506aa22160ba895282ab04e43338c2117f616c418392de826b0234335867106d6221409a891f112e493c0aa87e119f51ae633389e325062c12107c20f0cce021c12881d3011a1ae46798d33044a333235cc08d041e48243368671010e199c126825103a60a3c01381390d72115406980eb15662ffa35cc66b0ce20dac3378665153a2acc07580d3089214dc5638cf70d7233ea563c66b0ce20dac30c860d05f2084c266822519a52ace09c91ef17ed2a7609c866f0cca19ac5ff8d3f01d6133406984490a6e1d8469c420fa412083a53cc3cf00ed257e96c8c32826b04d467d84cd12bd22163358671011a0dac66d81350e05083e046820f066334441838d330ce219ac1b583550cce2b7a107c20f08920234927819d00fa19c4332866b0cce0dac1988cdb19c20c1c1aa80e5110a2b6c56983e9099a02fc67d86c30a3e1fd429093308663083c90f813483770184338866f0cda0a2c0c581bb14f20c1c198866706aa03948e08adb04ae0fa46bf8c2894f30c1c3338c3902ea250a0ddc19d00fa19946828c3502ea036c1aa81bb129e251c37d83e923b106b636480be826b01843358671011a0dac927819d00fa199c48f81ad060e29dc4af835501ca2b6c1f480bf0d921f443a081352499257e335867106d61864306895e94ef18643068d3f14eb13344afc2f9042506b6045866b0ce20dac22c8d05035a1a6248fc6710cde19b4333828b0316247c183895f0662133496c8c4886631994333833092bf19943338c391a7e05d4266893a923f19946828c351a2a05d41aa84cd128d225e09c86650cce) (ReplayFast.packedGroup 6 0x23400a86190c1a0be4335867106d6084c0a2833707d2051c09b82e100ca0f9c3028077076e04bc1e98657060504be107924f010205ac0d085770d861b1c3fa87e50ee61b642d781a9025e05c426780fb18b6319c6348c6b0a460394232412f8342083c04286650cce05b407c812e8b5f083c04286650cce45440b7817101f2133a2bbc081110e02fc0728d38899f068436186c70fea1f9437a86d9025a0b8c67080e5198905ae63f819701ca0d5405f86c30fea1bd40de81b5191e14940b88c91035245420a3c213028a0cdc1f48081249e083c04281390cca199c5fb8bff01ca2fb417181a106aa02fc36186c70fea1f9437a86d9026a2fa4080927b02d904d607d812c802b04d404680151ac635340a281391806019c07892811a160de419b821d0b6200c46b69209107d005609a928100ce023433886190c1a19ac336801506d20bcc0b5912724d9005609a8067011a183430b8015043a00c411b883e802b00540788378802b04d40468139181a051c610801501ea0de617d82bc849b02140d48890802b04e49408bfb0b6210ec14d8bed00be065c0408c1305ca02fc36287f70e1e1d94126816b04a6090400a81c507de2fcc204911117cd093636487d10e820a6c0cb82df04870d4c19e4147828e0f7a0a4c139180104d604681351ac604e460180850ce219bc332866702924a4c128803102da063c09b8d4c829302040a28c85032a083c30c860d05f20cdc0a48d0b0b6235b490e8d6506f210bc05f86c70fca1b646a681950272300c09b92aa82ab09341094135811a186430682f9026a03c404286710cde1994333815525260944018816d031e494c15e4155811a186430682f902aa35e4338866b04860da409a83ff81e20af2170c04f07fd090e09a80f1026e090c17083ff810a19c433786650cce496a170c0650d710ad61e784b8848704d409b80f100ca051419b86050c1a19ac30b82e1056a0134121830322fa195a121c1370602090a15ac6710cde063c15a9150848701341ff8da315ea068468b85b118e2450407d824287ff03c403286050c2a18343368c410b3615bc2d342e1826a04dc078924b24e60ad60c88145066e0214338866f0cca199c267818f02da03e41218cf31916318c62182e302f224c2121c20f01022bd412180bf0d8e1f9436c812d05c6336c2d88d0282ab487404686190c1a0be409a8145066e0214338866f0cca19b4333815525260944213803102da063c929813704263544126c3e719060b845514155811a186430682f9026a03c4338866b0cda05541268369056a0a341d4d22302790b861718ce6849b04d407882bd026a04dc90e820f06a60934679920507fe322c6ce8c631b3e0b8c07d85291a8a04b2126c13501e24874042866f0cda093402686cf026e48740a283370bb203448a880a905c20ea41f392bb05c633dc2038cec875319ac337853b0c0a185c2538aa305c633dc62b8cf919da126c2948b6685c319ac337853b0c0a185c2538c8d18a6323c64385290936101c5b3424d8cde04d409b86710c1a185c0c79151046f06a425b415582aa0232107c05f00c231e20aad209249504d60a28337010a04e43328bf7181a2fb4030829f0102065c1718135184210ec2d88bfb245249f4949825317e62f9c06c804503d20f9c55b41358102018409c8667243a304c172842f017e1b1c3f2870125c608640e081c904a22fea046c135011a4a043998cb5028f160c2ea4135811a4a0411b8067027219c4336813502aa300c6b18d251a16051c6b685b1041e03cc1268077009e014402691b1050e471c9068902849b04e460183d31ad5083e0aa8d63011a4a0411b8135049a051e90e857703263494072928108ae093c6b08063017e1b243e887a11aca176422a81471ad105563358671026a0dac04692810cce05546998d1106aa1f3a0aac66b0ce204d41b5808d00ce055410780f307520c1c17086b887c7074410343a981e619ac338836b2502019c6828355222e0f3c45586710cde062c4428c34848710bc21d8db0841f023409a866b0ce20dac0aa9281041e0ea418382e10486019c33786650c321834336866707c601dc88b845107a214ec210851f075e032410f822303a20bcc1438137015e06249068dbd0b6224fa1f1c66f0cca19ac06280c72475090e38187e1060e34fc1aa8242841f487410742e18cde19943368667009e01348d8920d085224ec49f83e7126d083e046824f026a19ac338836b02aa06749408457046e17640638455123e1c0c170804d11121b1436387f70fca1b8c387875d24a21754940824f05c2019c2b98583041e0edc03b420f87c60e7c6cb4155a50204e45ff8897243e055209ac20f011a04e409a8c02841f083c09c8c0d026a0232107c08d041e16bc09ac0f12502019c338860d0cd619b430b82bd05720da409a828d009a01dc17d82230b9f0ebc25c45afa50204e4610925f17f5083e90f820e899f039c06c8c4487c710dc2178d8c87bf04e460e420f811a4a0409c820f1806358c6858d6901e213341ef8d6d0b62205c9478d6087bf35a490e8ccb1ac90cc605f86c90fa21e84284420f811a4a0409c820f181a368468880f1060e0cc495282bd011a4a046888139181a19c4337866b0cda0da41f181351886062c1468ccd02ea0964483420f811a0f7c4c480f1041e0af2201c4390876))) (q (ReplayFast.packedGroup 6 0xe2c24e42f78c8a0be2177c2ef0c260bda3fac19f22b107a603d81e88fdb03648dc47e580d2434a1f8c43707e112d625a84b68fc701fc93147e181c635f23e2c5030f891f7e04092c68fbb10e48cf47d380f649da3e8c62d21b904d60ca81348f9f01a462047c980d230ba3e1c19525891f0621892e88f7f01ec89b47bb80ae0802037c05d00dd16de32f85b68b73197c2dc45b58cbe16d22d9c65f0b65135633084d489a3198426845618c4e15820a8c07d02a1026603d8098848301fc120415380fa054a0abc07d02ad0e8603183a0873f018c1cf409580f602521f7c08107dd0e76031839c874b018c1d243a380c60e8a10cc061043104c602f81308267017c099412d80be04b21f6c08107d9025e03d8096813701ec04d47b588be103a16dc62b05b50b6631582d885bb18ac16e44a38c52128a250c6290941127e314849e85af18ac16b464b8c4a192a184c6630611135e33084d689a71984269430d8cc60c32185c6630615193e312864e893b18a424e45638c4e158a2aec6270ab9157e313855e8f6718b486247ad8fda1f8a0e7c7ed039d1eae3f687be8e5f1fb439747a58fda1eca39fc7fd0e7d1c5e3fe87168d2f1f9434b478b8fca1e2a369c7e50da51d8e3fa91d28e9f1fd43b1474d8e9e1d3239dc74f0e751ca63a787288e3b1d3c38e470b8e9e1c2a379c74f0de51e8e3d687aa8f331eb43cc47858f5a1e123b8c7ad0ee11bc63d686f08f431f743e4478f8fba1f023b7c7dd0edd1e363ee87b48c03201c300477b900e1f0a3b5c8070f751d163a287a48ecb1d143c747618e8a1dea3abc7450ead1d763d187d28eb31f443d047538fa21e3237dc7d10df51a4e3fb86928e871fdc3a94669900a19a23a0c8030cd11cfe3fd86688dff2004334469b8ffe19a2300c7df0c01073e37f81ce802f1a6c00b46978d2e005a349c693002d1cce183819d05360ce238dc0ff00be2402253c193094d1c3e315922c8e0718f48874701810e43ba373c62d21790fee04483fa8167020c05940af810602ba2b5c62f0ad50876033821c87fb02241fe440181121002110c0670441087e033821e8447019c1114251810e0942124c0870491092e043824a8637199c18d46578c5a195a273c66509cd13a633284e889d7199427544e58cca13921dac069076902b604180ac8157020c05540b1810602c22b4c62f0ad115c631785708adb18bc2b6456f8c5e15ba256c631095912a631884a8894b18c425244ab8c6212aa03bc06500ed196e316865a8cb318b432c431d8cce0c7218cc66706311b8e042907882d302140b44167810a059a0b6c08502d913b633284ec811b0f7404646db827247a236cc051215d1b560798d5c8d9f04e461046c982723062363c139182d1b1609c8c128d8704e460646b98272301a34cc13917fd1a5609c8bfa8cbb04e45fb460582722fca2e9c13917d916be09c8be68aef04e45f744cf8272300a253c07d01fa05cc0a843e98d1e1a1a1d4c725030f1f7438d4185830e1a140c2436d8b7e0a1a1b2c17502e6396219bc68d064e4202170c7110fca1b64122424f8b7e1082122c19d00c2257a0b7c07d02dd08de8cd873e82df055c0b782448427147c24684ea82df3154373416b8f461d0a0aac7010fca1cfa0a3c36d0cf20d92097c12f1231023600a8667011a0d440d591c8811b1864306808d05e904be3328bb52162052c4c840bf8e8a1daa046c0150cce0d745eb834c802b02fc6a880bf1a9a023400a80bf029204bc0a286190c1a0bcc19b866b0ce20d9c0aa925900ca00c410e412f811a02fc1d4866f0cda10a205fc015011a04e4097928108ae05ac6428c031ac6349402f8195026e02040728c5d01f6359c05f81a9049e455a05fc08d190a005469280e51ac6020409c8c0305c2065402f928108ae019c04286710cde45440b8818f028e03ac6b28077079e0edc0b78d5f1ac202fc1ba916882d7005404681390c1a185c0b58c0d1a6604dc0728355046e322c63180fb00be48141f4416b802a04bc94084570cd619c41b5808d042604dc92b816a849f10e46db416b811a0054335867106d64a0422b8213010a19bc8a8818f01d605ac0b7c067085a034a0b5c08d22a205c400a866b0ce20dac9408457042605ac0d0805f010205bc072835522b905be033808d05c219c43379151031e03ac03b86650cce02140b780f90062017c04080152502115c0a2860d0c2e316c12789e3066e0b7c09a86db09721f441e786c90aed093e03380d3043a112416f83e51a7105ae04080152502115c335867106d6023463f8355094e05ac21b9135049e3222253d28100c62274644824f15e9084e040813917fe03945f6805f03420d541098be901f6129c0d48c190872455a253c13917da017c1f4ccc922a1084e09c8bfb17fe19c4336922317ce0a2c12b89c4825f00540468139041e04bc6428c031ac633a4692819505c204dc04080e50526317407d821322a206a46b4915522ad084e33786171ace33a41498139180601940ca820f0ce218340b8818f01d601dc0a382b51ac9051e072808111fe14a48b286c2825f186430682f90cd619c400a836b027219bc3028617025e30346798d33191604dc171835518c6129c6cf86d5150504be04686190c1a0be43358671002a0dac109924f028a0cdc107808107d205ac0d0812f018a03542d780be825f) (q (ReplayFast.packedGroup 6 0x39f2421c30111ee21344218811101b203431b81ed1d021c3a421cec906c20c0447b884d10863dac129801b005a08041b08359043a440409b914710de379c425484384a6006c016820102963cf433181ed1086420631b8f7d8c4a49a27bbc7371edf1fac3254f6b918208ec4784ec98d1a094c06480c105720d441b548c19d9205d47648083010e05cc726481f9182207a646c62509821d0434d8785191921361948083010a42dc0c2818b021a049427a8847247a1ca433186250cd1211e3318625109a211c840884a9bcf021c0f68f3d1ed60c1c7b78de704523df27b5cf771e1a0b8c7b5515f87ce13428aec483093d455e24f848310dd451e044808509e2451a8aacc0b10dd3afe75f81751c8945461f385b8a29f127c8a6c2d90f0f1ca43c34f3d8106021c0428e771e76095c79e5147890e13aa8a0c3290106021c042828d0d02062a73cc01b005a0802732ce7905c63afc0bc8e649d8f0af41424e798106021476381791cf1327637f86a50bc122ae3318087010a0c3464e88aaa26f30f414647db8fb61bfa89ac6ff0f1a1572764c083010e021473d81791d9144c63d085b4a25b0a2c893c0c10579448e2a78620a23f006c0168206a23b31dc2da51158dfe1a942f248c182962302888c6630e7d36f62a0855e8613198c1844db9810602146dc8dbc9d031ca4740510f8db20dba880c02b003604aa877c73b061543a63f8864ca1bb0b0c86550d381120214862c48d09d5232601d806f24ea1efa45bc8b70982232285ec86d098221c285bc083010a42c627d818aa15b18f432c50a184a6030415c50938d4a1bfa840c4c10906323e647869aa0f332d424e50098d0a0dba802c7b10e7e17d42af4ecd8c7a1a2c32c4e818fe6192a6dececd02f23a026dcc17302ea394a6dbc1d9043d36d689c812c9b6318ac39f430984761fe48eb83089b57077c0f086209b4b18840f090e09b4701fc14892409b43074410f4d9f997a0cac0564d9d81ea11ea6cbc5750745364e2798c849b23020421c87629b1b03840718f849b13014c6bf4d878a4614326bfc0ed04d602ba6bed027078e40ca6bcc44508f135ce1c790ce9ad7120c2694d698ac6422c325437f891e12c41bf86209acf15042b04d65a40e034c04290e09ac710242038e549ac3499c3264d5f855e42726aec5e31aaf1a943f7495592aa0e726a8c4c90eca1ad26a7c06909751afe12b80950d7e483a6a6c5b107dd352e8c786bd012d34fe24190949a6749d404a46d18792126c368806e9a330c4c1a54d1781f603fc72346d18da2046a689c1070d55343e02f91569003066c40086e502a134362aa86430c41342e2b785bb0b7a02ca684c291038a09541204d05818e087c00f8076998f112c6634d03832a46740994d01834e0c541a44cfb865a08cc18c4cf981da02ba67bd0f30e9533ce1a082cb063133c628080a9031d33b61b78ac70a7533a629f855e99b713ec29a4cd98d161a1a669c4f7094933460808166999b168c3d94ca7994e1292665c48709493326077847a998f0dec1da4cc58c561bfa661c6ff0d4a179a65ec0ef015d32ee160872905ad32d63c28740996713c424384aa99631dfc3d8855d0bf612722dbc7f90ef616da657c485095132a637f87a10b71329e30d856899431cdc879923c993319141794c9589ea325264bc645096d32560b184e699231e143f88648991f1e0424f47a98fd219223d3c7a70f521dfc646c7eb093e17c43244c8b88be1042644c5530aa200da643c163190b12342734c8386461a1a63dc125095531e608b817a98ef1e8437f4c738cd217b43244c718ede1e5a635c2c3061931a6040807f18c1318e933864898c315042dc4c5f8906135a62ec315244d316e040843b0ec5316600e820098af13cc2754c55836a29dc04a4c53860e0cfa628d0bb2265312602b8206988b017c3ee90d70259310e021805f01b2310409a81f30d6d31060bc809486730a541aa8338987b18bc1034c3b852a0d54920816b067130e606d840b008e07a2619c4fb031d30be02083bd073e25564aa806e985730a480783c9200930a61de83c32011308602680ac983b11242eb4c198a3612342724c178b7e10a2609c4df0dc514e606385d88a6714e433b8532981b025453b81b698171234277851109c9301e06e8047081a0262601c0f5057115662ac8620980313fc3434bff86fe0df43104bfb86ba2fba5fbc44507692fce24284a4900f09fc4034bef81ea0af25f6c4330ec52fa61b0868697cf00ec1e3840d17bf01bc5eed275012d2f6e88083568feb10f43fa4baf83e6458a5b3c6fb03692bde1a6834f064a2bda580c307033a054257bc2cb21c12bd61a180d2958f06ac4484ab38356430a54ec4850e612a0e294846494f30dcc1ce4a77a3861bda53ac4550bb51b4e36986ba900700ec06b880293c7103404b498981e642da4afc6ad03e60a2249bc2d70e421d241ab491f8a5206da48cd1e5227a0862483d1e51203435400b48ff85060a04343441d81de060c20e80ac918716042ed48aba3ae1fe244ec743080a0e6244bd1ff23c9223e3b19162911743a41004889a3ca4a8c0a94887804e0802442c3050691205e1b9839e900f107c0574289833603fc8f2428585121a0c14248058ee61192401c0950d7e0902400d19b23c91ffe3a087a30a551ff61e8823e8ff71dc43a047f78906) (ReplayFast.packedGroup 6 0x1a40338fd723223f520e6c1cd039618028bec75f234e43548d6800b23c922e6290917d08c20edc06780c300d2019445c847d1c6522e68be83b7019e030c23e88b8a2db153c2b54e038c36183c25c48e1a2da380a45cc46122ee033c03380651bfe38ec26288b911c215d42ed8e40a35f16b42d5854f0add46ae270851e8fdb01f43f6517da2fa0f0c1de8461076e033c061847d209d45f68bb917d098a23ca8bec461076e46aa45cc4c5097e22e4320917ca357033c061806908fa41728d1c72105b91b4e0bc86d2a3430b8c14f8d02a33f16fc054842a8d431a841d2519d86ee0fb28acc19b22b146663f491978e420b5a8cac1f90ac51b4e04b86d30235459e192916690d3085c43451938b7a1a1a49bc2c1126d30be1b98c2ea32301a40338065077e0f2c6fe48d190e6085c468518b844a089c70a518999d2461e42182d6a2f3033c066806922f145fe31e917d80d2121425c51798972123428f501997de40622ccc5d90b3145de6a780cf019a01a428f863d091a12e28b6c2251c2d45a600c80270b7616fc1044cf1865633c28b3c4f502c606228b2c0c30579455e190836aa2ab13d434351538f0e48f289bc229044e3dea880c06900ce43be2a78596a1b708a47f950bd8cfe44da850c01f0439425e359875f0782454a19cc1970671423e84f8fef8c8a2ffa7f6c61b0c3e078a7bbc2cb06460c6a7a5c37307760e7279dd0d107693c7622983b49e0f161c6d04f05818e177226fc4df0d553b2e0ed821c9d7f0c9484b4e97899a055a35fc2910d7d39fe24783830c4139c627090a69cdb0a6410c4d0782fa3342679c1a10259306627983f71831328e07580769903113c1c183fc8f2f1e843cb48c1864233ca45bc065027522c6033821f005a034a455c66706421a1a44ac4850c8a1882441c68d21b521e61c788718a821572437c5f10be6453a436c4fb0a6d21ae435878d0abe17bc2fe864b22120b6a435c7250fde0b6c433c5f30c9512662fd84990ac1214e3eb85e6909b1a0c340818b0312014c05748098a9e2022425c6ff0ede10523fdc64509651ed63fd87b4908f17142a285b2906b0cac2df80a9051520ce0f2882f8c56212a414c7a50fb1205634587b29023153c1d78596901b0794315808e82df043416d408f8d3643cc16b407980f2023c44a836510ce18dc406832d0c9618dc3128087010a1fa43f3872b0e7e19842fc865f1a0e320465182e7053207240cd80ff02dd203603c836510ce20bc060802d055a087415c8f1d1f520b8c7f7480b9fda3aac12b8ff880f301e404788f69013167c2b443eb8c72151484742c98a7e189c84742c7858e39c42038e6c858f10242058f32830b00b410e408f86ca3b3203cc3650112202c40a8185101a2044438882922aa21b431286630296120c3fc87910ef6317c2698439029620240418079010e021443c823b07d639ec78288ab011e02440d185fd05920b1c2da86930b924a1a414d14710de052c04380851e9608ec43c480d901620541b28185101a23c411d82c50106021c41988aa904b11b429d41859ed621c44148184903f1e1424e48158106021440f8815104a0ca48504825903e209240ac835102a14840c244278a02109a40ac8350c6e189433188150982318a0c2c2c50c4a198c04180850652062c0c284f5021a432c42348358a4218943318083010a20441948829217a21b43a087850316061427a810d22ad20a61949100903f202c312866306ca20a440f886d0cd2451c379886f02961214398886b012605ec086813c903f0d9440586370a4218943318083010e021439f87e90c92207c11d8f4b106705d474b481f82e2020c04288b7228e121440f8731116239fa418c5f1105b19246d887e89053130444186250cc63582405c365105a20cc41888351016020c015801b010a20a409581171d9605d472848358c6e0ca47b588c1106920ce4168365010600b404291471066087475f8853105a0b1431b808502963c1c7a182e310993afe8a38833058a1894331808509fe202c0a58f071e8619a417190ee90a7202c1948f7686cb0c0447b885306c936e616c87290fe61922460c4c10c921fa43bf8083010a062c0c284f5021a4574419488d821a3232429c8830c6e198c7be48458106021c14582850b7a447a421c78d0e490d9618088f710ce18dc1b288138fd2192a1b2c843105e211418088f710ce3cec40983270c6e020c043802d010a1ec410e864b0fde1c24352836503ca223414582a506ba08b46dc885305c605cc75f488d8b7a224c6de888c86cb3cec40980890106021c14282a506ba2304429889306ca16c42f14845860223dc433810d1e921fa4390884522830b0416c4f3ba282079479d810d108a0b0416d91638e521fcc7a44f3b810602140c24843860223dc4218f3b10cd44060418085214313fc7bbc12503193dae19490b69e9318dc3254f3d8c82173a79dc637108a3b260f68e7d85824732732c4f7095922c604988b090a7020c0428e651b7121367bb830a90971c8c3874843860223dc42688431096214c3318e7d1182052c8809147210221ba73ec66321022042429c23b1cfa07b44294e7d90f2207c31b9147116e19244298de78fd21c84387484b84a6006c0168de72142212c1008f3c9bcf094c0608083010e021473d8e791e76096c15c8f489097020c042825904aa)))) (q (q (ReplayFast.packedGroup 6 0xd40a75285892200da5aac4c109862d52919c6490fd21c843bf9232a507466432752818fd2193a93fc73f0d361fa487991b10c9549f673f814ea1ef43dc250527b822e0b726bdc59d1af549e665a84a0a4ef082c3eb85e0a4eb43cc16e527386020da2938c545195149b601b82d324cb124431052638906317c87b849ca4bf12440854d7d9afa387a92ec021040d496e301868699b318b466c50fb98d643ec38752598b8a2e6292bc1d30add494e2308b62a4a307fc2b7524f8c4a18a4526524d8bfa0c32681c05f1a0532a632f8ca8a49712fc2608b60a4930ac466148a583d22292923c627245948ee2308cc2a47307641285237879a166c2d35235820204aa916c65f245948ce24f92318bfe0b62916c541195148ae933864ea44f18dc50851e18c6e18cc17c8a10a39f12fc2608a38a33f197c5374c29a38e30a2606c0d9181942f633d90bca12f038c84b46bf81b61afa8bfc0df036d361e2198d86988b068c6224c538536314a1f8c0e307e13f3e04191e09bd301146f44f9b80c23f3a74bc19f1d2d225631888949b2f10fc6cb49e381ba278a6bcc0f51af1200607f88009883010c6204be781ba2f9a3f1c29b0fc51f7e21b87de8fbb018c3ee47d380761f4a7c1c4f51f05367e21791ce996f06a48bf4cad83524042655c0431f35327e280919e993703bc6cf4c8789ea321a403c0ef100d04d602f81348f9f03c43e747bf81ae1efa457c07d0cca020465690e3195601fc64f92811936499465b86150c1a22ba912c6650cce05b4019914b01a2053c0d3801489bf06a426f52238d1242b2651c04d19453b361808ecc982706a4609441d80a6107263bcc77015e007c12552218bf6135a7c1c16309d1384630f90e09bdb01f403f8c6a98ef031c125803507f931a66348ded04523e0a634c225044e3842457c5750b36239a2dbc5b710c11c6622f852a8b6f23bc38c85b7115e31a441e85bd11b922be32f862b18ed16de32f862b010201fc2db808100f601fc84282610bbe1bfc3b784108e331c642dd88b490734214130471991ba1c6441c85bf244222ba38cc07f00f607e4131871921e61c7431582d70bf219a241cc839244331a42a087c70f4a4862178c2cb05e148660fa855e8f9b1f3438e8260a42b00c400e8206a4274c8c000800f12a94836007839ca40b02f41d152038bce355c32752018c3e0bd28fdd13900dd47e607780b0a3ef113c2eb51f588aa47c60d5851e9cdb072473651ef80ae04aa8f4c3911acd479e27b84aaa3c72d7c2e28b6289bf042426f51e180ca03ac86151dfa27a04ca610c0eb1841476e0e98204a3b3121c27351d5835233428e9c557006d473e1ba840707d946f61a8834f064243828dac5811e3946ae0ec824aa323042427186aaa2ff11348d551698c82164a884c1d1044142d60ed821ea0cf4a8c0ab505f80fa03fc0cd869ca0ab14040c750498906127280cc10d1cc9404627081689fc706547f14da3a41e1c546d14c5581b23152807d0d7074940360bc81731d053f8e0728d0e9fb3065407d91e49faf068c8f24fd5834604b27e9c277110f00644434f9b82f23e6a7e7c07f03921a4a7cdc0d9012d383620580969beb186c2554deb8c8212f26f4c25b013135ee2a7856898571fbc3274c29a2ca2fa61b18be88d4f1a9c327452f80d2186c30784bc8a5b1ca416e41e983d2140c6a743618c96442416c41e9a32207a42978c2b07820ef41e1852d185214ec1db83c1077a0f0c296852f027235ec06780c3204e2fbc1b084788a5b4154296904e985307a461583c3077a019c7e982291851374e42185629b1f0f048274c2b83d201a46158d8f07920f2c8224d8f80d241741e39046985707a40348de9232222dc6e98d8f00ce3f5c815852d0a5e04e401382271f3608a43dd8c49185616f46fe86869bd301940a081e9079246446e9852d0a5e04e41db80cf018601a423c8d6f1bd230ac5f7836186c242d415c4de980d2019c1148fce9ba701a482f83c9209114be034868d1ba637a46f5852f17de40426f5c06922ca40341e5900e9bd31a341e083c31bd214bc8b290149bd340648334dd380ce374c1e083c304523f8c2978fdc9ba701a403382291fb214bc7ea41e980d201940f48dd31c6a38cc1e28e289ba701946e98e3b077238ba6e9c06511730efc1dd8e2c83d301940a083b7019e030c23c9191116e353c45c81e900d2019460a82bb98120eec60241e9a2d21014297852d238e0edc061806900ca016c01382bb1c6a375c6f88e2f032a012c6e98687236a16fc20f8e390572092c6e684371c2a37d406c91bd03d1374e0328df100ce38046fe82251c290aee8b4852f0a5a471c0348065057637ac6e990a31bd2383c6fec36117dd37a6033806900ca08946fe4dd380ca01a46f580671bfa030c2df82b9044a383a15dc3b70186019c03283bb1bf637a471882bb0d0e16fc15c82251c190aee0328dd3032a37a406180270d0646bc8bf8171065606041948325057609246e38e0d01b246f40228c0ca2ff009400c917f025545a68e380250032009c8b487bb187a428c19591cb825647262428cd2a38f01a488b51c5832a06f26fac06700ca0a4c1488df4a3833a048a051bd84ae096c6f051b9a5a21a5271bce370816372a8dbc16305960c6a8dac0cf0186106423c51b3844e3e328d8c5f305b1464645c88cc9fab) (q (ReplayFast.packedGroup 6 0x28c45208a35140e29845238c9114a131ce51f809f18e5127625f840f8716116c24e840f0ede1e0a848c65f26b932461c58637192131ce87e909118e64ebc5db8b8516ca12fc98753af89824d8c9ae8ab709824d7498d8aa307162a5a639d0fd18e64242648cc91209131ce6398bc6a31f05448c78016a1232e4c5cf93af26c64d745574ba7a12235aa51fd0fd174e28c404f9281249e295416586670e821cfc3c287990fd24edc51f8a56a76f0c9424193bb093e0514086910ba752439c2b78a538d02062251fca3f14660e2c88592fb276e294a9ddcc5f148a4df61f38a6ea61f0e2c98d5281a1fa293a5d3c09f25022e9a925c2fb26f92e9e87e8b9f271218ac19287410f0a2e9c9dd91ab277a495c3408bb709060624086849f261e492a9dec2cb062a0bda9ddc62b27121d043cc82cb21c205145db8bc398be2e141f38bd4974f4e245ba8b5717860e2c5d3537d918246ac1a0937ca773120c83f52a58cc2197c5d25281813e43f49529280a76f120489152818c564a02891c62f22454a069b18b5117261cfc2629280a54b18ac9b1873f18e61fa495253638cbe4d8a639cb5917524ecc261931a98c731cc39482d70bf217cc63153b58bf20b5a9d9cb7707162d629bcc5530aa24de2433c86705ad2e26330865f17114ec62b485710aa6080204fc325013e4ea428085bb0ade222c05280570319027e2dd8163275a027c297c52f0ad14eb628085bb0042029495d409f813e14bc9d653aba7562e4c9d7c4c516a14eb62dd83250ade4a2410082d106312afe55f84bf15294eae26084c316b14dce160863705cd027e04f852f82be056c0b180850aa61544868852f26f1027e9d5834102b6058c04285010b7615bc1009129004e00d495d809f01a64dcc9d683b324414eb62d583ab08ce16ec2808421196e12ea9b9c5bb26e64b2c21053ab8d1e4db29d4c61d0aa64d02584cb0916314e9e31a8a6aa39f0aac1ab4a31946228e453084bf149928c69d391cf098a28c29d3ca350986291a584c4c516114e9655284c315214dc60649370804702140119390a7474e3418c53a1804e034a9cfc085005a4d02014c0c300514e7631b8635159100a6067802908fa10829cdc45f08c228ba9ccc6250e7d2956330865f14a94e5e31b933aa72b117c2f052db8c4a4b6a297c51f0a5d4e4e312922aa7230c6c18e808727194e3e042808706394de6192938d006e057c9a04ba7a6f22e9a9c6c2d105a600da9c5c18f01d604ea865c62b21954e26330865f17652ad6330865f156931ce3f98c72a5774aec2145387885203bc23e470186321c04310512f823644bc0db53858ff21e4483f47ff88be1ffa9c1c62f0cce0b442a98620a6f318ac5ba937916ad4e06997882ca6ff167432d537d8c8a0bc29bdc125031d4de637f83e70ede1174207537783da0b5a9bac5530a9e3cea981c569260615c29b9c4490baa4dbc23e5371835643d29b7c5bb10114db631785bb1d7d4ce61199338a6d743241005369828a135a9b3c72526cb1e3490c53638cc22ed29b0c10d03114d7e0f692f2a6bb18dc416531b8cc24c6a2f2c2af0bc94d6e9718990a6b34cc40c453578b7615ba9aac6371595465e086886aa32b42343f485fd232d35a60fc8d69232a4d4e2f99186a6a3014c055534f83f232ea9a6c32d0d454cde3339336a6970b04566534983f24caa9a3c6430aae18829a2d1ab06314cf630d861126794d0e32f869aa683092c870533f9f8208a470e533d8436166a99dc62518c54ce6196831ca66f0b2c44a533583e24b02845d08b0c914cce2788ccaa66304348a0532f8c6a2dfa996c4f1090e015c255532b8c5632ea993c62b172e4c344ef5257a4ae092a351c6a30c9521c60fa8936903f21c43dbc81f0f6d4c961c084b2a64743344384c8d822e323292bc55324ad4c860a28188a6271ca4989531d897e0e3c24e4ebf8cce3afa98dc48325f54c6616086910f514c5e0f8908ca62b43cc989c5f305ad4c463ad8f4aa61f197c3148bb7178e2d9424184bf191d4c360fc92c0a61708cc630514da29a128a984c65f25dd4c1e1a392068c030b0431c8600a60b210c16e53038c3a439a980c1e50ad51fee24687faa247191489152fb8c5241e297cc0fb1fc546668cc864ca5eb07e4979c2c105ad4bc624d8d66a5df0e4431487410d3648b43b887a5082609648f4452d8a5a19a2976d2e3177d4ba60fc82dc997732ec33452e586420b2c1a0831a84c7421413152e389824b8608b886ea5bf01540565233898221ba29bc4430a6d21be4379232a5bb03bc05652db8cbe4b666b08a10a5a3110c1fe52cf8e4e1ca43c286690bee1282918d23109414b2665a84a2a58f0dec22583fc89ab051426a52c585960d1c18c52c18cbe1504866855ea3330b048cc52bf8c821882641c66719054a36063928ca577053c221842aa57303441a74cd9864e336295ac6250c4e299a959c1e9114d4abe8d78570a55b034494652ab81e601da954c10d247931ae0a28c6aa54f130491552a58982193a7b7cf6f0f8d4a8e08682d8a54311842f0529f85820b6a947c46f01a500a6014928ea53b18b43448686a52f123c01b52938c5648b45e7529182b6062a947c0cf029d4886320859a9027197c2a286350d22204a86ec6630f2f18ac86e45eba44217a42f585b90f2e135a910c7f919521e44910528d84a2) (ReplayFast.packedGroup 6 0x22342ce85a309390e4e014832502c64ea427a8c8726e22f8c1c9888a97c73b342084bc38cbe1d025b8c0d108ed14be31a8f6f108d05461ee8be2805300a404f8a58805300a45b893ad0b76054419285a30a5e4c0a5b8c151013e43f452780290b464d8c04f83250c521fe43c893bb0f66051433a930294af113489940298052054251fc2ad0bc521fe247862089ab110c8994029813e43f4014868b26da293c5318a591476135452240298052167404f90fd10fe298a4ffc2af0fb521fe527849d856e175453789a3147628b453584bf055e171480e402980521272326c2af222917963c884d2893b127404f8a44893b027c87e8a6314b2293c26a849d146d135625f937c893b0f9c241849d1475027e04f8ecd064a27fc2f284f502c6321c44684d5260517964ff841110fe31cc9b189ff0c9a18ac20890fd1d721cfc3fc87d70ef620c45e185e50c561d043cc86690e520c942418a5716fe2b249dc8145275228fa52bc62b0ff21dec5b882c114ad2dc63fc877b07d6295e52b8aa28bcb2dc45d889e71656117c2e285e4906318fc4184029911a02140144eb9a75a16ec4ff93b080534eb428085bb00524de42b44c7393fe31cc3264e11a6c2127a6dcc5bb0ad131ce9b1862b18e61cfc3eb8b4313f22e0c6b0c2af1923117c2f34c738b764eb4297888c9117294c30f84eb089a0ff4010888b09aa15ba5e1cb6d17162e6452bc3e7108d294e1a7831a93ff10444ff859d0b46193432f862b0e7e1f5c52989d114ae27d2529c65f0c561cfc3eb8a53161e2cfc52bc5c52541294e15790750bc611848f14393864a058c64384f5059613541c949ff88220adc2d1864d0c5643f45ce89ff168627e45b182af097e34f24ffc5a313fd28e687091ab05e927fe39f87d713f2494c83a8b428c9b1044766864c937b15e43eac76b0fa91936192864d275218ac20889bd166a2ddc5e289ed0cbe1cfc33487d70e5228e451f89ff158128fe16092f305b207940868a530ad528e62d1907508ba2d624ffd3a90596439c2b649bd8c9a18ac2088bc50cbe1cfc3eb8b3513da2234157859d0bc6232e2e28bc0911b16ec1929302909b0ac44de464d88223b340b192a5028a18ac87e864d0e821e645e2884d172521fe6bd86750f6521365bb93b9175119360b192a50c5610443268bc50e7e19a43a087d70e3a1e640b193ad0b7605140428b35119a27b45d482af26f2317c2f185c50b622f04838859d260120c617f865a8823027c538841121fa0c940a88163013e13d48cf888d149d1b9633a836e89ab0c949b886670316213404180c721ea2bdc63b82128823298c04fc09f02a213545e3854b0c560c940b184f50e821dc45c2845f0316123404584eb07ba104226ac15109aa1b94192816325ca13d487e883110fe197c446c88d031121fe260832502c64b9427a935515960b049b08db8906318ac5ce865f0d3643cc9ac8aae8dcb05440b184d525ca18ac5e2865f0e7e1fa47a48ac08b2f0b049b090ca89ab027c0a88c870c5e0c9433384f50d1e1a1c0b1937109aa2134060854d869e43d22a5c65f17a91356192816305964d0424686452705103e22683fc8727495c87041eb8cbe1cfa0a8c15114b205440f58a70870f153c41841eb82a243f45318a6f149e13040f582cb25b507ae87e809f02a2493c5278a550e821e143cc93b682a3027c207815103d62eda11cc2c1219507ae9c481eb17aa120c31587410f320c945e1814504722e1484a934b070d08e69c487410f322f0c0a282cb21c208cc5c2848307ce4254938850304710e1e2818acd07d608e62cb8bd283d743f45cf415182a22ea40e784c10c564d8c91541cfa1fa2e2a0a8c09f081e13540a8854a839b153c2b641518982120c330862b064a05c418288cb0e821fe434d935d263628e43c2879907260e1c24f810d022628fc0a2807d13fe0afc4d9887f15964254281850702a21b942cb8697273a07ac2a68239039a073a51fc48320fe2b2a51cc4c10cc24d7455148cb8982232c16584830cc218ac31786670e824c6c3c28799093e04344ff814518be35ac20584070a0612ec09d83af00ea01cc84780af1d71232e16584c10906198431587410f0a1e6424f810d13fe051446549ff864a442a465c4c10cc235ac9c08503075e12ea418c3af22d1165e9d4859f075e19042cb84b3235638422a5cbc50cc220c44ff862b0cc21d043cc848320fe01f434d90f30ff21cac0b883051002232c56082c10c6e0ba416b90cb039a01242a54a0da6ba2b024ffc62b0d3643cc4e9935f153520c616586610c561d043cc8bc509060c945bb83e720fe05148708233195217bc315926889ab43f4330862b09aa277c55787ad85821a6c879937689ab1eb432690fd0cc218ac19282cb173a0f9c3a087990c8a20c44ff84812706325c9a0850309a927fe3158525212920c631586610e821e641f389ff028a20c483f49ff859618ac8708233105a17bc65447ada1fa2db2326d0fd1725152e33090950f5a41fc0cf854b01fa463a207c09f18e643f45188a3f192219345218a39149a295c536848307ce103a326cc73013e43f451f8c9114622954927864d13fe358450249ff94aa493c9878a0d1ac227fa506c4830716103c82483e70f0a43a4506537d89064df4207530f9ac22802326cc7321fa28fc5188a55249e499c3268a029923))) (q (ReplayFast.packedGroup 6 0xabc15b820303e23e1a58bcb1713bd318631084b906fe15f45fb4a93871e359a3d0cbb70f422e123e6c32502b64dc226bc9fb168a152c313802909f60abc3e68bb717861e143cc849f021a31cc0a284d7152607e453847cd805213ec192816321c208cc1fb85151f06062c1ee808b0f9a318280ec63b2039461e1c7881ea03b1a242d086569c231a2441243f7864a4e7c0148163268243c401380d307ee144c7c14cfb871e2d22639c325031105be238846901a500a60b78029177e43f4708816f005228343128a6913e607b46314a0d89822e5a208ccfb06ad05be6398bc50822187c63d816f141a31cc20882cb203a31cc4f6501d8cbe43b49a48aa482df40740b74a0d82de31cc20882cb230e197c5065187a30e05ba639c4110c3e31cc63dc4ff18f531ce639816f23a613045ce51d3882231cc0b791d3059627e40fc91991595474e5378c73a1fa474c7088411059631cc26089df2123197c9a48aae98e7474c708841105960afc63990911365461e20882cb230d407620882cb1346407450851d3934610441658a111c22407631b901ca30f197c31392d8811f197c15f808ea2631304527408f8c4e023a208d0fd0821442e32f9384a1a74d4c2af45b58c8218842aac55523a510462088bc502de434c20885b4a1db197c31381f90d3643cc3d2910a8b6b197c3138b9313da1a6c87987a50b69434e2088a62a03b150498b4c2b9856157a6b2c32502c6123464384f5268213ac28e851b004e00d41fe90ed1ac9359e8c38d66882343f42084e11a1fa05ba208c16f08223844869924b26c640744fc910d95964d24537501da6c613043128541203a4c349cb8a10a03b279c241901ca1a71044283c325273e141a80ec625134644c44d94e118052494a208c16f0c4a10449b192a7168318944ef8b9d261a293a208c16f0c4a10442608b4113f24a045374b4182de1044260832502c6438411984f50c4a197c34d922d0f020f7427584811c211046192816321c208cc59089df173a293c0fc901c82df05bc0148bcf02de10444fd450782c64d041928163006a0c6c1a184f5190e123428d84eb274244341fe4411882205bc313854b14e207e4334871d0e524bcc56688c106820bec1198147054a097a208c16f13f605bc313854b0cd21ca420882cb0a0b29c497a8acc882305bc5ea816f25821044313854b0ff21e44334871d064a29c45a28bb703f214145c285010a0e05145498c5e8a0f43841198506882305bc313832502c613d45a090e1082208cc4fb922d07ba43125a0c4f502c60c9430f82cb192a434c28e854c882305bc2a586270cd21c740b1832521c208cc2088a6d0a0e2d02208c163064a4384119816f258200a40b18a7103f24a4c20883dd170a123462b47178e2e1d22960c16f173d16d631381f925d24bc463141fba48e150431387f90ef616d421d869b0f4a21e439f87d7055e407441c908f0bce07ec06e89e3072249ae9358464a543189c84e501da03a41c2947c4c12457189c915528183f2318a938c7911ad530ae3c68c2aa4c7189c39f87f925821f5c3bd85e304aa44526d1c1c90522368a6adc2c11ab544c631b9318a217359c6b0c49b05b9297e0c3823304bd05be52f816f00522efa52fcecd221605bc6b08b3113d2297c19292a503f2189c37f932b030e2af493190708a0b197c2824d6182de2c5c4ce85410cbe189c92b4b1783e2127251cc2cb268a0bc2052c0a520a9236604492d282df3b340b7464d83f207da253c5a10f6505be014910b26c605bc2538b3b16fa29a4315873f0fae35844f94597871e2db2283c1f920e114161f392ee894f05bc88584a70a0a189c9b1850713aa27e41f387b5072243f44ef45078c4e4d8c15785070e022e0a283c62726c61bfc3c68541243229141f3930925011416885913113cd129e58b89c516562d0c1f3930921fa2c820b7c16f00521404202910b26c62cec5d690fd064a0c145e689f314d22e5c3158bc30f32129c6b581451472165c56244a78c562f0c3cc87850906237446c85070a0a19342e481b30a4a4a1c24f91752386129c6558c5f0b6220e2326c5270c9928e631e82cb05fe28e2931c23305960c641968d5ea3d30ac42f1416f8c4e00a4885936323d205bc4fc89a30a82495e9b286fe82df43f4313863d0a024d8c15791310cd21fe437f871d0e521e443c6925324ae07e4838826525e633a4119808b02de05146b58c5f0a062a4c5e88acb05960bfc17a865b0b0e12ea549c3dd055e189c334871d04ca022c83885b1152619320b7c32521c2063415f816ea4af189c99a8a6ea4a7293c9938b9ca26344c452c51e98c4e27145a1918fa61a28b2898c627261a2ed288ac5410b693dbe0fa8f6ea03b40746de510b8c5a0c940b184f50c7a434c643848d0a3a3694165854c9b4b199c6d29340a1d30bfc32c508f8cbe4c8a80ec71d0f7120e615788389edf4bcc4218dbc93cb198432f89e49d730b04639c1f917c7461c6de48299052179a549c459084528de37f8541226127362a286390b8a15e610b857888cf119c947408f83f2023a446ca93139a4d3c51b488b871e4c6a3d0c3e7072241249318783028a1e8498590e08e03117c661449d8c4e4b02208c65f0c5243348f44393896e12e4228851e813f199c38040298052027c9404029813e298c0148163013e10441c9936d0d16) (q (ReplayFast.packedGroup 6 0x37968f2800b0ec535ce8a191b89ad316c41204d67806a00c433286ab229203446b2d2fd002935861c083fa951b4e942628a8c9ab7387c7fb82291f8533ee84a8bd0996b18ac9274c53843e2932580c3551ea11ba607e8b010dd2314a630c451076905660ac810a98a32c1c1978acc82bb05742734a95810210ec97c4a8d951a2a442608a949787190c4f58620973706546874b8183da43ea4e4c9c91bca44dc7b64b6183da08b2570c4c515c12c5e0f6870e957f191493249c7939613044e349eb859a2c5a4e7c9cf13d612fc4ee48138c4a204a4e4cabf13912c5e167803688ef111c23b4b0da006389c1148fcc96133f0c7c782271c3d2afe11582251bf12ab67108ff904523f1a549c64509220b3c31049f7a75627da536cc970976123c1da4a4d8c8a0bd2213c0a9084d28ce55f8aac945328a45868b1f097e2cca514cb090986130458549f796ca2e7c25f8bc693933ea489b8e0a91d7018c90948a789f64a72452c103020a1882446c501182d222e247838490d702740c5481f892a139a283c4c3149d13468d187d688e34e9c3254469863a06ac57b43f785621f6a0fdc08f03f60fdc01484fb0d1a14d43e6853b08da35947b58469098622940b74469805213ec34685350f9a14ec7b5846d114e05ba1fbc02909f607ec346853b08da35942f283f726c63b345cd89f714da35cc5b043f7805213ec0fd868d0a6a179429d87cd0a0611b423484711aca0c9476683f70c162e7c75f8bb7083e120c0c58c3316ca0514086838f21ee134a1fbc0290bca0c9465a8b9f028a2edc2418b6509a61e543d2887883f735940fd89f9011e07ec1fb8b9d14de07e46b4849b10d50fde014808f0a0e0fdc9b1864503f6134440f832505964e7c31384fb0cce0abc44588eb14da07e437f818720e20994119808b258a2722445c627005213ec344888a903f189c51481f90a9b1a6c86790f31ac113463228029111a2e6a0fdc507011e207c0fd89df0052130c32283f70596199c27d89d108da209429986750ce615320fdc3f726c600a45198b8121da130c313852102e228ec52c846d090614cc5e1926303f6140c3cc85b109a128ce2a08a4f03f242342f98be2903f150428383f726c6189c014881f18c226a6322888d8d1243a240fcb170a0e0fdc9b182cb005213ec4d48a33168a0fdc9b186270cd21d343a087990dfe1e3424182cb00520c941578879111a207a4d4c6270d124c34516888b8dfe1a9483a84590a750fde1658029064a058c1fb90f121c24d0418d8469004e4c1a40fc357065a359c18d43f782c626a41fb43f587ea43022a6c51724fa10821facc5107ea431a283d0fd1116141c52689f90c4e197c2a089df134626cc4f386371ab5141e445808f103e141c9b1910c8a0f153428384c314763ae454b481f805213ec192866702c6062c40f841f083633ec7c18609214515361928029216e11b429985030f9a207c2838a93028a1532549c65f0c4e2e9c55b8eb914b1222e445850593f6152c3138504903f00a427d832502c626a4529861f103e33ea4d4c029064a4dc4299488ba1fa41544fc8029111626a4313909113a126a64cd89a905822a4a82ad0fd0052023c2f29363111641548c38a6f16c635ce0fc8d72a30f00a444590ed0c4e28ec848c38f211d41562838b9c996b4d0465a90e0a09319042ca4dd39ba60b5a6b2c02909f62fca67dc16309d527260b789c8996b009c903408fa1fa023a64ac0c5069d1afe02386be91b3113c46c4bb380521a341928341247d023e526808f26c648aa5c0c627231d29362f280288f43197c5ce44d7872233ea047c4d7011e182c01484fb064a199c3d085c10d0e29345cf8bb726360e445c24a4d80521a34165861f09f60c940b18c9509d6145440fc0890a991e8601485e527120b2c305862709f60c9433387a1176e120c98d8741071e1e143cc849f021a062482a814509a6317c28183dd103e19d4210888d88da2d9240fc4fb0d0e107c43645058cd21ca428247a1a712277452693491559023e01484fb064a199c94e85c100520b2c2f2808f26c6222c4468b9c811f00a416585e5057e222c5498b810f42120c047881f071e27423d0c7a113cd2e0652c8483103e0e3c51d4a93949e2a3e0fa8be2911b2ed4241888c911713ec70847a183f22a4c0fc865f26562a3a283d091149d135e313802909ae141c2f2888b27121e845c08bb3072232d482447a189ae141c44580290bca0c943d0488b89ae141c5cf45e58a22321a283c02909f60c9433385c12539135e01485e509ae141c8c38b9b17663594236888b16c1461e26b850700522e7c6b2846d176e120c8c38b649acb00a4639c68d09f614ea26bc54b0c4e00a427d8d65173e135c5d984830d361fe498d87810f220e3c24f8b61021a11b463984831acf051426985030a65318692b89a089af2e7c519848309ad28ce6b28bb6939314cc29d85170cea19cc93e90c08bcb3b34014922305fe359c6b2936300521a2431e86570cce13ec31685e5139211b429a8c610902223631392fb071e22324e4c0290f0713ec3bec6890a7517966b38d6500521a2431e86570cce0c9427d929d0c5a384429a853b0a061f3420f8a5320aa05140868c6109021e0c40f849f071e1df42f289c88f07043440f849f071e1e0c3be878d0f2236f426981f91465359e58b8b1d13b6) (ReplayFast.packedGroup 6 0x42f403c4e7d875612e2667c0e301c234d20e5c1c303960b5a649c62f0c5a16b46ac4c7583ea261a625c6371cf9046e086811b027520a61588828985b17f416b478980de47ac0df47058c5e18b42d34477879a16b2212c0df00dd046e08d849b1b02180c304917b0569046e3c4811b27b214a43018609097212dc3828ca3056a312c6d68c9301b203cc23b80fb080a1092382c3d1079e36b215ac62f0c5a16b208dc2b519aa31d407d8fd90dae1b7c3828765199e328c616804302f2046a667c3b707a6131c2948cce856b180c30493dd076e44bc6498fd90dbe1d942638529056a36b2897c62f00a2081c0e98203225e4f6a9eec62f00a2081c0e982030cfe19ec65186d905154f6e3018609097144be33f867b07a21f3c651828a8f1319f433985210a764f6c0798789047e328c03b8c2d007203640bc912f18e94f6e33e86730a761484317862d00921e2465185ad189603640bc912f19251e261db83d3098e1e240f98fd919254f663178631171a07d452353d782c64b929eac1f527a7158c3dc8729276a433a9e8d16f0ea14f3e0719096a79b146429a45cf8c0618242e753cb82d60cf29e4c64305f14886161823b061941268249221075e16b22bcc6390af1304e9308b60813f0c5c609809ea78f1dac38f53c5820232b2600c6310656300226ec38109ba053a9e1d1d509c932c60fc90d28f5332c43d4440187ce100482553c1848e0c7a915c053016542460fa90d29f6b198434d4f75a45600da414c8290ac537ce0d490909ac312346b048e19eea23846f94f759eea08a41138f889eeb3dd41158fb49ae719c433682871ae54efe02e80e1052206b29dec6810d06062a9ddc1d118914ede24291d2a25f03ec0ca912ea7631a04342828aa427013490953af80aa32f2845c485192d21e643c84c321154ea62dd8570a74f040408284e6a74b065c07386cca5a718e410b92d2a7433e447fc82251f8d17ae32f85eaa73f18a439f5397804201da9c4ce5d02ea3b429b5c5112265355e0f681f114cd26b66ab85e6932b265450481ed135926560fa81f11329235e028936a90b7235c41d81f910b529de06c8179195629dc0df4185830a034a9c2c03f00dd0bb6111821f05da076a9c0d0c918914df607f8152a6f30ca40c54f0387863c0a9b8c1d90b06087a9b2c4cb02d14d866d58248a2b70a548ad4f09832e3c229acc2e3026515de9128576a6ab1acc3a984c6a6a70ddc21b839ea69f00ec037534d917a06f29a5c0c501a211e29a4c68d268b13dc29d5335858a0c2a993c1a902cd39ee03f807d1cf535160ca8d4502594c8e028820704024c662de8568923f039c48f53178a9e16742b5530f83b20872986c0f5079e01da8cad2f70bb52a0e1df8a829203110421a852a85d3017c03082e885cf0ba4173805f1201434e8ca85ef21a546568ca864aa6171a243d953098c36139c2758383081d0b9e17382e903424792983c50902a645d43cf5303868a051a93bc491097116ce93b85b29993106c66450f9a1f2134a51bc627146d418e21c84330882418a87ac3250636182c18e80871d7e16fc87a401786ea012c00b530182fa05a297cc1db04413d2e21e8f4aa5eb10c47a5486581e601940d58864a5e310dc1bb839c97bf0f242058bdea5df14940cc917e8da300f436852e981de110c20d80ad00420fea8ecc4f123b146260fa918883d318f40f4864525b701941818140a5b30cbc4664f19822e45026a7d33109512336161830a917b47ac0374869a38e033401288ab0d0e0ca40b341e983d2033c0668d4f0f4f4ccc28f41e98c82233496c88e503d2353c281864506a601a40328025003204ec086812b02e222f426087a71e3214ac22c83d510d14b6631e88f29e33019c0328f191c02037c0ca81b50df21ac48cd806f000647926abcd570c95386e6fc85751c354b4e162832f05cd4b262de8df59bea15ba962c58f043d49ce3459272911b02a44464e1189f2384295ac5bf24a13f3e0d58fce9bd3036c6f44d79879a35e2620c0d9188132162778c84903f13d440f51498b7a45228d0c62b2569359e3338d669b3719946cd823d21c600521f5c65f07d545f603091a09877065c61d46d380be45f2212c0430da5108e21286810845425e1e3804100dd255684b83c121aa1f0c009800312a94b0603e9158a54f014488252938c4e1cfa940c629259140163139004a4cb0acc0694b55822e48f25a6cb55169a13145c8526384a20a3292bc26706ba0c72929cddd1e82089c7a3524f81060224214524b810a0224275522d8972318425b522b93d62afa57bc61f1931008e1928085010e032457b8022a42703ac05751d38c8a12e28dcc58d0c41468e1948c32a31f120c2504a8d83560d32519ca8d1465122e243848b0d55461e2008014a293154c0fe856a98a331445a251458596293243fc64510fd450e0af811d021544de9a682f6a21b08ec12f4c858a223212690c6991a4216ba881c6630cbe2c1287dc6610cc62be287bc64124c943b6042808721c143a60918058a12306ac18d4d738d3200546b98604a0ab15442b4481f82c2207a801c6872206062a109c21309d12dc60628b709f9b0aac1184d21a28a348412b869493c7011c4f14f8f834e1aaa62cc03118b12b8e1fd844d09752b865708ae309862bb2570c4c115c13e0e2008eb98aa215ba713c4090fd9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47ec1718dfc848b39140d48e470356394c0368e4b05c609146fed13d1bf949ce21e94491cad37f60368e4b048636fc36a8e4903860f4c10c82250ae639447278dfd17de49cc2d5544780da392c0308191035a4354722806d1c9647ec68b81a722fa394a8fdc19123c9090e1218e53034e391468b91fb21aa1f0a8fdce610486394c0d58e5f1c8a069c68b80df23f6512c72b94491c8e01f40368e4b00c206441138e49288e06b2a24c4410872398ca248e58a88f01b472582990526511aa25c2431ca6069c723807d01be06ac72f8e4500da392c21e822922b2393c14c8e4d044e511472451fb876e395402091fb1fad090e1218e44a8930dec8da424380da392c1718191026601b472582e3053e064436e816b0452393c1218beea88f3934727944584ce300aa1fcdab04a146061718e5283bb06440d381dd1c8945a6a0f8e52a01f161c10f41dd9a2e4792036ce4503ba403c03641dd843a00d403681dd1a0a39820eed2091cae087400f80c500da01dc9878e4d00fe077411181911cc610fc14e9169076e0f4c72d80e727e1403e8c085731cc2160c2c38e631cae10fc72a82df287e396c1e9900ea87f10fc1b980e7077250fc1cf8e530ebe069c0d590d51a2e3f5472f544380a2081c2a79322a303031410f8223003e00d416f807723023982a10c43f1cc5460668283d31cba395472b8e5b27ee435c97a406d80da088c7228e5105d64602036c06d1c89502e06f940a80db39842c18e630b0e395c21f8dbf00da36fc062821d03a239241158e4f057a36fc728822b1c9e0d748c0406d9cae398c2b9819105be04cc36f929907460e94036800f00264774151829d2842394aa20c6df25320e8aa1ccf4b0a1a1d643af51819cc236fc06f918105be088c2b985870b0650e472b51819cc236fc06f8e53184e308c8c08e63054650fc72b8587043e36dc726940100fe397c2208d02a87f0644151843f287b1b4c681807f2877003c72683a50ae636daa1cce63087e502aa1bcdbf22525052a1ac267057150ce16f821ca84350847265397852a0a8c7278e6301ea112449a52d78ae64b5a1bcc0f106f2394284fc42f06ea0fba2ebc4530bad403e079819500ee395400f8373043e15cc807813292330f3c9cb909e8023068402f82e3001a46b48ee91f300220862006c00b001a24629c2c5831cc14d660788dbf01ea396c1138e4b270a4d6410f5139a2724ada9c2c0f11b7e089c72594331cae4e1410f543381e236fc07a8e5b01aa25529c2c0d501e236fc07a8e5b006a065402e80c7076a0edc72e93850a521ab435986b103e61bec9948133238a394c16f835319294d666138c23086210cc72b94011cbd477e0d18e44957f309c6118031020e477c3108abf0c8208828efc0310b12507c11050a99c8a065411f83d31cc108fe72a80f300ee08fc6f28e491cae0894a048e511c9e1d7c5fd90d526b2394a6f2c0511c9208947278e451ca203c40ca8e610386018472a8021236a398c1508de51cb62fec5fb8e530ae60b8c8ef82189bcb39140ca8e5d01ce42a41e28529086a39642258cc70c824b047238de508ca10147388d61096d37963bb877323363792854c42f0102039c1e880771caa358c01091b51cc634147258061054239747228529078a06548544d0587a2161c68283b4a863006c04480c11cb2398403b83d31cb60f445418e56a85f019407880d2a81b0c149f0c17102cd4ca603f829b23594ac614982991c9e4ca47264a83a856039c031842f010201945418e4f26e24f848d681970332064c7298e5f1c8e02142ef940c950750646b180f11cba039c217852915061de437d92b103794dc61488293052e393472593711cc550b62ef8e4ea8570ee472a542986ba3942a13c4351cc550962ef8e5aa847068472250a1a14201da26ec44d09b95086987941f85d63942680c2df1c9a3404723541d844a08a47308e491b7e177c36a8e5aa83713848715419832a3912a0bc0f7032e2acc729541584563922a09c3551ca550462ef8e62a81f0c14907540d9cc614e4559540b985e3952a04c57506e610fc1d24cf7a39e33dc9bb4cd1895631ec6684d8fa812363c717540987720ef471d540783da29a2a02cb3f16060cbc5645403958a2cec1978afea80312bc25881daa7ff27ec4f684c113bd4fae06f81b49cd70c8c9f54e679cce096412a8e6a9ccf399c12b8f0ea7fb2c7c4a881171455057627a815ca7f7358c77753f9a7f23bdc2058e5aa7f310342038e5887c718bc1f153f7832a04ca464c0d711914fd6029812a8237046c6d953f39b6e368414653f19a1e1b4c9f7c01307394fb67c88fc7044e38829f5c31f034e0c629f4c1a909b2452a065c51f0196034a9f3c10702cd4f965578af1065e2c8295fc485257d495e193808505f6495c1b25389822e432a806d00d2711084e3408bf28197199406580c90112021410953e38106021c33a86790519426e2df909aa7c3469c97853df859643b2993c087010a0b2c18f4dc38e424bca6e0cdc3264e370412a8dc4a64f095c12c8de29c0b05d40db4de1810e02143eec321063908d63ee82351d2d370e6e18de104b6381216ac03500660b52272c0330926315c99384e4a4a316f492853dd851a4f6e07680aca7b318943ed512f983644bc6d6517b878e3602897c3c11b2942f6305867f005a021c00d808321da) (q (ReplayFast.packedGroup 6 0x2fc07c82df23ba31160028e571c8a03e4012802b00da035407380d31cb6111c2218e5f188a3962559c145156600c474b82209567398455980e701ca396c727823f01be36fa559ce610b06497c0028e571cc604c621f8e4500fa066c07c80bf23b900462228e5a800b391400281311c9639441718e5305be01b40088e4f0ecb0d741a74011802208a46df4131a4be0012008c131075e00cc00e801100ee031c86c8491096d0f9610e8e4a826300cc09883b507ca4b1472d43e59c8a06541f28dbf01ce391407c91e50b174354359821487cb00cc0988765076904c672280bf01f210b4228844b088a397c72c8e5b034602040738d0e800b391405f80f9000a10b4228844b088a397c72c8e5b034602041f24005803a2acc0028e5b02624aac6df41318262393c0198ab3076a08a46b14131800a396c015806d0f9100160198ab3076a15cc05f80e70b16397c72e80111b7e45f409883cb1c9e1b7486a92b10d3e1acc725806f000a08628bec13121aa1acc9ac458b81ce00cc55983b50ae6124472280bf01f2309c61181a30866477403e800d1c8e392c083858a956704c486a86b3156636fc8be8e4b2562393c9628e5b26b3039410a52c5879a3982958c03100da4ac4962517d956636fc09890d50d6608a49ac8e4f016e4b12559c1310dbe1d841db83cf1cb6395472e852922fa2acc72792c50f9e509a9acce61079a085472d41319c8a03e409852c59c8a02fc07c8033004a00ac0368c271846034ca1780d51b7e065409691dd21aa01f400086b31c8e01bc0838109076e1f9473052b1a4e64b14731525f806250ca8dcc2df04413a5e167925e8b230094015806d01aa039c06984491cb5162e2c585910c411bae018821e817f02fc018821d017e1bac73182a322d11bae05f8031270a087a2c4c589237102fe72582a11cc6176472582991c9a00c412882a11cc6113c72c84551cbe00949588e5b0532393414f8e5301f20c1418a8e47099a3a5c37580bf1b3e3952958c2a11cc601b422492b0a5eb0174291843301ce1d8c3b987e122fa101485384cb06612d1e6138c232802397c72e8e6303b2393414e807f086a039c01a801f25ea0ed41e88e551b7e017472281a3168d4bd673180c707564bd403b8dbea5eb0f2c8f152d78b4e3982939c435087e10ec72d8e571cb202243e45139834249cc89c81dd81ce077403752738342017c0738001000e000c01f812d1c921b7c8cd8da1253215cc3e08e570b1e398c8fdc435054646b27cdc0611c9a01fc356876317f7508c72941b58d5e2fec1e68e531cae395414f8373288a39340e48f9b01f206d28c1c43f0aea0e7a0dad4451c9a2fec72986b30df61ab4386806d17de300c1a98253241e1f8c0cb83051c8e4f840da51818a4e066472b843128723972850c08900da1134a178089089a42847318e571caa01b46df91810ae615d47258da1126a39246db8e4d26b239128c0c43101ce30ba850ce571caa01b4226942f1b7e10c40738a750ae630ba559c7452532395455992f51cad2ace1db852901ce2acc72f84330332425e23284052142429a559ce6128220edc29480e708b201a415283d11b7e03dc72a90970d661ad437d876122fa0224a0b8ab3282606f28bec0e708b239649fc842f08c91f3e229806d285e006c3e78e60a143132c284423f87a603d403680652862486c73190a11c9637f472f8199047d428607a83d307fe428417d8e50987f089472486d51cc106b68ef83c101ce10fc031829d00fe06b436690d5253245f461f85751c96088c16f8e4527de3f5261fc07f053a10fc03180e7187d45f603180e70d9a4a6496b4d69853a35a289ec573227a392c11182bd05720c9c9f985bd0b4e0bf4728513d8ae615d453a8e629bfb03cc223806500da50c4069423f847e39126cbd1831cb1361e369839c802300440108e611312228e01087cf1c9e4dc4072837b1cb2020472a8e5b08464fe42178e5d0a520f1423288a30ee650643b1401198c200446b1ce4b0b0e3982121c06d052e361a008c4511c8a12bc630857300ca01b46138c231ac6396c12180e71cc215f42c087e51cc60a8496080111c8e394c6f2808506262f0c1a84d87a85e393a121cd631cb610d41214d63a152090e73191b51cc101b603682431cb639741e28e5483bb0f1c72a406d9cba01b472582431cb607742198e5f0356394c72282e30352345c07385291b2e35120eec2431cb606440ee8e53034e06ac7228d171cbe39748f286df0e8a361a0eec2431cb6039c0ee8d631c89365e062835306aa0af47274d6380da392c1218e5b01ce309614f8010968f46b43589096866f46b43588215a12e39520eec57303ba395c10a8dbf066e1d961e88e60866f077472b82431cb601b472580d1076a331c1be8e59084602046b18e4522fa394c0d381ab1c8e13b472f84cd168d085619b806d042a392a19bce550486396c0368e4b00c2064484b86ad042e07cc3b1800b025a3912122c3b914f107767228e5d0486396c1df843100da392c0308191184a039c29481dd0dbe466c94c8765073a365c264800f235a0a4c9ec4243848639820eec06d1c964fdc0ee91808487090c6df806d1c96309c61183371c9e0a4c0728244866f0f4c06880c505722fbc23e8337269509161218dbf07a601b472582451cbe49cca23807d0016391c0d38e451ca6) (ReplayFast.packedGroup 6 0xb8c99491f31cd90fee21881b51b7e0f04073801100ba0a841138e491ca20d747298197286a39347cd9329234e4b341cf433d867a395a1ded4291ca50cf6008842d06790e96987912905190cf60da940b1b7d06b66138c2317d23942008c2bd0022392c0da8dbf00ba01b41d28e5b01ce06b419e8e5700d2395402083bd1c9a01fc14c81c907f6397c22880d3010a02247238e59085e0dd482f8e4487f7395472e83b7036a36fc8ef92f4877b01a403683ab240d0cf60088e4b0ae60cf20d6c0111c9615cc0d68e57067b15d42ea8e62835b15cc0088e4b074a396c0368cc7035a114419e84531cc50cf672f8e59085e02040738353036a36fc02e82a12852394c0d2924102d6085c19e41ad80d206b406943a58ae6398403680b71cc615d472b84450f920f340d6c02f076900462b98da11b6e088c0088e5b17de0ae4193828d0b7a441c96b40118ae639846db8e4d00da175473188b10022395c0da8dbf035a44f472f4011836a36fc1268010836b06d473043a381e62462176ce4f286a3922121c2b904a635a211fc2ed02cd06d60da83a31cc608fc72b83d1114646d211fc23f1c9e4dc472281b51cb6039c72e800f886206541df8243001e4fc21d1c23f1c9e06d4a124243877e0e8a11fd431048608fc7314243836a396c03687cf077a395c5418e58847f39540789431048601dc010823f1cae34141fd423f836a396c72e83c5086a039c722819507362a0c1b98d87047e12ea121ce55036a396c1e88e5723022a0c72f90a11cb108fe72c844d048506d60da823f1c9d06d61d280b71cc60f4c0798077004234140da43a5a6e2039405b8e631c8a37f472f8441032a395c4c4801f0da63954a0483731c960e942b991b928790fee6f28e4a877b113ca1743a3832a361a1bcc4310772205a0ecce63089e396422a8e5f28560ddc040806301ce10b40ec8e4d0522477c8b5424d849a114c7308339968e403a126c24d00da22c2176c3050671093611180f51cb608de72882df05d6391489c8e52836b42a472540b7846e03cc6df81b51c9e398422486cb016d08de0da8e4f1cc2112403682351c9608a461f8dbe846b160c45841b59cc211246138c2301ea30740da81db88f2059472880f517de2fa42df82b8836b160c725823f1b7e0edc72a80411ca2037c21281b5044e39220b2c47909f211f20abc1991b2104c61aa81bc817f03d490d400d9b7e003405f8e4f00d2395c21b8e5900ce392c72880c3085a309c61182271c920ae47e9827b1852428c20b847a801b04c40368891001904c6002802d003600bc0448e591cc210dc72b8581079a3cea05fc067016f08a4725400d9b7e393c05b80bb085a08a4725800d1ca60d54a1b82df017e14846a281bd0bb6000c37c858f0b061ac472b8f03084902fe16f83551b7e02ec216806d184e308c28f80bf0c8a132c2468d171c8e4adc0ed86d70dba45d40b581570e660c141288e4c817f309c6118130801b36fc1148e4b184e308c05f800d026332dc72c84371cae163ca00821e801b01b468b8e47001a0c14a0f8350817f10b4036816f14ea163c2c68e57086e39646b084b8801b02ec8fa84cb20ce1f0a002c06d0056009401980051cae04c4723800d085a10f421b84311cbe396472d84e107f605bc65b400d846e398c0b2800d1cbe08d472280bf01f22e6a11bc00d1cbe08d40988e47000a395c72280bf01f20094015806d046e393c1268e5b032a25546df942f089a39640408d0e846f08dca0e8e4a846f003472f81311c8e04240838e45017e03e40188c27184608d411b8e630b12059411082df23ba068455f8e52846f08dc0028e571c8a03e401882ed1b7e0f04375857307461d7c86a821d05be33cc8b442ed806208741bc942c846f003472f82351c8a0094015806d1cb6111c069819501e636fc0028e57017e23ac1de8e54846b0094015806d01aa039c06984471cb50036018800d1c9650cc0068e4b046a39140d181311c8e02fc07c823723ba01fc7268315247108de01882ec846b00347258031046a08dc176cc450ae6087a11bce53046e001472b80f91c8a08d47ea86df2532003472581a30262391c08380bf0062477400783a50ae632641104237800a395c07c8e45046a3f5436f92992336003472581a300be02fc11b91dd265250ea11bc1311c8e04246138c2305da15cc6224235801a392c16f80050a0604c47238109006237ac110400d9c8a003417182351ca500360028e57046e398c2ba8e45034602fc07c8c45001a477211ac2351c9e01b416f87651ca108de72281a3017e03e42c88d0f02cb04c472380330062059211ace45034602fc07c80e51a1e00c403f8e4d04a204c47238e4501f20c1418a8e5305c63f5411b833882cb01fc0408e4d1cb2113c1288165029d04c63668e4f01ca08d409888858bb2398a366c1311cc6391403e80051cae02fc012802b00da164411a80d301ea396c2189158846b04c47318e45033601f40028e5700be02fc216844f08921b3472c8e5b25320ddca15839c8263001472b8ab31c9615d472280f9004a00ac0368d630262035407380e5188a034c72d8e4f05c6111c2218e531ca2397c72c835d110a08d2098cab31c9604c4a0e8e4e826339145598e4b026239441718e531ac601b43b24131800a04c472b4d63800a395c21f8ab31c9615d4722819b00fa))) (q (ReplayFast.packedGroup 6 0x2d8627985bb07f210a25a3c64109712c7e590811712a5057628e815c957f024c8428264956718b431e8d610c412a0e03f91fc8dd71bac7338e6885ab0b545ff4a7585860b6a48cc1f5260a4862458d0b505e9114e29f8452914718a464747ab91461eac45889df123227442d189f292333b3415b8919134525561a082cb193124662ad81f50a9a080c660454d83ea18a42a647ab8f5622c2475c1f511111eae1588ecd138915e63d58578916314849ff48a3897e277a444c62b0dfe19a43c687291111224e0fc88918f621c84444cc2d0abd221658f881785fe42b23efd0131f3a08947ed47cf8f660c0a3b4cf6d1f160b8c7884765832a06da3aec2c31ba51cce32f923a801710ec005471b9c5a10247154715858e3cc2375c08b1cce3c3412d8f1a8dc31a3445546d187924bbc8f5842481fb03f436846d38316014c0c442e183920b843f146cd8d3617d42ae46cb820a4a5a350c5170a66111425d45d1a78643122c8c10102d1163602992dc8b173d840ba8eb68b13014c056441783ea105c16e44d9808e03640ba8d4b02a51156315909c88a70e442ae44498bea4232216c6770855109e1958188883307d49b382d6882f210c2b043fb891e0ec425c43f18cf21a149e6413f80ae014409f43ef97520f9652c83e507de47245c543ef8c6a2ec42f986330bde130c5a983af1c060fc43839091175a167c87783ef041a279c1568b6087e31ec4390921926ee2eb44f383ef8b3e4c621f2c635176218dc55b85f30bde193c3f487b10e4248649bb8bad13ce153c2de83e5171646c4086811712ee04ec1958c331012328a1f2ce65266e043491e8af8867b17b49c94255a3564f22036c06d1d423a3412a8e9a867319d43418366866f11b485d42f38d0a0da2176c68d06520da2131cd8f078e38d212ec63f05e5093690f823c8487024c131423f84ba08de1d482d6842b17142f041dd8b7a15ba0edc0ff1111076608e8cf0836b19840d6c629174d04b62df8426817b040498040b786520daa036c06d1fce09647c4406d84b6095c7bc4011883632f401092d0801b039c5f6400b86ea3532002c4230b7e438c279842a800300040da8dbf000a392c149829f0532089c7278e531c9a3924728835d0359001600080bd002203040da8dbf00da00147298295272e393c72d82370015001600080bd016d00060068e4f036a36fc1148e4b001a393c00081b51b7e0014a0a400d8002003472b8011018e01b49398e6311863982006ce45036a10c421f843d1cb60034731400583a2087c7308f070b06508472b40018002001472580b7a83e391400880d5036a36fc11191291c9208ac7278e6101ea161c72d89551cad00160008e45002203540da8dbf00ba08a47278e5101ea0d7472d8195016e1d8c3568004816f39140ca807f00fa34040ec4005816e0042000ce45002203540da8dbf00ba394c0d080051c9e03d472d80011c960b8c0ed4001800a393c0008e53001706d46df91291c9200fc0088e4501ea396c0d080d500ba4c3c72693290d620772002c001036a36fc1158229000a39240e88e4a800b06d46df822907c9000672982151c963954121800b00020b7c72281a1002203540da8dbf000a393c07a8e5b078e36d40374005848601f4723800b05be39140d081b51b7e00140368355025a490c36e817102d608fa121c2df1c8a068400880d5036a36fc02e8763235a1bd48cd82431c8a068400880d5036a36fc02e800500da396c07a8e4f0e360d5461d8e47281a4faa121c1b5046e36fa10ac2df1c8a394c0d0801101aa06d46df805d0452393c07a8e5b03b70cdc0ecc01101ea396c72280d5036a36fc005858b025906b613382b682cb149c28640b781aa06d410a8dbe801b003472f4011816e392c0da8dbf045200420a6c4d902d102de033801101ca06d46df805d00da053472d86e11cb202040b28e57086e0ddc11580b71c9239447318da1230a0a5c2b98e531c8a06843504165829a396c033806d088a034c0178e610b0e0f345fb414d9cc200440a68583282105360a68e5700220a94036942d043e0764458414d8b0e0ce42c3806d08a622c2008c1b51b7e393c730814d02ca396c0088e4b0b0e0932008c1651cb6393c0a6806900da076c008842f1b2d004612181db035a393414c807f036a36fc72881651cb6039c727814d00d2004402e806d235a47cc73682df057a034c1b2835d1bc1090e7288e4f252a2fea0edc1ad1c9a072414c81b51b7e059472d80e71c9e053402e842d08a2112c2298e5f1cb2398c8ef807f24821c5412141ad836a36fc11382ec82cb393c15e8e61029a11141e680b71cc601b403492071c9a0a740b28d79080a00440d684191cb2395421d85b106ea0fbc3b4875d0ba105360088c271846395c19e814d016e398c0ed8e5506e606d46df8e5500820edc21f839f077b4a6435a8424846b11e40b2847d0b7e220a0a6c33d1cae00440368e5b07f639640a68e4d010e24d472584491c8a06d46df819507e20a7c1de414d9cae004472d82bd029a392c20b8e44829b0af41198e57002206d46df8e5b07f63964973875b25aa0cf4730806d00ce061411a89351182398c042829d0b621f7c72383f1029a224a1fdce5b07f60af2224c06d22ca481a1fdc33d00da022449a8e4b1cae0fec4424417886206d46df80e700ba39441ae8e5317f6) (q (ReplayFast.packedGroup 6 0x9064428a2b16524ff464641858c8a019c03484b9069a187c17b40178d0a19e400b853a81f728644a1811715e103be5088931022e2aba021cb2b145a2c8458f8c8c802f0c8c1fc832b07e2452c00b8f55008609a419183f906560fc48a5827d1b2e005c7a780f504ee0c9c12980ef05be3c2c7418f41008a071429086a1069a065460680d91eb604cc806829b0dae04dc68191bb2386377492982410f7e24d41f080891ec503be19183f906560fc48a58017008609f474182771e82011407a8521064e1a1433c825306963d6c29a8517032e3034806813724a6019c0c2404386460fe419583f12296005c0218f0b05be3d442908f550e2603bc07d8ddd04e6068409993cb0db909ce1398f5481f704dc76880e501f63512389c29505263d6c1758f4681df0c8c1fc832b07e2452c00b80431e160b7c342867904a603bc6ee81370a6a2c047688c431eb63a0c9748fcf152903be19183f906560fc48a5801700863d4407782739eb60bac1148f4681df0c8c1fc832b07e2452c00b8b0080870c8c1fc832b07e2452c00b8f510a420c9c1a58f5b1eaa0c9c33c82530f9e010c6ee8989026e3c2c01c804d03423a0c8068c0c808708ac1148f4122523d1a00bc6850cf214d402180171d52005c195867904e6050200bc5210a32010c00b8323064e094c0c980df01de39cc14486d7233646ec37c81bd0e263a7c13482771d323a2c0e28d168e2708ac1aa8e8b1d5a46141148e9281df005c03585190a2e04ec8e4832b01064fd4077802501a50a068cd8288802f010c29080171b9a0a0486a82890e25373602186f923360a2419586791bae09cc73942818a42010c00b82810e27064c0b981b701ca39cc13e8f2485031c4c08680430a3214841958679033604ec1408273028a0c8c1938253201a06dc0728e9f04d23a6468bc7e3069a3ab2140c19b021a05142908281201a06dc0728e9f04d209dc74c81c51d150a06086813b065619e4139cc21104a328a00bc3f91cb60a248cd90d50df2005c68b81371b9a09cc1408e09038a37c268bc00104e60a0476e81c51da9005e68b8e5b033603fc02f807d002e04dc70a80e5036d005e1958dcd25d20a0471c8df1002e38ba70ac07d028a0cac80692e905023be476a80171de1345e68b8137000209f47734d179b9a09f470a40438a42094c72c81750326345c60686f9008600ec8cd82891cb73b1409b8dd6943b28744a94e599e5a39361448ccba3361be468b44e5890a13942be8b46952b3c2c7b18f51152a3da2646d15322b90fe633c868507f2144429a4c19821a12b21fcc3f9064e0c8c1958ccb18323964646898115fa2f8c5c94c8d9c9a198c72d8c8d1cbf06c45904e5d8c6a192a72dc94312d6198c728c4c1272530664c98a71160e2e7c5f1c66317c5026606c809896170cbc99a4a1d865e24c21fcc3f9116318f4229c48d0a2212da1fcc32706460cac1fc845315be114c4a181b115f9114e33c868508a5116e588838b1615114e5f988b1123a198c71a8a1d1446287c31486ff0f1a116c50d8ccd094e28942298a2688b718a41c5845b097e4a040bc884a91632fcc4584945928a12fc4a448b18c56198c40b87b3116220bc3fc872b12a631d4498859d15b74b4c4c648b18586198c9c490cb1ca22c7a1fcc6790f660c9c191832b07f112d630e88b087f32b6c342867907f2167425a8c191cb339645164e4b83622472547c2c3151d306631591031832392c5df8bcd16ba0ac43994e4ba20623aa60cc8eb16750fe63428adb18320fe431e848d076a12e25f1c1170f2d2b6e3428679096a333456d8e592206392c5f188eb15fd2f8e1618e5b130e31d45f14e5b836223ac5df4e59923a38d60d88a6295b728b466688171512440c59d8f6f03ea20bc56d40cb9c6a032a72bc991178a4b8c5ce4e559c8a29a2729ca6325c22e4a728cb93036225aa727c117130139364a18af125c62c1a25ac3f918161444298846d0969392e5e281b11321332e3428cca9c9318f425c44b5891a12d2723c613097139165cb92ed130d38d60f491789c67041c0b64e05823e049c01b4d178326345a368c0410da1003e073800e9bfb065495b44e58c624afa1fcc3f909c935ce3338d729bcb01fc9df41fb8ab607ea047c55b011d378621b919c9ba7101c84f4cdb8d1a336a122c431048934868b98d209b7f020c97f4db581ae4d3a664c443199100be17d9302804700bc0114d9780f639ea6c8d2370b59363e03292a698c718ac6314d878cc24a3a6bcc37b26491ba631492ce833b067437440238036008a412c4f91049358e2a893749abb0b349a34d4d8406081c0e993b09a97015c8824d1781b238121afc4f90a7619d4210414d835204040bf814c86b70d6c1af86869a1f138486348b98c224802131c2631b1e0f0c45c426384c6343c1e483c51c65343e82283cb1c51098e13190469a0313e42dd846d084133ce1e98c9e8f530e4426087a887d3199427a83e899db0a9422c85e6993300a4647c5bf1d7d31162ad85a6987f087c6d085530ad530ee194923e9867049c2544c2d9b6e0c62614c54f243e164a176c68d09f60ca467682ec984f35743254c23821a4c82259c3af0c82121425947f789861fda60ec5bf19052fee317919284c7098c82e4bed8b421b9a251c117094529d62af884314e92e9e5db814b13252e6e5e985c517a9) (ReplayFast.packedGroup 6 0x28b42ad814b0cf21904342867f0ce21c4c24284ad1c921ecc38184e52702161c7198f411e8e089c09b8ddc8e27189c33081b1148e120c1c790788d4f0fe419183270cf21a9c5698a210cc61ecc2ce88eb16491a9e33c8277002e0fe419186a7102e1ecc2ce81b115e62ac45d0832f0e8d1a9e0d88a5084ef0c9c1fc832b04ee251c48880fb12ea0c8c49d8679102e1ecc492859d065e1d1c4b7427781f6005c19586790e2609dc40b897e84ef19e4191832b01f61c4c40986610d4e129c4a08277130a07d441746a78cf20c9c19580fb0d4e1c4c409862b109625641588733131d212e33c88170e25204e40b891a8e2719e419383230656005c07d86a70e2624f4489892712fe0cbc3d9859d12f21d1e15888708e2719e41938323065603ec35386610e26246c48589090f660cbc2ce891505624a82389c32b01f61c4c497832b01f619e419383230d4e2504197862b0cc20ac484e47138cf20c9c19580fb0d4e129c3d9859d0c560cac389895705621ccc4c147138cc223aa353c661121a25443d9859d035b23ac4a54185827a2b7c018849102063cf462940fb835a061407d90dc830b06b41918017030a0fe4579866101f606d6312927e830b06d419583230d4e03ec0d6871309820612389c32b064621bc0c241b58d4e0c8c0d680fb064e48cc56841ad8646286431286630ff20fe400b81ad036a1a9c5288a470906052c312879109a6140c38991110fd11c4e3a3871309751d1e3238a310c9d1c4e1d78e5d14b91a9e3428bf2836b06b40d88952835b0cac48e40fb835a005c07d81b52262298a0dac1ad002e03ec19581b51ca6244a0dac32701f628b407d832b1c9506b63428c1881f7043434284ad01f60cac1938b1e81f703ec08680170d0a12b40da8117035a06c4331854d91d62e320d6c1b5022e1a1408681ad095a03ec31291110fd215340d881b48a9b005c13b8e5d171d0fc62cf916c836b043400b832b0d0a06d42568981098225aa0dac1b50c9d09de3418808836b0cac07d83f912ee0b0c08687e90e421c3c19580170d0a12b44b5854d18e906b607d82c3021a005c1fc832b0d0a12b40d681b504ee045c4ad897709060fc44c3854d89064a0c0f281dd0a9e395c409898c87e31a9c98e42c58a9e077213bc685021a12b4195896b036206d600b832b1c9e005c342810d095a2e4a0d6c647002e1a1408684ad13ed03ee0868685095a0c8c50c8323065603ec1fc81ad022e24ec3309392835b0c8c1958685064e03bc191832b1272005c0d88aec81f71a141938323065603bc00b810d095a03ec5768185836224e207dc4c1127a045c50a40ef821a24cc5098117095a2b4200bc3f906560c8c1938253002e06d40c281ad01de03ec16286790d0a43ec0868e65196a1c4c13b832f06961534549896b093604641f8914b1eb2064c29d852108b211b44b18c0d109515360868e6504ee0cbc2a687e91e9109de19786850cf2247452c8a4f04ee140c29a4713821a39945388b9f022e264a162c0ef036a03ec19782c5035a0fe4195871314e20b6438f91d7174e4cd2389c0ef036a03ec1fc832b0e2618dc197864b0fd21cd499a891d02962962389c2c50617458c16c40fb81de0c8c0d680fb160e18dc8e08a1881f70c8c195810d1cca03ea077c18506460c9c19583f914fe19e434280ee835b06141fc832b06460c9c3428679035a29fc077c0ef061614d2077c10d1cca03ba185c50314220b0c4988ab7029648f438f879123ae134c185848323924f920d6c1b507f20cac0d6832f0e26247452c814b0e8e4cd2389c32f26161c4c158893706ae31d43a5859d0e5e2b6a389c32f0a9a1d24922454d858a1c8439a82d9266a04340a58e6515d506b698581b5002e0fe4191867921f6286431581ad199a16745728b03042e0ac43348cc30e160f2c11741ad95fe18ac0fa8cba830b472433c8817030a198c00b832b0d0a1a0c0d6896b13262474549854d130e1c4c29884bb217e0a02389c32b123a0614331882f03ca285a0d6c18507f21c4c575814b0cf2205c191832b07e2452c331801715e229c452784c3093628ec58d850303592c6e34286790a6212ec1e68f5e95e319e440b8cb5030a198c0da868505622bc4298845919852bc638981170cf2205c0c283f915d6052c2818af10e1e07940fa8b97142f145c34286790d0614ec0ee85710c3a285c7014aeb9716045c52c471387f20cac33c8817030a1484389850315d62c6c5c58bb707de29647408b549637198c0a58af1247a06b45274af18e3e1ca43c887f309a617c4241864b173d2bae331879712392a4e4b584c312b5061633c88170309285e33f8671095e0f341bf87e4830b0c8c44d81b507f20c8c342867921f614ec0c28a170c5611649244185864e0c8c1f88713030a1a1433c853b0a2e2a4c09d80f301a52a4e38985030a2e1a1433c864507f20cac191867f0ce22bc48e48aeb16022ca41da854f15262c6a594c32b0972380c2488b1ba3de0772580c033004204aa575c6250a7611b45754af19432424457f4aeb95f22bc45828d3f15d52b7e09e8141009e04aa54acc611c0506d68e481b492a70c9c516488591d62c6a0dac1b50e271a1433c853485030f342b441b58a060fe41958323064e254c56f8b2b1642052c0da42778296120c13b427d85021be213bd0f9266909ce5398f191425)))) (q (q (ReplayFast.packedGroup 6 0x1a631a80688b331714537430b913e0ac472e87f30e9a016c0338357065a0c2c17c4333a566016c32183330b3e4402199c8db113e0ac44b4805b06660bfc44f859910ae07d41ab88910e911666848885e8667016c033832d27920c2e30f896c80b7016c95940698b8a309a02dc05b12d20c2c034806507b10c2e2d18302857b0b04185405b92d2016c4b7806502760c0c2cc810d110201a415e933307aa1164313889f0562179c3eb8721228221243308cc2857b030c15e80670666213c46882c119be432a02dc33300b516662d0859883d30cac0f443338562227a0f4c0a90b7e0a3a067c32b0b7a229a066c1e900d245e425d405ba5b601a470181711102227c8e380cf019a030c31e9177057a12e4290901d0c3e23941a785db1c222acc034806700ca016c10b8f131f5a37dc7d58fb71f5e065421f80df06660204447496f80ca009400c812b027525b603491d292d301940a04599819e01a4033863b0b3125961158e008a7f14fc2ae4959890e1b8a4abc621062e4d824a9cd3719851ba637482d90bf217fc93c49518b46195c33a8677194d1f564e687d50bc5252e307861121d525263178667270649b24a3c4c1133525160278076928700246b2493d8d1a14d249dc44b1ac124e61ff828e9267046c6364441886a110421d90608e2b07446d087150eba510a38ac1d100a21c5410e807701820f8c0328912925f0ee443f48f1881a011c1dc837306f24f441cc4885910a04ca0abc52702ad237e46f849d11e1245e1918318922b10141fe49138c8a12e470186170c3e1fd243fc37312251fd643f8f748ecf01f43fa47159b421c543b3491380c610fc8d449119c0a12a238ac1d1043e014438a490b9e4614a479244958cca188424a890a921b3cf424792849217124c01b476783a2510a38ac1d10ecd0b1e16387151cde103479b43378b7e0cda442c43f288121c63af90d527ed21be0288206849b093400a484ba3de15ba419c055040d206e3318b06903306540c98f08902718ac08b852c8f57168c3e84797889e0ff23c3c49502151d766828587006a087a39bc0872185055e21780e702ae2012397c1a706264f9a396ca1d12851a466f386488a9b0c8418c4549952a42fa286c4c30982272a272c06500ea034a269cbbf03ef07c40fb447d891a12da22dc34b271a294a1fcc4ef0a2613a21f5d0d705110b2603f8291235909de07a847c84e71eac4eb41af8d0219d429d41ad9bc24c7c9784151a4c208c2089c1a9089a20fc01992fc81f702a42df92ba81df07d43ae40438e62186c9ab401786561a1407d80ef002e010c5f98968808703bc191832b01f6005c4a0866309ca010c4758984808703bc191832b01f6005c4a0866309ca20cc077801701f60cac021896107f225d424184e5064625041618277131618ac0ee898f0c3642541f58503192e24ba021c4e50c5603bc07d832b002e0c8c4a086630ff21dec13b898b0d0a1a0c4c785c5108e054464e4017802e03ec077854d008503be02180ef036219e440b804306560c8c089874912620ac41ab832f1285044e08986611b621392089c04307f20cac33c832304ee044c49d8971102e249419792d30e5e1d2c922411381de06c402140ef87f2005c19586790d0a0c8c13b8bf30086139412980ef17462bcc4b68b8716aa1c7c39592d3102e2ac2077c68517e62bf4330867901de25944bd84830226205c493923d0e3e1cac969411390362064161862b0232044c40b89270c720cbc969872d0e5e1c8439a86910e964bcc83985490a8e151434b87111a120d5a077c679029603bc5c78817154a4b6439b872f25a503be0a58483022e2d540d7871f0e4e1e44378878518be134c63c84a10872102c02380990a1a1e7435b404389ca09dc07d801707f20cac19183270d0a19e4341804315aa2c8c4a48b33165e052c5f98b19022e03bc5968ccd16aa045c241871f0e4e1e44378878518be31e425083dd011610a422d40ef8a7e07d453a404380860fe41938b2a8087010c193868517e62c82021c4830cc2005c193832b09ca09dc1918679008612fc07782730482251466681ac84e72b645678817199a29cc56b82c10c720b22120c14b16aa1494938871e81df03ec1938b4480870c9c19583f904a60c8c07d84970d0a19e40218817048242e2021c0ef092e010a077c93301de09cc3c3915c89cb0c9c516832309ca005c1fc87970cf2205c158881310961d241ab81b1065e281a425c73503622944503814b1615204e0d88a148f2f0c8c195890b04ee245c27286790562205c4848747865e2f6c9694713944224340a58a128d4f189c84744e581f629c213bc32701f613945a2801701f6139413b854d83622f1a272c2770c82005c34286790d4e198427287130cae16743a3810d022e12b42a68685064e09dc35384e50e2619e40d886410cae167416186610f2e19848654797821a045c25688848e8f19843cb471389ca09dc353801706460c9c33c86830e8e06c433087b30b3a1c4a3a3c6611af623ac56b471391d62bea272c277002e0c8c19384e5142a06c450944e584ee19e42538017064e139451a81b1143513963538277002e0fe41958323064e19e427287130e662892389c32706460cac1fc801704ee1a9c27286790e26296c399c59d0f651c4e0d8827689cb1a142728e35144612fc5f98a1e89cb) (q (ReplayFast.packedGroup 6 0x4a44168b7321fa2da426086370c961fa43908bab120120b687e81290c6e192c3f487b10fd620b45dd8b9107221b32416d0fd0c6e20b42608ae78f423df2416c1290c6e192c3f48721175629bc31b882c920329bc5b98b7926ba361c3318b6f22ce2b9a416c82d2206459c9b1471988be4e5438c85e712020a5c0cc9160904f457408688269887021c041828c987f07946254af38b3e2bca008cc0b0a2200442994c2da58e37aa614c03b18a90fa62de80170c5e0fa202cc07300b12f7e34286831be90b46092832321da0b44468441387ce104a5edc32305a30b4412390e11cd616425e1c5bb235e4ea25d5d33114dd2e9e08681b4974b1a9c56249b78cbe3df2351c6a326be26da5d1c1f525e51a8e31b92f30d4608949b9430b8d1e0c2a5d0c65f272504a632f9080824304a409088b6932f07d40f889969227244c0f44b6f974a2eac3d48b6e971f02740694b8d848e3fb2596c0d7165915262a78548970f18ac0f549eb8c8227aa3d4c4c10f51213e280884e90d70c9c43544498bda11220b2c43302c90e1e2cf83869023167c40840c3834e030a4a5c5a312952d6e2a88db8969f065463f404d8ce219bc026804f031d2cce3159110813f0c5404f42fd8cbe447212ec2fd04b91b3631386cc8803132c2004b2f8d12195a596c04717bd067e0cf9306946f197c51b400d833200320b2c19902c9122e2458cd0939f11349b546018c561802417c663105d143628689ce93af18f46bc49b7865e26da4e3c45d20e914364e3850d098a275a50ac02114292ca61d8859a964b440c9c9493f8cc6197c5688c4d127e024c5734b2389f6468c0809378963719d433c8286954f2a9c32083af185214ca58cc1ab06a12c2e13c8cf896071a3429d4afb8d1a209257aca070982280a553d21d070d24a655c8aa714124b8c4944af3843a2042578c2a1039216c45414aed8cbe2b543d0919f1e322642575c48322bd2b7e32f87a109822f1255dcb9909822f02554cabb09822aa256dcac109822aba56bc057006d22ae19088aa95ab197c56548118c822042569c117229917462e88cb295a3198c32f89b6959f0cac5fd4a5b94b643ba563c05500ae063a53fc49114fd1e1e08e878688ff13ec346847e956716f444147fb98164b1c3fd4ab18cbe2f42439c3690a6a21cc29d4a9597e613c425b81ab07250d1e1a382ee94ff19149164a759102225252ec61d0c1e30fc17a45498aa2152252dc71507b129469548afe85ef0b2c17b4a4789de1a1a17bcc2d05ed081601a80210409288e194937a82bb12340ae4a1f827a050402792aa8ba3121c27885d0943b261c4f9809316f90956165834104aa2302255c6310c4219bc2554a1b8c6219942438620942f0d1c0694a15814e4aea509c28710660a2a4f5c61b095e164a3fdc5110ff5266e17d82ec8f0f05843c3498f9aaa20b24c5c65f179926161d793b69307123c2da48ab910e22aa4bfc4f90a7525ee1958979815214040c5497596ba424451d40b78d1a02da4b7c96f16c925c6346836e92df135c8408a9685db3dac1768cda904f1404413496d8c4e44d24b4c10d195d1ebe3d7877b222925264a489690812101c7514969a0461034752405b80b638dc203840d1b912526753902f0816409249ac6ab26f1244e6768c9e901f0cac4074737855e309a058c0ed0161006600c8736922300644894495803212523fac0190fe9243600c891091e7006448648e58032252246dc0191a95234600c8e0488b7006422d42ed80320bb2365c0190d95155600c85548b6b00642da40bf803202fa45ec019178522de00c8c88915700649d1489f80324992443c01915e905be00c816e910300644f544678032119a43dc019271921de00c939090eb0064903487380322b1a069c01901a521a600c907a806f006401b448980321222105c20b0f79217e34d90f310af45040868cf0909f30740fd484983ca1272420d34b10d920de26b93928f530e443d485ef0be21edc2ae482b8982318a413c32b015222340c683dd26d1206624d90ca901f16fc054828c8f77052c0498e768e37416482684cd1ebd1bae4e893771475135e32f8b6286b316ac2b542eb969e135c5ad41bf842e33fa066c2eb261d030e18a914a80db03d449a405b8e36371a00cc05b1d9a0062034c373072d019e8158fc30aea40f2032c61f1c8d006695980190199009e1128bf4804b16fc1fe401980b6006417d89688033212443d8025101e0064439887b108222dc0fa91968033016c27d83290d1a471c0618019004e18bc34385bd0b760ae441580af10ee092c15691a300d21eec43a859f00d90096424806500ce21ec02d832702e21a348e380250032210445b812b0c6213dc84886870b7a21ca033c1bf12d10196061806700ca0ae444389c910920d64375805b05f621ea375c05b0dd6206465882fb1081206602d82fb10e51bae4139091106d0d6606182b9110e213c00c81710156212402d868d0a420edc8e380270c5e215c34388ab10d20d64124881910be016c1a980651b821bac06f8d45037a000c45e485f80b60bec4154857804a006427b812b116d213e34180c30572212402d868d06de22040dfc2fb00b506e631b89ac816b06fc05a81b8909322dc08688f31e921fa4390914110bd0cce19291b6861716f4600405b80b619144b4805b05fe23cc199830b11c9) (ReplayFast.packedGroup 6 0x13ec1948163277a1b4c65e8c728a5f13d40b1930903b9085687e80788427085c5cc41b9898628ea03cc0790372084c5578ad5042a2844174c1170369085656a8625125a2424491821511f21a6c7be81ed262908561f4862f064e16f4681892507ce0b14297892a842706e403c86470c4a084c5528aab1532117c32f8c9d15524e4c2e183871465084e10981b9042a281c8cf8e50842b045c97181b50cbe2af2109c1b907d2191c4968923124e130422f864f11c2480c3f783270b7a0a943528837042a0fc449541b980f2189431b864b0fd606e43d0869a8373078431b864b0fd21c8478c83e903721a343f582c10c5e18949bb812912060c9c2de8a471f6a25ca0dcc63700f22b9c0f086370c961fa43908f1912c6078431b864b0fd21c8478c82c10fce1cac17487f10f461fbc35287eb07d20d4c312934312fa20740dc41e18c6e467c7be41b989821c6203cc3e9133a47240dc89a712a64ccc2d98ab507d226ac109856f0bf618742a8855303c201e446849ab974e2f7a2d9ca071402282c53785b31409269e31b93330c961fa439089ab134e18dc32587e90e424d7c4f28f7c935718dc9998a551ef9269e0ee861b1a9d267619385bd03ba186c2a885531866270c48649538b3e0732470c6250c9e1fa44708d61170e26ba470c1eb14dd06e60dc85bd0c8e4aba41bc28f050e328c98791af11c106e68e4883712a60a9431281b9098a135c4ce8a8b1985267626284d7210106e68e48475106e254c05882a5037226744d58a9b124e2a440f6845d01263a224cec6370c961fa4390935f133906e65178a07146a06e241bd1c9106e34fa4ccc64b0fd21c849bb85f91ef9254e8e48953106e26644cec99d098a135c84089a6933b26ac31b91c1210204343308cb313c126668e48475055a07b46608f85133213148408a8a933333044cc908115212666660845d148120de23a8d61133220dc2308da7272526664d589cb13a64d7422e8da692a711d43128d3f145e28d44a982ad133213144ce4a3588ba4e6c51a4d6183da318a6a5c5bd051d351651d845d148934fe8cf93929a43489c7be4d17a1022aba520d081153528be52084c5145d3436312873f0cbe2e0a5accb5908ba2dda5c4cb890986135a684cdb724dd34161288b94938f2c844ef8b6d138e2d422b6c5ab0ad9340e3468a4689c72fbc271812c892b22dc24a4cff810e020c0608ec69387021c5ca47178562270a12fc25f0e2e473a3d7c7af1b79156686485589617015458545b38a8a16ca554d39315523df22d9c5c507ce117c2d9420b87ce082a4e1c2ad1385082e423820b139933b6434853a984f0ab461340fb8a0203ea5bdc16f218110a673f842885d72dec17545eb87ce17aa2c6c58d0a752aa631a86371551078667681e1268233fc2c84ceda1c233b42c84cff849633b267cc3a7097533b618c81a721c13346308860f07093336332915489331bfc94092fb0f1a1262197cafd166a0cbc5604c97804200d4044849522652e7692c8b9c972b4f741434b7b992e2dec5ca4cbba1022b12653c3a709792dee1c5838f16f5325e1c6838f16d5078e83681e2991b1a2432c4a478cca291a644c5c5179531fe9ce864a850b50fc1424c55809e42ba5ffcbff09712e9627b8872974319bc332866d174200525b3cb670d792a2e5d28a8a989b19042aa859a985b06542e94c0b844e3f724c1d0f7130600da5ddd3f927f63bb25a4cb4917760f241e28e3e977738c41e5905297571294340856e96af15240ee4b49a0ae41a41e38e4283c72d2422f8b568033078c00c859a974b117c548496592ca462c6f882291f0d25967d989651ee509667b68e8f04b23e925d0c42b22652e4601e803b00012de606f81bc86cf34841b34b6f9c4240dc1e0902c96d3487c90e853295b71c1c11844538c8a114a553c66509ea2fea53ac8b714e9253e6868555117924a631a8aba8d4750fc40743e987d22b2c1f4865f129e2c74351892915b6167c5534b3188da327a58ed393155e130c54b4aed8a22302c2468c2c95b7197c4fed39d1ef924a61f4894f0cbe2e949c98a11155e126c0da4901a03206d2351c6a3120224a41f4865f0c8e2e84519936f1552276e31a8f7c92531a8c32f83e912022e8449483e90c4a1bfc352864714663df431a8aa9070e170c2f1939505622a1a480c3e921fa197c4808969036a281c0d889089203197c48089fc92532a642608a9a8d470fa432f86a3129e4e4c49488eb15e9253e1f4865f1422240624281b5021a12a2351c3e90cbe43f456d939287d304a45378c4b03da04a453782c10c6e0fa41b0810d0d46253c481811712011a8e0948a6f07d218dc4ed864b0fd21f9c390872b0d4618dc1608361021a459c4f4d3632101276e4e0898f8c6e3b224a7c94f02520fa453786370c961fa439087e70e561a8c9af89c0929f04a41f48a6f0c6e192c3f582c106c204343f487210052253c9af89e90362240a4a7c6251662253c9718b1d1f6a32cc59349019cca276a366c64b0fd21fac3d886cc90af021c041912c8bf715bc30d84a887d30fa409486370c961fa43908a6f228204346578aed210117962fd84a087d304a431b864b0fd21c841f4885714dd0fa61f4908126c61794881482d8716135a1f4c901105a191c84083e92549240687e863715ce130431b81290c8e29bc181898e905b))) (q (ReplayFast.packedGroup 6 0x2012324d2930fd116ce0f290d2864306d40f281e085ef085c53241b585ee00442d986490642399408681b48c93004417b8a688b67004417b8987172e16cc53444b5896a498a259cc1903690bde17b909114890bde0d782f7096625a40da44b38c4a24745168649071a28ec3658f7d0be218d4535933309662964281909514dd1b2e3308a59090e334c71a42f7a1220bdc32446a18996429a324c6250d9a17bc2f6913480f301e450f87e716061a144b845d198420f522d9c117036b06d42f685f906c1167e0198a7e8a77252c4a843df8cca438c00a845123e219ac33781ab0a7619c43338a8d06ba21cc30c860d06a20bd400d930d07be0f3491185870b5504be912812e861f121454a409f861e027a2afc59f14b5143691489568803101420044d983261362245c18f02023e3a224c63715e90fc626192e085d30ab455f41af85d243f40d7909107e200444c58bbf1ca22e5a174c3f1035e004417490910643262c5df939321023df42628ac50c6a0c845ae42e9a122262c174898687e306bc84881af00220fc44c5908113362b121f8c0111316261c480898b05d30ba45cb4321930a2f2a17bc391149d06be0088a69148a06bc53187a9149e0bdc50c919f05e2348217bc6250cc644449c98f7d0fd213149138471130a28ea0d7c1af14de467c3468a45002229a443183270d4e3df41c89227149e0bec5d28214857344ac1b541af835e07dc0f0c4490c4a4334224855f0bde3df20d7c1af002229a44f981ed03c20c845348b97133620ac5df41e1802227cc0d78a6903da078417b82b9177e318c262898516b90ae600881af03c228744f98a6903da0ae417d8e8685ef00444f98a69179618d44cc42b9a3f24d220f0c98714d22e5c97084c300f22d720dcc2ad192106be0d781f70372112494987e901ed06e60fb8449210226ca0d7c011030b29a40accac5131e27ca07bc64b1962489a058c391071a2d4203ac4d303e207d44a3405988e601d407b402f86562a9a008c0590a9e077402c80110a9e12145d5401180b2254c0ac8059002200bc05881852206189439f869b1efa1f5c87985f3138e130c37541858a9e199c165832500524f7c89184fb0ade19d40d7853509f61a8423c84af0a724e2c99e85d082b3004405887190ff615b2058c05912a6004401781e101621fec9d540b18c4a2e247be85f315261cfc3eb89c7271206e202cc18501620cac2de82f7005e00440ac80b10022061417b81dd0c364c9c1658059228622da058c18521fa02c40c2802905722c9217bc18521fa191c058802f030a16cc17b4309814643a217bc02922064e4c323850d14520c24494873681630bdc88180b1030a004427d87fb07e2140c29984bb0a6a42fc33a828087e318947be85f10c6a4cbc67d83e485ef00bc0c2801100460c9427d86250ff64d8c35082f7142e4e2c086848a82b333fc68481dd0c1e187430d8059116e04740ac83f080b3028c09180588163191c05845d182461b2a2b6d363272512d60298d04830b06143128caf266604349b1848b836a1cfc3f48470867312144864185830a0ce415c43f1869a0be219cc0110ff60ce219ecb1f14590ce69b18f7d0c6a263453582e9173107869c985ed0bf2197c8cf87a103c22b4c4c842b992520ae2184cb9d0986478a15ccadf1ef9061619e818483c319243f4933b1a1a20b43d04185a676197c8cf87a125c22642058c5490ad900be01789530161049610d82f88163004405885bd05f618bc32282550add02c600880b1005e0bec194862f0c8a078412a80750ade0ae437240b1805e02c41c383af243e12ea058c0b1002204941a09103030a1fa4657810d036a11c212ac61b0c2a12d20c2d103273104960178011024a0fc43418675247d049600882fb05de444c10f40b1802200bc03cc2fb030900be0088255002202c4184833900f213fc01781250916109a19cc01106430bec09281212426050a184c6470b660044058802f0612191c19093b706de4b1c2e84321805e0bec33382cb25ca0c844ac912286130bec39540b196ae191c00880b105e2189440e8b4d1462143457082fb05861524184832d067215ba40ec0110d1a0bec10a8685143e14ea090c4ff144502c632385b301621c6409080b1180631ca12ac2fb0fcd02c6058854f03ba09523f8c8a510950956008825501611f9e09e8c5502810bc617d89548163191c2d980b084970d0417d82f08163048412580b10c8e16ac49f93928497004432388c10496154c2b6471980522c92090c1210a9e077438c472b943e4d2238cc0110242095612a8b24897b260c01b861f076212f22fdc45d16fd0dbe242864507250d667c1801486430c841a08a390672183c1ac41218c8e004409085ab0bf619d4341836e8bf729742b545b38b7a4aba297c4fb164624d210ac2fb12e1078617d814082430bec00840798b7a199c090401180f243f40088ad51efa2c744a9939c824330049f184ff03ba04849644011842a27a400880790c6e189432587eb0a5e440c34d4011802216cc87d90808023078431b8ec90022191c0f085b327fe2b449ae401180f2078431b864b0fd21c841f49141021a00448d145b383c218dc764807900520fa463984590cce18bc23f85b319b6295c7b581e10c6e192c3f3872b13ce26b415280b7065a4dcc4328c6913aa0f9c4fc45b38052) (q (ReplayFast.packedGroup 6 0x108436a921d0d721a5434c85d30d921b0c36789431ae2002c072805f257a0cea0d3c5bd0cde493c0fe80a504a620540d388ed03b2064430a8617227e1b541c280150d861a5434c839b201e06ac90e840301ca366c1078af10cb90766337842106f6445a0d3c66f014a10142de8c17085648741ee86d50d9e16bc36d86b90aee1a54031843f008e0a743f640a58c5e0cac05480a519e225e408081a7191e426c01785611f1e359c0688ba104a220aa0d3c0a5034e07643358cf1065625e40808085015218bc0f4881516c2223473f8317255a344a0f4ccf1065625e4080808503d24eb40eec8b703b907a60f4832b12f2076433580a50c5e058c271943e83b3183c0ee81d919e20cac4bc8101010a02a440a8b61111a08d495686aa846b33c419589790202021440a8b5b0ca202940ad892b0d1d076605281a786d220d2052c0a512ae33c41958979020220540ec8c9f0daa223422180a90a0216f431782350602168c66c868b034e0d9a11ac0a9014a255c678832b12f2040440a8b6103fe07f40ec888d0aca18bc11a8b31196e0dec25d4235911a0cac4bc8cf10202327c22185ab034e20d413b8235251a0c5c4c142778cce4ab441f41a78566227c13b8235034e1a3461d808c814b255c19585bd19e225e408080a5116e15ba0ecc1d912af02244464785848e07ea372c62b0cc61fe433491d70dc91ba631486e88dcb1ca437245e58f0a17924aac0df111d1e2606f8788929f18bc2b7866d0c41252e7ee9015045238ea085c61b0c3a042a4a3c1751d551b1e3638d5703ea2682363cd5713e1023633286671296253c4a38021127e255404686c692ab008449f894f0cba1b3c1508061128e199c01a869912aa1b0c128843b0d2a35cc07281c90b6244846168253150525561ee86c78db61ae41dd86c6929f00d410e4947804224fc01a821d0cca199c4a3894ba42e482429c88d90029251e30a860d0d9e2ca48f1493f8cce328c03b80c701e644ac5d0493d8c8e2f0c00849358c4a24a2496c63b26fd24ae0b78c9e925319a49898f7c924f16749854925855a085c609935e92470ab40f683a9a21a0ea458b490d85622432092c61f0c220492486c2ad137d242651d870f15c920560ff81fd006d1cb640a872c92071034480c3b90d761d548d3837306f20e642b98c44885b19d421648f9932e28940f689be91c327640f68a48919b199c6ae821b171916ce33393df0b651e5625787e48abb150483f87950f4a1572449c34b002914b6315852c90f327349e3914090e71444277893c896312c425790c890cb015464d93af0506428a431c40d21560de23f0c42f080e1f82425c1f322de10f49f78fd686932f5c1a444a984f60ada12fc2ab04bd122624484a8908318fc64648378cee40223e4c7c90b3520b67de843d1f891ede03087b690572fbc41a481d85562afa402c84b02791136226851e8f6f072414c8a8283b32d6c0ec87b68feb0cac2df80a90a02400a3dbd149006e07fc9d447a98b7a154c0fe856e8e9f186c92884888e6f4edc1d388d080f30bb403c472b8086004238ccc9d0bc217d42f689bc8d9b168c41846a3a12628fa2b0c5010b76400a29bc98714d2045c5cb4499856e16b47c44079a39201e21b4cbef193d0d06313849884bb0b2c1a0825c868b0ca41a2836887f313bc289853707f1029619480a4893312642fa85f70f6e15822cbcb8507222e7a058c0b10b2d0bce33b82f28c9b36ac5ca45b38596253a034d3d100d1021e04380830515119e0a08449928a04f219bc3af1e7a12ec2468af723ea27aa053c0a7066d0eb6546853486c7187c3fa435b8e421cd4372415f80ea0fa20a3c15f21c103de0af811d031101d609490fd00e9023e2d685a7075a0f5203ac5b300ea16fc09480a90a024de40a386150c0e023c62e835b1069023e0a3860f0c0e185430d81290b6601d467880a90a024de40808085011e191c2ad83510d46056c07b93ab08ce327a1a8c6eb11b5051e09485b300ea02a428093790b7e156c0a381a718ba203c1a886eb02c64aea0a3c1290b66140403a80a90b7e4de40428253011e1014194835302e2191c2ad8363028e0e9422490490b4e3aac810819701b22d9c04d4449a41202fc965812c86c702a4280937919e216fc19486cd05660d8c84c83f5097212dc0d48451019503de67880a904a60d4c0b880f70b5a33cc1db86c7089219342df850117d21b3641a81e903a63122326ce1f0fa63aa2224cc150fa6311a07bd03b026e410c75d8e43032e30a203ac08f0892191c32680750fd203dc9ff40758ab61ec403a8dbc8c9b15040fb8c2a88931b3453743f58c1a496a052c1230149023e0948f6b0b66140404780a90b7e4de466d81a9089205bc1fa44498a0202a49bc81a90b7e3dac2708b7a811f16cc094855b011e31cc236897509862d02047c1290892193c3f487211126023c4dd864d0e1d11262d9855b244e29bc5278879089116ce38c85b3035d1c660d781e5244e42342a08a6e8dd700d492e46e5a47a308c46644b383522102224cafb12e904a609483e887e3189c34d432198320af2094c1290dca197c690832109fa12ca094d0910dca197c22486eb0dca04a449885410c6e156c63a908c82530c8409483f08dd71b9491389b68dcb424453744499efa11249c946cd996227e21f8caaf07e22bec54b46cb8e9e) (ReplayFast.packedGroup 6 0x3f140cc81bb1f82149c219800d0c3a184c30f80d519c6077c124850d06223d0c7dc807d06aa456a04dc09f1f8a06640dd8fc10a4e10cc0f480d5013611943bc86fb036e041c76b80c3018a05c40ba80b8820f06ec7e0809f1f8a149c21981e901aa05e40ec8fba8187132c06181071e8604c40ba8e8e8263027c00684cb020e47647a180c302e205cc76b810327e9041e061817103763f0404f8fc50866003406281070e5e059c7dc8317034a3e940988e8f01d603b46fc8fa91bca149c1aa86fb16f104c600680c302e21cbc7dc8107018a059c18b8fa5013e3f140d281bb1f8210cc06a81311f5203c46fc805d031a4ca2098c00d018605c43978fb9013e3f140d281bb1f82035429381a302610766206926b13c5068e04f8fc5033206ec7e0852708661bd43ce850a818706ec7e0809f1f8a10cc06a8527033214243a286fd036d028607f8f14813f00340dd8fc11f76027c6fc93cf0d5a1acc35a81f30df61d847e18f1501420a247dc8f430342041c294917f0fc205c46568fbe813f3eec0f481bb1f82035407880eb1f523a3c7e18f150a52065411e8ed7009e027c35d86bd23361e2c37d8289098e1d947a1849702e248d204fc00d0c2606ec7e08ce313c6301c0b8817504a6095c7a18fa5013e4752050c195001a07a40dd8fc101aa37f43e1828905be000c7a18d1906a614a49a6400d9f76003474780ed1f52083c050400d9f76030c6fc8fc3007607a421286b50ec21abc8e181bb1f8214a400680c5081a278c3f08cab04bd030e7e1800d03d206ec7e080d5018a03ac74785291f761034061817102f205d476b8f4303b216440abcfbf099610bc3658d9e818703ac74781bb1f823eec2068fc30a5207a406a89e30d7a1b0437d876108ca02ec48f40b98b223d0a050c0eb1bf23ef40f480d5008201bc35681bb1f8245bc122400d83763f047e285271f8a02e47de80a1001a3a3a04dc1bb051a3f02006c07b00c606ec7e0843303d2035404d800d05f1026e0ab81bb1f8210cc0d18df901e23ea414a82911f723e940618775238606ec7e080d5051a37a47b681d321ca094412983150662026a061c1e903763f0406a80c719c6119420284091f8e030c7df41a383763f0421981e901aa06343bb82e4831b07a43588db482af3f2411a8fa901e2018c0ab81bb1f8210cc0f480d50b9a218c7dd41579bf201ec0dd8fc103d200343568db4814302e47de8fc503763f040768fa9014209dc7df837701da3ea40758df900c606ec7e08fc503d2170c7dd80410fc2101c3bb877502ae08ac3aa92d505220e643d78dd2814303b47d481bb1f8210cc0f480d5018e338c05084650bbe10147e38fc9018732043cb91f70afe325a050c06303763f0421981e90eee1dcc8d380a1241a0032050c0ed1f5203ac6fc81bb1f82031c14b8fc901420ff41b8922f0f8102860768fa905223e9407580a0817302e418340a1814243944e440b981721aec358820f1f5203c40c68df881733f140d180c31f7e0dec06080b91bf203c47d4829705223f247d28797080a438c6f48cab09e63db476b93a703a62b5a05cc0c31f7e02e40dd8fc1086607a406a818d0d5a1ad43ce8761212d0cc60ba8f42831b07a46da40c383763f0421981e906621ddc3ba86b10eaa4b548e180c31f5203b4078818d1d1d030e0dd8fc1052a0a5c1488fb91f4a0ccc7478fbb1b3e278c26584cd02e2030c7a1433381d637e40f481bb1f823eec020840706ea374c1cc822b0f5d0cc60f481bb1f82035423284071f75068e0d183079d1e03b47d4820f83763f042ef8fc91f8e160478241a383763f047e2843303d2035403d8f1500be068c10742f98ee60b96232828d881a3eea107c76306621dcc2658465080a1024107428b878a3eea13bc5df1f91097e76b81d91f7d07a60f48fc6841f429c7df41e983d2031c4618fc9041e3eea11ec179175e3f6211ac1bb0bbe3f02107c1bb1f820f1c6fc80f10bbe3ea20f4c1bb1f823ef41dc8fba83b305c40ba8f43020240420ddc0f30281069e2928fc4832332dc7a1418d9b6a37e2097cc6f18da1a1a07ac3250596058c19990e1065a08cc12f4015831a08cc635400b84060adc7c440098c2a16f42b486670012002c0fe82508017186430a860d0c2e253a004c615256a19c405285bd0012342c14640098ce219bc2de924f001600241458c170856110c07a80d28013028405288ed001619c430c860d0b7a094c00a800906d604bc6168ca30e2a0be49b785a303760fa45cd412f8ce2029447685bd00160284129801500120dac332866f0842438c1ee812f032246940dd81a70d3106ee30c860d0cce328c17c936f0b460fa42ea8c511ad9069e2bb8695099e1b1417286db0cba0c1c2188da283234b2c38a86ce825f23b422b86650cde10848719225115e06440978715037506462e186991a6234e469583f31a4a1c54031837307724e94670929923050026332866f0842438c4769225115e064411e80091ae2069c6988d39169e34ac670857501ce24ba0d3c12f0479064633288d8825f1994337842121c6185430686170b86166c09781bb194612942d18825173a177c5cd88cb098236a200ac8ed227e1b5400a85770d2a1a64361921d0326039436780090b6210ec3db865c801716f433780a5244a22bc332840501a206440d38033257635940a788ed0356))))) (q (q (q (ReplayFast.packedGroup 6 0x2f499140eb895e1ecc1d586770a3a492c27287b30cee12bc28e862f0c7a0ebc33587d105fe4be405c84b1074e0eac33c867512a21a2c98583db2496132c31783b7050218740758201092a094c07c8787027648d422d930918ae10142378cc910ea03b408088c91bbe136471841019cea3a6c75782e11d0903b674a88c91bb213646fd40eb80ae04ea061d0df257611ea05ec0c90352042c01b40b98f6619d42b840a180ba44ea04dc05d0792037c8c680bc80d3132c0a7406386f6112c86c8063195a11f40b4406386f6112c86c8109283612da006c13d1e2a02e47de806319c6339c0618033020604140808f43013600340348fc10142257c0b340a1888a0f343f24069801a37e406181011e863eec4af93ce801b030c07580b91f7a00340348063020202847478c850b12438c27c810681d701a4061809b020602e47de83cf244629344b7409b820a040c01980b91f7a3eec7e18ce319ce0edc1e2809a8187018c034818d1bf2013c8e540bd8082109205cc06923923c5405c800d00c6030c74793510b7e0e6c7dd806919c6339c25d85110a32005c05e90a31e8605cc7e040c38736018c03485211e2a12ec28885190b2239347a140b99e2a02e47df8437001a018c2c48e8f1f76102c02383731f860eec034852114f206b43ad875f09961d0c86a875307320a242648f43025204042c8834702d902e600680630b123a3c1cd80690a423c5405c882d1c9a4f147a140b980c63f0c7dd83bb00d2148453c875f21aa1d4c14484c91e8606d408091ee81433c540808f43033603e403485211996479204dcfc11f8e11143f240639f8601a405c8e8f01423eec0318fc102fa3d0c0c9852102e2039c0db86f90dfa1d848d383c501d6026c06190a708ca101c7df40eb80c63f0405c8e8f02fa3d0c0c980690a4205c407381b70dee45d4265937d1e29030e21792c71f7d02867dd80631f8202e4747817d1e86064c034852102e2039c0db86fd0ec210147e1835f078a119421a92cb1f91018e7dd80b91d1e05f47a1819300d205c429080631bf2010406f81b70df21ac403783c91f85018e05c8e8f02fa3d0c0c0817100d200340318445079e3c5423c80ff0a42338c673841b083e3efc8518fc5099a10e40cf406381723a3c0c0806919c6339c7de8063083e428c25d40639f760dcc7e1806301723a3c0be8f43032601f40c0805302e201a40068ce319ce02bc061880704f235fc8518f6d1f4a3f1402581c51e961d6c0508692818714840068ce319ce3ea407281b70df2469c7a58fc510ca111c23c83d3274102e67dd80d91f863c54023817101861d7c35e80b913c6025c7de8fc1080a102c7df90a7099603ac7a1819b03b503ae2228171001a39c47e286d101da11e2061c17100d2148437d876481730dcc1dd83a1073a4bc42b9843f1f7e47dc7e4406981720edc0ab8fbb01d601a40b880c3080a106c747804702ca37e41e78fbd1e2a05e404b86bb0d6e466c425828903223f120bcc157018603ac20d80d91d1d05966da80d717b9030e0ab80c301d501a60758157001a01a420d858880d3055c05c80691bf20f4c7e341318dea0a9c0de40699d1e01a40808f4301720edc6da86ad03e604c2034c15701d6110c05c806923de0edc7478db50d5e470c0068f6d08f610144648de904a609647d492c310e903ae7df8fbb02ae02e41db80eb079a0f4c7de8df900820ef497840eb9f8603ac027805727d903ae78a8fbf1f76055c05c83b701d60f3c7de92f10eb61d7c8e190d505123d0c0b2817102fa3a3c02380d91c19059605c83b702ae0f3c7de92f10ebe43541448f431f7606549fb91e505be000c0b2840508163084747416581720edc978875f0ea61d6c3a18fbb06ea06b41cc84cb0252164426481a9034d03ae78a8fbf01720edc0348df902ca059c35681f3051203aa0b3cdf91b6a2ab49f688ed1d1d05967dd804101720edc0b88b2d1d1e05f47a1895f0849004e8b781f3073a004c8f241579f763f0c7e080b9076e055c7e28f150866148c0b280e70eb21d143bc86fd08ca05e43b241579e2a3f047e1852901ce02e41db81a302ce06947a18101035232b40ab8168834b3f0405c818d1bf205cc7de83d11f8d068e0ca8fc11f8605c448f86f72386278c747817d04fa3d0a0c6c06b028105e60b8816682e70fac1224167801a101420685891d1d02e603480b91f8628c4086806901723f0c67290cb04720afc5268a328173059c3238fc31f7600348598fc1078a02e46fc93cf0d661d4c29484c882cf191c0068167128a37e20b3cfc51f863eec02083c90a4a354421240eba46a3d0a034c0691bf203ac7e08fc30516125c7dd852926aa4f3a034c069017300344a24069890a31ec0758fc701723ef454e83b71f82125c00685891d1e01a47dd413185123c52034c245008e103403440b9953a0edc7e08497001a0f446fc8fbb266643f402093cf214e16243578fbf12921d0c05c41078846093c90840eb953a11d40758fbf076e3eec1ba849717e61074747804708160e5c3a8875722de1ad49788db51f7a03b61e78df881d72a74061c00d088611ea05cc375072d027e88f8350813709147de400d81363a3c0758df901da3ea404f8fc503763f0406a80b91f4a003413789c88173066429384331bca1bec15881bc801b026c74780eb1bf201740768fa9013e) (q (ReplayFast.packedGroup 6 0xa5c8e484bb088e367214bc48518662a7487e93db195e4ccc14a8bf30cee09bc1ea81370e0612ec25c861319a20b4458c82f307d225245c24295a14e295c25d4291860618f405c809e851b08cc5e78bd5173628da145c03710f64f02137c28b051209bc242828d05220a5433784a4852b4edc1d88645090a18c4864911f06710a4684593b708a218c45f983b50cde3fba146d08b276e114487e828b051209bc32284850c622a7479e83a70ab219ac30a86650cde0f7c6b284ab23e216348b9428b953a43f41378645002e12143188caf094a049c340866f18862e540de8dab11a1006610d801884fb09f425a428984de446c44a854904de446c44a8553090a19146578cd326660e4c064873682930524892807684fb007c326426f84de09de5f98677102d09be137861d04ee16f42b49251276e005c2d583b11102030442b82fb08cd09be8e482cd195e09bc39b4277a1fa0b3c16682cb0c32191400b84850c622a7465784a5013e1a0425a426f8192451c1b74261824e32ba12fc551111509661138f9684af19a4865872905860b740f689b8836719141d781b284ab01441ea40198c820ebc00f80190a723132127c903180d09260e88832848b38f47ef8229202d09060a684b6815b123437140ab815602b400b836c847b159c2d4423b891a24ec57142358c721dac300857b09024462118d38f06c9013632e804d127d08be2688a3e841f263408b8b9883ef46cc70e41ef87224f4a0f4c5872211077e08b81f505ba105c2f2872683b743cc3f5886683b307b441741cd89ae23aa015c4fb159d007600e802a81ef0c9407b41b78c1e06da081c10323dd070e32084bc8033155c00c41bd891e2ffa0ddc137221d06e68e4830e836f181c12a41b38abe254a0d6c30105d906a62ce81cc811b19940469186834f12b433b87b2834b0f743da40098cd600220d1c62b0d3607b493a41298efe1e4c094419f8c56217a0a8c2ad03da05449bb419b923217d44754193a6ae004205cc5a30171064666184590ef9063627c8c1c82f7085c2f087190fb217a42bc4179805a006c422820082e7221c50b83e882cf045c3744165928e3d5a0abc34322ad053e0fb940713e5050e28d8c86827718bc559407985f601e209ac217001904a62418826802b140419580a9002a203a085cca51591042671182291ff5041e70d8e2282030cb409240ed8c561eb2057c2af0476197c31293d90ff219a48438f7d1986171c2e491d70ef61c742f785f30b72098418680451c4d014e2e282b10fa9012e0fa8ce90f721ca416b85f9111101060fa82b1200a2b6a01ec04b0082078401e404b83ee010608085ad076e169c486803d04060adc02580ed00a6378c0208f0f076e041c212404180823dfa029c8f903de04ec08480d501ce036406f81b31c263714269805308da02ba084c3b70ae6042408581291ba23864707858327ee37dc36e86df03861a7c94c9205043104a621282270d5a07cc094858327ee3ca2094d3f71e25042e2c085871c32089c7db4109876e15cc0848dd1032a22141d78e0e82130edc2b98425044e1ab40f9810b0212161c6fe8f12821710fc9fb8c2f1e3d042621286ad03e637f479040ed84060b7c31b83030c963dec0a18e0b0fde1fcc47c810d00ba00fc06f84250d4a1d3415e86b106ae267c4288197184e47ec83a404b820216b41db85a70ae6243410182b707a60f44025830305be03b2025cf7b1fe23fd47f9804b11e20de41b98e9d0eb6227490940ed820216b41e980ed121a080c15b813702123c3c7608f1f1216126c2698e6511c1042615b81010b5a0f44486813707a6169c2b98203021604d436f92990252053c08488f8829f3dfc7c283791f01042608085a7121a042401e41299a5234dc1bc8d2e82173b847718ee510e20de2080c0ed121a00f410182b71f123fe46a188f906060404793810b026e0422085c2031e4e3e240f78e1701be0b7c085810700dd042e1018f89098a130c26991c911c104268d0813b00d615cc334909d19864f64385843501ce309411741078d5a07cc6fe410184063e2408089ef03da2992080cd4313b503b6486803d056e34f49c940a1856e3e1a048c4f909f606d201ec2030e2e1b1c24c91a1007a028438b82b7198203b429083b719822224515885510b20242076c8eb1341028638b82030d8e0adc24c803d0a420edc8d089f111aa234c59c8091998219a48438d5f0d46330c385871d053610d422c823104ca36340cb89550122028201ec2b704061c5c3638499076e33048d086690dfe03b4080870b0e3a1ca435289f114ce2ef4118826505ba06e40d8803c82030adc10187170d8e33048d086690dfe433c44480ed0e161c7435289a114c208c4132907503622f9a076ca2b11d62ce201ec03d02c903ae00b8d4a805700ac018891081873f9482d8ebd20ca085c2058aa0817b084c55740b981721ecc33a8e030ad102e605c87b30cea42fc2b440b9875e0e9c1d587d10f6619e433b866b0cea18f44a8868b261618bc28184af0172079425882ff25f203ac28f91f1019206a45eb80bd021a04dc02b88db10ee229408e853d07b61164061808b161a43eca02832f27ca1cb40d880ed0e260b74392871f0e4e1e3c3d1852b0202120c120860114e5040654289cd164d03b60bd86ef0dda43cc3c882dd1ad6288205ec13b00a2) (ReplayFast.packedGroup 6 0x3545db85a11061035652c80d513ce03c46588bac81e303c44bb816502aa2e2c4b4816518962adc0388b5305ba1ca43f9864b0c6a06cc5d840f181e2059606a81ed13cd03c607883e50c961fa439087eb0c4a0b5c2fc869a81e32ea40e784c10ad903560388b53118e018c5d6862f01aa2e2c07880a512ee1ea408b92e3057a2ea455b80a71a02438c4884155822e4b8c16e83ef1d0103c60318bad002207949b1893481ab01c40438b5280e301c406a8bb70c9e1fa43d880f1175a29640fa8dbd176903c606a8bb700e2193c3f4872101e205540f292f314b1055607880d5176e01c432787e90e42004452c935f039503c606a8bb700e229640aa801101e225dc9708043171503c606a8bb702aa00440788bb100e2193c3f786a5014a279c8df8a3e82ab03545db80710c9e1fa43908a5903ca1c3c57c80f117622adc1788b2b056203545db80710c9e1fbc384822d041a2adc3f487210e1e2be41658635226d03c655b857301aa2edc038864f0fd21c840aa80f114b200443958b8b25c225dc05289e705e205920aacb2b14b20ac406a8bb700e2193c3f9874d0fde1c243f48721248a065c0aa81e503da00440e5c72b13ce2e2c05292e112ed0556116870f03960a7c19f8155043103c60f280d5176e01c432787e90e42296438782f115f1035606a82750d121ccc07842759d9a2cac06a82b100e2296413a901b0b3a03c213ac0d517521184766807117de369c83488eb0b3a2eb2138c5a90fa1035606a80f082cb2c5c57c4131864a229a06acbb101aa2ea44d48ecd156e04c459540d580e2118406a89e7055a179c3eb8ecd056e34f469d873e81ab11842908bb100e20edc7668b2b0562035480a8bd725ee147c5368ab7044643fa06acb2b0a420edc23a80a5036225da038c071176e130c26280d5171501c603880f180c62eb2038cecd165601c455b80f1171612fc5d486890e662ec4098c053176903c67668b2b21fa25dc0d880d5a3922ea2038c9a90c7e0bfc5d48659097e19dc5f98b8a80c7296447585f50bf21062009c37b0706166a007cca31d56112406280d501e603c481b8ff9001e01c4009827100f63cbc0ca805f207614a4755813102e205942c88063099640c4217840904ea1bdc94382a9238909d696a91c307da001c04c4131832a30343b28003112d004e224807101e2328c7558eeb04ea310435d919b1fb23cba007d02d089203cc81b843101e23fe406a903b0a520efc797800f032a004c09842759ff23aac138c25304b6202c9448f90813f027c437423f84e2476a0abcbb9042e2ae2089c3290686056c0ab8189031643d46c487dc81f713ec3469379096614ba040c0a923450056086801480ff290c48d8093134101f62838a3a80f701ec477808100fe491a03dc8ef01f601f4040807b02261f1c3e587eb0ee21e64325864f11ba17c431a88e7047e22d483f88c519162bb4467423f81f64dbc54e88a9098622fa089c65f01f61894040807f0b7217bc93440fb851a228408980fb1079044e08981ed10c1044e430862b055e01ec03f823f0bf20a5207dc11301f601f4040807b118a208c13a88bf18be1e6c379829084eb09d48e488ce84eb03ec13a882282270a344508297022606c4467411384fa226419188f501f60a3c089429781f6208a13ec0fb10460a5c659810d04f90a5e03e807b117e0a5c39c86f1052331e4430427583620a3445042518c4e19a2089c4ef0b6e4a7207dc8f50226094407d802884a303ec41e889900fa01fc5c0886081f703ec128807d010243f415340fb84a209d44468291089a03ea148c15b12f503ee1288275111a275c07d42758522094613a832b09ea09440b1818a84fb09f4430425184a20294040807f11ba491c477425184a2233a153c899118a22fc62f879b0e760a5e6f6886084eb02a413a829180fa020414888ce84eb0a5c27a88cf054e02a413a845f116909d6195862d00fa01fc7a68275199a3d4c32a8f66854f33248624297852e233c0b180a904a10a5e46780a900fa0204148c07b116a43f446288bf191631c462f4251916a23bc040807b19161db43bd91d700fa01fc2dc924d1131044e14b832b052222bc6b3866704a222bc040807f1a221f140898d14852f1a24040807b00fe0a5c4579229186a344489f811310d90a5e4308291064a20f403e807f1702226214ac07b00fe20e2148c5b7114d0a3e91288ae851b3b3447a427d994237b212fc55b03c2094c0a742418cce224a118c961162a06c45ba4135a39211d2061c3b10b55027e94d828e810f446c54e826f002e121431890fd18662fcc65793330d02047c14a809f010e030c19c87a917b604d41f48231172a09f431e8641051908c61488d4d1842050209ac6770d02005c09a8d4d05724b7a09ac017051e0ae42c440c38d02005c1d3825f0dd60a3c20e85d0813f0a5c1d783ab074e12146198a9d21fa4f6c999829517e61a041378017074a027c76685dd0462030c9b189fc818709bc5e9813506721ea45cd85a7018504d609a887c8463027c76682a7052e0ebc1d38caf04de005c09b835d07b608c42d387a90671027e2428c33153a43f49ed8bf30d0209bc00b83a5054e0a5c1d783a7195e4ccc14a811f223618c41f482cd0c7a02e404f824110ae0a2c13e42cd86062f4c4a4813515410a9e14b83ab23922a746ce4297953a))) (q (ReplayFast.packedGroup 6 0x44e089862f0c5a076c2d68db283b701c415d807107920f0c6b741138236044c317862d08ed044e60d8db3075e044c038411b817e1c146a08c1b023604be1158cd48237097405f867d0c5e19fc339867b04ea0f3460d8d41023604bc9dd81da8237097413a83cd023509d612e827507b10aa6509820284eb18b431785a70b9e097615a80711836044c6d941db845233f20aec43f185d044e1e48d8081eb0e441a040bf822602fc12e80f50c06182c17a835d2791044e05f80f50226161c0ed4113817e097417d8d58817f097431782a900ea29a45628c3f04ba42f413a80f5055201d43178ac51e921fac3f487210226227c5348631172e3c644c386070c5a06bc407930f209202fc227812c822718bc5348631172e3c644c3867d0ce6188c0ae811321f61a6a154c62f0c5a0aa46ac85ad0567173c07a42a98c5a18bc5e78a7103ea097413a82b301ea182c1ae82a9286a15345838a8f17a90aa6317862d0c12335479e85ac84eb097431682750a0a18bc101862d0d8e2f643118a6713e21eb456142758c5e061603a818484bf312c534425d81ea2fbc1ff86091e7a18b431780710b5a36b48bd8c1a817f181c30180bf0f9103d6317862d0b4e03d431685d5173636ea0e6c5c5179905566448bc881eb17546dd8be101ea2f443178c890c622e740af8019273e1fa207ac5c50c5e2f345f0825e812313ec048407184ea01c417f827502aa24b407a415596ba073451d40719476055454b82c101ea01c413a84d7101a4c5a07acb5f14762d8c07a8a9709ae33143c789cc81eb2d8c2a280f50ae601c413a84d7147618ac8f181eb05fa19a43eb82330e52178c15282b1161e0c9c12e828703ca242207ac0f513a20abc1a9857309ae17548f182a88263199c098802885531a8c15b8d4681eb0aa458740918cce0242038ca3b05522c3c34086830cda07345ae867517f627440f680f50d021a0c33681cd16ba19d45fd89d1055e16ec5a58b630c56135c1d48abf25e62b944ad90f300e23ed40cec16300c503d634086830cda07345ae867517f6274415785bb16962d8c31584d7152e07b415c82e90596256c16780f50bfe018c844910b0a5a06746af42cf85561a0c67b82d7065a1c9452f8318859b1e3466242b996c628ec572892313a10aa6766827485074e6c531427596ca2d8c31284d703d63df43f4863700322a5a12fc0af02bd05560e68b5c80570194346802f005602dc58581548437058c27a886b019508362fd8b5e83ff0adc7bd41e192fa3c6455e41cf8c4a1cfc0d9c65f053e29ba057c625015d049613c81ae820348540d740f18652122c9bc40afa4ce0062007c00f16dd029e00c8c7e81230c9494e408fa432210c0e7407da19617fc4514079a0aa23442a9856880cb13e4004813a80b300643f486250e7e198407840198032472400c826f00b20aa439581e5053e298a02cc059003209bc32784c500ca261415c406580b2006432585ed0c4a1cac0d981e5125228ea02cc01904de1214318864f0c9618d431988e913ea2f0412f84c517962d7c395911b195e432439b40198c9618d42f985ed0bde193c00c8abb173211c42618b5f04362f2c229864b0c6618bc02c81930022186c30a861d1a0239f493e40598c9617b40f289348033023c00b80790c9618cc05783fb00b20ecc00c85bd10ae01f4317854f00ca22f4472866b0cde0eb46b2407d8c12185c30d8491095e01943d481c28033193c00c807d0c9617b413a84c301210166325863300320fec03c80af011e191c93b84bb23a6380c28b851900b201942d6820c812323ac5ae406583fe4ad400840598c12005c10685ad0b7a215c4888815024a23341a64019875e006424791d2803302bc04780590122005c62183af0c9618cc25d806524ee14640538019006d029e0398309014e06d2048c0af0122023c00b86750b7e06d485b83af097614646764059859a02bc04781e503c2237c080827b05060ebc25d80590a2e146406941e1875e076e30491d2820307940f081e5059a0ebc057808f002e01e459d84bb23a6185c53490a303b609543a588f302024912166c08f057b16f44044275972e424452740af8c9e192c2f6864713ee06cc05784c102d72e5c073c8eb149d02be5df88eb14c5023e327864b0c6a191c047852100f2192c31a85f30bda189437f86a5015e05ac59f88e3173227d45e88d5f13fe41d49c485c9032e10d4073829482d701e414f81e50c8e00f42a78192815f189432585ed0dfe1a9403c82df134628b442e8a6f1abe27fc83a80af0b92065c21a80e7067e05ac13a421b903225b2047c9f715764ffc0d9825f141a0aa203cc2fb00f2193c32586350c66191c4fb8abb075e0cdc79e81b3097649dc246848f15ee22e48f8821b088e4344039808e85732d7412f89d085532efc12f89ec854f4cb453a429f926a17b42fc91cc852f18bc3f8407b80f6241a04dc07b01350a5603d888e852301ec43f428f80f60b9a146c07b0d3909f603d8fe284eb01ec920423780f61a5a10cc2ad23d9083632185d90b2507be315845f1939073e47581f5276901c616082af126e4ce403841cb8e9e12920b2cecd0b4d05562de800906b103560fa81ee80e308dc838406381aa2edc0388b5300c60552078ca5901e22ec40b2804b1759059606a8bb700e21b345a9415581722eb2078c07116a6) (q (ReplayFast.packedGroup 6 0x197c324404588a60162017ca69124627ca015c38b00e1001e12f8ac480071a3427d8329035a43f4001800702e600ac1758075035e0bec10a8345024a09ec151402b800e000c34681ad09f61484129832902e20d4c2d68d83016a097437b91c30056468c75a80d9012a011401d8f99037638c2015cd83194607f413f8e311f3208ac805400780061a3427d85bd0276029401782cf01f600ac04e80a3000e474423c90a4800f0bec0a4400389f62c0c3468329000616f409d83f50c2e185414084b88007000c66d84fb16062bec4cd846b08e643f40d68f6b0652001c0af8101035e1bac563840f006e075c0e880b7049a18345b481cd1b2216545e540b7865213ec5638f6b0d1a09740fe823f04f622ac05b887301e1001e2cb8bce80071a3457d8cdb09f62c0c1db852104a605c41a980b50df21bdc8d3917505da01ac09c87d30f1204ec0038003007e0edc1a9832302ca0f342b980bb1f2607f475840bba6a60e7c05d81531f2a07f4759415389aa4b4426584e10dd6054c79f42ed82e214841a980b50df2469c66d82ed09f62c0c57d83b70d1a0c441908323027605941e685731c524d4c4e78e2a8647094c71887d30f123ad401f81fd1f310c8609b807313123bcc79a8fd923fe02d2188c6b91b0601cc4c4430fa2ce018a186c62b0ff10b3632f8cba81e70b340798bce859b197c5cf8629014a264c53886690e520bc478c8acc81e729c432f82cd03ea03ca184c8b100c50c1e31583f684c7098c1ea8070802b1c3c91e81e500290c0e32f807c804f009c21442d5804e0b5200ec02700390c0601385b285fb009c3ca42f9804e12c217ac0270fe9070e01381c2837b009c0de4285804e0a12179c0270b090ba6013847e85cf009c42742e5804e236a168c02719310b3e01386e08577009ca0042b9804e4e0215ac02711ad0ace013909a8553009c97c42a5804e363a151c02720050a4601388a4850f009c6d24275804e320a12ec0271105093e0138eca8493009c6d54201804e0dfa0fec02711fd072e01390c8836b009c3434179804e18820b4c52d04722652079cdbd17a9030e013861b06c5003e007812901861b64028807507d20804193884501e604dc24440f38db220dc0e5400f8252030c38a805121fa079403a864700e200c401a855303a607540fe893f00ee031406380f302d2121c2788a1b21b206d42568137001d05a69b18169237a0a7c8f08f7c81872a748e483e902f2191c23a80711692030c131417988ea098409480750c8e01c42428caf023e2d24252866f0d0a05e40dac0271cf208042d581d50b6905e69998263214e2054041817924ae35f44a484c51159061603884c31a2d04a649e8074824313cc03140b1816201c203ac07507d102065998afe80eb0614124807500e202040908129036a079412784c518962ae2127c1b503ca01d48cc8ac48253048403a8081049204a427e8321158904a603a8e4482430204124807500e22b145df84c520ee1fa4390824f015204845cb8cf112f604a40868063247a058c57f424f80e22efc83b87e90efe1c842628637035e2df40f28691253e2bfc08690fd22ce2e5c3fb806282e7009c27d868d064e16fc0ae909b015225ec6818a151ace081c931408181d21a34124807500e22b1431b864b0fd21c840b98b7d02ba2944040417380ea2b1431b864b0fd21dfc27d8f6b0d1a0c9c22e89ad054a02dc196835b15fe093c031816310d60fe40b9424f8fee43f45cb40e98d1a0c9c1248075158a0b0431b8c4b06c20794086853701d206d2124c07514d107c609782b110a5076e192929083431174038418d871e01c20aec027031904be0fa889082370bec6294043808606d2089c08700e103a684191e6819b07c47e6402785660ad46498027026e24ca05fc3c500e1009e013812f0ae60334089862f0c5a02fc08d8bf517f2018460d85ad180a03a41d78c0881d3303c074843106f2469c164819517d5046e317862d045233d467e85ad0ae633ac9e786ad22de0de41d78cee817f02fc317812f022618b469a8bfd199e35042d68d270ae602fc1d78d2d086230ba013c113017e18bc01382032516094c08d8d3517fa30dc0ae8d268237009c317820304a64a2c0668113023608a467a8c3119d6057620683c71191046e08980272516074c61e80390c5e080c129812f0c5a303c5f28c050bbe301c2068c1b183e24042c08c08804f033408d802717e208a465c40278456009a08dc0bf17fa046c65f412f822618b431785a71b5a02fc6a085df0baa36ea066c0bf0c5e18b406685a71b6e306c6a0812f017e18bc33f867b03a20aa2066c0cd02260924317824f0342080c06685730226076c2c1825d02ba362a12ec5df0456335a127c0cd0226161c2c78dad0bbe36ea0d0c0cd02260684124cc1b0b06307c2ef8c0e8343033408981a11b1636542c185df1b31068608981a10b06076e89781da8343094c0668573022618bc0ae81a11b0a0de43ad91c3180e08ac627824919ad06862ef80cc82bb02fc6678daf02ba35d2066c573022602fc33f867b1a8234d45fe85870b06038c6968d490782093c12e82871a3a03346918c7d054606841488d2684bb02fc0898d410b0e34b469a824f197e18bc0a7424f817e18bc31683e30492080c6938039186e094c12741db87ae01c208dc22719b9044e08985cf0235) (ReplayFast.packedGroup 6 0x19411980f70ef61984186409d89f60c94369408b8112004c001807b0356010c003832501160d3c053854105960c0418f8215046603dc3e381fb0f4a14fa045d1c9011101ee04491c912f6022400184fb064a062c213809d021a01ec04592b901a211e4299408b8116004c021800705960c7c05382330a8203dc3e387cb0f021dc48c78413030903de8a8815280f7022403d80030046004c0f088690a65034604484fb064a1b4c03d81a50006008c529845b0c26329a03dc0890006008c27d832501a21b4c03d80f7051501ee192808909f61b4c4bd80430006008c3338013006a00cc8e4807b19f207842d283110e35069624780890006008c19284fb2162028c83e828a81a709ec031404381120c9427d818b0112000c01184fb0146027402182d3059e034a021c04300c60a8c14540898112054c0a18013000e189c15e82c3053e06ec13d90fd05da07ec0d242c38112050c053815307ce004c003866102a6189c3da90fd03f50af60ce81450112004c00380a721fa03ce0a9813b03f60cda044c2d10d1e43f407980a68027199c2de80a5014e019432f862b0026022415e830b0286054c09d830d07ce1ed43bd802b108e202410a42bd814e197c04480a502a6019431587410f320af40a293b9239204ea15ec089014e004c32f80650c5619a43a68155248a0cb47da90f309f63ddc21393310101032e19284688113004c01183250cce067414f808917f61a3c16782d3171e062a009c0030026067414f808910d60b0c16680ca8497120c09d4013a1fa004c05280030496029c2de8809042a19141a2424b8c8208540eb85d506a1004e3d4801311824b9405280a705fa054a009c0a500060af4125821503c611d40538153027600ac10e8012857b092c15e8214849715cc1a388c11b6e092a1a8c47503c615cc2d5906a868f029c052834582a6082c040434388be050a009c3e70802412c188844f00250bf611981450bd5022614f819d05fa010c03180890c360e042de88150add0bf60ce829f05f903760ed8155039e357a049c125012604a206dc0dd01b63b921a0c065022e03a212dcea71fea096c7c64241a58e090219dc00703ea019219bc4830ab901be1db806e86670edc1ce407188c601c2198c3c900e10ca62308070864f0eec0384323879601c2190c4bf00e10c56265851e8623132c899416d899605b2031c4e700c50bf6274806285db13ac03142eb89da018a16ac4db00c50b4e2898062859f145403142cd8a36018a161c51d00c50a9e28880628547124c031429f89ea018a144c4f100c50a06277806284f71234031420184020bf211dc3810475030e30b80c284eb19041fd4147864a051a0e1d0c50a3d01ee2aa81c280bf017c03d417388be05ca066c0cd25261c1a12fca27166e2b645478b3c84bb0e34038425794c62bf4269882e849b0b541da423f85aa3182089c2c30582044a0a3c2d3028d05860b08062800f001c5e740f3800e03ca03fc00700fd08c600382308437001c12b4215800e2f4a0fec0070d8d07ee003859683c7001c0f141e1800e0baa0edc0071035075e0038b9a839f001c62841cd800e216a0ddc0070a9506ce00388b2835f001c41041ad800e23da0c9c00715b906160038b6a82e7001c5214165800e24120b1c007141d057e00389dc82b3001c41d4155800e2d120a9c007170905260038b068287001c5e3413b800e2e7a094c00715d1049600389b88227001c53e4101800e2bba07dc007136103c6003894081d3001c4c940bb800e268205bc0071235005634d87f921e6475c00a40af800e07ec9b68bce814f001c5ea409f828a109a040c007159901d600389fa80cb001c53840598b763ae2022c31524a9010e40f8062805f07340aa401985622a22008cca30db2027a007c2b11349001e00c90fd001e006400382890032004400380430032451c332800f000e316489082a680230164007c00f273a001c00c8a9d00e9003e0038019001e2a7404080108033001c00c8045005e01942a780a680cb04a453781e5053d00be32f8007008a153c00c802f00ca029e0c9808195e6074440840658c8e27dc9c9404580324e740038065008a029403ac01103ca01d2022c02f014e1fa43908045003218940f58a6f26b60782032c065014d01d60d98f7c808b189405387e90f421cfa00cc04505e20062022d103015d0066323802f07d2001c34780750b7a011400c87e90c4a016439f84f304ea440a03ac3e9003201963f487210c4a01d2022c01901021fa2017c02f153a001c022802f0c4a01943f4872100eb1cfc2fc865f13f24ddc8cf40658032029c325864f26de17b40c24045805e001c032804507d100be01787fb00e9020600881e5039d01d6017887307d100be003801103ca4d8c02c89351a41001e03a80071316053c49a8a68800f02dc003802f01d20fa2017c075177e00bc04084c50225020603a898b272500be03a8e54800f02ec03a8bcd005e000c5df800700b203c2017c07514d22f3405d802f02b22ecc57f400780ea29a405d800700324f5c04087e8800f148427a807514d202ec56281591e921fa43908735000e02a400a8aff02c6076c07d8d92800f01d405d81af03ca001a07dc143043503c603a82cc81770fa405bc0190fd201d44c5939880eb057c03a8019025e1fa205ad11f19fd01d60af801914de)))) (q (q (ReplayFast.packedGroup 6 0x540328629014e197c334872901d22d540a44015807a00a2003c085002a055409d81530c52001c03a80a70376357c196804502920c94165808a808b024c003c03d0292019486e810d105e079419580af03b618a43fc8791035a063c0c480a3028a029c9dc8161151e07740034015996a011404b801500c9025e022809380ea029c4918064808b01140a44087832e1bfc0c3852d210e099408c829b01b2025c19f873d0d6d00563318014808b02740224085810a004c014408580ca021431580dd00e902160e7814900ca0cac05786e4810707640b2407f8cc61fe48eb869b0f021bfc3b78027064200ac3ff928109461ed420a92fb03320364281811907ba0f8428784810f3e0bac8e1814524420252031c2ed081e018a03cc065007a0bc43158081008601e4162800680f306ec4754043814e07ac3de89cd042900f60dd80a7007a001c31386ff0f1a150490c8064807b0194007801301d206ec09d881303ca0b140aa81d7060d00a6032803d005218ac0538043008a16ec34086750cbe003c09d81530a6a1fe428182a70f222baa01ec07500ca003c0dd81a3005b0d0409d401b85820202007c00f003607940168007093a029a00dc03d0036003c8e48a9d03c500f654e803d003604d201ec00f005a0cec016801b001e0342016c02d195d00ce7538f5302ee3ba2016cbf3001e006c2a486810ad215bc27e828909ee19bc24285ab0c822d1c13a84b705220b9435083b3029a032401e401ba392121479e800f042a32bc0868087153a006c5f98289006618ac01682dd228207b407d40338186058c2cc817a805b1984391400f995e47242428033168e121431e84b7001e05345f9400f890a18f425b8ecd005a003c01980b5076223441d9811f024e31ec00d828b0696359415c82490f4e03145eb80ab050900f618a8289038500ce01e802d0c7a16a4019400fa39218f400780338066195a007c03d090a18f403f802d029e003c04984b90406021422881370c0a080415f85a90b0e259404180790a520c8c0a88a62812700b410182ad1ef5021631e84b680ff3b3415b400f805a080c093803d0c7a3b3400d848500fe04dc03b84b90fa23dec64a875d0ed2003a03fc02d040601fc03c8083807a18f424284b7097211445f9873105122dc418a407f805a080c01e8ecd00fe25941918de30a52213203fc605090a18f400d824e80f3121401e802d0c7a37bc7c2822909723e8c7b885870b5100f6043802d0c7a080c76682b7153a1214093810d003600cc3d984a7096e12e41d38241079a0aa48e48bf303721a14144814d0cc21a8443b816904ae291453783e708be1f7a019c67717e500b6766802d0e6616742a786750cf2069c03c856b10ae39e2016cbf30a7618f41448661153a13dc23a866f090a31ec00d8caf021a12dc25c8549029a114411f8cc702f20c1415f8315018a162401690cb050500b633090cb14de29141f382c70b1620047b0401b84ee0984657802d0036152424281bb021a2eac0f2852d00c900b600d848519a632bc5f9866f0512422c9db811f08a20e9c18a80c914e9006e5f98677102e09bc01e801b0062007c2428bf30cde09bc27e84ff016619140e58249000e0a24460816d005a01fa00dc26f003600cc102833880672fcc27f82890d0a020c04282cb211600cc6f993648067006c0198338810b13fc9f4908a81072fcc27e826f09fe020c9158cae80ff13fc137807e81072fcc13784ff000e020c03fc0b700fe0592041c26f005b07f4016407f83f20a24330807e805b2fcc27e826f09fe0a2433084f70d0a00b405d807f92d214b2016d1a10cc200b403f82cb25ca43841198243046101fe330809302523a1c17d881d032500b60a58e77105e01fa00dcbf309fa0a2427f868504de0214016801b01064f7c104827702b2226c0d981cd0f7606ba068c5ad1f45032e07881170201030e0b98a62804f00ac01340af89f613fc09d829f0c52055428081530cc20d0c9244089895e098a03dc1a10bcd0116032804503da0222022c0130cce01ec022866101120c9403281550c564cac334808105960abc3a6871d015d010e00980290086027400985c0815f104483840438cce0ba4021409d8cea004c0574059a2420162045c31b063205140ce82330bd502260098074808b0674022407b85d200a2022c013064a011430d861d0c1e0a1a022c29f008a09ec1764045808a01ec33382e9064a0a7c009808900c61f340c580cb064a31dc87888748113011403d8013064a187c15190e121ce4d041fe87850ade001a03dc29f05a6034a022c0130051010e009803c804f0c8498d4013814e010c044800300f6056c1a7804300f60c4c0448003008a06740ad86670046191400984fb000616fc0548835004e2dec97b8068802702248e48013000e010c0ce814501e501ee04491c900f6245c1198013000e02240018043033a092c053815b028a008c313910b0a82189c65483dd02a605bc096407b80860674125801300860674003807b0c4e3ed203dc01300ca010c18b82bf033a0514003862721e6029c16b910b03ca203c0a94043811213ec0098007064a010c03d831d063608cc03282bf014e15044bd80f70f8e43cc951842680f725ec044807b013a000c0d58023064a022c30f831f14a6091c061408b811202740098007014e1504021808b028e) (q (ReplayFast.packedGroup 6 0x14003800304563e8c7b885a1043d001e018801f000a04e40358001025605c4131822b1f3e3dc47cb86d105763e82002c13900d6000402b807318924eec90a8fd10256098c7ee81710da20be47ef40018006001477f85a30b4201dc01780371dca000477b80070072373c375820704aa112c00b82291db236dc0128a128073000c003802f000a3bfc2d1886e800f000c0008ef7006e3b9401780051dfe004477d865318ce072c0e881d31db23b6c03080391b9e0f4426e8ef51dde3bf47a580e5033210f40034039805e074476c803704523b92000c0371dca00bc0288dcf000207441148ed88003000c0028eff0b4600bc0288dcf006e3b9407083dd00ee094c103803900aa3bbc00093f90f7e1aec358806e80a3000c01780051dfe168c02882070006001477f83d11dea10dc04591bb005e01dc12985a10382074c76d8d690baa3c02045c0051dfe0f4477a8eef26223bea01bc043011600bc03b8279000200145c880d700de010c00180051dfe168c01786eb0b4246547808da11db201dc1338edb039209e400092f704a61ab4357870d238635a43df89151ded00be76980971dca003c632802f03ea00dc527402f8086000c0028eff0b42465478085a3005d025e0018ed3000a3bfc2d08011044a3b64049c2ff044501de0218003000a3bfc2d182b71dca080c7698043056223e2002c00300223bfc77d8eef064e3bd41988dcf0eba3b640498ee50526328c00080db00c2194c04b8ec3032a00141be837b1dee2eec03b8f010b02175a03bcc6718b610ec35b8c391bd2094c15a8ed2800b000c0088eff1df63bbc1988dcf1d8601dc06380c501820c9c77a875d1db2024c77282931946000406d865318ce46d41da8f010b3a08947698203242a081c6a68017054a0be40c78005047602b422092c11d9d025e0498ee51dfe3bec77783311b9e0c9c77a875d1db201441128ed28127010c7778efb0662022e1ff8dce80e702e400140638f06000a027c07112cd011e00182ff002100de2f3939f0fad00d69858002802701c448740118006004401085a30b42004c7c68035207200dc0fa802e806f000c01a9039002200842d0859914d500d60018011004216842ea40218fa2000a009d037002612ec008903707a20502009c0030022488c31e85a30026354c65b902f00420be409f82068043080c12980130022354c8148255086e0ddc10383330382074c0e881cb0eb63fa400684df23760a64a07401380061f4400180110b4600847c6814f008600847c68013001a08940fb83ff1fe9004e001802100222fb400980170065004e00180211f1a00442d18bed0cea1a042df86590baa184431f9039044200bc01a81f500c6004c537403380863422010c0030022168c88f86eb242a080c010828b006e07040e981d11fd200cc02180030022168c88f92150dd6008401b81d1001a01840e98fe903aa0704101828b04a63d4c1e8902520520dcc0278047046e1c443f1901f149a0d2a023cf53009e0a6412980471d4e09e47fa8f2b01ca0b843b3827d203e40d421f8fcf2071013e07f8f2a8067010c12980111ea6387499f8ff517ae09e41a68ea7203e035c01d87e325d601ba010c01120663d4c039805500ae38748128ea700663ba406b80fc8023000c02180210c7624b432c86750cf2013c65180111272000c0218021125a013c31d86590cea19e40088f8d194632343739033056e134c12d8321001e09ca008c0110405013e0279032804340cc010804f9c3a0cc48124021809e022c0108003215a19d406383b51d7209c2027c0030116331c0079033244642b43e886750cee1ff42108ca31e0a252481c8b9d0642232c5b940218116003c8198077204a00840278f1d1dd240e424d8b9c811740a481983272049021e021821903fd02160218203029e08640504083801e01fe001807514c62e4c0418085276602942dd89ed1af62f0403f8043166a18ac4ff85c517890216021807501062e4c59a8a630c56021423a8b5916ee35dc00d408580fe010c59a80a513da0abc20281710c56357c0f6801481072e4c5318bbf031a4f5203aca631302003c038811700ea2efc040c18d0dd101d608b808103ca01d2040c81300ff197c5e24075800618ac0d48bc51782197c2e283030dd202fc64e407180ea2e5c03f8a4f155e000c02180b916420ac431e862b117606c45c98079124e19841098b9904724cac186845524920fdc11a85cb0b9a043c08a81e7066a01c42a3828c80ff000c05c82ff102e19d4496859f036e201203ac075172601e433080e680f30c2400140758086397a032c92512610116911800280873b34001403da70e11d2016c1bd05e648b2014ce0b06623fc200dc1a12491004e5088a6b04162912003d1a70591000e0078065007a004c00381250006032c03a40078c5606ec3348729000e0bc400d8029000600b416d81e500f100f61298013000618ac01e80cb03b6086a01ec2530051004e01e801303b2057a01ec01300062f8c0414013860a000c0168074800701140098149010a0434022801303b6001c001862b105e0cec052813b007a050c0a98081068607bc2e180a700860e1c03f4085808a004c03ac1db000e14b486581e506760afc08982c50f52046a022c02900ea07640a4403d800e0bec09e40158c5619a4394870f2656021a003c0070276) (ReplayFast.packedGroup 6 0x10b49fa8ede80af28445628041007500f62d48ca300ae003c02280eb00fe00f408283291a36330a02bc6d500220114003401f8baa356c556800d042e042402b801f005201bc1e68011008a14a402dca6300962efa00fc019017203cc02a86750cee177c00883cd003d015e0068109020e15d486d40438406053c043403d80ee041468f40339b6e088c6d080b916360152016c0930189008e33c80851b4200ca00fc445198e00f2009c07112d5001e1948082800b02fc5fb8c610a6100060088001000a04dc3628013017e034c0318533000e4d1414080bb160219841318c6101120254016805b057e432c527401380460004008813704c6007c00380690b0e010c007801314c62e4c02b8da700f9010e7168fd1008608a407e900680af004c5c980050022000409b801f000e01a404a8a63018606341988ab9182208e2009c011000a000409b801f000e02ec3628057013a003c05680b1066230442928e3d0112004c0348095172e0ae412e80cd1bde09cc0fa85bf1479004e0028011000204dc362801f000e02ec131809d01620cc42928e3d0112015c00780ad0362304404c805f012a2e5c15c825d019a37bc13981f5147a327c009405f8022001c05d80c30d8a318411f8b01060a0c9402f40b1813a00440008137003e001c05d86c504c614948288089004601a404a85870572010a04ec00f00ae007c003809d00d2008a04ecda7012a05aa02bc0050022000409b801f000e0c8471d8263209e008c0348587129603f402b4069802200040028137018619d40038223047a0274034805714c638ec6ff800f0642292c10b8a02813b004409b8675000e08f40214069800a004400081370cea001c04e823d0186003c111805700d202f46ff409d8b7616a2034c02b031a015c71d8dff1bde0c840f681570b7a274a02dc0bf04c61b144bf80d30a6613ec140814d08a22c0435090d9076a001c2be858704020a4408193f50086015c02d8dcb031a376c0ba895c80470044061800f0045017e0da880102fe376a011c0050022000409b8263003e008c08980e101761b14034811d0246017c6b1823f049a15bc07d81e503d2252c12291030a4a14b4531405f82e2004409b86c5060a0c940da817f00be02644008f650662376a04ccdd506623ce202fc05f1e6501a62a4829680bf0c140b88325100206d40bf8f5c804700440008005026e008c050805f209e40fc06c832101d1017e050805f20820cc4712405f81b2063406f40578662302c7cf40238002004400281370d8a007c07080bb04c616a42be82910b0e008c58093f523de010c02b842b08460ecc034812080af015c0588b9680af06340158b7c808738b412c8fd08047004400081370d8a0a4400f8123064a008c0da817f02320ec4145401f800a000400880c1002204dc71f90690662414a002c00f0002004409b8043003e0004002805f1bfe0c140398e13044a37bc02b8c490dd6485488f820323de0a2c0e081d31c5a05c40be8e070d7e372a02fc3db000a03ec04985db1c8203e400f8dff0022030c04e8dd51c4a0b8c0854043803e00040028011008637fc0618dd50142389406c82e3023638fc0508e2505c601cc06f8195012603e403b80dd04a60844716839507220e24099805f0dae03fc8e18ddb0132341c6e5411b8032384a021c001026e004200fc001002204dc002801e8033010c00c40918086097a001c091000504660988002822b010c89341138e66000a087c4a700050416021821882030644001400b8086002a07ec043095103ee02192f681f3010c5eb40f7925a000a079c841000503c6021833c81d3010c19740cf819e000a073c7ab00050396021834c81c3010c3e740df8086500a06ec0432809036e597800281b3010c9f240d780864652069c77d000503460218bee8047010c01140cb9af6000a064d0ad0005031e9058002818b1b9c00140c385fe000a060c655000502fe34480028177194c00140b98c7e000a05bc63b000502d602189208167010c4a640af80862a02056c043164102ae0218b10814f010c58940a3808623ea050c04306950276021834e812f010c51640958b3a000a049c5a10005022e02189a480ef010c15b406f8b46000a030c65b0005015632c800280a3010c4e240478086270201fc043150d00ee0218a888073010c59d403780862d0a018c043167d00be02189b4804b010c56c401f9c7e000c00885a10125001e3d98002800b001403583da800b000c00280010022007c17f8003008616842d180110caa194c09c802f1f623c5c15b80df032a00c415c800f004a00fc03786ad0d5e07cc8e180070006037c0088655027200dc9fa8181030609fc0da40378006094c00886531d22026404a817102ea2c047a28fd1081612dc6878fda8063010c7d882b704a6037c082803104f23a44007803b23de01bc0b88d328063010c7d882b704a6037c97b8bd702720174012803f00de1ab435786b10e1a470c01b8fa7006207141a48305241e177414e8fe0806f094c135826d04d23a440da809502e205d47a2936505a900c67e5861f04a63e9c48b81c526521f8c7a284df232217748318fde805f000c2d08222804b088c7b8401f800a007c00182270b42168c02380250bce1f5c3d88dbd14dd009617b8a08803f089c00284d10bcd0016114800f0009001e07c87c2800b))) (q (ReplayFast.packedGroup 6 0xc415880dd01424004068904080230064014802d0066004c00881710032003431582b1003600d40a789f3002a357a01ac10d19e22df2016c03300220064006862b0036068c4f9832b16fa009c01685bf015203e48b8403391d60062009c0110032003400981f108b20ca40318032801f003c1074033801e2e4a016c02d05e900be0168bfa804f00b41594025805a4db2011c00f1731004e0078b968023008c007804f002200644c3802b16f900460098987001e004c0278025064200445df4025801e004c0278019022e00f2009c02d001e0094006801912fe116400981f5031a20a2012c019001a07d4012800f17260ca40f8402380460122012c18d27a50036007802d001600e400680ad000200940c68093004e0b9c0484027801e002c01c80ad004a06340498001003202cc08b819a804b003c0168019007207d4005800d015a000407785630f721ca40138093004a0b9c93d80b2804f006401c800d03ea158c3dc8729004e003c0fa80ad17460b74086811719e2010a013c00f005a00e400c81f50ac61ee4394871d01de003420280ad00ee080c16e8117004e00bc17380a2804f003c05682ad04ca3e1c1908a76801b003c01c80ad001a008e0c693d500310036007800b015a000400c809301aa029a003c021001900060038035007200840168023006e02940398001159e0036006808c8003003c0398007004600dc0528001015e02b427d829f004e00fa000c00f014a01cc056857305be085c111804d019e00cc23a80011fba126c7e84037801e00ec003801901e221e401b403b800e008401d402b8056059a021c0210169001e0218021000e24c4003804300a62642003c02d0032008c010804500e615cc19580a50446011c10b804d019e2fec14f866100e6085c315801b001e11d4041800716da0c847ee4047803218ac1588021009501160108044808700b400c80230042011403981710c560ac402387d7036201ec0218acb0e8e2e0c03a815d1609011e007802d02e201c408b862b0e421dfc0f58f1905b248f491885ff0056127c54f832114f6057455e4045806a015c56240238046011c022802100ca0062023c00f0032011401181ed00e2045c16e87250e1200842b98047055641bc0f6810b045d011e00c80230042249401d40238042003c0228023003201440518117011621e40234051804226cc02989f8808b00840168077006a15cc00c862b020a011403980551366014410b874713764db411189d519be006a02ac019020a18ac492804b80862b2a022c9f3124a2b12016c02d001500d60258019801600645348097012a29ac0108a1100a629ba00cc00b006a024c53580190c4e29bc021c65f0b8a1f6a01ac00f006a063452740358d4e29ba00fc0930015006615880968023007c03c400b801e00840088a11149e025c31482b114de467c0298a6b016e036c5318019001600d40f587010fae06c45228913123900d60088a6f0032212453440198022025c53780211422014c0218a6a8023015400880350032008402d80772292087402281bf15610116022803480b70ac46a140558032197c01b4035803200a632f85f5011e2f3200cc00f003200a44758b96805300a49958010805300d400c8055005200443158021029e07d45df8039056206c44c3805b16fa1fe422a823900361e4406f810d021e0c3c33b8bcd013e4ee202dc19f0021015600c801100aa07d401c805780a62f3202ac2170582370c383822d0562462401c400b820a002a00cc0730031012600780128033152498c8018808b16f40654043822619d40654019806a01dc082901b00e6003c008807f001e0c8407689de802300440108ad48023008401d803511d62b1456080190c5600442a7810b07ed0046010803b0e02492455180110651002e0a7800a807b01f42fb85f9229d00ce19481a101550036063800c805b0304006402380e223f2010c0c30019007e3308483003e0084006818d0c52030c12883f10d521e04867896d094217bc2fe81c70a8601240888a11051e08940808cc309f23512010ca69003f045c3308239001a030c5628117010100763308078802301bc6dc400d803a007c01680f901f601dc008800f0192039c00b8675006600340108a6b17322f2c0fa819b09364f4a010c21700460082019cdbf27e5008e177914501c90086508804b1589004600e801f01f203ec08a8023002201b46aa802d01ae008407383cd00ce00a2011c01f003a00b406b903d1aaa01dc1298459207601bc00780c9008a19d4011800d054200a42e280670422016c1e8845f1612387c0f2826704f23fac754842d10062db44098a44805329ac4758bca803f1f9c00ec01d016e03dc062809300aa02fc041800f003e0ac401c80ad031a0c84813401f803a031404980b700aa02fc007808301ee3fdc68f832102d5007600e8031003e0ac47fb80331fe6331c0148ca30746108c106801080670c9c7f8401f80420074535803100de2f2c1588d1f11d5007600e80330446368405c80f300c217540828ffb1fee3dec0a7806f0106003c1908b9c803b003410b801d00c202e400c8ff8803b003410b801f00d600f403783d307a2004402b80b901e6015400e800f00b6117c0218097056214a47fb404380de010c0258038808701bc02183d300d60ac40208ff71fe22e5c5be849b19e6) (q (ReplayFast.packedGroup 3 0x1cc001c0110016025400080310002000c008800b012a001c0098005019e005400c8b7f00562632002c0090022002c04a8001000a27d2004c0210022002c04a800115910016008801900060ac4005809500024d7c5bf87250d4a01ea001c01105620084009800b012a00042dd84f9001201dc02c80050036000c06e80a1002d006e00480130022002c04a8019000227d4007801d0345005e8008fff064e3ff2004c01309f200440048017005d0056008800b012a00040114013804200440058095003218ac00080310046020c190832903622634009802516fe11d46d3801a8027004400580950002020c19480230642) (ReplayFast.packedGroup 2 0x1801f000200640048023000a003c01e4005800a0064004800b0046001c09c808503ea009c07a8b7e801700145e54009800a2f2c0038005003207d4011800d00ba0ac409781f10e0e1d243eb80e3045a49148f482a1032e14a421a809b03be0a52003c005001a000c002801f003200040208bca800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41165 : (runProg 6 (evenMask 217) (s41165,get4 s41165 0) p41165).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h16 h20 h28 h30 h46 h52 h54 h56 h63 h64 h75 h76 h80 h84 h87 h90 h98 h107 h108 h117 h120 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s41165 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3877,(R Z7701 u108 108),(R u1 Z4 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5316 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1922 u117 117),(R Z5992 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2948 57),(R Z6814 u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4366 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1119,Z5432,Z1119,Z1119⟩,⟨Z2083,(R (R Z6195 u28 28) u75 75),Z2083,Z2083⟩,⟨(R u126 Z3207 126),Z6923,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4930,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u76 Z1439 76),(R Z5577 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2394 126),(R Z6444 u52 52),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3501,Z7166,Z3501,Z3501⟩⟩,⟨⟨Z695,(R (R Z5041 u63 63) u127 127),Z695,Z695⟩,⟨(R u65 Z1703 65),(R Z5748 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2645,(R (R Z6622 u52 52) u98 98),Z2645,Z2645⟩,⟨Z3710,Z7515,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4116,(R (R Z7739 u28 28) u52 52),(R u65 Z23 65)⟩,⟨(R Z967 u84 84),(R Z5344 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1971 u98 98),Z6028,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u121 Z2964 121),(R (R Z6846 u28 28) u52 52),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z289,(R (R Z4467 u63 63) u127 127),Z289,Z289⟩,⟨(R u7 Z1148 7),Z5462,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2161 u46 46),Z6252,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3328,(R Z6990 u52 52),Z3328,Z3328⟩⟩,⟨⟨Z473,Z4953,Z473,Z473⟩,⟨(R u126 Z1530 126),(R (R Z5616 u63 63) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2454,(R Z6496 u28 28),Z2454,Z2454⟩,⟨Z3564,(R Z7241 u75 75),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z722 7),(R Z5206 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1789 u43 43),Z5817,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2700,Z6664,Z2700,Z2700⟩,⟨Z3754,Z7558,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4254 u90 90),(R Z7787 u108 108),(R u1 Z39 1)⟩,⟨Z1046,(R Z5366 u90 90),Z1046,Z1046⟩,⟨(R u7 Z1997 7),Z6076,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6877,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4636 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1239 57),(R (R Z5493 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2254,Z6359,Z2254,Z2254⟩,⟨Z3380,(R Z7042 u75 75),Z3380,Z3380⟩⟩,⟨⟨(R (R (R u76 (R Z597 u75 75) 76) u80 80) u108 108),Z4977,(R (R (R u76 (R Z597 u75 75) 76) u80 80) u108 108),(R (R (R u76 (R Z597 u75 75) 76) u80 80) u108 108)⟩,⟨Z1580,(R Z5648 u117 117),Z1580,Z1580⟩,⟨(R u57 Z2512 57),(R Z6526 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3610,(R Z7316 u108 108),Z3610,Z3610⟩⟩,⟨⟨Z811,(R Z5243 u117 117),Z811,Z811⟩,⟨Z1825,(R (R Z5846 u63 63) u127 127),Z1825,Z1825⟩,⟨(R (R Z2821 u117 117) u120 120),Z6717,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3789,(R Z7592 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4311 u63 63) u90 90) u127 127),Z7834,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5401 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u56 Z2047 56),Z6144,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6899 u52 52),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4702,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1353,Z5522,Z1353,Z1353⟩,⟨Z2336,Z6408,Z2336,Z2336⟩,⟨Z3441,(R Z7120 u98 98),Z3441,Z3441⟩⟩,⟨⟨Z632,Z5010,Z632,Z632⟩,⟨Z1643,(R Z5703 u117 117),Z1643,Z1643⟩,⟨(R Z2585 u54 54),Z6576,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3651,Z7383,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z856 65),Z5285,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1874,(R Z5947 u52 52),Z1874,Z1874⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z6794,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,⟨Z3835,Z7626,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3914,(R (R Z7708 u98 98) u108 108),(R u1 Z11 1)⟩,⟨(R Z915 u90 90),(R Z5321 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1928,Z6002,Z1928,Z1928⟩,⟨(R u121 Z2952 121),(R Z6825 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4392,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1125,(R (R Z5442 u63 63) u127 127),Z1125,Z1125⟩,⟨(R u121 Z2117 121),(R Z6208 u75 75),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3302 126),Z6954,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4937 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1469 u30 30),Z5588,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2423 u43 43),(R Z6456 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3512,(R Z7179 u75 75),Z3512,Z3512⟩⟩,⟨⟨(R Z701 u80 80),(R Z5047 u117 117),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1720,(R Z5764 u117 117),Z1720,Z1720⟩,⟨Z2652,Z6632,Z2652,Z2652⟩,⟨Z3725,(R Z7520 u52 52),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4192 u90 90),(R Z7749 u28 28),(R u65 Z27 65)⟩,⟨(R u20 Z976 20),(R (R Z5348 u90 90) u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1975 u98 98),(R Z6036 u75 75),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6856 u98 98),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z293,(R (R Z4511 u63 63) u127 127),Z293,Z293⟩,⟨(R u56 Z1191 56),Z5468,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z6264 u98 98),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3339,(R (R Z6997 u28 28) u108 108),Z3339,Z3339⟩⟩,⟨⟨Z484,Z4960,Z484,Z484⟩,⟨(R u126 Z1542 126),Z5630,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u16 Z2472 16),(R Z6503 u98 98),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3570,(R Z7247 u75 75),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z746 71),Z5212,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1794,(R (R Z5822 u63 63) u127 127),Z1794,Z1794⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6676 u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3760,(R Z7578 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4282 u90 90),(R Z7800 u98 98),(R u1 Z43 1)⟩,⟨(R Z1070 u87 87),(R Z5376 u90 90),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u71 Z2013 71),Z6092,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6887,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4660 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1254 57),(R (R Z5502 u63 63) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z6372 u98 98),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3386,Z7056,Z3386,Z3386⟩⟩,⟨⟨Z606,Z4984,Z606,Z606⟩,⟨(R Z1600 u87 87),Z5661,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R u57 Z2522 57),Z6530,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3615,Z7332,Z3615,Z3615⟩⟩,⟨⟨(R u1 Z823 1),Z5250,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1833,(R Z5853 u117 117),Z1833,Z1833⟩,⟨(R u56 Z2829 56),Z6725,(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3806,(R Z7596 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4322,(R (R Z7844 u52 52) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1104,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1104,Z1104⟩,⟨Z2058,(R Z6156 u108 108),Z2058,Z2058⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R Z6905 u75 75),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4708 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1365 u28 28),Z5540,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2345,Z6416,Z2345,Z2345⟩,⟨Z3447,(R Z7132 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z647,Z5019,Z647,Z647⟩,⟨(R Z1655 u80 80),(R Z5713 u117 117),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2607 u98 98),Z6592,(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3668,(R Z7394 u108 108),Z3668,Z3668⟩⟩,⟨⟨(R u20 Z868 20),(R Z5294 u117 117),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1885,Z5960,Z1885,Z1885⟩,⟨(R u57 Z2935 57),(R Z6798 u98 98),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3859,(R Z7647 u28 28),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4064,Z7715,(R u1 Z15 1)⟩,⟨(R u20 Z921 20),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6011,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2956 121),Z6833,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z264,(R Z4406 u117 117),Z264,Z264⟩,⟨(R u7 Z1132 7),Z5447,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6224 u75 75),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3318,Z6966,Z3318,Z3318⟩⟩,⟨⟨Z447,(R Z4944 u90 90),Z447,Z447⟩,⟨Z1484,Z5601,Z1484,Z1484⟩,⟨(R u107 Z2428 107),Z6472,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3521,(R (R Z7205 u28 28) u75 75),Z3521,Z3521⟩⟩,⟨⟨Z705,(R (R (R Z5053 u63 63) u117 117) u127 127),Z705,Z705⟩,⟨Z1729,(R Z5770 u117 117),Z1729,Z1729⟩,⟨Z2659,(R Z6640 u108 108),Z2659,Z2659⟩,⟨Z3733,(R (R Z7529 u28 28) u52 52),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4216,(R (R Z7757 u28 28) u52 52),(R u65 Z31 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z5353 u90 90),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u7 Z1984 7),Z6050,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6861 u52 52) u98 98),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z297,(R Z4540 u117 117),Z297,Z297⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5481,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u107 Z2232 107),(R Z6280 u108 108),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3353,(R Z7009 u98 98),Z3353,Z3353⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R (R Z4965 u63 63) u127 127),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1555,(R Z5634 u117 117),Z1555,Z1555⟩,⟨(R Z2501 u108 108),Z6508,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3579,(R (R Z7266 u75 75) u98 98),Z3579,Z3579⟩⟩,⟨⟨(R u16 Z774 16),Z5220,(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R u107 Z1805 107),(R (R Z5831 u63 63) u127 127),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2735,Z6688,Z2735,Z2735⟩,⟨Z3776,Z7583,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4291 u90 90),(R Z7809 u98 98),(R u65 Z64 65)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z5390 u90 90),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u71 Z2021 71),Z6100,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3102,(R Z6891 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u71 Z331 71),Z4674,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1279 121),Z5511,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2316 u46 46),Z6384,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3413,(R Z7064 u108 108),Z3413,Z3413⟩⟩,⟨⟨Z620,Z4989,Z620,Z620⟩,⟨(R (R Z1605 u87 87) u127 127),(R (R Z5671 u63 63) u127 127),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u121 Z2541 121),(R Z6548 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3632,(R Z7349 u108 108),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5257 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1854,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1854,Z1854⟩,⟨(R Z2851 u63 63),(R Z6753 u75 75),(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z3823,(R Z7607 u98 98),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4344,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1109,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1109,Z1109⟩,⟨Z2071,Z6168,Z2071,Z2071⟩,⟨(R u126 Z3199 126),(R Z6912 u75 75),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1389,(R (R Z5550 u63 63) u127 127),Z1389,Z1389⟩,⟨(R u126 Z2380 126),Z6424,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3456,(R (R Z7148 u98 98) u108 108),Z3456,Z3456⟩⟩,⟨⟨Z652,Z5031,Z652,Z652⟩,⟨Z1659,(R (R Z5731 u63 63) u127 127),Z1659,Z1659⟩,⟨(R Z2612 u98 98),(R Z6604 u98 98),(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3677,Z7496,Z3677,Z3677⟩⟩,⟨⟨(R u20 Z877 20),Z5301,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1895,Z5974,Z1895,Z1895⟩,⟨(R u57 Z2940 57),(R Z6802 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3863,(R (R Z7689 u28 28) u98 98),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4093,(R Z7727 u108 108),(R u65 Z19 65)⟩,⟨Z943,(R (R (R Z5339 u63 63) u90 90) u127 127),Z943,Z943⟩,⟨Z1953,Z6020,Z1953,Z1953⟩,⟨(R u121 Z2960 121),Z6838,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z270,(R (R Z4419 u63 63) u127 127),Z270,Z270⟩,⟨(R u7 Z1141 7),Z5454,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2145,Z6240,Z2145,Z2145⟩,⟨Z3322,(R Z6978 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z460,(R (R Z4948 u90 90) u117 117),Z460,Z460⟩,⟨Z1495,Z5610,Z1495,Z1495⟩,⟨(R u107 Z2434 107),Z6492,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3530,(R (R Z7223 u75 75) u108 108),Z3530,Z3530⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z5196 u90 90),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1735,(R (R Z5782 u63 63) u127 127),Z1735,Z1735⟩,⟨Z2664,Z6650,Z2664,Z2664⟩,⟨Z3739,(R (R Z7544 u52 52) u98 98),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z35,(R Z4239 u117 117),(R Z7762 u28 28),Z35⟩,⟨Z1030,(R Z5361 u90 90),Z1030,Z1030⟩,⟨(R u7 Z1992 7),Z6060,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),(R Z6870 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4582,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z5488,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),Z6350,(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,⟨Z3373,(R Z7027 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R (R u76 (R Z593 u75 75) 76) u80 80),Z4969,(R (R u76 (R Z593 u75 75) 76) u80 80),(R (R u76 (R Z593 u75 75) 76) u80 80)⟩,⟨Z1574,Z5641,Z1574,Z1574⟩,⟨(R (R Z2505 u80 80) u108 108),Z6516,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3595,(R (R Z7283 u75 75) u108 108),Z3595,Z3595⟩⟩,⟨⟨(R u16 (R Z781 u12 12) 16),Z5233,(R u16 (R Z781 u12 12) 16),(R u16 (R Z781 u12 12) 16)⟩,⟨Z1819,Z5838,Z1819,Z1819⟩,⟨(R Z2744 u54 54),Z6708,(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z3783,(R Z7588 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4307 u90 90),(R (R Z7815 u52 52) u98 98),(R Z87 u98 98)⟩,⟨Z1082,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1082,Z1082⟩,⟨Z2030,Z6124,Z2030,Z2030⟩,⟨(R Z3120 u108 108),Z6895,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R Z4689 u63 63) u127 127),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5516,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2325,Z6400,Z2325,Z2325⟩,⟨Z3425,Z7102,Z3425,Z3425⟩⟩,⟨⟨Z626,Z5000,Z626,Z626⟩,⟨Z1633,(R (R Z5692 u63 63) u127 127),Z1633,Z1633⟩,⟨(R Z2556 u117 117),(R (R Z6562 u28 28) u52 52),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3642,(R Z7362 u98 98),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z849 65),Z5271,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5899,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6766,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3828,Z7615,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z194,(R Z4356 u117 117),Z194,Z194⟩,⟨Z1114,Z5426,Z1114,Z1114⟩,⟨(R Z2079 u120 120),(R Z6184 u75 75),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3203 126),Z6919,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z387,Z4922,Z387,Z387⟩,⟨(R Z1393 u75 75),(R (R Z5565 u63 63) u127 127),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u126 Z2388 126),(R Z6436 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3471,(R Z7159 u108 108),Z3471,Z3471⟩⟩,⟨⟨(R u16 Z663 16),Z5036,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u1 Z1674 1),(R Z5739 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2635 u52 52),(R Z6612 u98 98),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3692,(R Z7510 u52 52),Z3692,Z3692⟩⟩,⟨⟨Z882,(R (R (R Z5309 u63 63) u117 117) u127 127),Z882,Z882⟩,⟨Z1902,Z5982,Z1902,Z1902⟩,⟨(R u57 Z2944 57),(R Z6808 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3873,(R (R Z7695 u28 28) u52 52),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R Z7703 u52 52),(R u1 Z5 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5317 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1923 u117 117),Z5996,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2949 121),(R Z6816 u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4368 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1121,Z5433,Z1121,Z1121⟩,⟨(R u57 Z2089 57),(R (R Z6196 u28 28) u75 75),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3208 126),(R Z6928 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4933 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5580 u63 63) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2401,Z6448,Z2401,Z2401⟩,⟨Z3503,(R (R Z7168 u52 52) u108 108),Z3503,Z3503⟩⟩,⟨⟨Z696,(R Z5043 u117 117),Z696,Z696⟩,⟨(R u65 Z1704 65),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2646,(R (R Z6624 u52 52) u98 98),Z2646,Z2646⟩,⟨Z3712,Z7516,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4119 u63 63) u127 127),(R (R Z7742 u28 28) u98 98),(R u65 Z24 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5345 u90 90),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R Z1972 u98 98),Z6030,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2965,(R Z6847 u28 28),Z2965,Z2965⟩⟩,⟨⟨Z290,Z4469,Z290,Z290⟩,⟨(R u7 Z1149 7),(R (R Z5463 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2162 u46 46),(R Z6255 u28 28),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3333,(R (R Z6993 u28 28) u98 98),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z477 76),Z4955,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u126 Z1535 126),Z5625,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2459,Z6498,Z2459,Z2459⟩,⟨Z3566,(R Z7243 u75 75),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1790 u43 43),Z5818,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2706,(R Z6668 u52 52),Z2706,Z2706⟩,⟨Z3756,(R Z7559 u52 52),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4256 u90 90),(R (R Z7792 u52 52) u108 108),(R u1 Z40 1)⟩,⟨Z1047,(R Z5371 u90 90),Z1047,Z1047⟩,⟨(R u71 Z2007 71),Z6080,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3059 121),(R (R Z6879 u52 52) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4646 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1242 57),Z5497,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2256,Z6360,Z2256,Z2256⟩,⟨Z3382,(R Z7048 u75 75),Z3382,Z3382⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u108 108),(R (R Z4978 u63 63) u127 127),(R (R (R u76 Z598 76) u80 80) u108 108),(R (R (R u76 Z598 76) u80 80) u108 108)⟩,⟨Z1582,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1582,Z1582⟩,⟨(R u57 Z2515 57),(R Z6527 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3611,(R Z7322 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z814 1),Z5245,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1827,(R Z5848 u117 117),Z1827,Z1827⟩,⟨Z2825,Z6719,Z2825,Z2825⟩,⟨Z3801,(R (R Z7593 u28 28) u108 108),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4312 u63 63) u90 90) u127 127),Z7836,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5402 u63 63) u90 90) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u56 Z2049 56),Z6148,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6900,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4705 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,Z5525,Z1358,Z1358⟩,⟨Z2339,(R Z6410 u28 28),Z2339,Z2339⟩,⟨Z3443,Z7121,Z3443,Z3443⟩⟩,⟨⟨Z635,(R (R Z5011 u63 63) u127 127),Z635,Z635⟩,⟨Z1650,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1650,Z1650⟩,⟨(R (R Z2586 u52 52) u54 54),Z6580,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3661,(R Z7384 u108 108),Z3661,Z3661⟩⟩,⟨⟨Z859,Z5287,Z859,Z859⟩,⟨Z1876,Z5950,Z1876,Z1876⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z6795,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,⟨Z3837,(R Z7627 u108 108),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4056,(R (R Z7710 u52 52) u98 98),(R u1 Z12 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5322 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1931,Z6004,Z1931,Z1931⟩,⟨(R u121 Z2953 121),(R Z6829 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z247,Z4393,Z247,Z247⟩,⟨Z1126,Z5443,Z1126,Z1126⟩,⟨(R u121 Z2119 121),(R Z6212 u75 75),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3303 126),(R Z6955 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4938 u90 90),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R Z1470 u30 30),Z5591,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2425 u63 63),Z6460,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3515,(R (R Z7184 u75 75) u108 108),Z3515,Z3515⟩⟩,⟨⟨(R Z702 u80 80),Z5049,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1723,(R (R Z5767 u63 63) u127 127),Z1723,Z1723⟩,⟨Z2655,Z6634,Z2655,Z2655⟩,⟨Z3727,(R Z7522 u28 28),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4194,(R (R Z7750 u28 28) u108 108),(R u65 Z28 65)⟩,⟨(R u20 Z982 20),(R Z5350 u90 90),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1976 u98 98),Z6040,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6857 u98 98),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z294,Z4524,Z294,Z294⟩,⟨(R u20 Z1193 20),(R Z5469 u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2187 u98 98),Z6268,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3341,(R (R Z6999 u28 28) u52 52),Z3341,Z3341⟩⟩,⟨⟨(R Z491 u90 90),Z4961,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u126 Z1546 126),(R (R Z5631 u63 63) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6504 u98 98),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3572,(R (R Z7252 u28 28) u75 75),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z751 71),Z5215,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 Z1796 107),(R Z5824 u117 117),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6680,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3762,Z7579,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4284 u90 90),(R Z7803 u98 98),(R u1 Z45 1)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5377 u90 90),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u71 Z2016 71),(R Z6094 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6888,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4669 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1274 121),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2295,Z6376,Z2295,Z2295⟩,⟨Z3388,(R Z7058 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z609,Z4985,Z609,Z609⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R Z5662 u63 63) u127 127),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R u57 Z2524 57),Z6532,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3616,(R Z7333 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u1 Z825 1),Z5251,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1836,(R (R Z5856 u63 63) u127 127),Z1836,Z1836⟩,⟨(R u56 Z2831 56),Z6726,(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3808,Z7600,Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z141,Z4328,(R Z7848 u52 52),Z141⟩,⟨Z1105,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1105,Z1105⟩,⟨Z2061,Z6160,Z2061,Z2061⟩,⟨(R u126 Z3195 126),(R Z6906 u75 75),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4714 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1372,(R (R Z5541 u63 63) u127 127),Z1372,Z1372⟩,⟨Z2346,(R Z6418 u98 98),Z2346,Z2346⟩,⟨Z3449,(R (R Z7135 u28 28) u52 52),Z3449,Z3449⟩⟩,⟨⟨Z649,(R (R Z5020 u63 63) u127 127),Z649,Z649⟩,⟨(R Z1656 u80 80),Z5715,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2608,(R Z6596 u52 52),Z2608,Z2608⟩,⟨Z3670,Z7489,Z3670,Z3670⟩⟩,⟨⟨Z869,Z5296,Z869,Z869⟩,⟨Z1888,(R Z5962 u75 75),Z1888,Z1888⟩,⟨(R u57 Z2936 57),Z6799,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3860,(R (R Z7648 u28 28) u108 108),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4068,Z7718,(R u1 Z16 1)⟩,⟨(R u20 Z922 20),(R Z5327 u90 90),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6012,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2957 121),Z6834,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z267,(R Z4408 u117 117),Z267,Z267⟩,⟨(R u7 Z1135 7),(R Z5450 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),(R (R Z6226 u52 52) u75 75),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,(R Z6967 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z450,(R Z4945 u90 90),Z450,Z450⟩,⟨Z1485,Z5603,Z1485,Z1485⟩,⟨Z2429,Z6476,Z2429,Z2429⟩,⟨Z3522,(R Z7216 u75 75),Z3522,Z3522⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R Z5056 u63 63) u127 127),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1730,(R (R Z5773 u63 63) u127 127),Z1730,Z1730⟩,⟨Z2660,Z6644,Z2660,Z2660⟩,⟨Z3735,(R Z7539 u98 98),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4224,(R (R Z7759 u28 28) u108 108),(R u65 Z32 65)⟩,⟨Z1023,(R Z5355 u90 90),Z1023,Z1023⟩,⟨(R u7 Z1986 7),Z6052,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,Z6864,Z3018,Z3018⟩⟩,⟨⟨Z298,Z4548,Z298,Z298⟩,⟨Z1222,Z5483,Z1222,Z1222⟩,⟨(R (R u107 Z2236 107) u108 108),Z6284,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3355,(R Z7010 u98 98),Z3355,Z3355⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4966,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1558,Z5636,Z1558,Z1558⟩,⟨(R (R Z2502 u80 80) u108 108),Z6512,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3589,(R (R Z7267 u75 75) u98 98),Z3589,Z3589⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z5221 u63 63) u127 127),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u107 Z1808 107),(R Z5833 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2740 u54 54),(R (R Z6694 u52 52) u108 108),(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨Z3778,(R Z7584 u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4300 u90 90) u117 117),(R (R Z7810 u52 52) u98 98),(R u65 Z66 65)⟩,⟨Z1076,(R Z5392 u90 90),Z1076,Z1076⟩,⟨(R u71 Z2022 71),(R Z6104 u75 75),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3106,Z6892,Z3106,Z3106⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4685,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u121 Z1280 121),Z5513,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2318 u46 46),Z6392,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3415,Z7090,Z3415,Z3415⟩⟩,⟨⟨Z621,(R (R Z4990 u63 63) u127 127),Z621,Z621⟩,⟨Z1606,(R (R Z5686 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u121 Z2542 121),(R Z6552 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,(R Z7357 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z843 65),Z5261,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1863,(R (R Z5868 u63 63) u127 127),Z1863,Z1863⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z6756 u75 75) u98 98),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3824,(R (R Z7608 u98 98) u108 108),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4346,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1110,Z5418,Z1110,Z1110⟩,⟨Z2074,(R Z6172 u75 75),Z2074,Z2074⟩,⟨(R u126 Z3200 126),(R (R Z6913 u75 75) u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4730 u63 63) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1390 u75 75),Z5559,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u126 Z2382 126),Z6428,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3458,(R (R Z7150 u52 52) u98 98),Z3458,Z3458⟩⟩,⟨⟨(R u16 Z653 16),(R Z5032 u117 117),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u1 Z1663 1),(R Z5734 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z6608 u98 98),Z2613,Z2613⟩,⟨Z3689,(R Z7497 u108 108),Z3689,Z3689⟩⟩,⟨⟨(R u20 Z878 20),(R (R Z5302 u63 63) u127 127),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1897,Z5976,Z1897,Z1897⟩,⟨(R u57 Z2941 57),(R Z6804 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3864,(R Z7690 u28 28),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4095,(R (R Z7728 u52 52) u108 108),(R u65 Z20 65)⟩,⟨Z958,(R Z5340 u90 90),Z958,Z958⟩,⟨Z1954,(R Z6022 u52 52),Z1954,Z1954⟩,⟨(R u121 Z2961 121),(R Z6841 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z271,(R (R Z4420 u63 63) u127 127),Z271,Z271⟩,⟨(R u7 Z1143 7),Z5457,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2151,Z6244,Z2151,Z2151⟩,⟨Z3323,(R Z6980 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R Z462 u12 12),(R Z4950 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1496,Z5611,Z1496,Z1496⟩,⟨(R u107 Z2438 107),(R Z6493 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3531,(R Z7227 u75 75),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z716 7),(R Z5198 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,(R Z5784 u117 117),Z1765,Z1765⟩,⟨Z2665,Z6652,Z2665,Z2665⟩,⟨Z3741,(R Z7548 u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4248,(R (R (R Z7764 u28 28) u52 52) u108 108),(R u1 Z36 1)⟩,⟨Z1032,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1032,Z1032⟩,⟨(R u7 Z1993 7),(R Z6064 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3046 121),(R Z6874 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4585 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1232 u87 87) u120 120),Z5489,(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),Z6352,(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,⟨Z3375,(R (R Z7032 u52 52) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R (R (R u76 (R Z594 u75 75) 76) u80 80) u108 108),Z4971,(R (R (R u76 (R Z594 u75 75) 76) u80 80) u108 108),(R (R (R u76 (R Z594 u75 75) 76) u80 80) u108 108)⟩,⟨(R Z1577 u63 63),(R (R Z5642 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z6517 u108 108),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3596,Z7308,Z3596,Z3596⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z5234 u63 63) u127 127),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1820,(R Z5839 u117 117),Z1820,Z1820⟩,⟨(R u126 Z2815 126),(R Z6710 u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3784,(R (R Z7589 u28 28) u98 98),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z88,(R Z4308 u90 90),(R (R Z7817 u52 52) u98 98),Z88⟩,⟨Z1088,(R Z5397 u90 90),Z1088,Z1088⟩,⟨Z2041,Z6128,Z2041,Z2041⟩,⟨(R Z3121 u108 108),Z6896,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4690 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1312 u28 28),(R Z5517 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2328,Z6404,Z2328,Z2328⟩,⟨Z3427,Z7113,Z3427,Z3427⟩⟩,⟨⟨Z628,(R (R Z5001 u63 63) u127 127),Z628,Z628⟩,⟨Z1634,Z5696,Z1634,Z1634⟩,⟨Z2560,(R (R Z6564 u28 28) u52 52),Z2560,Z2560⟩,⟨Z3644,(R Z7366 u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z851 65),(R Z5273 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1870 u98 98) u108 108),Z5902,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6774,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨Z3829,Z7618,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4362,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1115,(R Z5427 u117 117),Z1115,Z1115⟩,⟨(R Z2080 u120 120),(R Z6188 u75 75),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3204 126),Z6920,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4924,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u76 Z1426 76),Z5566,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2390 126),Z6440,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3472,(R Z7163 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5037,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),Z5741,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2637 u52 52),(R (R Z6614 u98 98) u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3696,(R Z7512 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z883,(R (R Z5312 u63 63) u127 127),Z883,Z883⟩,⟨Z1919,Z5984,Z1919,Z1919⟩,⟨(R u57 Z2945 57),(R Z6810 u98 98),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3874,(R Z7696 u28 28),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3879,(R Z7705 u98 98),(R u1 Z6 1)⟩,⟨(R Z913 u84 84),(R Z5319 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1924,(R Z5998 u98 98),Z1924,Z1924⟩,⟨(R u121 Z2950 121),Z6818,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4369,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1123,Z5435,Z1123,Z1123⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6200 u75 75),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3209 126),(R Z6930 u52 52),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4935,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1447,Z1447⟩,⟨Z2403,Z6452,Z2403,Z2403⟩,⟨Z3505,(R Z7176 u75 75),Z3505,Z3505⟩⟩,⟨⟨(R Z699 u80 80),Z5045,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1706 u98 98),(R (R Z5752 u63 63) u127 127),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2647,(R Z6626 u98 98),Z2647,Z2647⟩,⟨Z3713,Z7517,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4120 u63 63) u127 127),(R (R Z7743 u28 28) u98 98),(R u65 Z25 65)⟩,⟨(R u20 Z971 20),(R Z5346 u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1973 u98 98),Z6031,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6851,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z291,Z4474,Z291,Z291⟩,⟨Z1182,Z5466,Z1182,Z1182⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z6256 u28 28),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3335,(R Z6995 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z479 76),Z4958,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u126 Z1536 126),Z5626,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u16 Z2461 16),Z6500,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3568,(R (R Z7244 u75 75) u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z725 7),Z5209,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1791 u43 43),(R Z5819 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2713 u120 120),Z6672,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3757,(R Z7568 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4260 u90 90),(R Z7798 u98 98),(R u1 Z41 1)⟩,⟨Z1049,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1049,Z1049⟩,⟨(R u71 Z2010 71),Z6084,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6884 u75 75),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4647 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),(R (R Z5498 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2259,(R Z6364 u28 28),Z2259,Z2259⟩,⟨Z3384,(R (R Z7049 u75 75) u108 108),Z3384,Z3384⟩⟩,⟨⟨Z599,Z4979,Z599,Z599⟩,⟨Z1585,(R (R Z5652 u63 63) u127 127),Z1585,Z1585⟩,⟨(R u57 Z2518 57),(R Z6528 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3613,Z7327,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5246 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1829,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1829,Z1829⟩,⟨(R u56 Z2826 56),Z6720,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3803,(R Z7594 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4313,(R Z7842 u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5403 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2052,Z6151,Z2052,Z2052⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6901 u75 75),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z4706 u63 63) u127 127),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1360,(R (R Z5531 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2342,(R Z6411 u28 28),Z2342,Z2342⟩,⟨Z3445,Z7123,Z3445,Z3445⟩⟩,⟨⟨Z644,Z5014,Z644,Z644⟩,⟨(R Z1653 u80 80),(R (R Z5707 u63 63) u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2590,Z6584,Z2590,Z2590⟩,⟨Z3663,(R Z7388 u108 108),Z3663,Z3663⟩⟩,⟨⟨Z864,(R Z5288 u117 117),Z864,Z864⟩,⟨Z1877,Z5954,Z1877,Z1877⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z6796 u28 28),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,⟨Z3854,(R Z7632 u52 52),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4060 u90 90),Z7713,(R u1 Z13 1)⟩,⟨Z917,(R (R Z5323 u90 90) u117 117),Z917,Z917⟩,⟨Z1937,Z6008,Z1937,Z1937⟩,⟨(R u121 Z2954 121),(R Z6831 u98 98),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z259,Z4400,Z259,Z259⟩,⟨Z1127,Z5444,Z1127,Z1127⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6216 u75 75),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3306 126),(R Z6957 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z440,(R Z4939 u90 90),Z440,Z440⟩,⟨(R Z1472 u30 30),Z5596,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6464 u98 98),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3517,(R Z7203 u75 75),Z3517,Z3517⟩⟩,⟨⟨Z703,(R (R Z5050 u63 63) u127 127),Z703,Z703⟩,⟨Z1724,Z5768,Z1724,Z1724⟩,⟨Z2657,Z6636,Z2657,Z2657⟩,⟨Z3729,(R Z7526 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4196,(R (R Z7752 u28 28) u52 52),(R u65 Z29 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R Z5351 u63 63) u90 90) u127 127),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1977,Z6046,Z1977,Z1977⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6858 u98 98),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z295,Z4528,Z295,Z295⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5471,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R (R Z2188 u98 98) u108 108),Z6272,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3351,(R Z7005 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R Z514 u12 12),(R Z4962 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1553,Z5632,Z1553,Z1553⟩,⟨Z2482,Z6506,Z2482,Z2482⟩,⟨Z3574,(R (R (R Z7253 u28 28) u75 75) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),Z5216,(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1797,(R (R Z5827 u63 63) u127 127),Z1797,Z1797⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6682 u52 52),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3763,Z7581,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4288 u90 90),(R (R Z7806 u52 52) u98 98),(R u65 Z62 65)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5380 u90 90),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u71 Z2018 71),(R Z6095 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6889,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4670 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1276 121),(R (R Z5508 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,Z6380,Z2310,Z2310⟩,⟨Z3390,Z7059,Z3390,Z3390⟩⟩,⟨⟨Z615,Z4986,Z615,Z615⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5668 u117 117),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u57 Z2525 57),(R Z6536 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3619,Z7338,Z3619,Z3619⟩⟩,⟨⟨(R u1 Z827 1),(R Z5254 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1850,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1850,Z1850⟩,⟨(R u56 Z2832 56),(R Z6727 u108 108),(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3809,(R Z7603 u52 52),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4332,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1106,(R (R Z5413 u90 90) u117 117),Z1106,Z1106⟩,⟨Z2067,(R Z6162 u52 52),Z2067,Z2067⟩,⟨(R u126 Z3197 126),(R (R Z6909 u75 75) u98 98),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1376,Z5544,Z1376,Z1376⟩,⟨Z2347,(R Z6420 u98 98),Z2347,Z2347⟩,⟨Z3451,(R Z7146 u98 98),Z3451,Z3451⟩⟩,⟨⟨Z650,Z5029,Z650,Z650⟩,⟨(R Z1657 u80 80),(R (R Z5716 u63 63) u127 127),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2610 u98 98),Z6600,(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3671,(R Z7491 u28 28),Z3671,Z3671⟩⟩,⟨⟨(R u20 Z875 20),(R (R Z5297 u63 63) u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1893,(R Z5964 u75 75),Z1893,Z1893⟩,⟨(R u57 Z2938 57),Z6800,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3861,(R (R Z7650 u28 28) u52 52),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4084,(R Z7723 u108 108),(R u1 Z17 1)⟩,⟨(R u20 Z924 20),(R Z5333 u90 90),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6014 u108 108),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2958 121),(R Z6835 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z268,Z4416,Z268,Z268⟩,⟨(R u7 Z1137 7),Z5452,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),(R (R Z6228 u52 52) u75 75),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3320,(R Z6969 u52 52),Z3320,Z3320⟩⟩,⟨⟨Z457,(R Z4946 u90 90),Z457,Z457⟩,⟨Z1487,Z5606,Z1487,Z1487⟩,⟨Z2431,Z6484,Z2431,Z2431⟩,⟨Z3524,(R (R Z7217 u28 28) u75 75),Z3524,Z3524⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z5193 u90 90),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1732,Z5777,Z1732,Z1732⟩,⟨Z2661,(R Z6646 u52 52),Z2661,Z2661⟩,⟨Z3737,(R Z7540 u98 98),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4228,(R Z7760 u28 28),(R u65 Z33 65)⟩,⟨Z1025,(R Z5356 u90 90),Z1025,Z1025⟩,⟨(R u7 Z1987 7),Z6056,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),(R Z6865 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4551 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5484 u117 117),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),(R Z6288 u52 52),(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,⟨Z3359,(R (R Z7014 u52 52) u98 98),Z3359,Z3359⟩⟩,⟨⟨(R Z519 u43 43),Z4967,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1559,(R (R Z5637 u63 63) u127 127),Z1559,Z1559⟩,⟨(R (R Z2503 u80 80) u108 108),Z6514,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3591,(R (R (R Z7270 u52 52) u75 75) u98 98),Z3591,Z3591⟩⟩,⟨⟨(R u16 (R Z779 u12 12) 16),Z5222,(R u16 (R Z779 u12 12) 16),(R u16 (R Z779 u12 12) 16)⟩,⟨Z1814,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1814,Z1814⟩,⟨(R Z2741 u54 54),(R Z6700 u108 108),(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨Z3780,(R Z7586 u52 52),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4305 u90 90),(R (R Z7812 u98 98) u108 108),(R u65 Z67 65)⟩,⟨Z1077,(R (R Z5393 u90 90) u117 117),Z1077,Z1077⟩,⟨(R u71 Z2023 71),Z6108,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3115,(R Z6893 u98 98),Z3115,Z3115⟩⟩,⟨⟨Z334,Z4687,Z334,Z334⟩,⟨(R Z1282 u90 90),Z5514,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2319 u46 46),(R Z6394 u52 52),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3422,(R Z7091 u108 108),Z3422,Z3422⟩⟩,⟨⟨Z623,Z4994,Z623,Z623⟩,⟨(R u16 Z1614 16),(R Z5689 u117 117),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u121 Z2547 121),(R (R Z6555 u28 28) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3635,(R (R Z7358 u28 28) u108 108),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5267 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1866 u98 98) u108 108),(R (R (R Z5871 u63 63) u117 117) u127 127),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z6759 u75 75),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3826,Z7613,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4350,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1112,Z5420,Z1112,Z1112⟩,⟨(R Z2077 u120 120),(R Z6178 u75 75),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3201 126),(R (R Z6915 u52 52) u75 75),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4731 u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1391 u75 75),Z5561,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u126 Z2384 126),Z6430,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3469,Z7153,Z3469,Z3469⟩⟩,⟨⟨(R u16 Z654 16),Z5034,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u1 Z1666 1),Z5736,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,(R Z6610 u98 98),Z2632,Z2632⟩,⟨Z3690,(R Z7499 u52 52),Z3690,Z3690⟩⟩,⟨⟨(R u20 Z879 20),(R (R Z5306 u63 63) u127 127),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1898,Z5978,Z1898,Z1898⟩,⟨(R u57 Z2942 57),Z6806,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3866,(R Z7692 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4107 u117 117),(R Z7729 u108 108),(R u65 Z21 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5341 u90 90),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1965,(R Z6024 u52 52),Z1965,Z1965⟩,⟨(R u121 Z2962 121),(R Z6843 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z287,(R Z4453 u117 117),Z287,Z287⟩,⟨(R u7 Z1145 7),Z5459,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2157 u46 46),Z6245,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3324,(R Z6982 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1497,(R Z5613 u117 117),Z1497,Z1497⟩,⟨(R u107 Z2440 107),(R Z6494 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3534,(R (R Z7238 u28 28) u75 75),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z719 7),(R Z5201 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1787 u43 43),(R (R (R Z5785 u63 63) u117 117) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2694,Z6656,Z2694,Z2694⟩,⟨Z3750,Z7552,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4251 u63 63) u127 127),(R (R Z7765 u28 28) u108 108),(R u1 Z37 1)⟩,⟨Z1038,(R Z5363 u90 90),Z1038,Z1038⟩,⟨(R u7 Z1995 7),Z6068,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6875,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4586 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5490 u117 117),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u107 (R Z2241 u75 75) 107),Z6356,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3376,(R Z7036 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R (R (R u76 (R Z595 u75 75) 76) u80 80) u108 108),Z4972,(R (R (R u76 (R Z595 u75 75) 76) u80 80) u108 108),(R (R (R u76 (R Z595 u75 75) 76) u80 80) u108 108)⟩,⟨(R Z1578 u63 63),(R Z5643 u117 117),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2507,(R Z6519 u108 108),Z2507,Z2507⟩,⟨Z3606,Z7309,Z3606,Z3606⟩⟩,⟨⟨(R u16 (R Z783 u12 12) 16),Z5240,(R u16 (R Z783 u12 12) 16),(R u16 (R Z783 u12 12) 16)⟩,⟨Z1822,Z5841,Z1822,Z1822⟩,⟨(R u126 Z2816 126),(R Z6712 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3786,(R Z7590 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4309 u63 63) u90 90) u127 127),(R Z7823 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1097 u30 30),(R Z5398 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u56 Z2042 56),Z6136,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3124,(R Z6897 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4691 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5519,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2332,Z6406,Z2332,Z2332⟩,⟨Z3428,(R Z7114 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z629,Z5006,Z629,Z629⟩,⟨Z1637,(R (R Z5697 u63 63) u127 127),Z1637,Z1637⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6568 u28 28),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3645,(R Z7372 u98 98),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z853 65),Z5275,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,Z5910,Z1871,Z1871⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6775 u108 108),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z3830,(R Z7623 u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4364,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1116,Z5429,Z1116,Z1116⟩,⟨(R Z2081 u120 120),(R Z6190 u75 75),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3205 126),Z6921,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4927,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1427,(R (R Z5571 u63 63) u127 127),Z1427,Z1427⟩,⟨(R u126 Z2391 126),(R Z6442 u52 52),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3475,Z7164,Z3475,Z3475⟩⟩,⟨⟨Z683,(R Z5038 u117 117),Z683,Z683⟩,⟨(R u65 Z1700 65),(R (R Z5742 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2642,(R (R Z6616 u98 98) u108 108),Z2642,Z2642⟩,⟨Z3707,Z7513,Z3707,Z3707⟩⟩,⟨⟨Z897,(R Z5314 u90 90),Z897,Z897⟩,⟨(R Z1920 u117 117),Z5986,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2946 57),Z6811,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3875,(R Z7697 u98 98),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3881,(R Z7707 u98 98),(R u1 Z7 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5320 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1925,(R Z6000 u98 98),Z1925,Z1925⟩,⟨(R u121 Z2951 121),Z6824,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4380,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1124,Z5436,Z1124,Z1124⟩,⟨(R u121 Z2115 121),(R (R Z6204 u75 75) u98 98),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3210 126),(R Z6949 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4936 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,(R (R Z5586 u63 63) u127 127),Z1461,Z1461⟩,⟨Z2405,(R Z6455 u28 28),Z2405,Z2405⟩,⟨Z3509,(R (R Z7178 u28 28) u75 75),Z3509,Z3509⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z5046 u63 63) u127 127),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1717,Z5761,Z1717,Z1717⟩,⟨Z2649,(R Z6628 u98 98),Z2649,Z2649⟩,⟨Z3715,(R Z7518 u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4190 u90 90),(R (R (R Z7744 u28 28) u98 98) u108 108),(R u65 Z26 65)⟩,⟨(R u20 Z973 20),(R Z5347 u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1974,Z6032,Z1974,Z1974⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6854 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z292,(R (R Z4510 u63 63) u127 127),Z292,Z292⟩,⟨(R u20 Z1187 20),Z5467,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2185 u108 108),Z6260,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3337,(R Z6996 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z481 76),Z4959,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u126 Z1541 126),(R Z5628 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u16 Z2463 16),(R Z6502 u98 98),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3569,(R (R Z7246 u52 52) u75 75),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z745 71),Z5210,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 Z1793 107),Z5821,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6675 u108 108),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3759,Z7573,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4276 u90 90),(R (R Z7799 u98 98) u108 108),(R u1 Z42 1)⟩,⟨Z1054,(R Z5375 u90 90),Z1054,Z1054⟩,⟨(R u71 Z2012 71),(R Z6086 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3071,Z6885,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4648 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1253 57),(R Z5499 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2264 u12 12) u43 43),Z6368,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3385,Z7055,Z3385,Z3385⟩⟩,⟨⟨Z605,Z4983,Z605,Z605⟩,⟨Z1591,Z5655,Z1591,Z1591⟩,⟨(R u57 Z2521 57),Z6529,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3614,(R Z7328 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z821 1),Z5248,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1831,(R (R Z5852 u63 63) u127 127),Z1831,Z1831⟩,⟨(R u56 Z2828 56),(R Z6723 u98 98),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3805,(R (R Z7595 u28 28) u52 52),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4316,(R Z7843 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,(R Z5406 u90 90),Z1103,Z1103⟩,⟨Z2057,Z6152,Z2057,Z2057⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6903 u75 75),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R Z4707 u63 63) u127 127),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R Z1363 u28 28),(R Z5538 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2344,(R Z6412 u28 28),Z2344,Z2344⟩,⟨Z3446,(R Z7124 u108 108),Z3446,Z3446⟩⟩,⟨⟨Z646,Z5015,Z646,Z646⟩,⟨Z1654,Z5710,Z1654,Z1654⟩,⟨Z2599,(R Z6588 u108 108),Z2599,Z2599⟩,⟨Z3666,(R Z7390 u52 52),Z3666,Z3666⟩⟩,⟨⟨(R u20 Z866 20),(R (R Z5291 u63 63) u127 127),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1879,Z5956,Z1879,Z1879⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z6797,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,⟨Z3858,(R Z7641 u52 52),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4062,(R Z7714 u108 108),(R u1 Z14 1)⟩,⟨(R u20 Z919 20),(R Z5325 u90 90),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6010,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2955 121),Z6832,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z261,(R Z4405 u117 117),Z261,Z261⟩,⟨Z1128,Z5446,Z1128,Z1128⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z6220 u75 75) u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6961 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z446,(R Z4942 u90 90),Z446,Z446⟩,⟨Z1481,(R (R Z5597 u63 63) u127 127),Z1481,Z1481⟩,⟨(R (R Z2427 u43 43) u63 63),Z6468,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3519,(R Z7204 u75 75),Z3519,Z3519⟩⟩,⟨⟨(R Z704 u80 80),(R Z5052 u117 117),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1726,Z5769,Z1726,Z1726⟩,⟨Z2658,(R Z6638 u108 108),Z2658,Z2658⟩,⟨Z3732,(R (R Z7527 u28 28) u108 108),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4200,(R Z7754 u28 28),(R u65 Z30 65)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R Z5352 u90 90),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R u7 Z1981 7),Z6048,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6859 u98 98) u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z296,(R Z4539 u117 117),Z296,Z296⟩,⟨(R u56 Z1197 56),(R (R Z5472 u63 63) u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u107 Z2226 107),Z6276,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3352,(R Z7007 u52 52),Z3352,Z3352⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4964,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1554,Z5633,Z1554,Z1554⟩,⟨Z2488,Z6507,Z2488,Z2488⟩,⟨Z3575,(R (R (R Z7255 u28 28) u52 52) u75 75),Z3575,Z3575⟩⟩,⟨⟨(R u16 Z761 16),(R Z5218 u117 117),(R u16 Z761 16),(R u16 Z761 16)⟩,⟨(R u107 Z1799 107),(R Z5828 u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2731,Z6686,Z2731,Z2731⟩,⟨Z3775,Z7582,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4290 u90 90),(R (R Z7808 u98 98) u108 108),(R u65 Z63 65)⟩,⟨(R Z1074 u117 117),(R (R (R Z5381 u63 63) u90 90) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2019 71),Z6098,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6890,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4671 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),Z5509,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2313,Z6382,Z2313,Z2313⟩,⟨Z3412,Z7063,Z3412,Z3412⟩⟩,⟨⟨Z618,(R Z4987 u117 117),Z618,Z618⟩,⟨(R (R Z1604 u87 87) u127 127),Z5670,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u121 Z2535 121),(R Z6544 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3620,(R Z7339 u108 108),Z3620,Z3620⟩⟩,⟨⟨Z833,Z5256,Z833,Z833⟩,⟨Z1851,(R (R Z5862 u63 63) u127 127),Z1851,Z1851⟩,⟨Z2837,Z6743,Z2837,Z2837⟩,⟨Z3820,(R Z7605 u98 98),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4340,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1108,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1108,Z1108⟩,⟨Z2069,(R Z6164 u52 52),Z2069,Z2069⟩,⟨(R u126 Z3198 126),(R Z6911 u75 75),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1388 u75 75),Z5549,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u126 Z2377 126),Z6422,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3454,(R Z7147 u98 98),Z3454,Z3454⟩⟩,⟨⟨Z651,Z5030,Z651,Z651⟩,⟨(R Z1658 u80 80),(R Z5728 u117 117),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2611 u98 98),(R Z6602 u98 98),(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3675,Z7492,Z3675,Z3675⟩⟩,⟨⟨(R u20 Z876 20),Z5298,(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1894,Z5968,Z1894,Z1894⟩,⟨(R u57 Z2939 57),Z6801,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3862,(R Z7688 u28 28),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4092,Z7724,(R u1 Z18 1)⟩,⟨(R u20 Z926 20),(R Z5338 u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1952,(R Z6016 u108 108),Z1952,Z1952⟩,⟨(R u121 Z2959 121),(R Z6837 u52 52),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z269,(R (R Z4418 u63 63) u127 127),Z269,Z269⟩,⟨(R u7 Z1139 7),(R (R Z5453 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,(R Z6232 u75 75),Z2136,Z2136⟩,⟨Z3321,(R Z6972 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z459,(R Z4947 u90 90),Z459,Z459⟩,⟨Z1490,(R (R Z5607 u63 63) u127 127),Z1490,Z1490⟩,⟨(R u107 Z2432 107),(R Z6488 u52 52),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3528,(R Z7222 u75 75),Z3528,Z3528⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z5195 u90 90),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1734,(R (R Z5778 u63 63) u127 127),Z1734,Z1734⟩,⟨Z2663,(R Z6648 u52 52),Z2663,Z2663⟩,⟨Z3738,(R Z7541 u98 98),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4230,(R (R Z7761 u28 28) u52 52),(R u65 Z34 65)⟩,⟨Z1027,(R (R Z5359 u90 90) u117 117),Z1027,Z1027⟩,⟨(R u7 Z1990 7),Z6058,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3022 57),Z6869,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4576 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z5487 u63 63) u127 127),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),Z6292,(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨Z3372,Z7022,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z586 76),Z4968,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1564,Z5638,Z1564,Z1564⟩,⟨(R Z2504 u80 80),Z6515,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3593,(R Z7278 u75 75),Z3593,Z3593⟩⟩,⟨⟨(R u16 (R Z780 u12 12) 16),(R Z5231 u117 117),(R u16 (R Z780 u12 12) 16),(R u16 (R Z780 u12 12) 16)⟩,⟨Z1818,(R (R Z5837 u63 63) u127 127),Z1818,Z1818⟩,⟨(R Z2743 u54 54),(R Z6704 u52 52),(R Z2743 u54 54),(R Z2743 u54 54)⟩,⟨Z3782,Z7587,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4306 u90 90),(R (R (R Z7813 u52 52) u98 98) u108 108),(R u65 Z69 65)⟩,⟨Z1079,(R Z5395 u90 90),Z1079,Z1079⟩,⟨Z2024,Z6120,Z2024,Z2024⟩,⟨(R Z3118 u108 108),Z6894,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u7 Z335 7),Z4688,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5515,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2320 u46 46),Z6398,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3424,(R Z7097 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z625,Z4996,Z625,Z625⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5691,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z6560 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3641,(R (R Z7360 u28 28) u52 52),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z847 65),Z5270,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1867 u98 98),Z5890,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R Z6760 u75 75) u108 108),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨Z3827,(R Z7614 u108 108),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4354 u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1113,Z5423,Z1113,Z1113⟩,⟨Z2078,(R Z6180 u75 75),Z2078,Z2078⟩,⟨(R u126 Z3202 126),Z6918,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4732 u63 63) u127 127),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1392 u75 75),(R Z5562 u117 117),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u126 Z2386 126),Z6432,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3470,Z7158,Z3470,Z3470⟩⟩,⟨⟨Z657,(R (R Z5035 u63 63) u127 127),Z657,Z657⟩,⟨(R u1 Z1672 1),(R (R Z5737 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2634 u52 52),(R Z6611 u98 98),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3691,Z7503,Z3691,Z3691⟩⟩,⟨⟨(R u20 Z880 20),(R Z5308 u117 117),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1899,Z5980,Z1899,Z1899⟩,⟨(R u57 Z2943 57),Z6807,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3868,(R (R Z7693 u28 28) u108 108),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4108 u117 117),(R Z7736 u28 28),(R u65 Z22 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5342 u90 90),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1966,Z6026,Z1966,Z1966⟩,⟨(R u121 Z2963 121),(R (R Z6844 u28 28) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z288,(R (R Z4466 u63 63) u127 127),Z288,Z288⟩,⟨(R u7 Z1146 7),(R Z5460 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2159 u46 46),Z6248,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3326,(R Z6988 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z470 76),Z4952,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1498,Z5615,Z1498,Z1498⟩,⟨(R Z2451 u127 127),(R Z6495 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3563,(R (R Z7240 u75 75) u98 98),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z720 7),(R Z5202 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,(R (R Z5788 u63 63) u127 127),Z1788,Z1788⟩,⟨Z2695,(R Z6660 u108 108),Z2695,Z2695⟩,⟨Z3752,(R Z7557 u108 108),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4252 u63 63) u127 127),(R Z7771 u98 98),(R u1 Z38 1)⟩,⟨Z1044,(R Z5365 u90 90),Z1044,Z1044⟩,⟨(R u7 Z1996 7),(R Z6072 u98 98),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3048 121),(R Z6876 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4587 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1235,Z5492,Z1235,Z1235⟩,⟨Z2253,Z6358,Z2253,Z2253⟩,⟨Z3378,(R Z7037 u75 75),Z3378,Z3378⟩⟩,⟨⟨(R (R u76 (R Z596 u75 75) 76) u108 108),(R Z4975 u117 117),(R (R u76 (R Z596 u75 75) 76) u108 108),(R (R u76 (R Z596 u75 75) 76) u108 108)⟩,⟨(R Z1579 u63 63),(R (R Z5646 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2509 57),Z6524,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3609,(R Z7312 u98 98),Z3609,Z3609⟩⟩,⟨⟨(R u16 (R Z784 u12 12) 16),Z5241,(R u16 (R Z784 u12 12) 16),(R u16 (R Z784 u12 12) 16)⟩,⟨Z1823,(R (R Z5842 u63 63) u127 127),Z1823,Z1823⟩,⟨(R u126 Z2818 126),Z6713,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3787,(R Z7591 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4310 u63 63) u90 90) u127 127),(R Z7827 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5399 u90 90) u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u56 Z2044 56),(R Z6140 u98 98),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6898,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R Z4692 u63 63) u127 127),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1341,(R (R Z5520 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2334,Z6407,Z2334,Z2334⟩,⟨Z3430,(R Z7118 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z631,(R Z5008 u117 117),Z631,Z631⟩,⟨Z1641,(R (R Z5701 u63 63) u127 127),Z1641,Z1641⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6572 u98 98),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3647,(R (R Z7375 u52 52) u98 98),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5276 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1873,Z5930,Z1873,Z1873⟩,⟨(R u56 Z2888 56),(R Z6777 u52 52),(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨Z3833,Z7624,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4365 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,(R (R Z5430 u63 63) u127 127),Z1118,Z1118⟩,⟨(R Z2082 u120 120),(R Z6192 u75 75),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3206 126),(R Z6922 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4929,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u76 Z1430 76),(R (R Z5576 u63 63) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2393 126),(R Z6443 u52 52),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3481,(R Z7165 u52 52),Z3481,Z3481⟩⟩,⟨⟨Z685,Z5040,Z685,Z685⟩,⟨(R u65 Z1701 65),(R (R Z5746 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2644,(R Z6620 u98 98),Z2644,Z2644⟩,⟨Z3708,(R Z7514 u98 98),Z3708,Z3708⟩⟩,⟨⟨Z909,(R Z5315 u90 90),Z909,Z909⟩,⟨(R Z1921 u117 117),Z5988,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2947 57),Z6813,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3876,Z7698,Z3876,Z3876⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41165 ok41165)
