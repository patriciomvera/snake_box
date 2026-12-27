import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s37093 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126452897726516) (lf 936845490522554404) (lf 155653)) (node (lf 6644129827) (lf 7114014772) (lf 6644129827) (lf 6644129827)) (node (lf 98531217785703672605851654) (lf 138000521404464) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 958517) (lf 765686709349597192) (lf 958517) (lf 958517))) (node (node (lf 1155211) (lf 1117004866834595916) (lf 127554489614374) (lf 1155211)) (node (lf 1351106279510458404) (lf 7527172402059630149686) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 936861435992506508) (lf 1130511268676403222) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3195149) (lf 828747003226963980) (lf 3195149) (lf 3195149))) (node (node (lf 1812111379) (lf 85767947239452) (lf 14899871928) (lf 1812111379)) (node (lf 3959873587) (lf 126450683035706) (lf 3959873587) (lf 3959873587)) (node (lf 6241869901) (lf 1130514568553513002) (lf 6241869901) (lf 6241869901)) (node (lf 3375425) (lf 855785094202769428) (lf 3375425) (lf 3375425))) (node (node (lf 18143888236565) (lf 8486322023603420708908) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144030826654) (lf 1117002666804461640) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 136904835916005) (lf 5534653800828964536328) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391859) (lf 936836693758312474) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597575) (lf 1035927978913873974) (lf 936857585150640164) (lf 1597575)) (node (lf 3557072901) (lf 1035937872303685684) (lf 3557072901) (lf 3557072901)) (node (lf 1477229061188665412) (lf 1130511267736879112) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1693419988264583256) (lf 122058139828232) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 6346382602072256233604) (lf 7114276875) (lf 882806693846089776) (lf 6346382602072256233604)) (node (lf 103915460010125) (lf 1026920777310191670) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714439) (lf 1130514567479771162) (lf 16040714439) (lf 16040714439)) (node (lf 3211543) (lf 828753600296828940) (lf 3211543) (lf 3211543))) (node (node (lf 1220755) (lf 8265042150715703230492) (lf 1044943977952362558) (lf 1220755)) (node (lf 11437512784544503578662) (lf 8412616123096857378880) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1585320401323098144) (lf 138001461477438) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3195211) (lf 999883789738131478) (lf 3195211) (lf 3195211))) (node (node (lf 846764701413179532) (lf 864785693569187884) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 141300197695665) (lf 1035940071327088716) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906676941) (lf 666607517547266056) (lf 15906676941) (lf 15906676941)) (node (lf 3506557) (lf 7231979445490303877146) (lf 3506557) (lf 3506557)))) (node (node (node (lf 2483200005) (lf 9329000506) (lf 936842192121839654) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 126450683035700) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1044949476249731208) (lf 1130500272888872972) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2105581) (lf 936859782294880264) (lf 2105581) (lf 2105581))) (node (node (lf 1433745) (lf 136348770959466) (lf 891809489148756016) (lf 1433745)) (node (lf 4228243495) (lf 1035927976967716918) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 122056529059872) (lf 1728595) (lf 1728595)) (node (lf 3227943) (lf 8781442889593360089100) (lf 3227943) (lf 3227943))) (node (node (lf 10805764245) (lf 1008892084881145884) (lf 1071984267817238596) (lf 10805764245)) (node (lf 9076653868811560468630) (lf 1116998268757917760) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504007331) (lf 1130534361105285182) (lf 15504007331) (lf 15504007331)) (node (lf 3473755) (lf 6494019608349008805910) (lf 3473755) (lf 3473755))) (node (node (lf 14966579351) (lf 94565114232876) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 136347495645270) (lf 15235326147) (lf 15235326147)) (node (lf 16040902862) (lf 6051225685288554807304) (lf 16040902862) (lf 16040902862)) (node (lf 85767946993675) (lf 828753601639006240) (lf 85767946993675) (lf 85767946993675)))) (node (node (node (lf 581639) (lf 918844284206678088) (lf 1071957877524906022) (lf 581639)) (node (lf 1400875) (lf 100061329965110) (lf 1400875) (lf 1400875)) (node (lf 112163810721930) (lf 1130500273425743892) (lf 112163810721930) (lf 112163810721930)) (node (lf 3195139) (lf 6493920523659648335884) (lf 3195139) (lf 3195139))) (node (node (lf 2214731785) (lf 1026906483658752028) (lf 114361961480254) (lf 2214731785)) (node (lf 4362477613) (lf 1026930672914726970) (lf 4362477613) (lf 4362477613)) (node (lf 53332287348809) (lf 1130496976098770982) (lf 53332287348809) (lf 53332287348809)) (node (lf 3375413) (lf 999881590580625428) (lf 3375413) (lf 3375413))) (node (node (lf 1269787) (lf 864785690750517292) (lf 130857454665838) (lf 1269787)) (node (lf 105565801250972) (lf 918844281186779208) (lf 105565801250972) (lf 105565801250972)) (node (lf 61029808136231) (lf 13959602264) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424615) (lf 855766398478565398) (lf 3424615) (lf 3424615))) (node (node (lf 10805813393) (lf 100059450884148) (lf 10805813393) (lf 10805813393)) (node (lf 125907840311491) (lf 125351439925338) (lf 125907840311491) (lf 125907840311491)) (node (lf 811059) (lf 7231862342004387381256) (lf 811059) (lf 811059)) (node (lf 94567060389932) (lf 6494001601647080685604) (lf 94567060389932) (lf 94567060389932))))) (node (node (node (node (lf 286731) (lf 100059450884107) (lf 8781442902787499622436) (lf 286731)) (node (lf 15235063971) (lf 105558888153140) (lf 15235063971) (lf 15235063971)) (node (lf 127007486189767) (lf 138004682154094) (lf 127007486189767) (lf 127007486189767)) (node (lf 8121147479) (lf 7305703361494888349704) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155085) (lf 125353386082390) (lf 7453277332776530870314) (lf 1155085)) (node (lf 103915728511147) (lf 8412616117599299239990) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695823) (lf 138003608682518) (lf 1695823) (lf 1695823)) (node (lf 3326221) (lf 999883789067042828) (lf 3326221) (lf 3326221))) (node (node (lf 10134659219) (lf 1116978477548388380) (lf 15570763864) (lf 10134659219)) (node (lf 12282388627) (lf 1035951066443415610) (lf 12282388627) (lf 12282388627)) (node (lf 6241755165) (lf 1130534359763107882) (lf 6241755165) (lf 6241755165)) (node (lf 3506497) (lf 999907978860085268) (lf 3506497) (lf 3506497))) (node (node (lf 18143888187405) (lf 900814488306401324) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926223028272) (lf 9150593976835685220424) (lf 175926223028272) (lf 175926223028272)) (node (lf 136355080093924) (lf 6493884492663606050824) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424633) (lf 7453223280784909303834) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1335443) (lf 105557411708939) (lf 909817290588504100) (lf 1335443)) (node (lf 55528894341157) (lf 1008918473160097844) (lf 55528894341157) (lf 55528894341157)) (node (lf 110514274869385) (lf 137997836812296) (lf 110514274869385) (lf 110514274869385)) (node (lf 141303956299961) (lf 7305766411889671651336) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 7527046286980775231620) (lf 136347495645195) (lf 101166881636400) (lf 7527046286980775231620)) (node (lf 8707655931444491223180) (lf 1008906378532306998) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085573325) (lf 138004279803930) (lf 123709085573325) (lf 123709085573325)) (node (lf 3326231) (lf 7305676342096147333132) (lf 3326231) (lf 3326231))) (node (node (lf 1220741) (lf 9150485866255372320796) (lf 122058542088254) (lf 1220741)) (node (lf 105015777091735) (lf 918839882871832640) (lf 105015777091735) (lf 105015777091735)) (node (lf 140752589668560) (lf 16845832280) (lf 140752589668560) (lf 140752589668560)) (node (lf 3391821) (lf 6125057705276382412822) (lf 3391821) (lf 3391821))) (node (node (lf 4228128799) (lf 900814489514475564) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933595545760) (lf 8486511192379956658252) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1957999) (lf 6051207670890045292552) (lf 1957999) (lf 1957999)) (node (lf 3408255) (lf 999907979262738458) (lf 3408255) (lf 3408255)))) (node (node (node (lf 10000343173) (lf 900825487919087680) (lf 936845490656772134) (lf 10000343173)) (node (lf 819750800901554310) (lf 1035951066443415604) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50032947060803) (lf 1130512367516958732) (lf 50032947060803) (lf 50032947060803)) (node (lf 7986864191) (lf 127557308579848) (lf 7986864191) (lf 7986864191))) (node (node (lf 1695883) (lf 7527046286976412385308) (lf 936859784979234864) (lf 1695883)) (node (lf 11879702695) (lf 918839882200645690) (lf 11879702695) (lf 11879702695)) (node (lf 1728707) (lf 1130494776941264932) (lf 1728707) (lf 1728707)) (node (lf 3457321) (lf 122058139861004) (lf 3457321) (lf 3457321))) (node (node (lf 12416458903) (lf 1116978477548650524) (lf 122059750948934) (lf 12416458903)) (node (lf 16711688377) (lf 105560230543424) (lf 16711688377) (lf 16711688377)) (node (lf 13134604253569890156580) (lf 1130534361507938372) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3375457) (lf 7305703369191469744150) (lf 3375457) (lf 3375457))) (node (node (lf 53328528793629) (lf 1035922479141044268) (lf 53328528793629) (lf 53328528793629)) (node (lf 14161633475) (lf 1117015860944044118) (lf 14161633475) (lf 14161633475)) (node (lf 131407076245678) (lf 7305604282303086018568) (lf 131407076245678) (lf 131407076245678)) (node (lf 1035913685262712860) (lf 936845490254118944) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 1630343) (lf 1026930675263766600) (lf 1044939578295173158) (lf 1630343)) (node (lf 90068884532267570048622602) (lf 1035927976698921014) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 51132458688525) (lf 1130514567077117972) (lf 51132458688525) (lf 51132458688525)) (node (lf 3285391) (lf 7305577262904345001996) (lf 3285391) (lf 3285391))) (node (node (lf 10805715085) (lf 7084369465202851627036) (lf 891820490707484740) (lf 10805715085)) (node (lf 401425) (lf 112156226453562) (lf 401425) (lf 401425)) (node (lf 12691900407449987498056) (lf 1130512369261789222) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3522869) (lf 828750302298767380) (lf 3522869) (lf 3522869))) (node (node (lf 50031738724379) (lf 94564040212524) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244511) (lf 918844282260521032) (lf 35738356244511) (lf 35738356244511)) (node (lf 128108608643239) (lf 15570960501) (lf 128108608643239) (lf 128108608643239)) (node (lf 3441003) (lf 882787996242837526) (lf 3441003) (lf 3441003))) (node (node (lf 123708011454621) (lf 100061329932340) (lf 123708011454621) (lf 123708011454621)) (node (lf 15369576645) (lf 136347495776346) (lf 15369576645) (lf 15369576645)) (node (lf 2023651) (lf 999889286356828168) (lf 2023651) (lf 2023651)) (node (lf 1035922481355735084) (lf 747687704002871332) (lf 1035922481355735084) (lf 1035922481355735084))))) (node (node (node (node (lf 77978150488493595035746308) (lf 900819990360948790) (lf 101166076330020) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 1035933474257109044) (lf 12013887651) (lf 12013887651)) (node (lf 1035937878814244998) (lf 1130488177992351752) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 974903) (lf 1044931879700398088) (lf 974903) (lf 974903))) (node (node (lf 81000833945388945089052676) (lf 7114244107) (lf 909828291207708714) (lf 81000833945388945089052676)) (node (lf 130303739125925) (lf 918834385582129206) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448523) (lf 1130493676758532122) (lf 14027448523) (lf 14027448523)) (node (lf 3260687) (lf 6493992581253686394892) (lf 3260687) (lf 3260687))) (node (node (lf 10403111059) (lf 864776896402423836) (lf 130857454469230) (lf 10403111059)) (node (lf 1387172460461703188) (lf 1117018059967332410) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123160269275294) (lf 1130512369932877872) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195205) (lf 122059750539284) (lf 3195205) (lf 3195205))) (node (node (lf 88521223397517) (lf 94565114003500) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691421873) (lf 1117002666804592712) (lf 106115691421873) (lf 106115691421873)) (node (lf 61030076801099) (lf 999876092217098248) (lf 61030076801099) (lf 61030076801099)) (node (lf 3539321) (lf 936839992293244954) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1089541) (lf 9060433978) (lf 127557308809252) (lf 1089541)) (node (lf 94569074278532) (lf 6040502324) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107132035269) (lf 1130534357481406472) (lf 128107132035269) (lf 128107132035269)) (node (lf 1153058410315186360) (lf 1044939576281907208) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 647185) (lf 123152416636939) (lf 7305766433879904206896) (lf 647185)) (node (lf 1433647) (lf 1116992771199811638) (lf 1433647) (lf 1433647)) (node (lf 123709085556881) (lf 1130496975696117792) (lf 123709085556881) (lf 123709085556881)) (node (lf 3277083) (lf 1044928581433901068) (lf 3277083) (lf 3277083))) (node (node (lf 10256777031044682629126) (lf 8412634117704157593628) (lf 936857587298123844) (lf 10256777031044682629126)) (node (lf 100617327796375) (lf 8486421113790339317824) (lf 100617327796375) (lf 100617327796375)) (node (lf 140752589553824) (lf 1130511271360757822) (lf 140752589553824) (lf 140752589553824)) (node (lf 3178841) (lf 7305649325995941199894) (lf 3178841) (lf 3178841))) (node (node (lf 10805829787) (lf 9150485875051465343020) (lf 10805829787) (lf 10805829787)) (node (lf 1597507) (lf 1026932872340865100) (lf 1597507) (lf 1597507)) (node (lf 909415) (lf 828744803935240200) (lf 909415) (lf 909415)) (node (lf 3539327) (lf 122059750588442) (lf 3539327) (lf 3539327)))) (node (node (node (lf 11074117765) (lf 105559156588555) (lf 855785095410728998) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 125351439925300) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 138003608600588) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 25636487230) (lf 127558248103944) (lf 25636487230) (lf 25636487230))) (node (node (lf 1433759) (lf 774704904928591900) (lf 1071971072335527984) (lf 1433759)) (node (lf 12819226795) (lf 1026926274868150330) (lf 12819226795) (lf 12819226795)) (node (lf 1720468) (lf 138001058660388) (lf 1720468) (lf 1720468)) (node (lf 3260715) (lf 999910177346502668) (lf 3260715) (lf 3260715))) (node (node (lf 12416360585) (lf 9150593952646429409308) (lf 127558248611910) (lf 12416360585)) (node (lf 34638576050203) (lf 9150593972437638709312) (lf 34638576050203) (lf 34638576050203)) (node (lf 130307766132901) (lf 122059079196742) (lf 130307766132901) (lf 130307766132901)) (node (lf 3514795) (lf 999895884366217238) (lf 3514795) (lf 3514795))) (node (node (lf 10625612834976808796176) (lf 8486511174787770613804) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55530505183301) (lf 126450951569494) (lf 55530505183301) (lf 55530505183301)) (node (lf 3014704) (lf 6051252706886319079432) (lf 3014704) (lf 3014704)) (node (lf 94561490010123) (lf 114361558630432) (lf 94561490010123) (lf 94561490010123)))) (node (node (node (lf 13490004101) (lf 1117002667811340360) (lf 936857585284857894) (lf 13490004101)) (node (lf 95669055742090) (lf 7527136373262611120182) (lf 95669055742090) (lf 95669055742090)) (node (lf 1495245658989821964) (lf 1130488178931875862) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 3482023) (lf 1044916486805815308) (lf 3482023) (lf 3482023))) (node (node (lf 11879456905) (lf 819740900128636956) (lf 114362498351174) (lf 11879456905)) (node (lf 105564995961004) (lf 1117004865827602490) (lf 105564995961004) (lf 105564995961004)) (node (lf 51133398212635) (lf 138004279902246) (lf 51133398212635) (lf 51133398212635)) (node (lf 3391803) (lf 6493992585651732906004) (lf 3391803) (lf 3391803))) (node (node (lf 85232590957989897477251082) (lf 1116987273641361452) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4228341791) (lf 1026930672914841672) (lf 4228341791) (lf 4228341791)) (node (lf 128108608413863) (lf 16846143576) (lf 128108608413863) (lf 128108608413863)) (node (lf 3285391) (lf 936859783234404374) (lf 3285391) (lf 3285391))) (node (node (lf 8265006124671624773776) (lf 1035927976698888244) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125907840311429) (lf 1035953265735155812) (lf 125907840311429) (lf 125907840311429)) (node (lf 2056403) (lf 7305658325498614562824) (lf 2056403) (lf 2056403)) (node (lf 9060171828) (lf 936842191987621924) (lf 9060171828) (lf 9060171828))))) (node (node (node (node (lf 1335429) (lf 100061598367751) (lf 936853187104063524) (lf 1335429)) (node (lf 6778298403) (lf 109956934729780) (lf 6778298403) (lf 6778298403)) (node (lf 48933166964805) (lf 1130496974085505032) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712130791) (lf 891813890416492552) (lf 16712130791) (lf 16712130791))) (node (node (lf 95118293049477) (lf 125353654517850) (lf 999903582289903658) (lf 95118293049477)) (node (lf 97318390243469) (lf 918834386655871030) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 138001058578458) (lf 13893198023) (lf 13893198023)) (node (lf 3178773) (lf 936838891842076684) (lf 3178773) (lf 3178773))) (node (node (lf 7748434236364146507923) (lf 864776897476165660) (lf 999906882167013438) (lf 7748434236364146507923)) (node (lf 34638307680279) (lf 7527172407557188288576) (lf 34638307680279) (lf 34638307680279)) (node (lf 193520556802136) (lf 138003608895536) (lf 193520556802136) (lf 193520556802136)) (node (lf 3227975) (lf 5903651740395191353366) (lf 3227975) (lf 3227975))) (node (node (lf 720662262378037388) (lf 864785692495446060) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 141300197744817) (lf 112157300277324) (lf 141300197744817) (lf 141300197744817)) (node (lf 1630363545429098570) (lf 6124985639985762959368) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3391869) (lf 936842191316533274) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4630585349) (lf 125353386082362) (lf 127558248333348) (lf 4630585349)) (node (lf 125355869642884) (lf 7114244148) (lf 125355869642884) (lf 125355869642884)) (node (lf 1044949476249747652) (lf 1130491476795719692) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 25502318684) (lf 1044942874816839688) (lf 25502318684) (lf 25502318684))) (node (node (lf 81605370723245044590002182) (lf 126450951569419) (lf 1044939578966261808) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 9150593966940080570422) (lf 7449485359) (lf 7449485359)) (node (lf 941365585509941392) (lf 1130511269347491872) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3244321) (lf 936845488911941644) (lf 3244321) (lf 3244321))) (node (node (lf 12282159251) (lf 85767947468828) (lf 122059750932548) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 1008911876090413120) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15504023779) (lf 138001460691006) (lf 15504023779) (lf 15504023779)) (node (lf 3342681) (lf 828753600967917590) (lf 3342681) (lf 3342681))) (node (node (lf 10671579287) (lf 9150503889449974857772) (lf 10671579287) (lf 10671579287)) (node (lf 6644359235) (lf 1117004865827848268) (lf 6644359235) (lf 6644359235)) (node (lf 7449960551) (lf 936831194992132104) (lf 7449960551) (lf 7449960551)) (node (lf 900805696441352220) (lf 7305649331493499338784) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 13221798021) (lf 105560230330375) (lf 114361558679590) (lf 13221798021)) (node (lf 3288637449) (lf 136347495776308) (lf 3288637449) (lf 3288637449)) (node (lf 113813212455107) (lf 1130491477332590612) (lf 113813212455107) (lf 113813212455107)) (node (lf 17248821441) (lf 5903624713299868942348) (lf 17248821441) (lf 17248821441))) (node (node (lf 1187857) (lf 918820090991247388) (lf 127558248431664) (lf 1187857)) (node (lf 16040583343) (lf 918844280247222330) (lf 16040583343) (lf 16040583343)) (node (lf 48934106587207) (lf 138002669273124) (lf 48934106587207) (lf 48934106587207)) (node (lf 3391789) (lf 122055186645004) (lf 3391789) (lf 3391789))) (node (node (lf 101165808402580) (lf 1035913683316555804) (lf 1071984268219891786) (lf 101165808402580)) (node (lf 1414162721943142426) (lf 1035933474525855808) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1044961022799544484) (lf 138002669584458) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3457381) (lf 114361558548502) (lf 3457381) (lf 3457381))) (node (node (lf 10805829789) (lf 9150611975841031946284) (lf 10805829789) (lf 10805829789)) (node (lf 11953940559313576148996) (lf 1035951066443415642) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 974947) (lf 999887087333539848) (lf 974947) (lf 974947)) (node (lf 94561892663307) (lf 1044939577892519968) (lf 94561892663307) (lf 94561892663307)))) (node (node (node (lf 106507) (lf 1008918473160097803) (lf 114360350081062) (lf 106507)) (node (lf 26941055131685) (lf 8412580088802280210486) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323589) (lf 1130496975025029142) (lf 130306155323589) (lf 130306155323589)) (node (lf 3227913) (lf 6272568601973985820684) (lf 3227913) (lf 3227913))) (node (node (lf 14027202705) (lf 819740901202378780) (lf 1071965575314260038) (lf 14027202705)) (node (lf 1466419) (lf 7114244154) (lf 1466419) (lf 1466419)) (node (lf 1558296054712582170) (lf 138001058709546) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 3522875) (lf 936839991890591764) (lf 3522875) (lf 3522875))) (node (node (lf 86871888846986) (lf 819749695953223724) (lf 86871888846986) (lf 86871888846986)) (node (lf 864796144030826654) (lf 1008916274136957000) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8781695141208057757862) (lf 138004683014254) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457393) (lf 127558248218646) (lf 3457393) (lf 3457393))) (node (node (lf 2886000675) (lf 109955995090996) (lf 2886000675) (lf 2886000675)) (node (lf 47833655337027) (lf 137998105485324) (lf 47833655337027) (lf 47833655337027)) (node (lf 1728691) (lf 1044926382142177288) (lf 1728691) (lf 1728691)) (node (lf 112159246352436) (lf 7010555471708161441828) (lf 112159246352436) (lf 112159246352436)))))) (node (node (node (node (node (lf 286725) (lf 136348502523956) (lf 792723700276658212) (lf 286725)) (node (lf 11208532131) (lf 136347495383092) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768226848774) (lf 138002266234954) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2023543) (lf 828759097586614280) (lf 2023543) (lf 2023543))) (node (node (lf 1269899) (lf 9060434006) (lf 127558248349734) (lf 1269899)) (node (lf 1351106279510458380) (lf 900819986804178998) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1062963875027697804) (lf 1130512368188047382) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3244301) (lf 7010456379322219577356) (lf 3244301) (lf 3244301))) (node (node (lf 1812127763) (lf 1008892084880883740) (lf 15570960568) (lf 1812127763)) (node (lf 3959840803) (lf 7114276922) (lf 3959840803) (lf 3959840803)) (node (lf 6241869853) (lf 138002669322282) (lf 6241869853) (lf 6241869853)) (node (lf 3408193) (lf 114361558532116) (lf 3408193) (lf 3408193))) (node (node (lf 18143888236557) (lf 819749697295401004) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015575691422) (lf 8412724213885960978504) (lf 105015575691422) (lf 105015575691422)) (node (lf 128108608659657) (lf 6051162634893771505672) (lf 128108608659657) (lf 128108608659657)) (node (lf 3252619) (lf 6125057707475405668378) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1204363) (lf 100064618692662) (lf 891802892078989348) (lf 1204363)) (node (lf 6778429477) (lf 109958276907060) (lf 6778429477) (lf 6778429477)) (node (lf 1477229061188648968) (lf 1130512367248523272) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 206716307161204) (lf 127555697967112) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7526974222789667537028) (lf 9329000538) (lf 891813893100847152) (lf 7526974222789667537028)) (node (lf 130303739076749) (lf 1035927976699150390) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845519) (lf 138002669191194) (lf 16040845519) (lf 16040845519)) (node (lf 3227927) (lf 7453232280287582666764) (lf 3227927) (lf 3227927))) (node (node (lf 10537312403) (lf 8412616103305648078876) (lf 8781560010671462629438) (lf 10537312403)) (node (lf 11437512784544503578646) (lf 8486403099391829803072) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 141302345490641) (lf 138001998348358) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244363) (lf 828750302432985110) (lf 3244363) (lf 3244363))) (node (node (lf 1302559) (lf 9150449846254446313516) (lf 1302559) (lf 1302559)) (node (lf 141300197630113) (lf 112157300310092) (lf 141300197630113) (lf 141300197630113)) (node (lf 15906676909) (lf 999880490263674888) (lf 15906676909) (lf 15906676909)) (node (lf 3539325) (lf 999903581216161818) (lf 3539325) (lf 3539325)))) (node (node (node (lf 4630683653) (lf 136348502523962) (lf 828759099599880230) (lf 4630683653)) (node (lf 100617059360931) (lf 7114276916) (lf 100617059360931) (lf 100617059360931)) (node (lf 1663051) (lf 138001058463756) (lf 1663051) (lf 1663051)) (node (lf 2105533) (lf 909801897425715208) (lf 2105533) (lf 2105533))) (node (node (lf 1695889) (lf 774704901304713244) (lf 999907980739133488) (lf 1695889)) (node (lf 7449468967) (lf 9150620988537844842550) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 138003608764448) (lf 6107619411) (lf 6107619411)) (node (lf 3260711) (lf 855785093665898508) (lf 3260711) (lf 3260711))) (node (node (lf 10134659209) (lf 1026906483659063324) (lf 936859786455629894) (lf 10134659209)) (node (lf 12953526455) (lf 1008911876090445888) (lf 12953526455) (lf 12953526455)) (node (lf 1876069) (lf 1130512371275055172) (lf 1876069) (lf 1876069)) (node (lf 3490139) (lf 828759098526138390) (lf 3490139) (lf 3490139))) (node (node (lf 14966841503) (lf 1116987273641639980) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 1026943867054456918) (lf 13624729795) (lf 13624729795)) (node (lf 16040902830) (lf 6125012661583527231496) (lf 16040902830) (lf 16040902830)) (node (lf 85771235835932) (lf 936839992695898144) (lf 85771235835932) (lf 85771235835932)))) (node (node (node (lf 1122439) (lf 918844284475113544) (lf 936853187238281254) (lf 1122439)) (node (lf 58827831877675) (lf 100061598400566) (lf 58827831877675) (lf 58827831877675)) (node (lf 113263322349706) (lf 1130507970007253012) (lf 113263322349706) (lf 113263322349706)) (node (lf 3219847) (lf 828743704692031500) (lf 3219847) (lf 3219847))) (node (node (lf 3288473609) (lf 85769020932124) (lf 104465953390654) (lf 3288473609)) (node (lf 401453) (lf 1035937872303685690) (lf 401453) (lf 401453)) (node (lf 66526963769431) (lf 1130500274633703462) (lf 66526963769431) (lf 66526963769431)) (node (lf 3391797) (lf 828747003763834900) (lf 3391797) (lf 3391797))) (node (node (lf 50029859676187) (lf 900814488306352172) (lf 130857453863000) (lf 50029859676187)) (node (lf 1564735) (lf 8265060189303468556360) (lf 1564735) (lf 1564735)) (node (lf 13208400242012121219142) (lf 16846028888) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457383) (lf 999903580947726358) (lf 3457383) (lf 3457383))) (node (node (lf 12953329821) (lf 864791188308672564) (lf 12953329821) (lf 12953329821)) (node (lf 15369543875) (lf 1117018059967332442) (lf 15369543875) (lf 15369543875)) (node (lf 679987) (lf 7305649318299359805448) (lf 679987) (lf 679987)) (node (lf 94563771711499) (lf 828753601907441700) (lf 94563771711499) (lf 94563771711499))))) (node (node (node (node (lf 286739) (lf 864791193073483830) (lf 855785095276511268) (lf 286739)) (node (lf 11476983971) (lf 105559156588596) (lf 11476983971) (lf 11476983971)) (node (lf 127007486173379) (lf 1130480481410842632) (lf 127007486173379) (lf 127007486173379)) (node (lf 8121147447) (lf 936845488643506184) (lf 8121147447) (lf 8121147447))) (node (node (lf 42333143932933) (lf 126452897726550) (lf 792726998811541546) (lf 42333143932933)) (node (lf 97318390292621) (lf 8486403093894271664182) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 138004279771158) (lf 5302214727) (lf 5302214727)) (node (lf 3162383) (lf 828750301761896460) (lf 3162383) (lf 3162383))) (node (node (lf 10403094675) (lf 7379562406379015110684) (lf 130854232637528) (lf 10403094675)) (node (lf 100067571941522) (lf 123152416636986) (lf 100067571941522) (lf 100067571941522)) (node (lf 15034212558) (lf 138001058758704) (lf 15034212558) (lf 15034212558)) (node (lf 3522881) (lf 1044943975133790228) (lf 3522881) (lf 3522881))) (node (node (lf 51129505521685) (lf 94564040261676) (lf 51129505521685) (lf 51129505521685)) (node (lf 175926223028256) (lf 1026930673317609544) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108541542600) (lf 7305541231908302716936) (lf 128108541542600) (lf 128108541542600)) (node (lf 3449251) (lf 936838892781600794) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597587) (lf 109960223064122) (lf 999910178957115428) (lf 1597587)) (node (lf 55528894275589) (lf 1026932871938015284) (lf 55528894275589) (lf 55528894275589)) (node (lf 128107132035271) (lf 122054918447112) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905775456441) (lf 936853185225015304) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 139275) (lf 136348770959450) (lf 122058140155952) (lf 139275)) (node (lf 8707709976289488486540) (lf 1026920777310224438) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085573321) (lf 1130534358689366042) (lf 123709085573321) (lf 123709085573321)) (node (lf 3162395) (lf 7453250294686092181516) (lf 3162395) (lf 3162395))) (node (node (lf 10537312389) (lf 918820091662532636) (lf 127556100227134) (lf 10537312389)) (node (lf 101717107859607) (lf 918839883140268096) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709957996704) (lf 16846143672) (lf 123709957996704) (lf 123709957996704)) (node (lf 3457357) (lf 6272631657866327261206) (lf 3457357) (lf 3457357))) (node (node (lf 2080595991) (lf 8265042159511796252716) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595480224) (lf 1008918473831350348) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7449960551) (lf 6124994647185017716744) (lf 7449960551) (lf 7449960551)) (node (lf 3441023) (lf 1044943975536443418) (lf 3441023) (lf 3441023)))) (node (node (node (lf 11074084997) (lf 105562176667712) (lf 792724799788285990) (lf 11074084997)) (node (lf 1035923583015338118) (lf 123152416636980) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979623499) (lf 1130514566540247052) (lf 58829979623499) (lf 58829979623499)) (node (lf 25636552814) (lf 122054918209544) (lf 25636552814) (lf 25636552814))) (node (node (lf 1302663) (lf 774704903854850076) (lf 114361021169712) (lf 1302663)) (node (lf 12819243183) (lf 105558888153146) (lf 12819243183) (lf 12819243183)) (node (lf 1728659) (lf 1130496975964553252) (lf 1728659) (lf 1728659)) (node (lf 3162411) (lf 7453340366678639755276) (lf 3162411) (lf 3162411))) (node (node (lf 12416376969) (lf 8412724189696705167388) (lf 127557309087814) (lf 12416376969)) (node (lf 136352328261814) (lf 1116998268757950528) (lf 136352328261814) (lf 136352328261814)) (node (lf 1603345245796859940) (lf 1130514570432561222) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3408225) (lf 7453277321781414592534) (lf 3408225) (lf 3408225))) (node (node (lf 53328528777233) (lf 94565114265644) (lf 53328528777233) (lf 53328528777233)) (node (lf 15235375299) (lf 1035953265466703958) (lf 15235375299) (lf 15235375299)) (node (lf 3014766) (lf 936833394015420424) (lf 3014766) (lf 3014766)) (node (lf 1035913685531148316) (lf 999895885037305888) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 1122313) (lf 1035937874518523976) (lf 8781505954281794551846) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 100062672142390) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132458639373) (lf 138002669142036) (lf 51132458639373) (lf 51132458639373)) (node (lf 3293443) (lf 936830095748923404) (lf 3293443) (lf 3293443))) (node (node (lf 11879456909) (lf 7379517370382741323804) (lf 114362364133444) (lf 11879456909)) (node (lf 106114751783085) (lf 1008918473160097850) (lf 106114751783085) (lf 106114751783085)) (node (lf 1549291054346977352) (lf 1130514568285077542) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3359031) (lf 7010483405318030360596) (lf 3359031) (lf 3359031))) (node (node (lf 50031738740763) (lf 1008900880973856812) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362592315) (lf 9150503904843137646664) (lf 4362592315) (lf 4362592315)) (node (lf 131407277777095) (lf 16846225616) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457387) (lf 936857584211116054) (lf 3457387) (lf 3457387))) (node (node (lf 15100813457) (lf 100061598367796) (lf 15100813457) (lf 15100813457)) (node (lf 13490495621) (lf 1026943867457142880) (lf 13490495621) (lf 13490495621)) (node (lf 2023635) (lf 1044925282630533128) (lf 2023635) (lf 2023635)) (node (lf 94567328989228) (lf 1044926384021225508) (lf 94567328989228) (lf 94567328989228))))) (node (node (node (node (lf 1106053) (lf 918834388602028086) (lf 122058140057636) (lf 1106053)) (node (lf 15235113123) (lf 105560230330420) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177416278150) (lf 1130491476527284232) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7986798679) (lf 8781442887394336833544) (lf 7986798679) (lf 7986798679))) (node (node (lf 81000834017446539126980612) (lf 136348502523990) (lf 114361558712362) (lf 81000834017446539126980612)) (node (lf 103915460059277) (lf 8265060179407863906358) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448519) (lf 1130494776270176282) (lf 14027448519) (lf 14027448519)) (node (lf 3293455) (lf 828752500785184780) (lf 3293455) (lf 3293455))) (node (node (lf 12013723795) (lf 8265006121918684200988) (lf 7305793463174249873470) (lf 12013723795)) (node (lf 11363716796102272647188) (lf 126450951569466) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123160269275294) (lf 1130514568956166192) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227973) (lf 127557308678164) (lf 3227973) (lf 3227973))) (node (node (lf 86322065875085) (lf 1116987273641410604) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691389105) (lf 112156226535500) (lf 106115691389105) (lf 106115691389105)) (node (lf 61030076801067) (lf 5534689829625983565832) (lf 61030076801067) (lf 61030076801067)) (node (lf 3187075) (lf 828755800259641370) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 6040272907) (lf 1071971071530221604) (lf 872488965)) (node (lf 125355869642914) (lf 123151745466420) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912455598217) (lf 1130484879725854732) (lf 114912455598217) (lf 114912455598217)) (node (lf 140754200477880) (lf 8781505937789120135176) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 253963) (lf 1117015861950873696) (lf 7453340386469849055280) (lf 253963)) (node (lf 3288719403) (lf 8412724203990356328502) (lf 3288719403) (lf 3288719403)) (node (lf 123709085524113) (lf 1130500274231050272) (lf 123709085524113) (lf 123709085524113)) (node (lf 3490077) (lf 828759097855049740) (lf 3490077) (lf 3490077))) (node (node (lf 10256777044238822162438) (lf 8486421093999130017820) (lf 1044943978355015748) (lf 10256777044238822162438)) (node (lf 105015642742935) (lf 918839884214009920) (lf 105015642742935) (lf 105015642742935)) (node (lf 6913040483) (lf 1130512370872401982) (lf 6913040483) (lf 6913040483)) (node (lf 3227993) (lf 936838892513165334) (lf 3227993) (lf 3227993))) (node (node (lf 10805829783) (lf 918828888023990316) (lf 10805829783) (lf 10805829783)) (node (lf 4765294659) (lf 9150611993433217990732) (lf 4765294659) (lf 4765294659)) (node (lf 7449927759) (lf 7010438362724686807048) (lf 7449927759) (lf 7449927759)) (node (lf 85771235328007) (lf 122056126169114) (lf 85771235328007) (lf 85771235328007)))) (node (node (node (lf 13221601413) (lf 105562445135936) (lf 882806693175001126) (lf 13221601413)) (node (lf 3288653861) (lf 1117018059967332404) (lf 3288653861) (lf 3288653861)) (node (lf 99740291179273090748661770) (lf 1130534357749841932) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 210014640652350) (lf 1071984263790706696) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1695903) (lf 819740897712701468) (lf 122057602564144) (lf 1695903)) (node (lf 16040452267) (lf 1035933474257109050) (lf 16040452267) (lf 16040452267)) (node (lf 14094467220) (lf 1130507971080994852) (lf 14094467220) (lf 14094467220)) (node (lf 3309867) (lf 8781559983183671934988) (lf 3309867) (lf 3309867))) (node (node (lf 12416458889) (lf 8486529180390187106332) (lf 1071978770393317446) (lf 12416458889)) (node (lf 1414164371814629418) (lf 8486529200181396406336) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 128108474179749) (lf 138003609075782) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375461) (lf 1044931880639922198) (lf 3375461) (lf 3375461))) (node (node (lf 10625756950164884652048) (lf 9150593961442522431532) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 11953940561512800755778) (lf 1117019159478976598) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 958563) (lf 6125039683181291503624) (lf 958563) (lf 958563)) (node (lf 94567328546860) (lf 122058140024864) (lf 94567328546860) (lf 94567328546860)))) (node (node (node (lf 13490069641) (lf 112159246434380) (lf 891803991590617126) (lf 13490069641)) (node (lf 94569476931722) (lf 864791189785149494) (lf 94569476931722) (lf 94569476931722)) (node (lf 114912724082885) (lf 1130491477466808342) (lf 114912724082885) (lf 114912724082885)) (node (lf 3383707) (lf 8781316788803793485836) (lf 3383707) (lf 3383707))) (node (node (lf 14026940553) (lf 8264961085922410414108) (lf 108863999901766) (lf 14026940553)) (node (lf 97318457409680) (lf 6040502330) (lf 97318457409680) (lf 97318457409680)) (node (lf 50033349713947) (lf 1071947978631921702) (lf 50033349713947) (lf 50033349713947)) (node (lf 3440955) (lf 936838892378947604) (lf 3440955) (lf 3440955))) (node (node (lf 85232590957989897410068490) (lf 819749694074175532) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96111964126363120197550110) (lf 1035937872303800392) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 131407143297191) (lf 16846225496) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375473) (lf 114359276339222) (lf 3375473) (lf 3375473))) (node (node (lf 1335331) (lf 100062672109620) (lf 1335331) (lf 1335331)) (node (lf 15369543813) (lf 9150621013826612281444) (lf 15369543813) (lf 15369543813)) (node (lf 2056371) (lf 936839991085285384) (lf 2056371) (lf 2056371)) (node (lf 3892740107) (lf 765702102512386084) (lf 3892740107) (lf 3892740107))))) (node (node (node (node (lf 1597573) (lf 100064886997046) (lf 999903581887250468) (lf 1597573)) (node (lf 3557138469) (lf 109957203165236) (lf 3557138469) (lf 3557138469)) (node (lf 40136939708425) (lf 1130500272620437512) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712130743) (lf 909828288926007304) (lf 16712130743) (lf 16712130743))) (node (node (lf 112710479093893) (lf 126452897726554) (lf 7453367404769078444074) (lf 112710479093893)) (node (lf 130304007577765) (lf 9150503894947532996662) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972619) (lf 1130507970409906202) (lf 14966972619) (lf 14966972619)) (node (lf 3195157) (lf 738667310608580620) (lf 3195157) (lf 3195157))) (node (node (lf 1220629) (lf 7527172387765978988572) (lf 936857586895470654) (lf 1220629)) (node (lf 30239992635415) (lf 900825484362317888) (lf 30239992635415) (lf 30239992635415)) (node (lf 1585320401323098144) (lf 138004279984176) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3260743) (lf 6272586621870053474326) (lf 3260743) (lf 3260743))) (node (node (lf 846764701413228692) (lf 8265006130714777223212) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115557171377) (lf 1117004865827684428) (lf 106115557171377) (lf 106115557171377)) (node (lf 1630363545429098538) (lf 6493920521460625080328) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3416479) (lf 909828290133966874) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409392645) (lf 7114014727) (lf 1071978768111616036) (lf 1409392645)) (node (lf 1368103) (lf 136347495612468) (lf 1368103) (lf 1368103)) (node (lf 936859236700815496) (lf 1130493675819008012) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2105595) (lf 936857583271591944) (lf 2105595) (lf 2105595))) (node (node (lf 1187979) (lf 1117019160485757030) (lf 7305793455477668479024) (lf 1187979)) (node (lf 3154468903) (lf 8486529194683838267446) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322190992) (lf 1130512368859136032) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3277089) (lf 792710506137124876) (lf 3277089) (lf 3277089))) (node (node (lf 12282224791) (lf 1035913683047989276) (lf 127557309071428) (lf 12282224791)) (node (lf 9076653869361651925142) (lf 1026926274868330560) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15369789635) (lf 122058542325822) (lf 15369789635) (lf 15369789635)) (node (lf 3359067) (lf 936839992024809494) (lf 3359067) (lf 3359067))) (node (node (lf 12819095707) (lf 94564040491052) (lf 12819095707) (lf 12819095707)) (node (lf 13356277955) (lf 125351037190230) (lf 13356277955) (lf 13356277955)) (node (lf 61030076833871) (lf 675614716802023432) (lf 61030076833871) (lf 61030076833871)) (node (lf 900805696709787676) (lf 936838893184253984) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 73735) (lf 105562176831552) (lf 101166210547750) (lf 73735)) (node (lf 162730942447652) (lf 864791188308705334) (lf 162730942447652) (lf 162730942447652)) (node (lf 927853687049044106) (lf 1130493676355878932) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 141303889002688) (lf 6051198665889813790732) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1140957193) (lf 85767678754844) (lf 1071984266475061296) (lf 1140957193)) (node (lf 8781505959783715651750) (lf 109956934729786) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106488855) (lf 138003608797220) (lf 48934106488855) (lf 48934106488855)) (node (lf 3440941) (lf 1071978766501003276) (lf 3440941) (lf 3440941))) (node (node (lf 101165137297544) (lf 9150620974244193681436) (lf 14899871832) (lf 101165137297544)) (node (lf 12953559213) (lf 9150620994035402981440) (lf 12953559213) (lf 12953559213)) (node (lf 1062975421309026468) (lf 122059347632202) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3539301) (lf 122058139942934) (lf 3539301) (lf 3539301))) (node (node (lf 106113677910173) (lf 1035922479409578028) (lf 106113677910173) (lf 106113677910173)) (node (lf 112713432342723) (lf 123152416637018) (lf 112713432342723) (lf 112713432342723)) (node (lf 974931) (lf 6272631650169745866760) (lf 974931) (lf 974931)) (node (lf 864785690750451723) (lf 999907979665391648) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 221195) (lf 1026932874287022156) (lf 122059750686758) (lf 221195)) (node (lf 26941055131661) (lf 8486367065097252634678) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 1130500273559961622) (lf 114912724033677) (lf 114912724033677)) (node (lf 3260681) (lf 6493929530858903093260) (lf 3260681) (lf 3260681))) (node (node (lf 7674638256168252833928) (lf 864776894657544220) (lf 114362766786634) (lf 7674638256168252833928)) (node (lf 3691421747) (lf 136347495612474) (lf 3691421747) (lf 3691421747)) (node (lf 12765561280206010400794) (lf 1130507971483648042) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3244351) (lf 7453250299084138692628) (lf 3244351) (lf 3244351))) (node (node (lf 85772310036618) (lf 819749696221659180) (lf 85772310036618) (lf 85772310036618)) (node (lf 105565935550638) (lf 1026930672914874440) (lf 105565935550638) (lf 105565935550638)) (node (lf 9076843046387410583718) (lf 130857453920366) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3482023) (lf 1071984264730230806) (lf 3482023) (lf 3482023))) (node (node (lf 3422871587) (lf 6040272948) (lf 3422871587) (lf 3422871587)) (node (lf 47834058006599) (lf 137999045009434) (lf 47834058006599) (lf 47834058006599)) (node (lf 1126035161941164210) (lf 6494019600652427411464) (lf 1126035161941164210) (lf 1126035161941164210)) (node (lf 9060401204) (lf 7231916400593078714404) (lf 9060401204) (lf 9060401204)))))) (node (node (node (node (node (lf 548869) (lf 136347495333899) (lf 999895885305741348) (lf 548869)) (node (lf 11476967587) (lf 900825483422728244) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 16846028917) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 991351) (lf 7010555456314998652936) (lf 991351) (lf 991351))) (node (node (lf 1400971) (lf 123154362794070) (lf 828759099868315690) (lf 1400971)) (node (lf 1351106279510409228) (lf 900819987072614454) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1062962225558880396) (lf 1130514567211335702) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3260685) (lf 7453178237092054122508) (lf 3260685) (lf 3260685))) (node (node (lf 3422740499) (lf 1026906483658801180) (lf 130855843856494) (lf 3422740499)) (node (lf 3959840787) (lf 136347495645242) (lf 3959840787) (lf 3959840787)) (node (lf 6510321741) (lf 138003608846378) (lf 6510321741) (lf 6510321741)) (node (lf 3440961) (lf 936856484565254164) (lf 3440961) (lf 3440961))) (node (node (lf 15944730714125) (lf 9150404810258172526636) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 8486511190180933402696) (lf 1581121) (lf 1581121)) (node (lf 136904835915977) (lf 6124949611188743929864) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375481) (lf 6493992588950267789338) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1335435) (lf 1116992772206690358) (lf 999907979933827108) (lf 1335435)) (node (lf 6778298373) (lf 1117002666804314164) (lf 6778298373) (lf 6778298373)) (node (lf 114912455614661) (lf 1130514566271811592) (lf 114912455614661) (lf 114912455614661)) (node (lf 1693419988264583256) (lf 1071957875511640072) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7527046280383705464964) (lf 136347495645191) (lf 909828291610361904) (lf 7527046280383705464964)) (node (lf 6936768500368374268044) (lf 100062672371766) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125297862) (lf 137999044771866) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3277079) (lf 999890386136907788) (lf 3277079) (lf 3277079))) (node (node (lf 10537312389) (lf 8486403079600620503068) (lf 114361960693822) (lf 10537312389)) (node (lf 101717107957927) (lf 900825485704495168) (lf 101717107957927) (lf 101717107957927)) (node (lf 123710025113761) (lf 138002266783818) (lf 123710025113761) (lf 123710025113761)) (node (lf 3342667) (lf 7010483406417541988374) (lf 3342667) (lf 3342667))) (node (node (lf 2214846491) (lf 7527172396562072010796) (lf 2214846491) (lf 2214846491)) (node (lf 7121298999747529801888) (lf 1117004865827717196) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15906480301) (lf 8781316786604770230280) (lf 15906480301) (lf 15906480301)) (node (lf 3359103) (lf 8781505947684724785178) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4630814725) (lf 136347495383051) (lf 7231916401692590342182) (lf 4630814725)) (node (lf 127005338427555) (lf 136347495645236) (lf 127005338427555) (lf 127005338427555)) (node (lf 50033081294923) (lf 1130507969470382092) (lf 50033081294923) (lf 50033081294923)) (node (lf 1941693) (lf 114358336815112) (lf 1941693) (lf 1941693))) (node (node (lf 1302667) (lf 6715389547731715719196) (lf 1044943977012838448) (lf 1302667)) (node (lf 7449600047) (lf 1116992771199942710) (lf 7449600047) (lf 7449600047)) (node (lf 5839151171) (lf 138004279853088) (lf 5839151171) (lf 5839151171)) (node (lf 3309863) (lf 909828289194442764) (lf 3309863) (lf 3309863))) (node (node (lf 12416376981) (lf 1035913683048022044) (lf 999910181238816838) (lf 12416376981)) (node (lf 136902151184567) (lf 1026926274868363328) (lf 136902151184567) (lf 136902151184567)) (node (lf 1603345245797105732) (lf 138001863344196) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3539291) (lf 7010555464011580047382) (lf 3539291) (lf 3539291))) (node (node (lf 8191210140627843104918) (lf 1008900880974168108) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161600707) (lf 1035951066443415638) (lf 14161600707) (lf 14161600707)) (node (lf 16040706222) (lf 6493947543058389352456) (lf 16040706222) (lf 16040706222)) (node (lf 1026906486007955484) (lf 7453250305681208459296) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 1237127) (lf 109960223178824) (lf 855775194571587622) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 1008906378532044854) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 1130511268542185492) (lf 1679437) (lf 1679437)) (node (lf 3227907) (lf 7010429357724455305228) (lf 3227907) (lf 3227907))) (node (node (lf 3288604689) (lf 1116978477548339228) (lf 122058542874686) (lf 3288604689)) (node (lf 4362477613) (lf 109958276907066) (lf 4362477613) (lf 4362477613)) (node (lf 66526426882121) (lf 138001058676774) (lf 66526426882121) (lf 66526426882121)) (node (lf 3424565) (lf 7010456383720266088468) (lf 3424565) (lf 3424565))) (node (node (lf 32437539397651) (lf 918828887084269612) (lf 130857454780526) (lf 32437539397651)) (node (lf 35738356244535) (lf 8412634141893413404744) (lf 35738356244535) (lf 35738356244535)) (node (lf 13208400242012121219110) (lf 14899871861) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359083) (lf 1044939577221431318) (lf 3359083) (lf 3359083))) (node (node (lf 15100813469) (lf 900819985864507444) (lf 15100813469) (lf 15100813469)) (node (lf 13758963909) (lf 126450951569498) (lf 13758963909) (lf 13758963909)) (node (lf 13651122103079349665842) (lf 936838891573641224) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 94564040146955) (lf 7305658340891777351716) (lf 94564040146955) (lf 94564040146955))))) (node (node (node (node (lf 548883) (lf 864791188308672523) (lf 891813892295540772) (lf 548883)) (node (lf 12013854883) (lf 1008911876090232884) (lf 12013854883) (lf 12013854883)) (node (lf 927851487757353094) (lf 1130484879457419272) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 974951) (lf 792708307113869320) (lf 974951) (lf 974951))) (node (node (lf 42334217805837) (lf 126450683002891) (lf 1044931881982099498) (lf 42334217805837)) (node (lf 130304007577771) (lf 900819988146356278) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731147) (lf 1130534358420930582) (lf 7449731147) (lf 7449731147)) (node (lf 3211535) (lf 7010483400919983849484) (lf 3211535) (lf 3211535))) (node (node (lf 12013707411) (lf 7527136358968959959068) (lf 15571075256) (lf 12013707411)) (node (lf 29140480991253) (lf 1117015860944044090) (lf 29140480991253) (lf 29140480991253)) (node (lf 123160269275294) (lf 1130507971886301232) (lf 123160269275294) (lf 123160269275294)) (node (lf 3547567) (lf 936859783100186644) (lf 3547567) (lf 3547567))) (node (node (lf 10478164980977407000588) (lf 1008900880973905964) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926222913568) (lf 9150611991234194735176) (lf 175926222913568) (lf 175926222913568)) (node (lf 136355080093896) (lf 7453115184498247565320) (lf 136355080093896) (lf 136355080093896)) (node (lf 3473785) (lf 6272640667264605274138) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1597603) (lf 109960491499578) (lf 114360215863332) (lf 1597603)) (node (lf 125905692565667) (lf 112157300195380) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455614601) (lf 138003608567816) (lf 114912455614601) (lf 114912455614601)) (node (lf 141303956185273) (lf 855758701897170952) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 253969) (lf 1035951068658057312) (lf 127555698294832) (lf 253969)) (node (lf 8707709974640019669132) (lf 1035927976699183158) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085556937) (lf 1130493677161185312) (lf 123709085556937) (lf 123709085556937)) (node (lf 3195163) (lf 765688908372852748) (lf 3195163) (lf 3195163))) (node (node (lf 1237015) (lf 918820091930968092) (lf 127558248546366) (lf 1237015)) (node (lf 135802102669479) (lf 8265060184905422045248) (lf 135802102669479) (lf 135802102669479)) (node (lf 140752589668512) (lf 16846225592) (lf 140752589668512) (lf 140752589668512)) (node (lf 3490125) (lf 6493992586751244533782) (lf 3490125) (lf 3490125))) (node (node (lf 4228112411) (lf 8412616112101741101100) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933327044768) (lf 9150593979034708475980) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 909419) (lf 6272568599774962565128) (lf 909419) (lf 909419)) (node (lf 3473791) (lf 936859783502839834) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13221568645) (lf 105558888153099) (lf 1044931881713664038) (lf 13221568645)) (node (lf 1035927981061849222) (lf 1117015860944044084) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979639883) (lf 138002669076492) (lf 58829979639883) (lf 58829979639883)) (node (lf 210014640652350) (lf 127552476348424) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1433735) (lf 8264916049926136627228) (lf 122059750768688) (lf 1433735)) (node (lf 16040468655) (lf 105559156588602) (lf 16040468655) (lf 16040468655)) (node (lf 14161584277) (lf 792723702222815268) (lf 14161584277) (lf 14161584277)) (node (lf 3195179) (lf 936857583540027404) (lf 3195179) (lf 3195179))) (node (node (lf 10805747849) (lf 8486511165991677591580) (lf 122059078959174) (lf 10805747849)) (node (lf 34638576115755) (lf 8412724209487914467392) (lf 34638576115755) (lf 34638576115755)) (node (lf 128108474425541) (lf 138002669551686) (lf 128108474425541) (lf 128108474425541)) (node (lf 3440993) (lf 936845489583030294) (lf 3440993) (lf 3440993))) (node (node (lf 53330676293661) (lf 1116987273641672748) (lf 53330676293661) (lf 53330676293661)) (node (lf 8338874188302428700867) (lf 125351439925334) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 24696963120) (lf 693629115311538184) (lf 24696963120) (lf 24696963120)) (node (lf 85769020735499) (lf 855785095008075808) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 4899086345) (lf 109960223342664) (lf 7305793449980110340134) (lf 4899086345)) (node (lf 96218878664867) (lf 1116992771199549494) (lf 96218878664867) (lf 96218878664867)) (node (lf 1495245658989871172) (lf 138003608666132) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 3318163) (lf 666609716570521612) (lf 3318163) (lf 3318163))) (node (node (lf 14026940557) (lf 7527091322972686172188) (lf 107764488273988) (lf 14026940557)) (node (lf 106114751766673) (lf 1026932871938015290) (lf 106114751766673) (lf 106114751766673)) (node (lf 1549304248486510664) (lf 138002669289510) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3424567) (lf 936836693355659284) (lf 3424567) (lf 3424567))) (node (node (lf 85231410240267290920763402) (lf 1026915279751774252) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592311) (lf 109957203279944) (lf 4362592311) (lf 4362592311)) (node (lf 131407277777063) (lf 130855843307630) (lf 131407277777063) (lf 131407277777063)) (node (lf 3506539) (lf 999907978994302998) (lf 3506539) (lf 3506539))) (node (node (lf 15101075617) (lf 1008906378532012084) (lf 15101075617) (lf 15101075617)) (node (lf 15369609413) (lf 9150612004428334268512) (lf 15369609413) (lf 15369609413)) (node (lf 2023603) (lf 6494001586253917896712) (lf 2023603) (lf 2023603)) (node (lf 1116987274916986924) (lf 828755800930730020) (lf 1116987274916986924) (lf 1116987274916986924))))) (node (node (node (node (lf 1138821) (lf 100064618528822) (lf 127555698196516) (lf 1138821)) (node (lf 8338730055520019054755) (lf 1116998268757737524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035941177349128326) (lf 1130493675550572552) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7986798647) (lf 855785093397463048) (lf 7986798647) (lf 7986798647))) (node (node (lf 95118293082253) (lf 136347495612427) (lf 122058140106794) (lf 95118293082253)) (node (lf 130303739125901) (lf 8412634131997808754742) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966989007) (lf 1130496975293464602) (lf 14966989007) (lf 14966989007)) (node (lf 3326223) (lf 7305649320498383061004) (lf 3326223) (lf 3326223))) (node (node (lf 14161207443) (lf 8412580074508629049372) (lf 936856487383826494) (lf 14161207443)) (node (lf 1387172460461588500) (lf 1117019159478976570) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14966964382) (lf 138002669371440) (lf 14966964382) (lf 14966964382)) (node (lf 3162439) (lf 1071971070456479764) (lf 3162439) (lf 3162439))) (node (node (lf 88521223348365) (lf 7379562415175108132908) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691389089) (lf 1008918473160179788) (lf 106115691389089) (lf 106115691389089)) (node (lf 61030076604459) (lf 5903624711100845686792) (lf 61030076604459) (lf 61030076604459)) (node (lf 3219847) (lf 7010528444612839030810) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 9328869434) (lf 122056797257764) (lf 1409359877)) (node (lf 1026915284114751620) (lf 125351037157428) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595131529) (lf 1130485979237498892) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905708339384) (lf 936856483759947784) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 385035) (lf 1035953267681312868) (lf 855780692129726512) (lf 385035)) (node (lf 3288719399) (lf 8486511180285328752694) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322191048) (lf 138001058627616) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3178785) (lf 7305703363693911605260) (lf 3178785) (lf 3178785))) (node (node (lf 10256777044239291965446) (lf 918820093004709916) (lf 999910181104599108) (lf 10256777044239291965446)) (node (lf 135802505322647) (lf 9150503900445091135552) (lf 135802505322647) (lf 135802505322647)) (node (lf 7181475939) (lf 1130514569895690302) (lf 7181475939) (lf 7181475939)) (node (lf 3277145) (lf 999889287296352278) (lf 3277145) (lf 3277145))) (node (node (lf 12819112095) (lf 8265060173910305767468) (lf 12819112095) (lf 12819112095)) (node (lf 5033730115) (lf 1035940071595622476) (lf 5033730115) (lf 5033730115)) (node (lf 909391) (lf 7305586267904576503816) (lf 909391) (lf 909391)) (node (lf 85770967089180) (lf 6125057710773940551712) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 11074183301) (lf 1026926277217255488) (lf 891813892429758502) (lf 11074183301)) (node (lf 2617548809) (lf 126450951569460) (lf 2617548809) (lf 2617548809)) (node (lf 99740291233317385855918090) (lf 1130485979774369812) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 17249018081) (lf 5534689831825006821388) (lf 17249018081) (lf 17249018081))) (node (node (lf 1695919) (lf 85765799706652) (lf 127555160703024) (lf 1695919)) (node (lf 12819226791) (lf 105560230330426) (lf 12819226791) (lf 12819226791)) (node (lf 14094467220) (lf 1130512369127571492) (lf 14094467220) (lf 14094467220)) (node (lf 3326251) (lf 114358605250572) (lf 3326251) (lf 3326251))) (node (node (lf 828750302433935496) (lf 1026906484061798428) (lf 1071984267951456326) (lf 828750302433935496)) (node (lf 1414164371814629402) (lf 1026926275271098432) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1062977070778040516) (lf 138004280164422) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3391845) (lf 8781442895090918227990) (lf 3391845) (lf 3391845))) (node (node (lf 87046201075363972919820304) (lf 8486529189186280128556) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 11953832472922519257092) (lf 136347495776342) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 958547) (lf 6493974564656153624584) (lf 958547) (lf 958547)) (node (lf 819749699241558060) (lf 936853186835628064) (lf 819749699241558060) (lf 819749699241558060)))) (node (node (node (lf 900799099506311300) (lf 112156226453515) (lf 999907980068044838) (lf 900799099506311300)) (node (lf 95668988559498) (lf 864791190053584950) (lf 95668988559498) (lf 95668988559498)) (node (lf 114912724082829) (lf 1130493676490096662) (lf 114912724082829) (lf 114912724082829)) (node (lf 3178761) (lf 6051207673089068548108) (lf 3178761) (lf 3178761))) (node (node (lf 11879587985) (lf 8412535038512355262492) (lf 122059079745606) (lf 11879587985)) (node (lf 105564995960976) (lf 123151745466426) (lf 105564995960976) (lf 105564995960976)) (node (lf 1558296054712647754) (lf 1130534359494672422) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 3473723) (lf 6494001592850987663380) (lf 3473723) (lf 3473723))) (node (node (lf 711654513434574986) (lf 7084369473998944649260) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691372719) (lf 109958277021768) (lf 106115691372719) (lf 106115691372719)) (node (lf 9076870068535266394310) (lf 16846225630) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408241) (lf 122059750555670) (lf 3408241) (lf 3408241))) (node (node (lf 2617548835) (lf 1116992771199516724) (lf 2617548835) (lf 2617548835)) (node (lf 8412634141899923931268) (lf 1117018059967381604) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859795) (lf 747672310840082440) (lf 1859795) (lf 1859795)) (node (lf 105557411659787) (lf 1044928583044513828) (lf 105557411659787) (lf 105557411659787))))) (node (node (node (node (lf 1204359) (lf 1008906381149601846) (lf 999906880422182948) (lf 1204359)) (node (lf 3020201989) (lf 1008916274136809524) (lf 3020201989) (lf 3020201989)) (node (lf 48933166964745) (lf 138001058430984) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781943) (lf 114361558433800) (lf 16577781943) (lf 16577781943))) (node (node (lf 112711552835717) (lf 126450683035659) (lf 1071984266072408106) (lf 112711552835717)) (node (lf 103915728511117) (lf 100061598629942) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714443) (lf 1130511268944838682) (lf 16040714443) (lf 16040714443)) (node (lf 3227925) (lf 1044925282898968588) (lf 3227925) (lf 3227925))) (node (node (lf 10182836931262867980292) (lf 900805693153017884) (lf 891817185730150462) (lf 10182836931262867980292)) (node (lf 34638307581975) (lf 900825484630753344) (lf 34638307581975) (lf 34638307581975)) (node (lf 193520556802080) (lf 1071953476190060592) (lf 193520556802080) (lf 193520556802080)) (node (lf 3342663) (lf 7010456384819777716246) (lf 3342663) (lf 3342663))) (node (node (lf 846764701413228684) (lf 8412580083304722071596) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115557171361) (lf 1008918473160212556) (lf 106115557171361) (lf 106115557171361)) (node (lf 1630363545428901930) (lf 7305577260705321746440) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3441021) (lf 114361558581274) (lf 3441021) (lf 3441021)))) (node (node (node (lf 2483134469) (lf 9060565050) (lf 1071984265669754916) (lf 2483134469)) (node (lf 3691307043) (lf 123151745499188) (lf 3691307043) (lf 3691307043)) (node (lf 1044945627757707400) (lf 1130494775330652172) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2056429) (lf 999907978054778888) (lf 2056429) (lf 2056429))) (node (node (lf 1187975) (lf 136348502524010) (lf 882802289893998640) (lf 1187975)) (node (lf 4228243499) (lf 1026920777712959542) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322158224) (lf 1130514567882424352) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3162407) (lf 999895883695128588) (lf 3162407) (lf 3162407))) (node (node (lf 100615985488019) (lf 85769021210652) (lf 122058944741444) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 1035933474257289280) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15369789603) (lf 138003609010238) (lf 15369789603) (lf 15369789603)) (node (lf 3391835) (lf 747680007421476886) (lf 3391835) (lf 3391835))) (node (node (lf 14966579355) (lf 1026915279752052780) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 126450683035734) (lf 13624713411) (lf 13624713411)) (node (lf 7449960527) (lf 999881589775319048) (lf 7449960527) (lf 7449960527)) (node (lf 85770967367708) (lf 999889287967440928) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 188423) (lf 105560230330379) (lf 122058140074022) (lf 188423)) (node (lf 162730271342600) (lf 900819985864540214) (lf 162730271342600) (lf 162730271342600)) (node (lf 927853687049044106) (lf 1130494775867523092) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3162371) (lf 6124985642184786214924) (lf 3162371) (lf 3162371))) (node (node (lf 2214731789) (lf 85767947190300) (lf 891817192172601406) (lf 2214731789)) (node (lf 1450033) (lf 109957203165242) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 1071946879120293924) (lf 47834326425623) (lf 47834326425623)) (node (lf 3457325) (lf 1071984264059142156) (lf 3457325) (lf 3457325))) (node (node (lf 101165808402568) (lf 1116978477548781596) (lf 15570960472) (lf 101165808402568)) (node (lf 12953559197) (lf 1116998268758081600) (lf 12953559197) (lf 12953559197)) (node (lf 1062977070777794724) (lf 138003609108554) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3359079) (lf 1071957876451164182) (lf 3359079) (lf 3359079))) (node (node (lf 12953329823) (lf 9150620983040286703660) (lf 12953329823) (lf 12953329823)) (node (lf 13490495683) (lf 1117015860944044122) (lf 13490495683) (lf 13490495683)) (node (lf 974899) (lf 6493992579054663139336) (lf 974899) (lf 974899)) (node (lf 900814492534374444) (lf 1044943975939096608) (lf 900814492534374444) (lf 900814492534374444)))) (node (node (node (lf 352267) (lf 1035940073541779532) (lf 127557308825638) (lf 352267)) (node (lf 24741897609229) (lf 864791191127326774) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 138001058545686) (lf 130305886822541) (lf 130305886822541)) (node (lf 3326217) (lf 936831195260567564) (lf 3326217) (lf 3326217))) (node (node (lf 1204243) (lf 900805692213379100) (lf 122059348181066) (lf 1204243)) (node (lf 3959857203) (lf 123151745499194) (lf 3959857203) (lf 3959857203)) (node (lf 1558295504352788506) (lf 1130511270018580522) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277119) (lf 936845489448812564) (lf 3277119) (lf 3277119))) (node (node (lf 86871821664394) (lf 8264961094718503436332) (lf 86871821664394) (lf 86871821664394)) (node (lf 105565935550622) (lf 1035937872303833160) (lf 105565935550622) (lf 105565935550622)) (node (lf 9076870068535266164902) (lf 138004683096174) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539313) (lf 828750302701420570) (lf 3539313) (lf 3539313))) (node (node (lf 6644097059) (lf 123151745237044) (lf 6644097059) (lf 6644097059)) (node (lf 56630687899719) (lf 137999716098084) (lf 56630687899719) (lf 56630687899719)) (node (lf 991349) (lf 828755799051681800) (lf 991349) (lf 991349)) (node (lf 9060433972) (lf 7305703376888051138596) (lf 9060433972) (lf 9060433972)))))) (node (node (node (node (node (lf 155659) (lf 136348770959412) (lf 1044931881579446308) (lf 155659)) (node (lf 12013838499) (lf 918839882200645684) (lf 12013838499) (lf 12013838499)) (node (lf 113812943986883) (lf 16846143605) (lf 113812943986883) (lf 113812943986883)) (node (lf 8121147495) (lf 7231916385199915925512) (lf 8121147495) (lf 8121147495))) (node (node (lf 1663115) (lf 123154631229526) (lf 7305703380186586021930) (lf 1663115)) (node (lf 97318390292645) (lf 8265042165009354391606) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062963875027648652) (lf 138002669158422) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3293453) (lf 936833394283855884) (lf 3293453) (lf 3293453))) (node (node (lf 82814444134824463330082835) (lf 85769020981276) (lf 14899675224) (lf 82814444134824463330082835)) (node (lf 12282388643) (lf 1026943867054456890) (lf 12282388643) (lf 12282388643)) (node (lf 6510321693) (lf 138004279935018) (lf 6510321693) (lf 6510321693)) (node (lf 3473729) (lf 936857584076898324) (lf 3473729) (lf 3473729))) (node (node (lf 51129237069845) (lf 864785690750566444) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738356162593) (lf 1008916274808094792) (lf 35738356162593) (lf 35738356162593)) (node (lf 136904835899593) (lf 6272523563778688778248) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408249) (lf 7010501423015074758682) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597579) (lf 105557411708935) (lf 1044943976207532068) (lf 1597579)) (node (lf 29140078338053) (lf 112156226453556) (lf 29140078338053) (lf 29140078338053)) (node (lf 128106595147973) (lf 138002669043720) (lf 128106595147973) (lf 128106595147973)) (node (lf 206716307144792) (lf 7231979435594699227144) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 7527046286980976582794) (lf 136348502523994) (lf 114361558761520) (lf 7527046286980976582794)) (node (lf 8707709976289488486564) (lf 1116992771199778870) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858317001) (lf 138003608715290) (lf 114912858317001) (lf 114912858317001)) (node (lf 3293463) (lf 828755799320117260) (lf 3293463) (lf 3293463))) (node (node (lf 1286293) (lf 900805694495195164) (lf 122059750883390) (lf 1286293)) (node (lf 105015777091751) (lf 9150485886046581620800) (lf 105015777091751) (lf 105015777091751)) (node (lf 141302345375905) (lf 16846028984) (lf 141302345375905) (lf 141302345375905)) (node (lf 3375437) (lf 999887088273063958) (lf 3375437) (lf 3375437))) (node (node (lf 2214846487) (lf 900814489246040108) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933595545776) (lf 8412724216084984234060) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 130307430383788) (lf 5682272789415183171592) (lf 130307430383788) (lf 130307430383788)) (node (lf 3383707) (lf 936857584479551514) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9463472261) (lf 900825487650652224) (lf 7305703377987562766374) (lf 9463472261)) (node (lf 127005875298467) (lf 1026943867054456884) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829174317131) (lf 1130511268005314572) (lf 58829174317131) (lf 58829174317131)) (node (lf 140754267504828) (lf 122059750440968) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 1433739) (lf 7379472334386467536924) (lf 8781541988576371720240) (lf 1433739)) (node (lf 11879702699) (lf 900825483422728250) (lf 11879702699) (lf 11879702699)) (node (lf 5839151123) (lf 1130534359092019232) (lf 5839151123) (lf 5839151123)) (node (lf 3408169) (lf 114361558466572) (lf 3408169) (lf 3408169))) (node (node (lf 10805764233) (lf 85769021243420) (lf 114362497564742) (lf 10805764233)) (node (lf 16711622839) (lf 1035933474257322048) (lf 16711622839) (lf 16711622839)) (node (lf 1603345245797105700) (lf 138003609059396) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3318163) (lf 7231916392896497319958) (lf 3318163) (lf 3318163))) (node (node (lf 1318945) (lf 1026915279752085548) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 123152416637014) (lf 15235342531) (lf 15235342531)) (node (lf 131407076245678) (lf 7010456377123196321800) (lf 131407076245678) (lf 131407076245678)) (node (lf 1026906486276390940) (lf 828759099197227040) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 1368199) (lf 109960491647048) (lf 999903582021468198) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 1026920777309962294) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 1130512368053829652) (lf 42336231399437) (lf 42336231399437)) (node (lf 3252619) (lf 7231790286609372577804) (lf 3252619) (lf 3252619))) (node (node (lf 9731940489) (lf 819740897981153308) (lf 1071961177267748926) (lf 9731940489)) (node (lf 532529) (lf 1117002666804314170) (lf 532529) (lf 532529)) (node (lf 66526963769417) (lf 1130507971215212582) (lf 66526963769417) (lf 66526963769417)) (node (lf 3473717) (lf 936833394820726804) (lf 3473717) (lf 3473717))) (node (node (lf 50029725442067) (lf 94563771777068) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356244527) (lf 8486421118188385828936) (lf 35738356244527) (lf 35738356244527)) (node (lf 13208400242012120989734) (lf 16846143696) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3391851) (lf 8781505945485701529622) (lf 3391851) (lf 3391851))) (node (node (lf 106113677893777) (lf 918834384642424884) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907840344261) (lf 1117019159478976602) (lf 125907840344261) (lf 125907840344261)) (node (lf 2056439) (lf 738665111585325064) (lf 2056439) (lf 2056439)) (node (lf 1026915282369413164) (lf 936839992964333604) (lf 1026915282369413164) (lf 1026915282369413164))))) (node (node (node (node (lf 548899) (lf 900819990092513334) (lf 114361558663204) (lf 548899)) (node (lf 15235080355) (lf 1026926274868150324) (lf 15235080355) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 1130485978969063432) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 974935) (lf 999895883426693128) (lf 974935) (lf 974935))) (node (node (lf 80999653353768227677749252) (lf 126453166162006) (lf 855785095679164458) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 9150485880549023481910) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 1130491477735243802) (lf 7449731143) (lf 7449731143)) (node (lf 3244303) (lf 936836692818788364) (lf 3244303) (lf 3244303))) (node (node (lf 14161191059) (lf 864776896133988380) (lf 130856783380590) (lf 14161191059)) (node (lf 1387172460461703204) (lf 125351439925306) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15034212510) (lf 1130511270421233712) (lf 15034212510) (lf 15034212510)) (node (lf 3178821) (lf 114359142121492) (lf 3178821) (lf 3178821))) (node (node (lf 10478164982626875768844) (lf 1026915279751823404) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 106115691421881) (lf 1035937872572366920) (lf 106115691421881) (lf 106115691421881)) (node (lf 136355080077512) (lf 936825697433911304) (lf 136355080077512) (lf 136355080077512)) (node (lf 3506553) (lf 828753601236353050) (lf 3506553) (lf 3506553)))) (node (node (node (lf 7158066364012550996100) (lf 9060401210) (lf 122059750670372) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 1117004865827602484) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595147913) (lf 138004279656456) (lf 128106595147913) (lf 128106595147913)) (node (lf 140754200477928) (lf 999903580008202248) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 385041) (lf 123154362876000) (lf 1071957878195994672) (lf 385041)) (node (lf 8707709976289488437388) (lf 100062672404534) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724066449) (lf 1130494776672829472) (lf 114912724066449) (lf 114912724066449)) (node (lf 3244315) (lf 999892585160196108) (lf 3244315) (lf 3244315))) (node (node (lf 10256632915856606773254) (lf 8265060165114212745244) (lf 1071984267414585406) (lf 10256632915856606773254)) (node (lf 105015642841239) (lf 8412634137495366893632) (lf 105015642841239) (lf 105015642841239)) (node (lf 1153045214564843680) (lf 138004682702958) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3408215) (lf 7010501420816051503126) (lf 3408215) (lf 3408215))) (node (node (lf 4228112407) (lf 8486403088396713525292) (lf 4228112407) (lf 4228112407)) (node (lf 9445602263833815416992) (lf 8486529206778466173004) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7449960527) (lf 6493929528659879837704) (lf 7449960527) (lf 7449960527)) (node (lf 3506559) (lf 114359544774682) (lf 3506559) (lf 3506559)))) (node (node (node (lf 10000375941) (lf 105559156588551) (lf 8781442903887011250214) (lf 10000375941)) (node (lf 1035927981531652230) (lf 1035953265466703924) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829979607107) (lf 122055186882572) (lf 58829979607107) (lf 58829979607107)) (node (lf 25636552766) (lf 1071931485487562760) (lf 25636552766) (lf 25636552766))) (node (node (lf 1695879) (lf 8412490002516081475612) (lf 127557308907568) (lf 1695879)) (node (lf 11745452199) (lf 1008911876090232890) (lf 11745452199) (lf 11745452199)) (node (lf 1720516) (lf 1130500274499485732) (lf 1720516) (lf 1720516)) (node (lf 3244331) (lf 1044943974596919308) (lf 3244331) (lf 3244331))) (node (node (lf 12416458901) (lf 1008892085552283676) (lf 127556637098054) (lf 12416458901)) (node (lf 34638576115739) (lf 1008911876761583680) (lf 34638576115739) (lf 34638576115739)) (node (lf 130307766132933) (lf 138001997561926) (lf 130307766132933) (lf 130307766132933)) (node (lf 3490145) (lf 792716003695263766) (lf 3490145) (lf 3490145))) (node (node (lf 53330676293649) (lf 8412724198492798189612) (lf 53330676293649) (lf 53330676293649)) (node (lf 1613893) (lf 1117018059967332438) (lf 1613893) (lf 1613893)) (node (lf 24696963120) (lf 999883788798607368) (lf 24696963120) (lf 24696963120)) (node (lf 1116978478555529244) (lf 909828290536620064) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 9740205138888510980100) (lf 109960491778120) (lf 882796792335859750) (lf 9740205138888510980100)) (node (lf 783720904639398026) (lf 7379562420672666271798) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1495245658989871116) (lf 1130534358286712852) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 3449251) (lf 999880490532110348) (lf 3449251) (lf 3449251))) (node (node (lf 10805715081) (lf 819740899860201500) (lf 122058945527876) (lf 10805715081)) (node (lf 864788446912544912) (lf 112157300195386) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1549304248956297288) (lf 138003608813606) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3359035) (lf 6125057704176870785044) (lf 3359035) (lf 3359035))) (node (node (lf 85232590831888008332066826) (lf 94565113954348) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228341815) (lf 1008916274136924232) (lf 4228341815) (lf 4228341815)) (node (lf 135805324288167) (lf 138004682899566) (lf 135805324288167) (lf 135805324288167)) (node (lf 3539307) (lf 1044943975268007958) (lf 3539307) (lf 3539307))) (node (node (lf 123708011454609) (lf 1026920777309929524) (lf 123708011454609) (lf 123708011454609)) (node (lf 13758931077) (lf 1117015860944126048) (lf 13758931077) (lf 13758931077)) (node (lf 2056419) (lf 828753600028393480) (lf 2056419) (lf 2056419)) (node (lf 100064618266676) (lf 7305676355290286866468) (lf 100064618266676) (lf 100064618266676))))) (node (node (node (node (lf 1204357) (lf 100061329932299) (lf 1071957877390688292) (lf 1204357)) (node (lf 1351717) (lf 918844280247222324) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1130494775062216712) (lf 1646665) (lf 1646665)) (node (lf 7986667575) (lf 882806691161735176) (lf 7986667575) (lf 7986667575))) (node (node (lf 112711552868493) (lf 123151745499147) (lf 7453340383171314171946) (lf 112711552868493)) (node (lf 103915728511141) (lf 8486421108292781178934) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040730831) (lf 1130500273828397082) (lf 16040730831) (lf 16040730831)) (node (lf 3424531) (lf 7453223273088327909388) (lf 3424531) (lf 3424531))) (node (node (lf 14161240211) (lf 8486367050803601473564) (lf 882809986475393086) (lf 14161240211)) (node (lf 1499191) (lf 136347495776314) (lf 1499191) (lf 1499191)) (node (lf 1843297) (lf 122057602801712) (lf 1843297) (lf 1843297)) (node (lf 3211591) (lf 122055723515924) (lf 3211591) (lf 3211591))) (node (node (lf 103914654638221) (lf 864785692227010604) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691323553) (lf 1035940071327055948) (lf 106115691323553) (lf 106115691323553)) (node (lf 58830516477995) (lf 6051198663690790535176) (lf 58830516477995) (lf 58830516477995)) (node (lf 3375485) (lf 7453250302382673575962) (lf 3375485) (lf 3375485)))) (node (node (node (lf 2483101701) (lf 123154631229498) (lf 127554355396644) (lf 2483101701)) (node (lf 125355399856260) (lf 126450683002932) (lf 125355399856260) (lf 125355399856260)) (node (lf 128107132035209) (lf 1130488178260787212) (lf 128107132035209) (lf 128107132035209)) (node (lf 140754200363192) (lf 999906878543134728) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 647215) (lf 1117018060974129252) (lf 999903582692556848) (lf 647215)) (node (lf 4228259887) (lf 1008906379203444790) (lf 4228259887) (lf 4228259887)) (node (lf 8265082710607389065360) (lf 1130507970812559392) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3211553) (lf 7453277316283856453644) (lf 3211553) (lf 3211553))) (node (node (lf 84023517546408279781031942) (lf 9150503880653881835548) (lf 114362363347012) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 105559156768832) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7181492323) (lf 138002669486142) (lf 7181492323) (lf 7181492323)) (node (lf 3293529) (lf 6494001593950499291158) (lf 3293529) (lf 3293529))) (node (node (lf 14966595743) (lf 8412634126500250615852) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 9150621000632472748108) (lf 5033746499) (lf 5033746499)) (node (lf 909359) (lf 7453160220494521352200) (lf 909359) (lf 909359)) (node (lf 819740903148535836) (lf 6493992592248802672672) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 13221666949) (lf 1035933476472012864) (lf 909828290939273254) (lf 13221666949)) (node (lf 3288653833) (lf 1117019159478976564) (lf 3288653833) (lf 3288653833)) (node (lf 99740291233317385788735498) (lf 1130488178797658132) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17249018049) (lf 5682263784414951669772) (lf 17249018049) (lf 17249018049))) (node (node (lf 7600842271574581133446) (lf 864776894657495068) (lf 1071953475720118320) (lf 7600842271574581133446)) (node (lf 16040452263) (lf 1116998268757737530) (lf 16040452263) (lf 16040452263)) (node (lf 1605780) (lf 1130514568150859812) (lf 1605780) (lf 1605780)) (node (lf 3375405) (lf 122059750473740) (lf 3375405) (lf 3375405))) (node (node (lf 87970997764232) (lf 9150611967044938924060) (lf 122059750981706) (lf 87970997764232)) (node (lf 1414164371814563866) (lf 9150611986836148224064) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1062977070778040484) (lf 1130534361642156102) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3424613) (lf 855785094336987158) (lf 3424613) (lf 3424613))) (node (node (lf 10625756967207516225552) (lf 1026915280154820652) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 97926681079912863791333380) (lf 1026943867054456922) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 958515) (lf 936836692550352904) (lf 958515) (lf 958515)) (node (lf 819749693805658123) (lf 999903581618815008) (lf 819749693805658123) (lf 819749693805658123)))) (node (node (node (lf 1138699) (lf 112159514902604) (lf 1044943976341749798) (lf 1138699)) (node (lf 1417261) (lf 8265006136212335362102) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 1130494776001740822) (lf 112713566560397) (lf 112713566560397)) (node (lf 3211529) (lf 6124994649384040972300) (lf 3211529) (lf 3211529))) (node (node (lf 14027071633) (lf 8486322014807327686684) (lf 127556637884486) (lf 14027071633)) (node (lf 105564995944592) (lf 126450683002938) (lf 105564995944592) (lf 105564995944592)) (node (lf 1558296054712647706) (lf 1130500274902138922) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 3506491) (lf 828753600833699860) (lf 3506491) (lf 3506491))) (node (node (lf 711654513434574986) (lf 7379517379178834346028) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691372703) (lf 1117002666804428872) (lf 106115691372703) (lf 106115691372703)) (node (lf 9076870068535266394278) (lf 130856782831726) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3441009) (lf 122055857733654) (lf 3441009) (lf 3441009))) (node (node (lf 2885984291) (lf 105557411708980) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 1117019159479009382) (lf 1630279) (lf 1630279)) (node (lf 1859763) (lf 999890385868472328) (lf 1859763) (lf 1859763)) (node (lf 109960223064116) (lf 828759099465662500) (lf 109960223064116) (lf 109960223064116))))) (node (node (node (node (lf 1335431) (lf 1026920779659116598) (lf 8781532974780047196196) (lf 1335431)) (node (lf 6778363941) (lf 1026930672914726964) (lf 6778363941) (lf 6778363941)) (node (lf 48933166948361) (lf 1130507969201946632) (lf 48933166948361) (lf 48933166948361)) (node (lf 2039929) (lf 101164197281800) (lf 2039929) (lf 2039929))) (node (node (lf 112711552966797) (lf 126453166162010) (lf 855785096081817648) (lf 112711552966797)) (node (lf 130304007577741) (lf 1008906378532274230) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972615) (lf 1130512368456482842) (lf 14966972615) (lf 14966972615)) (node (lf 3162391) (lf 8781388846397831544844) (lf 3162391) (lf 3162391))) (node (node (lf 1243008891726479364) (lf 900805693421453340) (lf 999907981678657598) (lf 1243008891726479364)) (node (lf 65425170161687) (lf 8265042170506912530496) (lf 65425170161687) (lf 65425170161687)) (node (lf 193520556769312) (lf 1130534360165761072) (lf 193520556769312) (lf 193520556769312)) (node (lf 3457353) (lf 936833394954944534) (lf 3457353) (lf 3457353))) (node (node (lf 846763051944411276) (lf 8486367059599694495788) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115288670369) (lf 1026932871938129996) (lf 106115288670369) (lf 106115288670369)) (node (lf 1630361895557480490) (lf 936830095480487944) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3473789) (lf 122058139975706) (lf 3473789) (lf 3473789)))) (node (node (node (lf 4630618117) (lf 7114014731) (lf 828755801064947750) (lf 4630618117)) (node (lf 6912663591) (lf 125351037190196) (lf 6912663591) (lf 6912663591)) (node (lf 1044949476249747592) (lf 1130496974353940492) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2056381) (lf 1044943974328483848) (lf 2056381) (lf 2056381))) (node (node (lf 1302673) (lf 136347495776267) (lf 936857585955946544) (lf 1302673)) (node (lf 7449468971) (lf 9150611981338590085174) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229187940496) (lf 138002669240352) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3211559) (lf 1044931879968833548) (lf 3211559) (lf 3211559))) (node (node (lf 819742003734659206) (lf 1116978477548617756) (lf 127556502880324) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 105560230510656) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15504007363) (lf 138004280098878) (lf 15504007363) (lf 15504007363)) (node (lf 3440987) (lf 999890386807996438) (lf 3440987) (lf 3440987))) (node (node (lf 12819095703) (lf 1035922479141011500) (lf 12819095703) (lf 12819095703)) (node (lf 14161584323) (lf 7114276950) (lf 14161584323) (lf 14161584323)) (node (lf 7449927759) (lf 8781325793804024987656) (lf 7449927759) (lf 7449927759)) (node (lf 85767678558219) (lf 6494001599448057430048) (lf 85767678558219) (lf 85767678558219)))) (node (node (node (lf 319495) (lf 1116998269764829248) (lf 127555698212902) (lf 319495)) (node (lf 162730942431240) (lf 918834384642457654) (lf 162730942431240) (lf 162730942431240)) (node (lf 113263389532298) (lf 1130496974890811412) (lf 113263389532298) (lf 113263389532298)) (node (lf 3187075) (lf 6272559594774731063308) (lf 3187075) (lf 3187075))) (node (node (lf 3288473613) (lf 1008892084880834588) (lf 909831590682116158) (lf 3288473613)) (node (lf 4362477615) (lf 1008916274136809530) (lf 4362477615) (lf 4362477615)) (node (lf 12618104419007622332438) (lf 1130534359360454692) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3522861) (lf 936831195797438484) (lf 3522861) (lf 3522861))) (node (node (lf 101165808386184) (lf 819749693805723692) (lf 15571075280) (lf 101165808386184)) (node (lf 12684992669) (lf 918844280918343752) (lf 12684992669) (lf 12684992669)) (node (lf 1892455) (lf 1130534361910591562) (lf 1892455) (lf 1892455)) (node (lf 3408231) (lf 7305766419586253045782) (lf 3408231) (lf 3408231))) (node (node (lf 15100813471) (lf 1116987273641803820) (lf 15100813471) (lf 15100813471)) (node (lf 13758931139) (lf 1035953265466703962) (lf 13758931139) (lf 13758931139)) (node (lf 811091) (lf 828752500516749320) (lf 811091) (lf 811091)) (node (lf 900814492802809900) (lf 122056528822304) (lf 900814492802809900) (lf 900814492802809900)))) (node (node (node (lf 614411) (lf 112157300195339) (lf 122056931475494) (lf 614411)) (node (lf 26941055082509) (lf 9150449851752004452406) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062963875027697860) (lf 1130507970141470742) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3178765) (lf 6272586616372495335436) (lf 3178765) (lf 3178765))) (node (node (lf 1543675923) (lf 918820090991296540) (lf 13960151128) (lf 1543675923)) (node (lf 3557187603) (lf 125351037190202) (lf 3557187603) (lf 3557187603)) (node (lf 6510321755) (lf 1130512369530224682) (lf 6510321755) (lf 6510321755)) (node (lf 3350935) (lf 1044931880505704468) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 8412535047308448284716) (lf 1286173) (lf 1286173)) (node (lf 105565935485086) (lf 109958277054536) (lf 105565935485086) (lf 105565935485086)) (node (lf 9076870067985174806694) (lf 5460866824533992112136) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359091) (lf 7010483408616565243930) (lf 3359091) (lf 3359091))) (node (node (lf 3422904355) (lf 126450682773556) (lf 3422904355) (lf 3422904355)) (node (lf 98530627489893313900199942) (lf 138000118751274) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 958565) (lf 7453250292487068925960) (lf 958565) (lf 958565)) (node (lf 125353386082356) (lf 7453277329477995986980) (lf 125353386082356) (lf 125353386082356)))))))
set_option maxRecDepth 524288 in
private def p37093 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ade2d68b12a56b18fc0a392b38286066a958c63f008e01240cf51cd89224732957c48d091e352a956c68f01714aae05c84010d1e4aa63c18718a54f017c0308ce8a54b07cc13a51cd81024732951c07b00fa325c67b92a1a4360b4494fc02904e94a761688274a52b49bc6595245834a069c64b924518f548b6246848f1a26479c6884d0ba3ce354a110c22124da492c328922d19f21944110922d05aa18fc31d8d0b075e4a6c1bf5289820619a2685cd0b0ca20884916926d05aa06d49448c42a51b012c8e0528980ce09ec944929501ee349a944c0870fd616546924d0b8ca208849168d0aa4ff021c24880d6a45b49b492582d500ce0c9c92b83830492031406981a3038600b40f9820308c649fc68c805d1a0a3574944827904f630ea110c2d500ce0884101928d245a4a6e0e18d2a8cd319a405c52998f061a8a94bc6a30f061a3a334c6690d2148b616a922d0102019c94ac0d71a4e125469552938b2a3212948c07b00fa3252943c0e3184d089602882308443088411252858102065491f52818f261a7a112c2d507060c9c9438047250908860e1928119b5087610e8225044225b2940c1c325023462945c0b92487490c33a52818ca20b54040927d25024a2c0fb81b5037e070c0d180d300ce09e4946808118fa349c02e9289239a3492947c2d500ce4a361938248a5170b540338249064e33e2940c63f0c7a0b54040927d054e194400c8029005a494c94380bf01a6068c0e181b50142118c0cd8d0503e64a0402e8cdb1a32096413c92891a4a05446125289857e01f4246859504ce1b34331868d0172039466152878c7e18f416a808124fa0a9c31d837f07060c9c91683af03c60282942ccd12507342c12c8c1ca5030b5493f8383064e0ccc63e527f838606fc644522d8c7e18ec05f80e9245949f610582749a9307dc03e847b08ea35246af8045076a004293dc223178549e61c99277864e0dea93ac435099d19a633486a5025d49ce1c2831706f549c60d5812ea4df064492c46bd8f261af2936c63f0c7a0aac157808505a249a2935c2af24d3081413a52678936145238ac7930e2949963ca868ca4c706d4165839706fd48be31f863b245d49861bf80d7070a122492fc1d124bb02e492dd2430d6949660418178a48349040c1808118a548ee2f985e700ca019c19e923aa4af06d41ca837ea4ab0144040863f01ce08c4050802902a2066c929c1bb2435494635287710d85493e3ca869aa497021492551cd88ea117a362c087239919b633686c4a49b1e6c3b3524b85a209c2119c233003208e2924c329072a0dea923c083248b04440be52438f261a2a920c17f0302060c6378c53247f013c050523d9aae479c6af523b819603341c15239a466337a91bc0bf01820e0a91ac2d52467080c12452318f5a1de62e686718ce21de2917c0c101e248b61d7837ea45718f42f7804b009a156a914c6050c9a45f68be8620a44f01a41dd8410a44b006c01682308ce701348d6465186c6172c3b986730f4a1942911c64d24431e9433987978f2e18e290fc5f1243b0fa4267521b810605f290cc49f0a2945fe0b48caa86fb18148bf437b86fa03441bd521781a60dfa90ac4e70e99484e1aa86ef0ce61e1431151fba3f61bba107c20d041e17ea908c5850c5d483e302864ea3ef47dc377520d8f0e482e3cd86e2a4130f94267466f8f1219bc3828388a40318e428e92010f31481e30d8657068a18ca902c207005d1c063398700a407184432746eb8f4e1baa900c79b0e9547fe0f0812703351b96372838b0cde1c128fec7a523f71e9c37051f98622474e31c91d30dc91cee3d3873aa3ef1e9c3c251f58cde1bb419151f38f161b928f8c2cf04dd47be2d083ed08fd47b632a862ea3d7192c8f4c5cb0f4a1e9c3b9474d8c42146425fc7890f161d3225ac4b5018612fa22dc3c308b5479e04384990786118a8f2c6550c6d478e05f80c30a1947860e0850ca3bf0d6c32351dd80d210328edc7710d49476606480cf005d475e2ff854b23ab18e43ab91d38f161e72103c207041217ea8e8c069093210328e7c087185a473624d8462a39701a431786190829472625180d69dc33c5c77084db1e11471e0db850ca38b195c31b51c38c3218d28e0c063086e01d28dfc525092a12f28dec2f5237703440f851b98b1e162c30c86330c7617ea8dbc06301e201d28dac063236710d403a51b181ea0e7c17a51af859a171a22dc0870932116a8d2c5230c8d143e04383bd2349142e28780d30a15468624991a0a35b018c079843300e946ae0db85252353125428851a780c6124c216840ea34b11cc248845aa347124c216840ca34310b425e519f8c720e243cc879b0e0546761af8646a3370d7432351998a02112c8cbc4f5232b18e439d91938f4e1e5a8c8c2d304e1463e2fe86230a8e46363c387558f361d528c5c2810c721b743bd879ea31317c48c3c5a50c8d46162fc85eb037206ec19d518389fe13da8c0c4ab0966035a8bfc6230c9a45f63c2917b8f4e1e928bcc65522ef0d1c3194177822e05da8bac5fd09ce189a312c5fd0c1618928b9c4c9099600ba8b8c2e50ba145be27f916d898613d2236c50508d945ae8b584e309ca2c7a8b5cb1b09ce2ce28b4d1691506139c54f516989c613945434b5196822d442708b26a2cf08fc12d46218bfa1882210c3fd0841) (ReplayFast.packedGroup 6 0x142c24f85710a6210ac209537d85920bd291ac11b24694b0e04080eb05324b0a9bdd263192d4de60f68530a6ef082c1678274a6eb324c12b8c96a6e7145c285466b8da600443a3866aa657491c995537185320bca9b7c2c904914db6311936b8c721e1c3cd8798a6d30fb42ad53678dce4d963bd86c8a48702e4921806e847b08f491a52d7802e011c93ec1a102f508f611e80830216049c0bd525da4ba07525fdc7710d2108f611e8701267a046c64c834917f649f49b289f3158a0bf496b8310a6cb49f41b7823ca6bf18fc31d814d02a20ea293ec23d0e024cf41b1927d26be31c491a93638c7e18ec0a2814107514d86166931ea6bf491c93e92350216486c995c1bd191149f691a823d10821c0499e83630c7e18ec93e8b170692326499583a8a4fb08f453583190bfa49f496bc6e90e1a1e44951527d82360c44500483d859248ca11ec23d193648d4085935b243508f696b8a01107a210411e92358be2134211ec63f0c7a4c1c64c9353192e48d4648821b04a608f464982a705aa49f291ad30726a6325c91a8c9304ae0544608535387260dea98ed31d0f094b5e9a989f326a60bf41aa86f90e1a1ec499a8aa4a54718143114cc59966095c6628c13251a32fa922d2a3248a33dc9168c1b04ce038496b535d8386329a9adc1bd1a794d66041817d02f218fc0148017021608c414c81a080ef01dc67153578f521cf63cd873ca6ab16042ab5353a4061ea43cd86f126454d4694c86cea69f0d0c19d534d8f161e22349c69301714d2e64d924718fd4d26931926ca68f31f49a2d24719314d0e30082fd06214d062318d34a66f09d467d4701870a1c0499b533f93220dac4d0533d8e022b5299dcc93193617cc2f38c7106820c743808a6aa6730e4c64c470186de0dac53e46ef87121c04377533786da29aa99ac60f0c9d4cce17e830ea66334d42468d40a65b020c996532f83760e0a996c27304e200a4068921aa65706c4994c10b02f94c9e130839f24de4924620827d199d491e0dc9246a64b020c085819302f54c8e180836f06a94a160749284a6430b6498fc4970b894c763d387a5241d484e2fe82fd24254c6e64a8595194134b616e8221047a3394129825719a23074696931b245f02fc077922ea6374a346935319892e4c5e2518d66a62b128c2e25313892e035a988c2b3056a3382987d2db07054c3612c8cc8a617039c95c530985b21712983c10b24a508f616e823d00ed4ba61018230a47f02fc062923e98b331649748c33030230da974c1890306315a62ccc59191e061461c52bf8c024afa11ec23d05b2473c16c92db81a6171296cc4890b89473e1c1834306fd08f632f823c939732f40d38c84847b473c11e81a313962644129816b25b2054c0a59254a5b326441b1921b0052005c1188bfd12de4afe17e92e8a39f08f405981a3056a017c925865f1396264412b92f302d630646178c1103f2486c1338029002e00ac07e810b0d9e08d48e78c0d0f06154c612866518420ed40218010a4ab4b6463881a518e5198e0d18cb1034a069c64a924718f1197e2d68650847b194415a805f2496197c11e82570cc6054c0a78c0f1832303403e81f901fe04bc35287710da216fc133928725b5198e12b82530ca208ec9259255260a306495f8662a60b17c4981c15109a14c06097810301fe315a2dfc05f0d221b0c05c85bf0481495606c92df01ca331465f928d195908f6328831706f60e5491b924b04a6095c11e9255260230646658d07251a340a980c2b500be01f42d685b525ff099c96bc0b924ca1b32365c7930d95495606f92df01ca30e492a8caca493492496b8c3ea5fb070c28a52bf891a123c333466380be194415c807d01721a3433186cd03f217bc2f382670b2a309433391e70ac215fc95f52fb9a02479c67f52f98066024297bc1f90ac2090297ac12f18f14b6e07192db0b2a3092979c25304ae3052924c27f04f6332a32fc1bf065249241bd8383070a0354168865f02964b7a32fd2472522197a976c6b925431e0c33c465fa48e197c0a582571821197e0a581452542197c35a92ed04ae304a976c1d103ae060428b851118d94a8602f82b90d1602e4246848f04ae199e61291e7184501de32882b904424bbc97180770cce06fc92383292492324c1bd8caf070a06940a58145182e317402d818124bd199e110807725c631dc33381a7195e33bc8d58cec80ef01dc03d807d192633840dd92a0a5c703949768cae8ccf088463b92e300ba194497782b901721a2c347865f0cce1ad435192f3195e0e541bd8317025d4bce971805d025e0c5c1bd838503ae145c2858ceea5e305fc0e852ef891a123c67591e719d104de02e80b9252e04da976c0e302a6305a971c0fd02064b8a975c51519dd4ba618791fb06a94b9e3d386eea5cb15846aa528781c6037c94391cd18154b8e9298c92a5c3021c8f3845f189211d46a652df81ca038c60952dd8c020c3c9068622a5b7492c07280e31962054c60c52d9834e06ac64752d784f230ea96ac5b115814b4e371830ea5a317cc2f381b524ae0cf41c152cf99d615846a546818f2a1a028c9c5e50c72464c3bf52cda442193a965c5fd2442483a964d17b0ea54b1e6a692191acd4b1607692c380a20282960c7950d994afe2d689daa57b06940c180b901224aee34587930cfd4ae604080470141)) (q (ReplayFast.packedGroup 6 0x4f0603e807900fe30fc68091cd1a054e9615e82b31a194cae99f93c1265606c40de81bb034602fc06880c500b634f46618d0501c201f415e93c501721a2c34787930f0619fc35a86a3274a04bc1c2838701fa000407f8d1902f631b4177817f264a09dc0478c50a78b06f406980d1278635748f38d53091e17146bc53c381a60344245848d1aa635e42b9c5730b914f060de83170b7633bc99f8d0502c2025406980d1019603141248d75005a4ec423193bf9af24ef62ca8d5ca7770b1468453b9a67e332c919c0d1019648ca91cc31701a2032c91c4d558ae64ec46aa53b7883610029dac55f04954ece1c282f4a763034c068856d0b9116ee99585bb037a4ebe12b8d18a75b0dac53153ab997a479c65d45bb81a202fc17a81b104aa4e8c0de83850b76336c0de92d31a094ea665892d319594e8e05f80d101c2036c6569371187116ee9d18161012a06c40de81a301a6034402d85bb0ee21a9435d8cc3274b068c062805b025e074407e93a4a7474e8c995525b8172496c0eb53a7870a09dc17753a3863a4e8a9d2c17f02f54e8e0dd935aa743343418e8c7a8b770aec0fc807d0d221b0c05c82410abe16ec2e48d78a65f0b2c997539f820606ac03e8351063a05b466292990d5d49963808ad48e8f004405c92650cc11b4e3a386d2a4d3333c67b808524d14e6e9cd8caaa5a70814969539d88c6335a9cdc3511a111c4e3c18712a7330814155471d8dfe1c729cbc2b101d64e5467082bd19ce0e4c17a539581020a2c138538b89124bbc67a937d859a171295dd2bb01714d66028828f040a08c29a8c68d01714c06980812f010603f40bd534999ee0d44686533f810a4dda996c0eb05dd4ba60bf81832586310a969c085050e09ca947c203251d4a8e02a92e8a48b0d440b64c5b806600d462d8c33258631828e7d2a10d053316081812e94030d4413247a589fe130c27b46c981ea1b223c4c06710791bbe0dd86e385960dfa364d2470be6179c931937d06810d362e28d1e861b0344652417980fa099204acc57047a01ac186834d0f124c1c9c585fd0686491c2f985e70de21e1c3c6879b0ef61b8c3648a01012a06ec1a0823b05ce096a04acc570dde08f4035834d0f124c1c9c585fd04ee491c041805b0c7e17cc2f3817924364d6408581a1051e02543d2834106c6473c1be82b100ee095c6628cf703f249123d2c34d0dde08f462b830d0f1218fc04181792436042c0d0828f01fa01ac9838343271617f437887870f361b8c500878d0ef61b2413b9247062e016c11d832704b60b7c3d28c73196232dc03e81af06d604bc9a882688f4b1bc43c287a70f4a0e1c9074bfb97f602e2500cad52666284a3c4d247010618fc2f985e70c7a06c493793490f120cea378c5fd25451bbe1a68c5701061bbc0d8921b24de00a49c846ef98ae491c1a68083047a01ac31f85f30bce18f498386ef06824ddc156932502ad1bbe31f863d0376473c16882cb054d0d361868c57047a01ac50086ef0de24c1c1a1834d064e06ec8e78cc90596095c667434da65a332c5fe92470be6179c1a08cd3267e4e4c66782e125462b545098787069a1e6c9695393810618fc16482ef017e03ac0bc921b02160682378cc57248e0c34500932d010608f42f985e7036205e49378cd103c607849c9834119a64cfc92486f1199d4e4e9318327199e095c66446ef94020c346688c572716020c0d88179047a0d1c0f18b5d162e1bbc52c4a0198ae08f45008231248e17cc2f380290406494c1a0528385c20e32500c0830c7e005c02a805102f605f40d881a08f130d049bb82ab01ea0e7c9be46f185920bba186c6f10bfa096462b823d00d64a8c3c4878b0e0a4a0c186930706862804509932786d60e22941c6f10bfa4a8c3c4878b0e0a096410b8c57248e020c11e806b038e06c4941921b24de00a49c8932d2726086c1c68a13264e0e7c67b539398ae020c10b81b124de486c014939100d608f4923928312de2644377834313411bc612c821718ae491c041823d00d64e2c0e381b1243649bc01492830de2086c9c8899113be1bbc1a289a0a72318fc31e82af055a4e3e16382748de308f452c8a01068a284c1c6836b0e061c2c3cd870d0de21ec41aa85dd0c9d4a0e2f985e70676498c941538b98ae08f4035938b260e0d1c52c538b847a315c0359307068e0d0c5ae8b170ddf0dac377430d8436096410b823d18ae01ac98383430c02491c041863f0be6179c31e92a3271e1e2417e830d0f162b544c8870507120d8c1a0937727160ab49928c5ea71f180462b806b25461e1c3cd86e3248e0c449c6c11b02ad4e2e31e863f04c20a9c15680eb26f91bbe17e92bf06aa09643775307a48e17cc2f38155260e0cea9c4c7a9270f1e6c378536380b603840d381d1025e4cee94c86b8a46b1dc43684ca5817e0bd262bd23518ae32940a78c98994b48d462b8ca526c63042652c23d246a315c99d8c8f192e095c64c8ca919260d0c0a2832718e2326c6528387167d4d8e0a88c98a69f18ec2858515095614c299dd33b26724cec11e85f30bce4d3c99d923526c6315a9aec0f505e94cee9ae933aa70b01a42499383877610329aec2cb26ba0dfa99dd23518ae08f42f985e727064df419c814526751a1e36987470d0d4e0e07c8ca2a70332449bfc0eb05320bba652c067194a18ec26d8ca7193e) (q (ReplayFast.packedGroup 6 0x35042da80b904b21a3c66993ad0f0648cc63f86a3062e3312957d2af1aae122c6af53cf9a7a070463f53c98d1602e29e3c38706a2261a9d6ccd31a420cac91942dfa74a0adc67d403181a603442e28031037e0b7c368c6d105860b1467346d199ea0b046a042df85be1b446bc53a398a647346b746d18da200c40df82df0b7633bc69e8ca7274634141a893ad276f12342478d0b9a1635729d6d3a31a0a07e42dd8ca700f6068c06980c500b602e4346868f0f2a1e0c366871904d616546ae91e708c6354c1d883bd0ac24eae9db8d46a74703440628275040a095466d46d1806206cc16f80e1198500c616f803119110b7e01885bb0be6179c0e181c1068231fc6388c7704ae095463d8c7525a631e41a89383191a0b7c11f85b914d50b7e01881c118ee095c63d93830b7631c40e18c7f04aa31d49698c7906a20b7c03d82c1036e31cc07081a300b61b4464685ef0bce09ac58986cd0afe1e548f3868d190a123405c46d1838200c49c185ad19190b7e06880c503e607e413a8c78806300c416f86d127464f229d4c48d091e4eaa9d1c5bb18ba095412b831d0582068c06980d100b601ec9d68cb327464ea40fc835106e61bec37e87830ee21b042df8241278e331a9d6c257036e4eb4695839f1a314f2e2ca8cfaa79303440968031279a4f22368c0310da24f2c9e6c1b7038632da9e5c0d1025a00c436893c88f031e6c3c085e4a79334f49688cc28da30e1416f80310b76317436893ad817e034412b82f51a311b4603d831d0582068c05f80d100b606dc66286a50ee21b4412b825519664ea417781f906a24dc613b8264a6571e0c3518cc498bb329c0db8c8e8d870db4530469f86da4eb232eca7506de2b3216fc031195e06dc677403185be00c432e81c319dd197632e81c3275d1a1613b923e8cbb197418b81c326a634aa32ec5bb04ae197464b8c9907264f2232ec1a304ae038402d807b020633149b186a502fe060c3b893c90d221b0c12a932b0726310c9618cd080630b7c07085bb0346016c018865d04ae1a1464d8d0d020633149b1869f02fe060c3c992f9188a19d403792c3006e334a342c65d006204b42f985e706820b7c2dd80d301a21a1404a85c50b5a32aa342c1a301c20b0412a81c701a6034402d863f0c7601ec0818cc526c61a9435187710f064f2434886fb075602e41b985c506a205a49cf85af155d197601881c7025a16ec0e282df0346034402d8c9319ce040c662865d26c61a8c61e817f03021e0c62e86fb247e1a1467082bd07f70d441b94031838e04b42dd81c50be6179c1a082df01c2016c0188c9319ce197461e937102fe0fec673863f0c760eac99e93830b5a33d29c1c0d3270303442e24685a72a0a3c34253718cba30f42dd8c9301c2068c06880c506ce0d446708275272a0814342d30d19c519762dd8c9300f60b7c07081a301a203140c181d106ce1aec1a8877119c21a1413882770066023a1fdc07b0346034c06893952586338466482bd06a207dc1b3818118ba48fc13b82650b8a1b3467a879525de4d421b3c10300f64e5c0b64031838e16ec07081a301a60344065805b0c7e18ec18e8c9b266e01ec081803102fe06749c081d107561ae435d93950f061dc467d86650cf21a8c34882bb026202e41b3806f0022105c1fd83b1081a34ca1b3c0bf01a200dc9b88cd280630c7401842df870a0b7c18b837b06ce0c749c08031a66e34dc97c85bb1936040c03d81c7025a071407080d3018a016c018806f0cea1e4c32e80110762118c2858d350a2e4e0a018c0bf018a00c40198039188a4f1469853838b76326c03d80e10346016c03786750cf21e4c3c1865d0d7200440e983b5279634c299bc0d1018a07cc0fc9336a5f3105c69b92f91a62107c69c52f98b76326c081807b01c2068c06980bf00b64e0c098869f0f2619fc35a93cb03a6145c25b846508f64be462253cb817e03140c0818318c6311402793c588f6028a9c1c0d3019634e426d93831a654e062dd831706f60c7464d810301c2068c06980cb00b605fc9e281d30d721e0c33c86a3270204c420b8d3909b6107c69993831a614f160e385bb062e0dec096937303894e0631f81c70b7606740bf831706f60c7464d812d01c2016c037803704ae4e049d053978d5a1e5435b938ba6e6074a1b3c38505be0c5c1bd836d19cd0b7e1c280e10b76068c05f80d100b60d9c9e48c9300f6331434f86a50f261dc433f8691271602e416f8cc9006e09646718ce505de4e5c13b93c518790b7e2dd8c9300f60e1407080bf01a20b7c67192c305de30f413b803327894e2e67781c319ce0e1c9c58ce2a79316ec05f80d104ae4f2417a8c96a793068c12b80e100b601ec66286a50ee21a44361830d04aa4caa9e3c55f0b914f160c1808ea73f34249698cdea657068c06980d124d207e415d80b9048248b42af85c91a3d0d9e1c281c70b7618fc0ce8367265601ec31f81c70b76067402d81a32656331412a82570d461e0c357810302fe03440b6938124d2346413081c326914e06068939526fe336c66581c3273e334a995c5bb01a2095c12a9381192d0d9e31f81c70b7606740bf80e1025a068c02d8c9300f6040c66286a50d461dc43c186910d5e05b40b7836719d64734676436780f6068c2f985e719de070c1a08ce70e020d9c22680b88b7706f42dd932b19dd) (ReplayFast.packedGroup 6 0x4e0c9da80b90d1a1e5436686ad069a02fc06880cb018a05fc342831f18b230141a893a702e6002c080826518ca09dc02980a0980b32c40c08c5e863f1a140bf82190b7600c499f92912756068c02d9383276a02e434887710dfa1a343ca86cd0d5a0d3405f80c5180a0d4418f8173278a002c387826504ee02846264c05843200c499f8d028d0b05fc2dd8031267e4a449d581a300b64e0c9da80b90d221dc437e868d0f2a1b341a682dd02d20c7c9e28c05000600dc62d8ccb18761a141324c05843218ec9d985170a5e07049f18cbf0a06059c2dd8031267e4a449d581a300b64e0c9da80b90d1e1e0c351818127ca31542618c04a7c7086431d93b30a5e070428b8031267e16ec9489383276a4eac0d1805b01721a343ca86cd02d20d3434787830d221dc437e831f278a140c0b3817f0d464f849f184dd197e301610c85bb00624cfc94893ab0346016c9c193b501721a3c3c186a30d161e4c35a8cc503ae0c5c3808d6f1a0630142c98318a767142c9d953e583024f4462a53e38b7600c499f929103464f449f0cc79186a31d491f937183ee4dc29e8c05b02614f160c18cb1195a07dc13e8264a7674e0c9d585bb00624cfc94881a300b64ed405c821902d2059c0bf868d0f2a1b34330836301a6032c062863d0be207146618181030631b4084870f19fa133c1ef8463005e120c0f9923f002209dc1db82651a0133f605f80c501463142387c031267e4e0c9da93ab069a16ec94881a3017e03440658057009e30fc9d38c4686e70ef4231431f80624cfc9da81a3017e0344065820306e508662dd8031267e4a449d581a300b64e0c9da80b90d1e1e0c351868b0f261ad418f93db276634049ce8cb127a208641ebd3bb1a0908661db868d0f2a1c84330868b0f261c3c9d5834d0b7600c499f9291017e031402d817f03024b0c62f8ccb009e00dc9e280a319fa119420d845107ae059c10c8010a7674e0c18f93db0b7600c499f92912756068c02d93b501721a343ca86cd06a24ecc132827727c14ece9c1831f27b60d442dd8031267e4a449d581a300b64ed405c86910ee21bf41a680bf01a2032c0f9933f276a0dce124831727660dca9f0c34d27bf02fc06882f2a74f016c05c86910ee21bf434787830e321a343ca86cd08360ecc200855f0496093c0f9831704ca4e9c1b953dd991231b46288103030a05b29edc031267e16ec9ecc09527af4c6c65553d58b2a115a9e2c0bf018a4f129e9c34f23254eee2dd8031267e32540d1805b27754f46018933f196216ec64a81a300b630fc0c18d052777070463c8cc506ce0d940e853b5857a4eea18fd3ab270616ec018933f2522068c06980d10196031402d844308be118c23991cd08ca0c7c6848cfd058a320405c431f876200b418f4c818d1e1e0c38c83b1005a016c20d93b508010c7e2dd8031267e4a449d581a300b60af405c868f0f061c6406880cb190206dc9da831e990316ec018933f25224eac0d1805b057a02e434587930e1e320465c803908360f52640c2bd275616ec018933f2522016c64081c1194e351c9e98c5099030af49d585bb00624cfc948805b27a2320461a8c7127a700e495e53d18b7600c499f92912756068c02d82bd01721a3c3c186a30d161e4c33a80d101964f4464e8039083601ba9e8ccc527730c5c12453aba7060fdc018933f0b76068c24792af195634243288d791ade47346a081b70382314c1a88cc7191a060c1b35233a79a34f40da8cc28df749e4695434d80621bec1a682211a190d3637d80d301a248cc916834ca737060c47e5341840207fc8c9444f857a0d44006800f02e6113c13552338b7600c499f92910df633dc15e81a300b602e434787830d4616ec37d8c9700624cfc67b83510346016c31f863d268232cc68c81c118f6040c0978367062e05fc0c0818318c2310491982a7247d4d060db8d188df7034c06885c50df600c41109341273600c499f822105be1bec2dd92910346016c31f863b27724ea405c93d10d1e323c65883ab0f060d4456a87190b2a4eaa9d4c48d27514f460db86fb0062088499f82df273616ec94881a300b602e434887710dfa3174682835106e60c5c919825919b54e6e37d939b2773331c0db8d78a737016c2dd80310df6088499f82df26824a440d1939b277216549d480b90d1e1e0c38c93aba752034c062805b0b720c7c0db8cbd23ce118c65d83b1077a100420d8cb8863f034c062805b1aba479c2318d5307620ef49d54319863e0c648c9539ba522315c9cd93b999624e760db8d04a737068c05f80c506a219249cd939d0d9a1e5434680b927534ea424781b71a154eb68f38d5ca73b0b84134539b9606123427884f301721a343ca86ad0d9a1c841358269001e002c10081ff04ee09ec229816d232611940bf80a717f14d069e68d3ca65700c499f8cfb0b764a4406980c500b600dc0fb801104ce0ec42ca93408df70b9c01880d301a21714110863b0c7e071c1d582e3267e0b7c2dd863d275a4e746558d09278e0a9c1018031267e16ec9cd8cab03460344065805b049234bc18b832b06e6323499586faa73b00c406980d10196031412c93d104924ee499e802d040616549ce53d18b7600c499f92910346016c2da80b90d221dc437e868b0f261ad418b83730b5a315c5a4816903a14eb62dd8031267e4a440d1805b1936)))) (q (q (ReplayFast.packedGroup 6 0x1c8434587930cea000c20693d51a49103606980cb00b60ec4002840d082e01ba623c1651a453026018933f19f10f5e34687950e421b34356929103460f5c0b8816f001a34141a88d331a82479c9ea8d3487af068c05f80c502fe341460183d71a6632dc8f38181030634d46318c450b2a013c22a846501450f5e1a8870f07ae2c0a601ccc71a8249041a8827702e6002c13245978d2a02e2001c1650b7600c499f92910346034c068805b000606cc0da81b71a7a3014682837306a202e434687950d5a1b349c18d5323ce35e46448597020605b22cbcd5d0433140c1a8859509e609ac60386492681000e0b280310346034c0688219038607040018c051806302422291e70ae64cc41a88c3506ce165a61acc8d091a3212222c1c1038605942dd8031267e4a440d18cbb272e1112604d33f19fe15cc18f4c05980a0af415f8d330ae63502602d33f19f633fc2b993b49807000c10c81c1038605942dd8031267e4a440d180d301a2016c05c868d0f2a1ab4366844523ce15cc33c8c0302da002c081826b25263232601c219000619e434587930d6a070c0d18351271632da33cc68f0f061a8c34587930d6a070c018933f19f64eec6584445990633fc69981032489000e0019383088a165e9d48cc6888b00c499f8165063e02dc0b3816902fe0d342dd929101a602fc065805b0302060c222848d25c231a46258d4b258648fc66b8277006e07dc13286cf0f06199433c801100de0ec420b840c888b060c05b816702d248f49208c53089a111413b82991ade2bbc1348cdf1a921b3c2c9c7830cc90c7e97d848d1a11000e10c81c300624cfc18f800306334ed463a40038432070418f816902fe05941a685bb00624cfc94881a3017e031402d80b90d161a3434787930f2a1e0c33a86b50d5a1b3439086a30cbe1c3c8f38003198e4f3465e844f0b2a114c1348465011a09dc0538c388007059c281816902fe07040e18165069a16ec018933f2522068c02d8181030630149e88cc509860c5c285851703ae165c00185930b2a34d46018318800716ec018933f2522016c135870100064be40374597862e30246a0923d0e02165c18c4c0598aa30d496193e08e1f05fc65d81810306319c62492c3247e4dc466a465f8b7600c499f92910346016c05c868f0f061a8c0b280d1019633fc63c8cc5062e093c2b88d06863f059401880d301a235542e4421982ca16ec018933f2522068c02d8d0506e60c7c0e28651057e02e4345868f0f261e0c35a86a30432322462f8cc2843316ec018933f252205941b981a300b6341418f81c50ca20afc05c868d0f2a1b340bf81690432354a18fc03102ca0dcc99f8d050b764a440d1805b037e34f41a882bd01720c7c34687950d5a1b349c1816d001609ac6a98d7907af479c9de43739aa64f0c9d6431f82fe00c499f81651a0a06fc69e82bd06a216ec94881a300b602e434687950d9a4e0c6a98d790433330c8f38181030635746368c510b2a48fc13b826882cb16ec018933f2522068c02d9383275605946558c9507ae0afc05c416584324e0c018933f06e6059418f8b030cbe070c67d8d41180a165469a465f86e6059418f8b03188e16ec32f81c4863f0dcc0b28c470432068c18f870f03864f341b38c7e8e1f0dcc62393ab0b7600c499f92910346016c62d870f0171316e18f837318b50c7e1b98167063d0dce10c837282cb0594623821927564e0c2dd8031267e4a440d1805b18ca02e438781c318eb33ec15f8d408e1f00c499f85bb038a1c3c3284c658432068c34587930d6a316c9c593cc98b71a3c3c186a30d161e4c35a8c47069a00c42dd81a300b6071493c8cb518b6317e0e892731989316e6448c47843204b40df93ce980b16ec018933f25224eac0d1805b04324e0c6a08cfb057e02e406980d1019603142318c81077a34c20b2c21902ca0c7c1b9c1c724650c7e18f81c306e51c3e15f8d0486e70c7c1a686fb00610c7e0bf821927564e0c1a685bb00624cfc94881a300b633ec6a08cb7057e06040c180b918c6311434692c3247e1e5466982770cc21b349954219a7564e0c1a685bb00624cfc94881a301a2032c02d8363276a02e434687950d5a1b341eb831f036606dc1b982190e1e05b4682800b0202040c1328c5504ee30149428c7504fa30d2387c031267e0d449ce4373a5220dcc0b9810319110dce1a88d04843305fc2dd8031267e4a449d581a300b64e0c9da80b907ae0c7c0db81b304321a343ca86cd0d5a0d340b48d0506e61c3c9ee8c4704ee317a623c0d3017e031431e80a1014e006c029846308fd1c3e96193dc86e7032c06880bf034600c42dd933f25220d349d59383276a016c05c83d7063e06cc0db8d05274e086434687950d9a0d8c06980c50c7a301462d870f19fa317c13b923f188e0dcc2414c5f8b7600c499f929104ca07dc66d4c5b8066086462d841d1ac5316e2dd8031267e4a449d581a300b64e0c9da9242980b17cc2f3883d23620cea1ebd3ab270600c42dd80d301a2032c06293db08c632041de8c9c863f16ec018933f25224eac0d1805b27064ed405c868f0f061a8c34587930d6a0c7c60283d71961301618f85bb00624cfc94893ab0346016c9c193b501721a343ca86cd0d5a0d3405f80d106a205b4005826504ee0bca342c46508bd0c7e2dd8031267e4a449d581a300b6) (q (ReplayFast.packedGroup 6 0x5940018167091214522b9c2d70ae548e61c38ad49ac70fdc24592af1ab24c7c16682d719a9350612b8cea97f32fe428a4bfd8592171209bc1ad00f604da5fcc49f0946355a0b3c165000614540b382bd00f606b402d80b90d1a1e5435686cd0e4235040ff8165092a3562100c0c301aa0bca0ffc351057a06b403d84f309e2113c2ca845304d621041348465001607dc10081ff04ee19240b6817f011a464c5fc8bfd00a202a26aac4a31a970b5c2e247678ece1e6c6a4c7a90c95351e251937c9a830594001851518eb12542518d6e82cf05940b3800324cd059e0b28003069a31d40b28167187730ec65cc0030a2930ee99f86af892a340a0b3c6af058a06b40b28cb902ce30ea67ed2191a95336e001921919d1335667582571a2530ee0018c3b19c63124665c0d50a2931260428275040a4c3261dc0030a2a1254224c2571a29059e042807b00b602e40b28003058e4b4c62d827104ea09dc0f981672432352c34687950cc21a2c3c9867f00f6016c66a8c49006e11220b3c07b00b602e434687950cc21a2c3c9867f187600dc12a8ceb187a0edc0b34c3b8d1a1e54330868b0f2619fc03d805b19ae30ec1db803302cf059c0474cb98006340c640c4950a291abe0b2834d0d5d31d690c92ae8d5f3424042937719ea1abc636cd09010a4ddc67a8255273d1bee15b82c119c50d3600182198946145209bc103063a04da0b2c34d043231b437d800582ca01ec0d6800482cb036c0b240059af20afc8f38d53091e021c02d80b90d161e4c33f80051a32359c8e684910d0a3142002d1e718ea35e46a9848f057e016c05c868b0f2619d434787830e32001400182c918d100166bc8d53091e016c6778561000a1002636c2191a0a021c9bb8cef18da4eba63ad1e71aa6106c6a3850f1acd31b600182c718d330246b34219869a35e46ae821901c2038c06d8cc31a3231449318d3d18b634142ca835118d20b248d88d2a98d3359c6bc8c670b6217bc2f38b1300da15dc2158ae498cf33bc6bc85ef0bce354c632c57f18c715845894c5b858e4e5210ccd5d04321bee69e8445888a33bc37d8220888b4ebc00182cb088a0dfa10cc34d1af2123403d805b035a0b1405c868d0f2a1ab43668c5b267e34142ca8351043209ac005816c98b70d346bc848d00f606b402d82c501721a343ca86cd19de316c682859506a207e41354c5b99de0d346bc848d00f606b402d82c50172316c9d74c5f8b22464a62dc0850d1a1e54330868b0f2619fc03d805b058e4e54138827518a209dc0f98033089319e4047844902cf059c008468584f61a1433c4c559812498c65f407780ee3392604c0871811311e07584869813124407c837386e6118a602c5ad0b624adc0b48958980719446a0470f99ea1abe12b8d1e8cf300cc04943d781c2038c1eb8cbc8cd7030c17a45bba5421b3a1a6c34d059a0b5c68c844784ae33ba222c3931a55103607180db18810f5e9318d12863f021413a801f0c7e18f4042827104ea035c102831e86e7008406b436784f234b21a6d31f1acd0c7e07682ae844b02141698275005a127423141db892e00c616985c48007034406985bb0006036c0188c37194647342e293da815f4cfc68240318006036c06980af25c208940db8d5d044a06dc06880d3006217146bc933f1a0a06d469e8351036617cc2f385951ae22be40ee81df15aa2c2c38084e306760d1c58b40af844a06dc00180db01c605946ae80af1a31059662891cd1acd02be018933f0006036c11281b71a0a06d469e8351036632240819383015e16ec94880d1076e35e4628859502ca336c96181db26fd089600180e301c200c4659822524f232d2112c00301c2036c61c8cbf239a32f4018933f19624e0c6638595196e08941a883b5160632e4224847b15dd089600180e101b630e465f91cd197a00c499f8cb12706331c2ca80e3196602bc2dd9291196e0d4466181c118e6040c0b28cad04060a64112416580b600dc0fb866b04d5000e01885bb01a603440b28003193e479c2b993da800705942dd8031267e4a440d180d301a2016c001831f036606d40db8c0506e602e434687950d5a1b3439083670ae60d9c8f38d05069a1c3c081817306a234f21a6cc8d069a35021b3cc8319fe34cc1a6c10306a205ca18fc00302ca16ec018933f2522068c06980d100b60f5c0e181c1180a4e0c1a6844523ce0c7c20686ad0f2a1a3405c8c3526620d4458183670b7a331a206c16f02e2040c1a88c7e863f0344069803102ca070c60285bb267e4a440d1805b063e19e405c434da7060f5c0e081c3000605942dd8031267e4a440d180d300b610341a6865f23ce30d4998810306a22c0c0b985bd0d5e331c91e87830306111c33286a318a633146b78ae91a9248e232fccbb255e060c970434d82fe10349c180d101a600c40b283d7038630140e08003069a16ec99f9291034602fc02d80b90d161a343c987950cea1ab436687211806197c8f3870f020605cc1a88cb71a6a4be49ea8005800a01ba387cc7f190a113c9ea465f9a660d44387440da7060344069803102ca0f5c0e18c0503824cfc18f865e87af00c499f83d701a2034c0b28c050ca20afc1a6927919f10f5e9c18031069a05941b980030b764cfc94881a300b602e41eb92790ca2311c60491e70b7600c499f92910346016c05c868d0f2a) (ReplayFast.packedGroup 6 0x1b3435682d70e1e312469b84970b9215b469f4c4985ae059403d8351106a05cc0b8800b020205fc132827704f609e498f8c6b189a33646a5805501860282387c2d7267e340c24b85c90ada341a0edc1db24d2336c67741db83b64d041fb8c490e1e0d4412b8ce68e1f179c2f7857f088a05945818b010b721c3a65cc0ed014131269a0926919c2312465c8cee98930354624526984ae4d020edc1db187b06b40d2938b113d076e0ed9269088a4e949a0816500f6016c05c868d0f2a1ab4366825719ce0d4441a817302e2002c0bf826504ee09ec13c8c3d258a33220edd34124d2076c988530d88ca12e2934d30d26810c7e168831e939308846718d1f0c7e17bc2f3863d07ee15842bf8be51602095493482610b2a098c68989c9239a0aaa934ccf705a249a29a0c4451a2a346424a8cb880ef095c03b533ba4323462988c25719c130ee38e83fe88ef1b4423b8650889f4c4415d8ce2888b0594001844f00ce4cfc1648445091230ec2e2933b180612343e180f901ae16f4451533b82ca000c9d78c47a432197a61dc48905920fdc24587c318124df495747c3988e3562222c44f0592000c22281ad26fe498c9a0889e888b113c164933f00ce059403d81610006016c31f84451876498c1bf8383070a0c5c199933b0ca24e9c15f80b90d1e1e0c35193b301f2302406b8081114606742ca87c3197a060c62553a78006340c6588c7901f2040c06b93630102060c61f533b80f6016c9d393ad057e02e434787830d464ecc249933aa767016c6628c869877111422782c9267e019c0b28003187217149d98d37180603e460493b501ad30e661c8c3b275e4ede69b84931a654eb661d8d6f0926355a9d3cd03092633fa61dc49709423532222c00318764e9c28a8444a74f30ec227933f02ca01ec02d8651088a125424d8d031ab20afc05c8d23274e1a3261dc44f05924cfc0b2807b0006016c61d85c5063202e434687950e424eb49db4c3b889e4cfc03d805b26320c6405c8c3b1a6e125469e4c3b8d1a1e543909319089e4cfc0b2807b1876001424a849b18ea348c6ac53b799f634dc6018c091a4634d29dacd431a694ece99f8165000614549d7cd531a0a35e48f393aea75b1a343ca8721089e4cfc001939b8a2a00160b2807b1af234140028d231ab94cee6628c82a5d34cec0eb4d23876e4f5261dd33f1876341244fc1ad1a79113e001844f113e12249be82cb0ca2123c24692c718124abc668d2191ab9227e22782cb00060dfc1c9923b02ca334444f8ced01f2302406b8ceb0ca20214451859519c1227e227816519a21944165800306fe0e4c91d889f1a46349c8f380f91a4a035c04288a30b2a33e244fccd1089e0b2c001837f072648ec0b285ef0bce0fdc9be86510afe1584693889f01f2035a668c44f24c633440d28d4f092a32fa91ec00305960dfc1c992631969334622786510596000c1bf839319ca000c22782cb06fe0e4c1c2926300f6016c16180b90d1609543c98cb519a21ad497481d09a9f0694661444f889e34dc0018c811a79350e04293cb11451b066018ce70bde179c1fb939a889f000c22784890a2a1b0232fc489000614440b281610c7e4abc6a6808708be473428791ab095a06746a1865f1a9e107c48f46c18d824edc6bc46c189124df2227c44f197205942f785e7092a127c2518c7518724e6c676444f99de1b049be86d102ca4eb41fb91e7089e48f49d7c351277a2c0a91ec069000631b66b38d0501f24e8a227c1ad00f6016c05c868d0f2a1c8436686ad02ca35bc636923d01f20d440fc844f08a220d40b8826508ca02340bf8277014e314a9d6c1650bde179c2bf8d53272e35e2360d3ab0da21b046a992a58926359a360c5ef0bce0fdc2bf8cef035a01ec02d80b90d1e1e0c36080d5019205946bc856116020d441b78d05254a09029d5c4971acd4ea638b93a78f2a1c829d1c085058e035a9cfc08708bd4e766708c5b18794e6e2bf93978ac216b45f25395988a316c67d416781724a5c098416582ca000c0b38514a71734dc8d58cb6a6ff05840d29255196e0ccc1c1537181d649e262ac2cb18a94d068d592631a6d4cae0438462a5f748ec06b416782ce059424a8d3725f63454110930d84ae33b297dc00301aa059c0b284951a6e0dfc1c98d26a5f316c495b5293997a4d8c642447785720b0c671416782ca000c0b380e108ee4b1c8d58cbba43232ea939c31d1a8b16545354c39892a127c6a6447782ca059c07080db187202040719267248a0d4406c800300d617bc2f383f71a8a49e49be9273274615fc8e6845f19da11dc2b08d0f08762b8a93cc0670592035a6a2c1650936351261ccc4d235630e2939c3f70bde179c9be857f18ca46ac65e8cc7195e16546314c659ab235bc2ca8c64a4cf32cc8d58d14a48b490c8d58cb118b630e2921cc4d18b6340a920cd0918b6314a6a2c16701b6038c058816500b6125463a8d591a2a31341db8c5b1a0607fc3ca871700da16c420041ff8d5a1b3439081fe98cb0fdc2f785e718ca33b2620c0870936118c1de80030a22117c1a8826106c618fc31d863d26fa11248e691ab095a0aac1d58c411a1e26241728ac69a1f107420d8d44988318fc0b0819d1a1e3104659841b273511262248cec82cf0594001926702cd311e0438463077a008422f863d0592302462380d682cf))) (q (ReplayFast.packedGroup 6 0x1a7c61c92ea8d3f035413a869e889311246a5844900061454224889b1602020c001817d003a00ac61c8ce9082a15ac6784c3984ae01dc68c4b018006145422a489b8892352c224889b181201dc20685c505a62c0466a4c09800a000c28a806c881b000c07080e3252a1032580c3b7091601fc37d800300b602e434687950cc227249758083000605f408580fd00b607e4008803504ae31824e4d31119ed226e2248d4b00ee1a1600293748893035406480030d0a05f40148497019e1124125856d1ad50b7e9d282df19ed112603b849708911a160028497194501de00280950006076c3428c9b1806020c0be802b00ee165441acd3508c6124469b40778d0a01dc1638cfa8d0b1a1400185150d0a00140018835010e118c015921b194d20d60ed8685000a02540018455063e0b1c418d3bf1a090c7e31f831e8e4300149ec46858d0a035406781db267e1c8492380c9000605f401480fd24b205fc38785f30bce4dbc18b833b18d2030c06a8005012a46c417a83850f8620c42ca9292906332349b18cc68f8731e49b18cb08e43001404a8003194632ac604931a8d0b1a14387c0d50192001404a8003092a31d424d8ca31ab205f42ca802904ea340a342c0d5000631a4002806d03b61b4406a80c9012a000c387924702fa00a407e82750d3e038406d8d050d0a165465e926f18951c3e00280951956324c98d92d304aa324234fc489000a025402d870f00fa02e434787830d461c842ca8ceb0d3e3212390c05b191a1a7c67a470f89120354064805b02ca338463c807f063a02e494b92f48d5b165463c469f863a04ba342ccc724de314a32fcd090ac2338222ac005194d11161608ce0863f020c92c817d003a042c06b80eb01ea0682132c7150ce901de0028003193633ec041807683b74c649be4165800a000c6508d0100ef4a7c0be406d835e32249238ca6800b000c0b2800501b20384071807703b610346598d15010247341eb84450ca227246888493063e33dc2ca806d04ca2dfa222c2d9092e495c97d41db80ee0014070923c80ef001407180e103b6001403b80e1015f4e2c69e40778006059400280e301b601dc22284550592302405780d906a22c0c41a9279092a4ef40018165000a038c06d8077088a036422a883524f212546bc4455815e000c0b2800501c6036c03b844508aa311460191cd1a6a165422f80af00ee300c0018165000a038c06d8445188a473469a859500da2dfc2158d3e88bf339c60185ef0bce15fc699856117c9115605782610006059400280e301b601dc22280e106a22c0c22a83f723ce117c2ca93af235632f222fc455015e0d4422f465d8efa1726386870b0719117e0018165000a038c06d8077088a01b456e842b1af911560b280af06a201dc2f785e70afe2c0403b8165160616e467a800501c2331c2f985e7047e34bc5318149068102be00280e301c2076c00280db01c24914057800501b64e74070924500ee4904001816508aa117c6a9806918d9117e2f785e707ee15842bf889b18d911560018165000a038c06d8077088a17bc2f384930afe4e5c6a944458bde179c68a8d371ade490c1a88b031ace16542dc8d591602479c24d87c30afd09962158d1a80ef01dc24b937d000a038c07081dba4ce346203bc00501b6038c06c81650006345469b8c4d24860b341a8808110624c6406b4005888a001403b81db0ca208840b9825725dd076e03b800509124c2203bc005088a059431f863b00ee09940b981db08aa0d4458185bd1af246ac1d58cc7070e2b3222ac00504ca4cc46018d3d23ce123c32f4265800a099416b92d884cb0014244800304ca111e28a8d3c84cb117c22a826500ee11140b280030c7e18ec1a8844723560eac56683871975111e223826488bf11541328077000a12240b28161000618fc24585c91a7a34d4288938b2356021c8e6850f08be12b40ce8c451a1e060c48f45c9800a122c222816506a217246208d628b93098431f863d1aba47341558c5104f6262a22ac077000634dc96380050912352c2458d591882359a132c0050912352c2228d0d00ee000c132933b1a210d3634f865c84cb0014222848b1a26310468c4077800a1114001807702e60994247848d188e342a132cd09010a4ddc12b8cf483b700146b78d67091e123432f91e71ab105ce9168d1e80ef001403b834d1a0901de2448030800b11149a08005044201da0b8d1e70afd00169a0844502ca01ec001805b187a076c99f82df01721a343ca86ad0d9a1c842e4870f000a05c469b8c031a66479c69a8d430b2a4f5422a800d001e11940b7826702fe09dc13d8c4501da029a0b8cc3905be30f403d8351160620d40b9817119b6002c080817f04ca09dc13d827925c231bc2ca8cfd275d001638785c9187a01ec02d9341088a076c99f82df01721a343ca87210d161e4c33f8165000a34dc6018d231a6a021c8e684910d0a3112002c70f0b9230f403d805b268211140ed933f05be02e434687950e420594001835119b600149cd4c6f98de314c66f80551971336e58185ad1add1c3e0ed933f02ca340c3878c3919fe341c033842b0ae2104a387c70f03b6000c99f8c498a2a3412387c1db267e340c67d85c9187a01ec02d9341088a0b7c05c868d0f2a1c84002c4950009172661e807b00b64d0422281db267e0b7c05c868d0f2a) (q (ReplayFast.packedGroup 6 0x3106560844b152d20c60028085058e09d400f81db106203c406b84a50be200648d684ce984f179c2f7857f19e2309c55692e51af1309e27984f11af2301c9728ac114d22fe62c88649869e19248c94831863e272c03b44498bce001404282c704ea00a400f85f31062272c224831e939703e44e4c49501ad20c60028085058e09d422780768cc74d846b345af863a33b22c9c5930d05113e014801f0be6179c224c14b067204fa223d2bb012500162f785e7000a111c23b81ad113e34d46738cfb180648642ca857f1a66117c2b0816b1625111e2238c9b1a8e01b2223cd47113d001600281db08ee16bc2248663089e111a331ccd10be6179c1a0844f07ee198c28a8094889f127c22747c3863a33ba331c35114d616545fc8d78889316bc0ed84770bce000c2f7857f0892307c69a8ce71a66300c03180f10ac2165422f8b1302d234f46908959256201d40a9934e8893179c0ed85ef0afe16bc23b85f3000a0d041a8844919d632146af92cf063a29a2224c5af03b611dc2f985e7000a0d042248515092a198a360c8e706da23ea357c31d190632343568c628cc70d443318b0314c616543428cf48cc70d4432f86630d3f33b4342c31d190d198e06180cf0c7a29ac2ca844b14be120c23f8d7d008e46ca32fc003182e303c9398c308b5f076c23b85f30bce00141a08cfb1a02338463c831d07ae48646824455808e01d21ebcd0917fe17bc2f38cff0afe197c5348aad158205961a784f309e2192462f409599de0c746444077800630b2002c095000a11dc1eb8147012a001423b84550b5e48641eb80771a7a48641fb84772522198c685835124320fdc246859510762c0c0ff8cc30f2a1a3405c80dd18a24b1c21681648cc748646bc45af87ae051c2f385ef0afe0f5c31f85af1a6a339c6998c030d8215842ca8b1302d24acc4ac45af8d3e14542244477a7ae315a22ac095000a0f5c22a84638296349222ac5e7000a17bc04a83d7089e48642bf849508aa339c6998c030ac2165422f8b1302d24ad44ac445586a23194963444fa54a357469e84499af20d442ca8c66888b10dc2c5922b00e90f5e00185ef0bce305c60f8c2518620d442ca8c2d243215fc6318c22800b00140a38333a6c20c7a002c00526f90c7e0018c26812b02546244165808e03c40328074812b1abc682407780ee0af415d8ce680ef111467d4005800a030c16682f4800b18ec251863f0752000c0a58c2c8007000c03b8165000a0b541bf8383070a0c5c19980950892498c92a83d709360c7a224c005044201da04ac00500ee0254110440d81ae128c68c409580ee001400182d507060ccc99f9263089e1942002c077000600140438685248e05f4015846301aa126c1bf838325a20e1418b83d6800b01dc0018685010605f4014929d0d0a020c001817d002e00a4923844900ee001404a840d0ca2226c227926f24da34b41189248889f059400280950cc616544e5440d80ee000c92382d906fe0e0c9688385062e08641ebc083000605f407e925902fe491c64493631985059603b8165081a0f5c110807702ca10341eb800305aa0e0c199831706fe0e1499f808724c6113c92c817d08aa05fc07e87c3057e1942227c00302ca01dc20689c907ad103603b800301c216bc62a840c87af0594043800308921a140be802b08c60354244849d08ee20c20b2c077000a0254001844f267e0b541bf8383070a0c5c199816507ae16bc041925902fa10340bf80fd24c61f0c390c5950ca1059603b844f00060b541c1832706fe4cfc31f863b02ca1c8492c8c41188f078c1d74c418e42000c03b838300d6498c9834721800a1c8464a82b3192e079e9b08ca282cb01dc227800305aa0e0c193837f00ce016c31f863b1882020c92c817d01fa11541d781e701ae122462380b900fa01fc0b24c4780ee000c16a8383062e016c34787830d4604bc03b800305aa0e0c1938005268d1156041800302fa03f4014925902fe01dc16a838306660c5c1bf8385267e019c02d9263063e1f0c061848900fa498405c845518e5310603b844f0006272616a8383064e001464c444f80ee17cc2f3844f0b5e491c20688358dde4cbc1c9833c8b5f038c0708077000a4dec647444f80ee000c2f985e70b5e0ac41bf8383070a0c5c41a8083248e49640be92d1067a05fc01480fd072609d422787c2906b01dc00182b106fe001464982b52672325a2d7c83500ee001404a85af0ca120d60028095089201dc342883105a20b6444d8651139216546a048318106000c0be80fd005249640bf924700ee016c1bf838325a209d41c283170f8601f405c868b0d1e1e4c3c186b50d4607440978c728d0b1a14224c077000a000c2f985e705960dfc1c18393268a0cf203bc0050006112464d808302fa00ac41a80050892025403b8ce7267e33ec2ca8c030e1f355469e445580b61a3c3c186a3277204ba03bc0770892095c68644498892021c001870f000a000c22a8515194d1c3e0be802b08c6124424d8d6688ab126c22a469f8a2a3572224c4490d3e4cfc41880030e1e145261cc38703a120c60028831012930266828b018b2a35e2356c6ad1919226e6898cf70b2a347a34fc0050d3e01b43878c088d3f01dc22486d10d0a020c001817d01fa00a4923840d0d3e145422486d100ee1a140419247081a000c0be802901fa) (ReplayFast.packedGroup 6 0x301c246805f0bde179c2bf8d53076e15842028ad316b2183c1a78c5e8cc318ec31f83ab033a330c1c38d79180e31440b2c183122223ec0b2891885b7346428a84951a2907566658173810a18fc31e926b04e1025631d863f000a0eac05782db02e60254224806303aa020407380d7092a127c68183510cc1075604a8c81000a02bc31d863f075605cc0ce81d5012a14541a8849f0cc331946a641d58df634245ff8ce1196230fc02f83870306075448888fb123213fc2798bf88893000c6188c19182616541a8923882e71bec44d8ce319ee4d240b98d1f10762c0c56a836d03fe34643ca86bf24324bdc688440d8cc201da057c005015e0b4c96d863d0c7e0214169827104ea0814157801f0006103425180d701ce112460d440d881a112407393ab01ad112600192f3182d10360018c1b01ce1032057d383015d08662168074812b025467740af815e08646ae40af815e11242d791ab0cc3054c695465f8c7e18ec0a983a68b5f46ac03b4449815e125c00286fb035a01ec31f863b075611246708ce3195e0d441c380e5104e2b54566844d017233bc34585110f26145c35a81d6889302bc24b8515012907560d6807b19ee30fc658818301be0e1c0ea891912221aec2268bfa812b017c31d863f000a0eac37d81ad00f601dc68283511a321124661838701ca2b5422680b90d221dc437e83fb0d0a0252224c63b0c7e0eac2f985e708920d340a58340889318fc2f985e70c760ce41d3834c83b74acc95c40af8432359a002c005018a03440d180af19363284649807f00be0b049c1847719564b4c62d827104ea12346488c3704ee006401e81db088e037462e41db800630442338c9d235a328a057c00501a2031400185ef0bce02bc2248c1f0cc2076c67d8275005a318c2bb91a71a6d076e22486612662300c368800519ce4cdc69a8003183e02bc0d180bf019616540ed85af279a197c216845500be000c60f807b188a037405c868d0f2a1b3403a8267009609f4669465f889234da2d7c003183e0714231c1531a411126057800501a2031400185f30bde179c3308449184a33ac2318341190a0c742d78d0104ea00b46318577234e35622d7cd5f06a216b453544638892000c2318c248893198436880af000a0344062863f0be617bc2f3869f068216bc0db844925a6316c13a819d005a197c560807b0006305c6078c3118263054605805f063a123401e818301ba23e495e844b11e1197e00280d1018a112413a802d0bce198405780d3019617bc2f8831f18c615dc2078429099d112600285af036e17cc2f3869f0682198405780bf0196112432f842d08aa20c2473c59524c920c62f985e70682112431f819d10620d4447385950e02241c56a935f18b1239e67a8cc718a6323418e818311cd20c66848bff19c230fc63c8cb1063a060c47888e702ca23e22d7c5f30bce1a7c1a08661015e001406880c50bde20c462d8275005a16bc03b8ac198c615dc8d345af8bde179c18f8c630aee16ba418cd0506a202545808a6a8d5f0ea417a4661a706001232fc1b70b2718ec22fc5310a1511165358a630896297a057c07b000a068c06992a726fa4abc36880af1a6a339c6018d33266e0edc0ed8c7f020611142ca8cfb272a4b4c669803d002219843ca868d0172037491944458bce339c069937d180634cc2b08003183e17bc2bf863f08be2c4c0b48d3d12b234840db83d782a2066a0edc12d279d02be2f3800501a64df42f7857f0be6076c057800501a64df42f385ef0afe4a9c03d80bf01a2032c062863f0be61a7c1a086af036e20c41eb826125a6316c1388275033a09dc0f9865f088a33a463b8caf273a33241db8103030600f406e80110b26023a222c003063a303c2228c8a8cbf000c32f8c17088a33c232fcac10cbe11149724ac194d22ab40b488f68cbf000c6118c0b182615840c188f687af179c2f7857f08920f5c222865f19e120c62f385ef0afe000c61884451af91abe2f985e70d3e0d04057800501a64df42f7857f017e032c03b8445012a309a34fc005038201dc342c14b1a5502be2f3800501a64df42f7857f0be602bc0edcceb1abe4b3c0ed8341190a0c742d68ac083b707046ae40af800a034c9be85e70bde15fc2f980af0682076c62d8d6f07ae33b432fc31d0d5e0d4463c43d787ae113e1a88d448893000c60c83510cbd076e2f385ef0afe35bc676863d09061a146248c40815f00140e08d66800b02bc0029219194d00160028085058e09d400f8003015e304407880d703b632ac6498ca11936316c2f985ef0bce18f42bf8c9f0ac211241a08c71063a31042418495194d02be0028085058e09d400f80030d3e307c07880d7015e0fdc9db40af800a098434f939525a6334c01e8ce700be076c9988d3500f61b4404282c704ea07cc69983b7089e31fc08181ab002219843ca868d01720374057444f8006113c60f469f83b6001404282c704ea007c00c8c5b0be6179c34f8831063e03c422780d7068231546ac85af8c7a120c6438d6f0b5e31042d592d498c703c400f801918c310bc03a4c5581e2102403a483181f2124c06b444f800a0214163844f04e91a7e0ed8005010a0b1c13a801f0be6179c22483411062272c34f8d58989b130c8cc469f8c7a316c24185e70bde15fc6b7869f188231246764c4198822ab2624c5611a99))))) (q (q (q (ReplayFast.packedGroup 6 0x79e00292470be6179c1a081e701e2020c31f823518b60b1c13a802902f606849af82f4846b001492385f30bce0d040f3806301e2118c03a823502c208f4041863f0bde18ec2f882390752115410a8593235a10b40ac83cd021600ba22ac1e701e21152231c04908c5115604182f508aa0344994423983ce03c403185e70c760544330846300ea10dc31782390695118e041863f25ad08e60f383490cc208e40b0823d08c616b46be4463886e118c915858e8473079c0a880f10bde18f4025928d235a155411c444f869a1ab4225844f07ad08e6041863f046e08e4014829924f919860b085930479197e6ac834d0d5a112c6b783d70b2a0c7467045939ab213ce68185951add118e078806300ea17bc2f3863d18c210d42bf855b0b11115631f82f505ee034414c81a124b1113e18e8ce10b2a33d2224c44b18fa10141eb4235859a001492385f30bce0d040f380f10c7e18ec11a86ae888b112c1eb4405863a33921ebc44514e108d698281e68433017402f8c7683cf058411e8083000630941998c310b2a306416382750052486c04ac1bd18590016002933f012a11dc16b85c30ada32a20b2c1e708ed02560b28d2102ca0f5c04a41d588c6307a0b2c165012a00142f985e7043207540a981470676101411a8d2e880b0b5c98a8d2a83ab025410c81d50cbd086604a81ff89e601da0eac095000a17cc2f381ff02ca07540a38153067634bc10c8235889e349210cc005012a08640eac0f50592075417a41ff812a07fc1994219812a054c0f6850b1a5507fe2f8814d09a10756001839f18390596002809500064cfc60c815319f10256002933f00ce000c31f863d012a059460f8d351a1a33ec3878c030b2a075407981ff00ea0124025804725620a9c9248c5911a107fe0018c1f086e34fa0eacd3702cb18ec31f80950756001499f81651a2632f4680838706a22b546ae8d550b5a357a0b2c63b0c7e02541d5800500ce07fc20281d501e605941a884490432001404a863b0c7e0eac0ff840503aa05941a88449046a02040ff8351089203cc99f80670c7e17bc31e91ad00ea10dc2aa8d7508aa0a9c05284ad0a1511561018236846b18fc99f863d05560d4407980670bde179c8d68075086e15d42aa823525f218fc31e82ab1a3e331c92493c6846b080c11a416581e618ec31f83ab267e0b7c0338cf71a1232c41c38593085a11546588bff0c7e06740b28c3e8b274cfc67b8cb1070e3414072848d035a4a4467f806101721a2c3c986b50d0a142a2b9c48d1add07560028095080a075222fc0bf018614520ead33f0c7618fc1d5845f1a060d4468c8cc3070e0752202c00505ae4c7c20244498c7a012402392b1009a31642428901120e112c47f4405800a4c5c6a541ffa67e000c60d80771aaa112204ac0050006198c0ff8095183d07fe3318005000607fc6128095812a164c33041ff8cc6198400281ff0b26025607882c9267e18fc31d863d05ea0bcc1d480950ae60ab20ffd33f0592019c0018c31183212342ca835110822c0c0ff87950e2e0c7c4e581c1181e10146118003267e30641a892f90ae230ba202c48d076e20ec00185b1080a136c61446638cc2001416493148cc30014164866300ee03c433082f48d1b12346bc466181e20b2499f863f0c7618f41d480951ace15cc15682f28ae703c416480670bde179c0238075068610dc2168575049d0b6e2508572812b019c1a1883c800b02546498005192e0b6c6514649810a464216dc003182203cc1298c91251a32a204ac09505b634841ebc00302a6307a16dc095000a34d403d8cb7034a0b6c9988d3f1a42343465b80e519ce017c15a80b90d1a1e543668c030006307c0318d3701e610dc1eb807519f6005432443d7856a000c60f863f03f21654133827704f631141eb92b88c9303cc031863f0c7a10dc94680750032011c157827285b70b6c69e45bd80c6012c03a42db89464e0428a4095812a0b6c8d58d27012a0b6c8d5840c89e746ac18f444586d61112227c35111cd10360a9831e87f7127c2bf42db881a0252057c15300ed025605780050c7e17cc2f3863b0756025416d8d131abe32f41c38d5d03820d042de42db812a0344062863b0c7e00141d580af05b607041fd827102e60a3c2278caf1966094c656444f8be6179c1a0844f070e13cc2dec5ad267913ce67a825319bd113e2f985e70682338c6008d1f2742113c2d68700889f0d3427884f30c924cf21fdc5f30bce0d0431d863f07561bec2de83fb195e32c46638c73063a113a1fdc34d09e213cc0d6807b070e039499e844d0d5a017405c86910ee21bf41fd85950b222ffc670831d026e296c30793d287f706b467a8d09063a0fea2dec89b2692499216dc0050cc234620eacb0115a9025631d863f000a0eac05786fb035a02546758d131abe32f402f838703aa357434f8d13197a039403d863f189606740b9818301aa246428885bd0a2e49720eacd13197a0e1c6af863b0c7e0eac68083510b5a2b5204ac005012a0b6c330871903a919262c8864914b51c6634f8515092a33b234fc515010a035424a8271051e094c66c46858a2e075a330c005015e198403b8cc319de039c023863b0c7e0eac1c38d790d0a16b45a44685835a01ec072805f0df6123405c868f0f061c6431d863f07560e1c03186850432359a342c4f109e6) (ReplayFast.packedGroup 6 0x1d6031807482ef020c0bb4175810605d20bdc08302f510460348410882701a4209409588860252333c0030ccd1a7e1e191d08d37012c8db469581e64a32348c00318611a3e0018c288d17000c61246858006308a331c003184119860018c1a8cbf000c60c45938006305a2b9c003182911de0018c1288c7000c60744558006302a226c003182111160018c1e882b000c61744078cee1e5434d811e880b168432343db8dce0eb63bd86dc82fb1694153416d80fa06b41a8817d02d90e9632c838386b6461a1a6c0c10b8d0b6e36787830d4608e2135c5a508fd08e60d6805f063a331211ac0690829076e0db851482fb09ac91a86b082cb03dc25c40b9875a190c1d24095800a17cc2f38095248e20d204ac005059602549a9800525360e0a04ac00524c617cc2f3809524760cf40df80b901e20594042938f003201d49a78d2a82cb02e400285e70be6025419e81bf24c617bc0be81651a5648646a3857f0ca2315c31f819d02863164602894682fb03c400285e70be60cf491d92630c7e076c00281bf059603c404080d7008e498c31f85f30bde17c414c814300ea08540cd8139005e028c20383db0799059600285e70be6025419e81bf2476498c165863f0bde18f40ce81652432351c2bf865108ee16546708cb1187e33fc0c185610f9625144e5844b090624ca0b2c165000a0b2c0be80c90b8a30220bec00524c605f43908cb083ab1bfc392417d800a02e42f385f3012a0cf40df923b059603c49318d4f00fe33bc6828c5100be0aec0c180dd24c102e62248095800a0b2c1c98ca506fd01b63c986aa800b02546928005012a3482002c005248e025411c81b102c217cc2f3833b047a01b499f808302fa0074014824905ae08d2036c00502c217cc2f39247012a0cec11e863b03aa18fc1d3834d089a08e404181b102fa03f4937807f0c7a086420286fb088a120c8d5806d18fa04bc35287710d2202e468c80df188508e600281d5012a11240b085f30bce491c19d823d0c7618fc1d384631a4208e416d933f05bd0b6e00281d5012a112423181610be6179c923833b047a18ec31f83a7069a113411c8455243603440de82db0cbe32d222ad24708a9118e0028463012a491c2b9932502b115ce31e8483235a121222ac10b02b107fe03c80df04fe00f40474095812a054c0ff4095800a000c22a8095183e054469c935b000a05849a58cb703aa34340728d3500fe000c60f8463034e017499f82df00ce020c31f92590342039c69b8075235a10b420b85731a6234cc05c83b509b630ec34a409588aa019c0028003012a30940a88593037a35722c9c003184a118c31f92590342039c03a934f1ab902560ea8455267e0b7c002809502a20b6c2c980d1037a4f0c661865f835e3464072838700ba01fc041865f02f605fc92f465f80ba01fc033802901fa092418b812f0d4a1dc434880b901ca34622c9c00503aa18fc99f82df012a118c033808324b2068407380750ae6164c9a78cc28ae7019c24480d705ae15cc21692ae8b27001492c817f03aa4cfc16f809505b606bc02e807f0b2603941c3925e8b27019c00284630c7e49640d080e700ea07549a78d1885b701fc0ea933f05be18ec31f83ab000a491c6398c7b070e197c2c9848b186a0b6c641465fa67e018442c8c8305b61ab204ad2470006306c96f8c0f182606bc1c380950006491c607805d00fe49640bf81d10d761dc434880b9091214546164455800611549828c1e88ab000c2f884552606309222ac005248e17cc2f383410c7618fc0ea83ab069a1bec0b0823d043201fc2268593035e115405f80d90cc602e222ac00503aa491c2f985e7068218ec31f83ab069a058411e844d08aa0544231806300ea197c21b862f0695197e92382190df601fc2c981af0cc21a3c3c186a30cc606f4342817f0cbe03fc6354685835e491c10c87c32601198e9238219010649640be817f01fa197a330c07f017234540728cbe8cbf06bc345868f0f261e0c35a86a3025e0c746718caf25c630e22c9d24718e631ec0d480e5070e02e434587930d6a07440bf8c8909e706f492c4455869a058411e844d00fe1bec92382190106000c60b8c1b25be303c609831d035e0e1c05c868b0d1e1e4c3c186b50d460ccc606810b25e205ea199c0ff025d07560ea8067000a491c04185f30bce0ccc0d8817d00524dbc19d839f0d910cce0ea82c9267e019c00292470c7e17cc2f3863b0c7a0ccc1d4833b272620f4227c2ad01d60bd2199c1d50592019c00281610bde179c227823d26de093c00c8029005a486c05f833300ea11548d19361086e15d222ac00503aa019c227936f0052486c0de8161047a034c6ae933f17fa13ca199c1d5267e000c6128c1906661654618444f83aa0b2422780f103cd113e0ea82c9063e0f5e07c81e786860bd20eac0050106079c0d8817d00524e3c00281e7248e17cc2f383410006075404181b102fa005c00e802924b203d49378161047a491c2f785e70c7a0f5c224807503c6101422a8593235646b421b842d0aaa12142bb8d05046e113c9c88cd71abe312c967827d1301164e31e84830cbd11560b0823d0c7a4d842418d59088b11141a64405880a31f2224c00318390f5e1cf8153069a000c31e8c17184a303c60c831d089616541eb8c3126c2120a11cc449069908d667c85951a5d)) (q (ReplayFast.packedGroup 6 0x1cac37a4d198556031c68c4d1f8a6a151a68cc0bb05e9341600a8025046d315662a859a8ef31de434b4d039a0a340c77581851d1934568fa87aa9a0b34147bf4d078dd2341a689c4bd0905344617e91f89a1f00cc03791cf0cf13436040808303ca0672685c18903023a1a684c0c701760bca683c7910c45341677281891d05340e0c081831cc93406167820b049533fe1648cf899fb014c0524cfb8422084c2fd4cf98406092a67bcc7506be028a67ac51319e302fc25d4cefa752115a676c0f9097533ae081816699d3038c8004ce781d60a2c0524ce3837605d2670c60d0c99337e0da80d699b703d40db80d699b312842094cd78a9633568c6862299a70b948cf4cd18b9a332e338878c99934d5c27b467d8dfe19f2663c59508a50de61658378998b010c08f4cc3810a0b4406b4cbf85aa0922203c41f080d32f607f81031cad32ee6df85951b6d059e02e8166997301640174cb785da0d6c2d28097055532ce2ad85a10b4602a2658c2b303ee09e41334caf81aa030c125801900e932b60dc8111027d32a639a87af0e821cac2d685990bb2192a17bc0eb01490bc617b80c105e1329e8f987049947027c0d04c9999320eba64ec5b10b99326e8bd864a98ff07b463f4c99939614c264bc5330a8d324639c87ae991f195c3234c8d821605d245cc5ad0c9922761f284d6911b227403d807f111a130c27e87410e5622e2645c5f50aa9322625185c6990f03b425d4c858cae320e1a4863298ff14c429683af13960ea263ec5450e861da263dc6010d2d31e634b8c778ce2174263ac0ed014931ce27f851898e31e1c3784c6f86d60d5a636c3e909ad0c8e17d836d064522e603f807d11711bce37991f3268522e645c859d8b5a1672634c1e90751319e38b872698cb1d2c28c4c6385a20dfa630c7870c41317629e853b005d316e2f4855a98b3049c2684c5785ca0a0a62ac72b0d2d314e973835898a30bf41ac4c49840a09ba622c07f00f211ba621d34d0ed131069b58620987714d42cf4c3780fe12343864c358c8a11fa35bc1d10d6e023a618c053014530be02a8236985b30bc0d58c2c985f3e8c0d781ad1e412d4607b8b50985b06b47b14c2981b6038c75c4c1f983e38141628e12984f00ec02e80dd184a0ccc940867e984b06240474c2381be119c01f80929843037c233803f088d307e15c82b71c65307601c841b080209940374c1b823a430420f90ba823b106c20e90bc8083010408e4c19808e028a60bc1b9022205d260ac5a50909304e06180c10b89304616582f2981f03c4606c04d23691a1e15d81f90d0d302e17980d50971302607c82f2878f0f1c1e285fa980f0b2c1c98c00980b124c207411d84360472600c0f905e92ffe03281bf01ad2ff61cd864697f713fc33242ef859a0bba5fcc0f909712d6615f92ac96a314940f849cb8596070c4e54b138386296a580c109027d1ade34086b69583128c3d04a6b893e08d252dc2d9239128061dd816f893e4772036c06d02dd239e17e8352913703cc8e04859830a047a41ec49323b920ee1878835a4161c0c1c448318262209e92882408547030405f837e85430a8c15086468f970eec8ee47c3805a0fd23d3d2bf02391e8e94086988f430b642e3477b8ef6074a3cfc1c30a191e761dd82348f37007c11842a9892608d2152c2a90c8a0a923ccd1d50a911e5605080a901da47ba3bdc77b0d71101e203806e8f0700ec3c147938aa608ca3c5c0ed08f60292343c08f0d0e099a3c1c08f0eff1a0c3bdc69d023d0f0631c870b07150efe1e083bf0bf505b60c2816c8ee31bf43b5c7390a310cfe39686fc82db04040b64337866e17b419f444780f2111a3b2c60b242516fe16185be8ec7037495e416d857a05b23b0c07d140104de16081368ebb03d48de4759a2d62d42199c1a706651d5e0348c608cf301e433c475180aa08c2037c05b00dd15262ff8548812701e4049426780fa099a0b7c07b02dd10060308400811f01e4047445380fe114a1ffc06107fd100e03084028483017c120413180ba04c2099c05d026504d602e8134825f0174097445180fe1142048c07901210c4e30083128623180418843158c020c52187c601061d115e03f84568c4717f431146278bfa189a134c07d04d1152e2ff854a8a8b17fc2a245478bfe151a083c78b020d1d3e3c587608ddb1e2c37647438f161d5a37dc79b0df51ca63cd87288db31e6c36c40118f060042399c7830e651a763c1869c8e1b1e4c9e4470b8e1a1c2a37cc70d0df11ba638686e88dbf1c3436f47398ea21d3a39ac7510e851cb63a8872c8d671d44359472b8ef61daa392c77b0ec51c863bd872a8e3f1dec38f47198ef61d622f2c7a70bc91c5e3d387648e231e9c3ae46ff8dfe1ce2387c7710e691aee3b886ba8e031e5438846398f4618e237ec7a10c711bee3cc86388d2f1e7c31c46658f3a18e22f2c77f0bc9041e34b81068023199400846dd8206017493846cd80ce4dba364c60126651ac630c92108d5f02148f846ad80b246d2355c06923451a9607991a08d4703dc8df40a9810202a2052c08101490926033824888bb021c22e4461810e1182128c06704a10936033824c8497019c125424f80ce093a13ac08504e909be042826e84e302141384273810a09ca207c069081d04fe032813e8147020405140a181020282053c081014d) (q (ReplayFast.packedGroup 6 0x461c179506d80d2019c12b906ca2cb02f420b80cf097249246ca87e10a46007c93e847922ca4a5e16e82571fc94596001864700d2019c94b839b22c94a5e034806724564596823907584aa3ff2784c52300d24a5c87a4523819a01a432c8f0920ea4a7c2919164a53f01a491590bea0eb1964066841d1e7e148c91590ca9e7f3cfc8ad4f0980ce3c2420e825720fe148c83c4f0980d2019c12b90750a463c2294ed31d0de14a6e0a785309c7338fc20c8e389c6f0e6c6004e0f803e0fb46174d079a0e35023f0cd95249207f420b80cf019a02f40348063003e392c7108e3d20ce10647238e511c6e49f494b86410c861964600884b0972383c23d82e5055e1f8294bc14f0a594a5623c84b8a52700fc13d844686cf0d9c32f5267812a1a2a924c417019e032c93385132491499e06780cb00c6499c2898e4aa4df17741885267a4ce0c6c45984e511093c26034806720e136560348d951e0e018c0348d951e1201946d191c98a4a055a6d1c417239136566ca841d1e2e07f606780cb0a2907ee0fe81fb0bc9368631085e50f0936560318da300ca364c933926f1b2a368426d8d9f0a4a2212937c06300ca071c0ab52678a2e0c6c933926f00c6033c05e8417097a3912948c5390aad48b69168df8a51b1f3c0e6885ea4e7163c2c685390ab51d8e03d8762a4e314cc2a2526fa4e6107420d927124de105c06780bd00ce007c25e9079226e49f412a902ca4fb154c61752738636499c20b80cf017a01a493e5271a4e249ca93ec4bd228d49ce18d926700d2453a938c41d082e033c05e84bd22b949be20b80cf017a49bc25e8f128afb482c18a45798afa17a42bc526f882e033c05e806924de12f4783526f882e106c8e48f0524de0c6c2c7526f80ce3be42a982551de549ae20d90eaa39f154c8e7409183120242934c6050c95499e27384e1112549962d2809f090d49861b5920e99d706ac675525f819a032c1c78380a4bb1e1c92bd20b061d37de03380631bee37a41298e0e9aa7354c313477f8452152a048c77f0121491627f92cc9c67186c1a28e3290770bec41d51f585ce0e32794c4db1e5130761d98c1c9fcb01a403380631be23cd67f28259208d20768fa881d0b023cd240ec81d09c249128fad1f51e6b004c00f8237019a02f4034806505ea495c12a82571ffa3cb480084db1e6a49128fac5810b0e47d292bc0bd019a0bd40318013003e08dc92b8ddd1bca3cd4405823f05ce215a405c2e71015495e03182531c163cd492b8223103e08fc45a52578fde08fc400524384a609547065241992e3de66a2830e87ab0ecc1ea48ad86c60d0240ec81d047e22b279ac0cf017a3cd218dd24106353cd62c284bc8637490c1a48f3500ce41fc8ad831b20ce033412b8f3f9802434a79ac31b20ce495c924806520ce3de403280671e7e004c00f8587046e095479a5257a4860d24034831b09b64524833806700d241d4066825722cb3004861506780d201940318e4b1b7a136c71e431ba4860334065906706360d241a3838122ca205218dd2430692019492180cd0196212c18d8347070220541b68f628637212c9219067068e20543fd825704aa0c7418d883aa0cf0334065806706920d1c4258381102a0db48335243a482490a924c06500d2033c05e84bd22b63dd48a4841d09b62192921c06500d2019c883910121ea3d6c82e84db2486186430d9245911608fc40a5243a20e01a487a80651eb6136c06686330cae212c60082e72155490606780cb0a25459603280631b7a0c747175151a10645442b091648e93326c3a4523d819e033403480670c3217142be523b8b62192a91cc36d240648d61c492338e161ec2916c2531c21328e1af8ca2a457033405e82f4a427095c12a8ff6a3eb203c11f886aa3e301a403391d38a7215ea8e8c2572145473e009801f046d472606780bd09791c8e2fa85f90429008600d8021004e00b4389d17309a5114622883d50e261c8a8e0c4a1081d0d36061834ca37f0ef422e51bd8572037c95651b7841e09221e5c3cb0bf546d615d8240822b045409f4dcb82fe05a492c8dcaa367039c03a42e980fe16540fc82e304ce4b041749350a35b1cac3a051a780ca018c0f68156a34719648ef42a9887a0aa422051a189ae13241fa51918bc20c4a7d1c5350a893c861e885449dd73bac38c85470bb21784311920d06253bae373878d06261d9e2ee86228bb706d4661446d88da177c2ed87670b3111b6654846c9dd31dd42e84d758a7235d2390c6970e4211c263ec5ad0a6a31f42cc446d89fe13d219fc505067e11b2772c5ab0a6e1662771c35f0b4a027c1554eb986da0e2a753c3a705ba173269ec6011a793a3681f90570b2a4182743c7430eed3a0e30c8e338cae18c26dfc0810106078c0cc4db787d210f26bac5830aa935be13f8ea69ad7087c2a54747876e1d1a6b3c0250491358e25685309abf45ec3264d5d889645ba6acc2dd050535567748ee30306398a6a9c78724164d0a6a7c6051a6535363058c769a97168c3234d478102021415582a50b4634126a2c7190dcd350e3c386229a830bec1884d3f8102020c093819e9a630d7404080831a6134f68e986c89a730b8c63bc62318ee1e3269bc78724161b2269ac60b1a6717f49b64d3183d20672695c44b09e9349e28286649a4b1a5c33885ca9a47098c1ac859b1a43) (ReplayFast.packedGroup 6 0x180468851f786d61bc48fb88e6a6834d0c90686f08427084c1028556a67b09d499dc02d2655473e91d91cf0f554ce68fe864ca66f0f9c6ba533386da27ca998c0f709791b963728d40a4df1bec332878723e649bc311531b8b0214e498d418f839a063a836c58120d94cbe92693298eea172a91dc60d24754c9629a92bca63b325c2e682530ac94c6e30c8574a6331b84187531783ba0d241d453158afa1e1a988c31523e61cfa983c01b046d4c168e4815ca607325c584530198a247ec36452fba63a188297cc57f0aee16148ee52f7819a00ba97ac4ad0a514bce1f3855aa45316b491452f187e24bbe117855aa5c318441b692e099c316c467052eb8df631c295fc36b257d1fde08e87f6a5cb0b9c63c52e3858e0bd23dcc11d0f71310e621859ca5c308fc6fb527da6d6189a8dec4e31881372e0e0813e8f2b013c3ca4cf781ca372a67ac0792379296e07081d290b3125467a45238102296a049c10110b100f601e809287370e6c291446d8b5a11b2655c1e50a59309601d8c2489fb130c27e4761857a1d821bec5fd06f9328627f851c993f083493e4511837a144264ac1bd02e9324e1b6920296a303b467b488d836e2d42199c05d06651d5e07887568cf3036c33c422580f601fc65091e7193e01f464a933f1926089465585ef0bce223296dc17b00564964069932b0376001296cc0cb00c6033c28a80769b4706f408b45698ad2368a8d9c04723654b5e03d807d18a14b5625182d301ad22362b0857f11194b4e08d84d4a5a301fc448916f11414b3e08d8314a58f080c12452c580fe01f42ce52bd8446151a95dc6412573133c2f58632a56b16b42e552b38c1e192a957c5eb0c5d4a9610f8c96a5370b2412752978052005c11b527d864a0932924c203049902de05b8402999717446658626a45717e419e51c99602057a8e0c0ed014d46d60fc91b4a2fb03e407a852aa0eb16c42d68b8e9fcb03c417a41e79c92079c8a54f699d0e173252dc06301ce296a60cc0e718313d3e2fd83bf1e7f15040174f3d8ad64702357c20b0d5d045e08b921a9e6b3cd412b90748a23126c28845c38b86230c11188ce8b87086c10f88e08b83170406a85c29bef16c432687ab0dda1d3c19085e10ac9368e2f485ef0bea083c164824a9b2b014c0504527897610ea08ec5271fca047403280671b46107479e841b1ed2105c03184631ee6365412b8f4e9b4701940318db91b4636f40328063023647226e5c189253522ce0c880a2910b45f43254167834e03940b346b78312037435b47e180f201fc7514527823a3f9408d80670a4e10743f0888520f2469c91582572195221608e811b00ca018c0ab811d02361f848d385250a4e3f9420e80cd00ce41fc12b8f3e903b0c6c45947e1882e033c05e84bd1fca149c20e80cf019614348ad451f80ca018c442862702ae1e3c0e387390a3d149e7f2806700c64a5c26d85270fc237cc6e5888509ce49f44498349068e20726e5cfe5252e149c08e84db0236032c03280631106055c0f287bd1b9620ba293c11d252e3f9426d811b00ce019492481c71b46149c29291a7109637dc44984d10bd617e494f838b06c60d041b68814a53f1c148e7d34d0de137de08d80cd09a2135c2f5862f1802473c6fb5297823a046c032806302ae018c7228417019e02f494b84bc8e130e3429087390e114a5e03185251c9545961b1929c9b2b459406780cd017a36546005295a21e43f42ca9094a4fb018c08e811b24bf01940ad4fe5823a01947f280630236056a7f2d27d24be01a494a92971fca43140348067208e09548e78ffc9fcb4a5c93e925f00d2019c7f2907784ae41da7f2d295239e3f9294dc27f011d4a5e08e811b09ad4a561cf922a832f065c3234fe5a52e01a483a8fe4a4fb0474924c11b24911e6e009879aa4bf018c03481fd1c79216601d8858a493018c0328156a27f17ac26840918076037404851338aaa42062fa84d4a0e7189c837cccb0b95024e13f8092a0db14e42aa4da58f1a189a5fecd990ac236921d0c3a117f93dbe37483149e1318243104e0f8c4648341884d95897a468c17947e180c6079c7244523a266107c8a7439b8836107489f41e7883a457208ec0cd1b2a49243f0852303ce107408e839b21fe46c4298439b882e106c20e852300060194031839b22ca191c784815d019a38da1cdc0cf019a02f48768c01073612e208ec7e103ce107420d80671c1e41bc12b811c9c1f1f840f3841d00ce383c840825721a9383e6ca87e103ce1074033801f1c1e412c93e82552005383e6ca87e103ce1074033801f1c1e49f412c8fe89e1314940a791069c1f095c3f04c1b9a8a152a0f3cd9524921f84291806903ce4a6c87841e780d2079c8a787e100d2079c9248d9500ce41cc87985230006033400f8e0f04aa408c12b8751185e306c2d18e370c8d383e03481e71b2a1f840339073003e49f412a902283cf49246ca87e11e121494032806302ba1f8420f92491b2a148c0018417017a01a4009906d2266079c8b286471c1e33dc0938ecf1ede497c8904f6f80ca01a47b7806720ee0c7440982570f6e0954862808d204e0a5c3ea4e0f80d2019c83b82551c1e409a8b2c0cf017a4a520f3c06900ce41dc12b90c5019a02f40f3506d8fc2107c92485230006105c06780cd017a01a425c916520da306c600839b8736)))) (q (q (ReplayFast.packedGroup 6 0x12b490484d7099253dc320848708fe0654362852aa9ef14c429481950d8a12022cfc2610b3d53d62f584cea9e71324a78c3df099d53be3068bd28b3f110c2cf54ed93ba08a452b449d8b1e15d21b9c49d06e553ae304866ea9d316b46688626a9cf1d5499454cf843e533aa47d48f0f2d53963078611154d538e919864ca423186432a92109993183c2618cc90c95538632a8d62a9bf195464154dd86da488467044b1896212a406b54db97861394a528b82a37b17f48de54d98c16188a189c6110625535e2808baa862708a418954d58bea1324a1a4f3f8a7e3cfaa21c3cf2885534e08d8cd6a79f14d49e752fb8c0a4bea6d2cda50a8d0c4e29a82fb285e17fc3d487ab06261e02a68c3cf2815369638c8da4a31b46343134da18c1636828c6d18d1a3d357e6af8772a7770db42d693baa99f0b9c7b48d1ea99b1b9c38c92bca997183c2618cc90c9d026e04d81a086e7021c1b954c98e86325a189c4c10625531e0b0819aa98b16b432592c91a3d530e64285eb18b1530617092348e930b9c2e6451b8e92146aa5fc5ad297b183c6a454bb8c1e184455054b985ce19728fecc9323fa4ebaa5bc5350b3552d62d6859aa967088ca59549fa93e1742a59d3af1a8a347a7bccf791a3d197632e85d0a9630b948b894afa93e0e22a56ce870ba152ae6538310a95314dc30a85ab294f08fc2b254a587ca502aa51c49d07964caa9a5c4a7269546b68d68598a9430f1c11a53938bfe4e4a9e1c6092785527e3388706a93b0b9c665549b85ce2652918d2312475526624d939ea92f0f3c939549589224e7aa49c2e3199552462d6943aa91f1cec27b548d86924712a45c053033d52262d69346a90f053c31954858c1a2dcaa41c2e50b9952063ba8c9ca8ff0b8c173899aa8fb0b8491c547b8b8242ba6a4c6fb1a9151e617d91f8a8ef14e42ac4c418c721ba418785dd18810fc62d0801b01360fc49ba547585c60a026fbc6111bed51ce17d860b0641344e04080870176032468953c38a6e16ac9e151ff824e47fc67e819ea8e3138c50c546f82461352a36c5370b56166aa35c60b27d951a62678641191549f62fe927ca8cf141427f8a2683c307840d080e702ad51962828518a3f318048fc54638a0a13fc5485375a6ea1212a30c48528bf03b425e545d85ca0e22a2dc2c704dd5166304860b153d515e2828770a8ab112c236528980ba4a22a29c505287b50f434b54518c1e16b4325476b8dfa13843b5544f8b5a49a2a26c6970ce2173aa25c5810c69512632b86b0a7ab049c9ea52d38982178c96945cf85c6173aa23d2350c9951169059428a887130426754418c4650fe3c6943d8ce24ad2a1dccd10de150e610d830ea86f16c42e554358af615dca19c4a123b94cde2d09336a86316b4837d06f0de150be2d686110c9550b65548501152550ae1038230a4bb0bec92e5257a4ae1ea2a14c21b275d4e563059394a84f1bec381838ca84b1834a11c5b123d550663029418a843141c2828934a83f0ef4230541d8c1a16c464d541b8df61ea491d4eeb82363baaa0cc6f1231e1e1c2f092568eff08a4775811b0efe335e1e784d68eff08a466b877f0bba3de2a0bc2fb25a74b4c1885415809e0282a09c5f5099d504628284ff1745503e1b1866ea81b141c27f8946a817049c26b540989c6139c5ba54078a0a13fc5cf540586da4cd2a01d4030a0213fc5d6540397ba14145d25191a3e64642a00c12709a94ffe30e85410bf54ff65f184ff17d94fee9fd8bdd0a0625429fdc4ff0a0e252251eca290a0228f29f8c5f50bd64fc246fd3fb11be140c51e53fb89fe141c46e53f9956613fc55553f7a0b2095c70e53f5a7ea2cb42808b42a7eb13fc2828b2aa7e72e9c2808bd69227244427f8912a7e3091c2bf53ed8bfa3102189d1f30e860c4c9f68548a7df015c1fa53ed879e4b4a9f5d3eb126e14144a853eb8a12141c5d653e7a7ce14142838930a7d31414283890ca7cf2e9c284894aa7cb18747a753e3839a3ae29f0d3e11452142446f53e18a0a141c46c53dd9456142447053db8c021bea337c66f0c454f661b6883a99ab33547d153b985ba4ee29ebc22310754f560f181a0a7a709242bf53cb8dd24f2a9e8c5b90c1a192a6d0c2fb1b414f3e10f918ea79b47cc9e5c5dd061d4f2607480a0a7870ff427293c2a78f08fc2b353c3a78618829e2c7110f094f0e3c687250ac54efe17d86150bc94ef66a28314a77748d49a3538f8c3a0cf2312d38f0c494ee60e3838ca76f181c31153b583da14b29d9c229275f0bec18743cb87920f2a7b7cf6f0c713b9634b872b1dc94eb608e880ea7570144051539d85f64e729d4c1cd07814e9e6a28312a74b0db437253a181da028a9cec217061d4e6e1118c96a72f124422e53958c02310292ed25d0de14e4e29a9391a3aa151a9c7c2fb24b94e2e2398491099e4e06264932aa6ff030c995537da6860c4417d8a66a62b4c54310537b8c1e4b329bbcc910a314dd69958491090d4dbe0698380a6db0d6c647536b8bfa17fc5294bc789ce13945e35363823a21c2423c11d108d1576939855ca6bf17f43008802a37b18248de535b858e09d29abc029005609d406a932aa67b0344069933ca6a70b440ddc1bb06fd4d3e079807498a30584628534b895e035a9a4c6550c8d4d1e308836d0c994d1608d8161033d47ee8fd88e69a23) (q (ReplayFast.packedGroup 6 0x568610d821f14a5257e4af89ef043625fa4afc223043e257aa15c04b2855359e6b380d6ab3f00dc0374027804e0fd2acec033011d566e24a845f097156660818130ab2f081c617559586ba0672906c4e50c1218849069438ab27124425c558983523c72ac3d2db089955665ff815c89d7136c275535fa6be34caaa3c425270954561db848b080150ee019806ea6bf182c3048a82a6ab02fc06984b8a65f19640af852d02ae13441a1931583820452934c01724d14ba61808354a51b01f403d8e7ea4d300ac1fa5241805a00aca8a5235834e4ba4097520f8ce614c28b7d055063a43728b2c6550a6141ce961828b0429419e29c9354859f082c1678248893312641e1823499c3338417392349fb70b3433591ae8ad315a467f855a9eef0b5c1274f2785ba17426d0c6011b413a9e2d69269285e2ae2743c5ad29ce347a643c5b1192e321c3aa83630eea3a9a68ac5cb1d0e15120eec1dd06ee02e2643cce12592325a113c2270d91272628186fa917b17f428492ea914f14d438c872b2ab2151a441c5ad2a8e0eac16e943a8b334cbc2cc482f88ea321a413c56121ed20763088d15240506c60d881748ffb169417847f1841e0932196cc9f046a5284016832d0499164607980630386272228fc085059e035a26ec48b076e0ffa25fc4251401101e01a84068637561c38141fb8446490200ec01d019e032c289806900ce019418d85fd0c0a12fc313878522f6147c99a914d20fe3ddc77095890582137483980ff035e04bc0fd88268a3f0c6c25f801d0a3d12fe18d8605103a0074032806309c6220c0ab84ff038e188c25f851c8637207400e806500c60c6c9af8157038e229c27f9200803b207418d801d0ff6224c44184ff0b222054302811b1a0d16462c887f1105e0dac1a1884a8fe3483c3d78739024e0d0c3de884b039a14722c8c06700ca459419b401d86364d7c06780cb0a2600743f888a7019e032c28987fd09862074307831b0236049c793882505f63504370917b0e761794325916f0b2222f23fec06900ca1ff47ad4f278636033c0658513103a053c1a1928d1e4e3f7a3fed10709b643d23f8c01d20ce183c40e811b00ce138c83f82552629007618d881d1006138c00e81270f6900763fe80cb003a05fc0ba8fb302d21fc2793c893019e032c03480650a263c9c26d8fdaab2348cca99558f8a0a1beaac6d0e70ac24372ac5c11d10c95626033806520fe0c747bb5587a70e56123d2c1690f49561617e8354a0e715848395583a5da01baac0d2d901960074323835d02e955fe0008130aafb019c03285f70bd20cf2abdd20b05fa4b4c2f255799bde158470c5559a96e085c13082a6aa1b01a403380650c3a55642fb8340915f14e403480672a192076457881ca63b14cc3d487ab0f5a1d543a78671263955de2d19575a102156aab9c2e3287522bea1888aeaae318742bf4d7587d235d298bc657262d33de01d8cf6aadf027c60a52f18b4a4bc29b4c5a126d1148e0e18522807b037c01e4cab8caa32aa612c0dd184931162828c44aaab168caaa536b8c024daa8bcc61b22f1355e6ab865123ce0012334c05d0cd131fe32c8c7e99d701ec6754c918a323244327556d8bfe1beaab5c5010cc952aea559532aad30abc15682eb04e9559e1b59446aacb020404384849c9b0e6c726556382720cf2a33c0e7014928f6a338a3caac314ec1f18554aabf0dac4fc52f7818e4bda931d263000953be30294eeaabb0d740f481a0aab7070c1bf55598c3a15eaaabc4610009555629e822d0aad084e1098274aaa706c490d5551a0a2095470a48ad915a19baaa7c12703ca14b40cc8da309a14ce61b593390d910a061318280aa9b01d40ab4d2d8cc234b422a457385fa15caaa5c3ed090d545e10d9516aa870f8c010508ba1162bf42808aeaa11713fc2828ae89fe709844734fed8c8606826b7d0851ade3fb275dc0872a853ab6756908b1d7609f48014ead9fe609e413f8eac9fe73a6c13d8ff2aa930db41b589728ae70dac1aa43678cc200141b38572aa8f0d8c1be554580b21552696d24b1a5a09ec32f5543877a00baaa0c4610a760ef42ad553f85a209d2a96d52d12e10d9e9258366aa7b1654133553b805a00a490d925301a654e6995800487930f2422e55379c3e42a412b905aa9df183ca77553585aa092a191c611064554ce1b5838aaa2f517465386c8aa27187486c85fa94ff544c53f521386d629726efd5171bbe484c7f155318436096aa97c21b0d9154b6501826314b1436618390d8aa03019c06695008f17014c3c5552783820572a8bd5272a2d4366184802ea10742e4718825720d1394672890d904ae420aa95c2d704950ba616182e894ff2b5c1b78a7eaa530dac327938906ad549e12c82531bdd549671190ad2a47095c82f5521a2e600bc09184d0aa3f06840cf81d9243554762fc83388d870dac361551b83ca14aaa8cc36b06a5545e82192131c05545618583beaa270db41b58a6caa23070419b550f8dda1eaa086c10d021e17eaa72c60529c954362c086190af5542e0da837eaa130d1c19c51fb8d920dac8fd550785fa0bec5324d379a6e1bc2a82c2e72471540e1b58ce0aa030194065837f066d53fe4f1836f13ed53f611f89e08ef30b9c3bc54fb8b5a47aaa7cc60910c9306e60d830e9e4314d479054f78eaa088c2a546c587ca) (ReplayFast.packedGroup 6 0x7c2690c59b1a420d4a7dac04f27413da60748dd5809e028a6e9c3c7082129ce3618a728a93088c2a483149ba337446e98dd504aa3efa6e9c25904a6374a6e8cfb71ba2095c7da4f3d8b623da49524eb18c02467a74ec61b0c6939ee28486389a8b0d7c0cd45499a8a1522739c5090cc939c6a5785cc9c6f38dc75f8e9d04f23ac2737c6410c8a0e9a736c4ad090d39ae2f585f9067531a632c835d18d139a62d284b889f3112c65484f89a2b14cc68a4d7f80ce35fa733c5a30ab5399695a8b0a9cc70f3c221956e9cc3098cad14e5f84b2108a72ec6411cb711fc2428e5981da028272bc5f70bd20ce266fc2d919bd30ce0728c329cab0d741d54e379c6e423413e90069c6f09fc13d8ff4998f0ed46634d7f840632e265ec2cf0f120ab2657c20f049530ce15c92ac8e3710bc2b885bf995e104a2c8c3bb1cf50e9607c83a4827b04f42c88e6b092a39ba2c8c5151cdd15be215883c88070c1c9f893fe874b0b34989433181c201ba11cc2bf2a7904f67358e71066235fc09e8e5d18660e9473082b504710e9621b80d3017e03441798c01097a0e949aa42399cde08e40e08e54847306f472b81c31cca04f472e831d0472494409e8e5d066235fc34a8e5b03ea10dc068824104a6157c7318e611c6e300498b858c86630cc4b0e8e648663100c1988e54880704f472e84030472587c72b4403827a397418e81a301a6034435391db0cda095412b8e5b1cc2398c60491b1050e396472f80e100fa07e48da85bf0abe46bc73943938ae2092a198c1c11cdd04f61988e551e7a04f2198c393066204f21ebc6a90e3a100a1c9c0d10492006405f813d00ea584c9c18e6901a2092400c80bf027a01d420b824f0abe068c739848f1cda136c201871b23b604c4b0f8cbc86630cc4738856d0ae239cc73483172a9239640688e6b0b223994b1080e51cc60f5c7304331817e034412580192c3504f60688d7f027a33e41278e5b04b258547308e5507263004735413d9ce235fc02d81a3017e03442af856d0ae215bc7398e69091e4ec472a81bf037206cc7328e571cb20b1403d80e1183a4d4473392c1027a092416781f31cbe1d8413b82e305e6398209ec0cb018a30cc1239615066204f465c8e5aa76339bc0e181b727610e4e6bf8e6304b239841cf8393276339647388d7f01c239940d180d100b64ec418b92c7059e093c72d8e5f0ae215b47348e73091e585c950959f083a39b29d8ce711afe038473280d31866398c9d88e732c4239a42b8832cac43068c162848f1cde06f472b8cbd00f619a2b0fc1bd1cdd58760e18e6e906306fc09f459185aa58742c88e6e8013001c004883085d31234174561d802a02ecb0dce7100ea10dc735561983520adc386561780fa0af495646ab878e1aaab0ac2551cc60cac72e4cb9877e32e2b09c42f1ce1584601691dcaa93054c731538189364e0279ec14b1cc51bce37995849d03160c2d192729cf7109c79e4ca7a8ba329ca1c4c8d89a231646464d55a26e106c7224a7b9d023552534ca6914f20dbc5684a6986da0dac533498794f60db41b58a6892eb55244ba836f130d29de53b836f159d39d673a827d04f239ea73ace7504f63cb2b07cf0d08ce39aab06c1a709b604d2b05c0ff0cd1343e06d8d0e99ff340467f82ac8e13141c3845609a02a417c12a8e22ac0f077c296560593da25f41148ab2ac070dac1b68a64ac030dbc648521386da484aa42c60f290957fe1a38336abfb03c4afdc04d00e957d61b5919e9cff1684afa484184c6021c0408085010602347558e7f089605a442055f98102020caca55f787d2322c26755f587da5592745ce8b192546b622591ad09e957ce2d2919ca753141c9d454ab85fa52aa681c36d1a051d1e2458746abe3168c8d155ef8d92482c38191fb257e0d441c44d879b0e57bc6c182791b1157be13d827d1bb957b606480c70b8a4c6a6fdc36f259932ee65d8dac9bb7060c0e94d879b0e376c13f8dfaabd70bd415255738b5a55caaf4c02d00560c2aaf3c5a10aa942061f6908126d1579628486fa9207240c57e85071201240e28184ff1205244e48985070a062d0aaf1d20907ca13249ba55e183c6577e0938ca2a9af14142848902a8235044a6b8bdaa5df168c1f992eeabbb0ab407580a2abb714f41169368a81b50344a7850317b557662d183ed013e4dd40939542a9c70daca719532abaf49e42bb413381fe04caaeaca47043e25aaae9c2230436273a26ec5e1061d099613284dcab2711d40769592aba307a429655cf88f630c2ae6c0ed01ce10faae5c61d0681572617e826306b1571e1118d36a94f1854a535531a6ce54c2ae2c7110dc1229e16e88a6ab870b548db55c19bca107481047c380321f0a054c04f015156fe1119418ab7b14e4addc5a107da1552adcc5a30aad56de10b9368ab6b0fb426753e5a1b24f92916cfeb245a37aa7f5cfeb04ae09548034feb9fd6096482655b180b656c2ad9c63f0c7a0a9c1b355b180ba01846da4df984a637e2ad7d021091e40ca7e4c0e11f9156b61018c2e8e9b18243a6477b81fe069c3bd5467808e519aad5c05118e956a6a9c83bd0009569e02b84ceab470dbc18083529a57130c6954e81ab4e568c74055a783123a02a8ec5eb2a3929ee569836f14f5569616982749d73124c2094e8ba4663ae2740ce8b03023a02ad1c1851ef9))) (q (ReplayFast.packedGroup 6 0xc0417e89eca26716841f69132a8d3161c1f494690c5d45de30d9176acbf03bcafd84d6acbb17ac90e565b821a133452a55d58a7a080c2ab55d3aba65752747ce8f030a060c7764e8f827a0604747564d8b2a42928a1c6df050144c611080049d2709e4749413589b6593409a4fd59d9a450c2339130835f069c0d78fd49d0b01e403f8e84a51301ec94443c989360f221ebc3d70261532e0b494ca9d5701f403c807f1d5542c685a84db216159661d992aaa187136c8615657a23e136c89452ab80c2123c955565581aa0344286565380860f62b28c04307660f62b27c1e51a8904662fa8118825f069c0974f43a146136c7a1564d891e0f5ab25c04b046d592600683d8ac8f300406a9366ac7b14c40db8528ac73188c3c3924d19a209e42cd558980a208da78ccf190356069c0d78f7e9e333c640d281ad1e493c66ac48f18ac371abc9258338a5ab021496a55df817e034c25e4827a222209c82f536781f212f212fd36704bd57462f685f70aed573e928857ea30756d42fa93688637058418d4355a70e1cf41aa85e323054f5e17393d6ab3b182c7074b799242140c5bc526f8bfa49baaccc3bb099d009e00a8026aad3160c948431b86360e2aa73c34b02b1537e04082a4a973052429648e98c3e0d2a360c6c106d60dbc4744f61835a06ac7b049e186da0dac4f0411982323cfaa1dcaeb0a0e23fa9f2c36525d14f1e0e69532a76b17dcb0d538585fa3de61118f78888f037c22348e1948e23840e68a0ea6e30b0415e903ea57f085c95f5333830254ca089c11310614cbe1b79334a5f30dbc90152f5824204a401752c182724f92528c1a514a14a3630694e6a4db069c09a4d2b8a0234aa6fcc2591bf148ae0f6932ea44319649da4c838cae320a902c6592ba13a761a38e9c85df03e41774d2da4da34b27e4c08126e13da60718fc89d07036ca1d482f892220ba28fc0670a3d07761a181dc9c6b195497a4195832a3da26edc0792519374e2f385ef0b8215ec25091e7261200126b0c0ed2b9d35561ad9568988318046204cdb8c324be2174c05f05d111be282846e99431a7c9c2848298cb03a46184a598bfa180452248b381d222ca52ac0552409294606e8dda94970b2466d4a4383565662349c27b2b390e6602e81af0d250e461c883990c8d0b4e1698c48947317ac9154a2d945a355420e84191c6928b68a39131083e38ea511c6550a51284e2f485f70bde374a4b7c5a1095a0f9c23f470985aa093a2b3cf2b06b1148651c85671496148452c84e31d0652745094521ac7a14843208ca10ace292cb1f870912de41b451185190e960fb437d84b51ac9288e3208d7492df58fc52a85c10b6248ec6bb92208e13159c5258ca1278e3192290c5670a421c2425a8a231472292c6508d612582290a384c5671496148451685051d06284c38496390c5d1c267418a130b0e294417385ff18f114862b38a4b2972159c384933314a217fc6508a4b1d06284c37d874b0eea14848b881c72bbe25ba999c70911c70fb4a05470991c63a0c50985671496073465082e70e11328651c8567149658f42708a231486159c5258e8314264ccc3d487af0e7232840e688e329be502ab1ec567149652e627f8a429d073a0cb238a589d0728e430783492972288ca468e832c79591e2b38a4b148613fc2b38a4b237a28e2b22c6192636474c94882d7258d590e2838664ac8311043ce843e9d071614741563f8ace142ab1ec58714aa4c745285333a4764cd452a93332c770d1cb1454df87d24f1aa5cc65729721ebc91d8c8314a952e62b38a4b09c21ce428c85072986238a975c1cd1d1527ce12382148acf4bac52c856722f227ca2b3c56725d62964a6f950514254f1eab68a508acf4bac52c86030c3618644f98a3914aa48ec2d887ab0e9e159c51183fd278d159e9758a590c32295491d87ab0e9e16c42e094b91472186c4f98603047e4c742b38a510b0e3dec26d916298d30d1463456398c3618649998ce114a94c762d8931d247558de17292338c1e0dac99392330c9d58d68bc813ea9734bac52c94b9038258ce8bc8115822a2c042684c998cb20d7464c8c68ac630f74267562b8a0605a4a474cd199a2188aa63c11b298d4bae2fe92eb0de21e34338929d2c561742b17c53926d158ae1b182e714261964b1581e911c6140c52154b9a972195452c86050cb2284c1738c76a9734ed4509852d038e52e2b16c2e70ba158ae16e82e307560d6c4b74c838c32320ab14c585238538ce2c08e32ac4f281497089e4ac4b14c4b11c67302ad58862d685b117ed587e24b84bca9cf14dc2dc85649e7b0b8c79e52ff8b5a539c7d14d5f9abe172a68ac5b11a293cae03e92fe9ceb3cac73a8e7889f3140427c561d8a0e4b929dec223277a4af2463c507118d586e19d833d05aa32ba2e4c2e70b91585e2a7858aac2b519c0aa54818eaa5202b09c50518f155260e6865caa7b088c9ff54af8ba219c437353ff8c021a5c31c87190dd24c4a9d8c22927431d54905931389ba151a784c4e31e114b761b59334a593045c0cc437d86fa4d8a60dc2fd18354b0627f876aa55b15b47bb4f418c0e4b72663c48d198d3cae0448e751e5609fc7a052a5811209ec6b75251878e47728d7c0e9014d3fd6a1792c91f45101e080840699e3034c678474780fe1d1a16dc1f905b61d827dfc0bb018a) (q (ReplayFast.packedGroup 6 0x5824ab8858880031ef441280010f6e019440f88250fde1fec1118eea80cb032c1ae865925b2033405e8013003e191c2d185a105e61f54052882304de0b8caae87c90ea220842c18e3680031ef40008065104a032c1ad865925b21fbcadf86470b46207a032c7cf0f71000606680bd00ce018c179879b1bbe019c03180cd017a0bcc3cd87e9002605fc05087bd0196196428b841725b2019400f86472b020e741c7826f1ba23c643ff80cb070a01940318d871cea038491a81d70002560a3ffc0cb06861f523fdd1a701951fa63f481ed01951fe677a8d9b04aa3bc23f4c645019a02f417987bd019619641d787cf104a1f543f485a1104659849e7881e8fd3209445e88128f9f0d0c06547bd819619640f691a71ac6046c09392210f7a53643c38785241645eca178d412c7d1ef6401888110861f3a3dcc0cb00ca018c0f6815c8f5b095479b46e5a27e47b22b1c5ab29050df62d1919c83fb066c5a881988197007c00980cb03fa0df411b8563068e033405e806700c60bd42c4922c86fb1ee43d685630c06211c17386230f1a19c41be8c9d11150df63dc87ad0c06211c31187910e161e1c905837d0bd2158c03280630dca20048fa81c702ae046c18a821704361fa41f48e668f73032c0fe8563068e22ec44986e58ac6211c06680bd05ce0bd437247ad86fa07f4423806700ca0b9c3d6920b0e061ee23d6c7ad0f7a158c06581fd068e22ec423806700ca0be41a0836319c11ef61be80cb03fa0d1c3d688030622046c63647ad8ac607f4423806500c61ef440082e70f5a1fe43c387910e1647d40e3920b271a0c423fcc6230c12222a3eec35f054d1f2630387c88f7b211c17393b70f221c2c1be81fd00ce01943dcc38906c60d042fc921c8ac70df40fe861d0ac6160c8f84563819607f42b18347108e1ee445b82e70cde182444447b9908e0b9c06581fd0ac60d1c42387b91006088c1c493a10e051ee642385632b7e53ac3fd4563908e0b9c03381fd0c3a01a403283632b9617dc2bf85a901960d1c3dc88030ac61fea3dcc06703fa01a403283632b96007c00980cb06fa54342c18237019a02f417a82f9068e211c3dc8223061e3ff479690030dd2136c3c886f111251ee61b588388ac71824668437d819607f41a3811d108e01a403387f70ac6088c43487b90c3a14e42bf85a906fa0dac41547b9819607f41a393630fee158c2c6811d044621a410d87dd0b46085c423806700ca018c6fc95b9252217dc2f4886b0682181ca074563819607f43fb834726c604743de87f910d64edc30387870f1a482c392830f0bc21ffc2b187b90ac91ffe2dc886c8f73047443587b926c51fe608e861d23e256fc43447bd908e032c0fe87f7068e4d8c08e858d05ce18743d6830f0dd21e44a7c86228f5b019c03282f90bba22b20fec7ad023a07f4438880f0fee04744238013003e21943de8217046e4ebc45786e710d64d9417391668f7b047442380cd017a01a4033806505ea0b9c3fc822310d222bc3de886a8ff3019c0328f2d10760c747f047c98b5633423e2d6571ec51eb63d687c500d2018c6db47c58f5a032c2c3834a8f5b1eb43e480cb0696538400e47b585f656723d6c85f0f92018c032815702361eb43e285ff108e0b9c2e88775241635043da87f90a1231e23e2c7c50ffe21ec421c2fb0a1247e22a4c5330a911f26065884310be032c0a7889d18da21843e4887d116a1424a9e880090c3217c065814f038e227463684d7079e2184381875524e21f143ff887b10e714249ed4861a3ea211a42fc06500c6049c0ab81e50039215e9648c5890870d2c2c2923c902b0d7c04f85a5055d202e1af85a326911ef611f8f37208e136c82547ad8f5a0d2c06547ad803a48444108815019a02f417a880b0dcb033c066806900ca16c42e38f7a83fb23a4065c1fd019602f4032806324be057409381f083fb211c3d685fd0dca019c032806302ba071c0f281fd10860cdc51c836324121ef41c5885f10e5210e0fe87fb00c601940ae925f038e046c42393a5102907f6031806502ba07940fe88571086441a42bc0651eb5210e03484db21ea223487847ad80ca018c92f815d0236071c3d68803108e52ac42147b98ac241ba372c847023a019c03286e5066e28e41b188570f7221a40e384d102361fdc1c587032416088c18a47b98f5a1b9442b806500ce0cdc1b18a3926c617f492f81c7023a211c09395b50f7221841c5885fabca1c0a42bc06500c60572372c11d101e211c032806310ae0d8c0ad815d0fee046c0e386e490af0474432884706da019442f8f5709b6438a3d6d5010f59215642a900c8f5b435c42b8847023a45bc9a387ad0ce21d228b7c5ad10d9217e034806700ca217a86bc857275937d630c863290af215c2c280cd019e171c05e82f51bea20842d8880b215d37d642380cd01960e0405e82f506da37d27bdcf55218e136c86b4df585ce427a42fd16f1ebd216e11b8dde90af479400e48558ac2405a423c8470039212e12c8df4908f212c423885f0c0a216c3104847908e033c066921110ae171c30685b110aa458a425c84b1ef6217a425c84b0c1e188c42dc78522f6513c42d4f7b9096211c06780cd2422215c2e385b10c1e01a4032885522aa136c7bd48558b0e4c7442a5663824e055aa45c05729155986304860b1029497e031925e8603) (ReplayFast.packedGroup 6 0x25829d9cf27102923162fe86fb27b623143bf9408933728349d9899aaa9f085c1e7859e986b12b42678643186a4e04294551fa69623b4ab588f0a813234cb2189eca63b062c941492da81224b2958c4111d0b0f1426746938c1a4c7205ac0db0d25002605a80088e9b138c3a643e18a760f82197c07b1d09044e197811280934ac400b92db0c7e011c024951eaa6b1804abd474780c21d1a28dc4ff0a3554862c09644a54b0b74952400981660022a89c0e52c31323608b8c8ca35b14048d6550d8eaa17f43bf85351f4625e44b983cf0c1255eaa80cabd0efe260a2cfc26f0b3e55baa7cc3651321222e313878724161d5429a888b1f45289e2818a26a9e317ac438409d8036027402b9374a9d72eac49a54cb892e12e2a5ec4b903cd52ae26685faa91712f4240548389fe141c4a1546f91ea140c555544f922a140c5a248c5918a141c4be522986d648a2a10cbab128e140449a4bab8a0614245d1494fa842253c2848baaa85f17f43328d330e861764304860b0a8a2a8298fd279263d504e0938d44a81f190432182a685ef0a6417b53d5898658aa9a3c15d27aa20c298cd3470a124c629bcc65926f1322e2d08c8aa81313fc49753db9566141c47a53d582be04240ae53cf8bf217b48db95d0a77f1ef49dcc4d12c62216a9d6c6c9275e299a9d5c2c303f2165479553a58bea51bc41053a38c4a28329c6d38d0a0e1424549538d91da1414479494fa842253a8cac5010a0a2f624d4d195054d03a607482aa934b269428089a8a6cb341c3cb53639ac2133a9afc0ed27554d3e0b495c8a69714242818a90a68f250c2808930a633140c5cf52f5960e141457652e382c20224aca43e187c2579a93fcd0124fd474e29c91d3077650d292fc3e324bd4b6628294bca4c719648cd4f198f7a3c62696c00524c634b296ac3e928261562969c0d504694b060608c30a4ff092c16482a6a4f3030406a84baa4bf14e41f98f62a47b0fb425a52359826587a902c4a30a5147c62818509174146ee7bd8004a34f27f41b58a0c9db33b647d981831fbd467e1f4940a827304e44105195a7560aaa8c0c5f72301322e1f68c8b2b6946062f4833d06765754a9a51738186034c0f8516f86d64dea772c44b1dc9459e1ae93d4995f39ac657514382820cda87dc15902ba4366024934e970f50245c350d7830a3eca83fc05303413dee9338d2c9ec71ef44114f4f8092135a1efcf4109a2133c1ef885a9e8313243de885b07de135a79fc5410bea14fc78cc85b09a13bae26495989d770a9cac482aa9ceb569c2684e55892649423e7c1c301ad07be3e781ef01ad37e6085817a90af049c42b4df78a06532a184c3092ac537461db92aa94730ddc06b491b9472246c48f4db785ba31da6d0cb690a12249a6b3cb870a0a2da2698c6f10f1a19c495a8b8a9a0f45ec6494cdf86de480c0b483550f5133461af819d813e067265cc65910d11d963b28cb91a0e272c9af4cb992424d7a3b2ccd119be1d9465c8d0786de4a723b2c35d1512287c1b787652682058408d81e30335337e57095bf13f12b6656f850515b1334662e929c993305a42818c98817b02f404f88b4998719640f48e549973571c4f242318b5a08c264cc79725ce4c8a421c1e91a62210c9024c5da42631745374c7f83ca06840cd91b3248e055a62ed21306de2b1a589ccfb04e52b762838d3294ab13fc48f4a4b8f7a134251cc5030a122d8248dc5011235272e47585031509248647e850315b923a647485090a0e2d8a474c9210a0a246a45dd3550a5d22de06091ba916b1344265951e915f30441d448899d8e43ec23390ea817b134426b84cb09920fd44448053017922b663a8530914f18048ca489396ce14045be487da75e350410b811b10f9222e1e792d31b412226a4583f48e9b13fc3a64881935613fc4d4487d99464ee440a426f86be09ba227c44f054d21eeaf4925090e317d42fc95ce90db045c0cd486b9a8a1e2a434d54f18b2049c0f284d70a6214b4029847b1b4607f20f7c1ef0a6103ae3048d32814f03ac05340018002596a389c0010e25219600092d48233000408c48618002295242fc0011495216e00092f4908f000496048438002326241dc0011e7d20e6000927e9057000465c43a580020e92412c00119bd208e00095129043000462e481f8002359a409c0011d75203e000952089630004258480380024362400c00126951ffe0008f4e8bb700042ed47fb80024e8a3fbc00119851fbe0008c7e8fd3000458947d58002272a06bc00101ad1f3e0009180805f000401747bd800245ca3dcc1cd23e91ede1c4826105ba3b8a3cdc2230a660bec9df93188ea3034405f82f303b90e761b2919e83af075c68f438f8efe26a2137c5a5013e0ab2118c671114e17320ebd1430eb504760f4959481eb03b425c40cf8946144a066c7752905032e2c68556817b554c0d0406980020204017917329e1019e07a92e2803b03e493c40018002032c1a487b90039019608d8e0e80c70bf47a0400180024d8c000958b0002182400e80cb00c61ee49158343023604743fb8d07101d007e81a8e4b04aa41fa000c0010039004e11f8df68003032c00083430002032c32c92d900ce018c009801f00d20d6c32385a300ca216a034c0cd017a019c0318013003e0bcc1188dde80cb55f406780cd00d2019c031829b0b8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2366842825711b14216842964d215d393e8728f5b063a4172721d347075138e6243939e9b4b0b649874cfd806a00cc09e4c759c02393c2ca8e4287370e6c71c4c3b892a14b2605c0f9181530d62d68d5e975343c49358e1c96a3387420e90f0969f17e426940cfa706033a552c0870901299e07b84ba94c339fc1f693a492572e4c281892a920b24148404a2799fa31d4503c45f0a5526668ca8ba109fe2ea24bfd1f112652436486894d8a0a14042848940921b266449695710a062e72482ce7f07da1684aa1937500a21c4caed80a1018603b499591ee8f2b1e542848a2691ff23fc2848501119523fe46485031365226644c85090a02240244ccae90a0623fa445ca071656140c48647c795da14244824699824e222a2b9c7c70a062262228c5030a0224ba1dac94d0a062f62189cc3b296e0ed42468450844f15cc999934280db0c4c036822711f217f4378934d0cca140c557459f8a0e353a113c2270c4a01b418982270c3e1a64a808520844f0c4c0368ab714fa2a94271949c80db089c189806d0c4a187c2cf8d4f118b4d2c476850111e1089e4628227062651bc189806d118a2a8430486230f1a19c453c861f0d3245c44bf48c58626231437887870eaa257c68f48c58c0a0c4c113806d0c3e1a6446285a50a6a188c66a918f0f0e1e343c283cf042e08c461a89cb14c213941a58a6694c327a4a9a8a6094cf49cc88442318b4a08c2462c227062617f43788787269a1d547d183cf09ae049ca8f4227862634cc30494d313d101b66a78b4f062636940368d4f169e0c4c31387872416089c1b4d39d0a0e13fc4784227824e420410b822709fe27b43648a64844f27ac3648a6280db353c5a783131b4a2d446a783130c4e1e1c3c2934d118a089c0bf806d247d089e27f93f92c0a4632036d38724164e8c4f7897f14ce4df4ae4822704c60404473811f06d201b29d1d50d13d548fe53c950d13c52d466a78b4f06262d446d2cda5247e4e764798503155148fe27f850711e23696a52916896a336943028b5127f13466a2c8d328e430f3c3904b4f86261bae6a7866fa8c650b2189c313169e148430586230f0e482c3c286eb0cde50a44d04bab810a020468c4b4f9756513c1898b4f247e182c3118787270e148417d8e0f02364e7426b83cf285e140c0c393e516054e7630586230f0e482c9ed8954a47f14845aa8e6d8c16188c3c3920b27b52eae305862306262d3c9a685fd1cda2eac69a4e6d926a55ac4a34e1b8a1234d26aec3e92ae92d3e189860b169e188c3c3879124161c2c6ae887d0a4135766ae86251c36357618994111a692d3e1898b3f1aba2d3c3128313167e35745a78e1b8c3e1a626aec3130c16138c310878f0e7251946ae8b329bfb42041f695db045e1c4a6aec3130c1618843c3920b0a4231dc16e939d10293186042808105592d8e10b925c96a3188c3c3924d0eaa2d3629a8cd52a9e347a503c5090a0224424a5cbd70a06252a2cfc5a12306513c31283ed069648942cf84d686270c4c30586230f0a45eca4449999332139c2728b9493332d7c2718b6292df168499b83e712de12b47368499261610ea46cce1b1c4a16546fe4873a366303c157459f8b3e4dd23cac8d90a02237234cc1270d32222a189cb510626187c1a58c610c1617f43118787269a482c6ae88731a66281c264879509ca2d323cac2f1215226642d083ed09ae4dd43ca847521fd266691f82e30a062662439cc610c16188c3c38d5d289e4e8c2728a09121e21cc594544f9cfe510eaed8f412b694e8e3058623269a1e1c2fe946b247e57942818b2aa47f2434ab5891098c331b408d8c60a343130c58e4a07a4161344503811b2bca350446b4d5da416281448593af10e6085c8c18b18940f1344ada811b1a82281a639c49908752d461898b508a8b14d42a294430bc92d465a8860b18c2046c26b83cf19aa2cec590944f09ca4fb2630c60b0c461e1c90585fd18c12d4630586230f0e482c2fe8b510236318637d8d4111ae140c5054b518c461e1c44e84d7079e3354507891510e62cba2cfd23f250a4c2c98243138b3e18941894b4d941250a44cb46258c4a266e32188688627167c093861f0d32222c189899b09ca1d924cdc60b024e187c34c888b0c421e1c3aa920b2add222e0f2835f0342026465191a118b11a660f294e7195a066c0cc86431ac614b429881c116a2005c09f462583ca049c636819b09ae32b41f981e12a9901b603686988b3f182c2cf916b1aba350a2cfc59f0c16188409386251116420410b93a291172cb49a685fd2ad62d0a312c60b0c421e3c39c81271116420410b862518e6282a445c60b27ea4fb22cfc60b0c421e1c926920b0eaa31844458b1f169a14d47d18d1f1e420f3c10b8b2d0b3e266a445c88b0c164fb427f8b449117182c44593ed09fe282a630cc611abb502c1e787550e7a3e8ca52919f165e2d3459d8d5d1689534ea1794d324dd0c4e504899706262ceaa04c2e7264d19be337942929f14f6e11193ae9b4b189c9a685fd281249f46d293daab17085cb174da58a6a088c6d25473842e046c840466f8c164ebc337825328e5560e1718996a6b70ab49ad82ae8257162488441238256048c4105581a1024da409581231cfe2082abec23f142155ee12b909eaae3141c93e556faade2674a148a0eaadf347cab1c223043e) (ReplayFast.packedGroup 6 0x489c2ab897d27ca04e20aac9470612029c30f8d4d0b460bb42ae95fb02a90bae394802f2b7221c42c642138b46157417695fb05d60ab41c8858d042505561a1812703c6504c92381549a9b251c4a7c0a706ba0d0c09381e30336068492396148723168c1ad82ad010a14e4733861d25de0f8c401933f2a82499c1c849478612251c16e861f209649f24a3d2211bea4de2184c0a71a9a18744a7835d128e168c153933f0686077409381e30612486c6a24c47a67e56942bf4947929e0d7430f89471b6e15743208c469b6f029c6a6894f06ba049c0f18dbf0342519c1b3c539283e0d9c92f864910e1355661883e3267e18740618c13162747742bf494f93e649f4313943f129d27ce69a80a690e30c1c4f946498c3a1abc1388649162603544384d4d814e187c6a6835d1aaa168c15383430b1a4cfcadc95552a7e395a6aac9471a9a187c053858d1aaa19042ae897d06ba491c8ff4d559a9a0d744a38c469367168c1ad89b3054d35360538d350c3e17044a3858d24fa253c2d691109a6b0774549d22119024de2514c5570bde191a4dad541000926ce2c6855d2aaa4b024bed1810aad0e8630285fd0742488a479c94d12550e8647992ca87230e441d08338928f0d0c05348f38b622662375c21b1a6d029e05388f30c4a1baa497c5051a9d2326464850509fe26ca479c9470c16188c3c686711a664ad4a0848e99cce048cabb48c9938a55ac4da47298b4614f441080991aa91886a20852088470fa421140a7928e029c9c68d4e814f182c05383e9128e188c3c3920b0e52188430586230f0e482ca1488ff1a651ca630593e11a65188673385f5282d160e47f927c8847160ca3b40a7928e029c8b480a7128e17f430586230f0e108c31084e711d21bea310c60b0c461e1c2fe8621125d108e4a3894d1a69029e05385a300da0d6c30f855d07e6496c16783cf128e12d4313878d0e3e1ca44648a810846332c12c82571fcd1ca631387870e52029c2d1806d06b6251c464938d11e52326464894712fa23a49ca497d8c3e029c46485a30aba189c3c3878d0e3e482c1e7860b275e397c63b48c980da029c1ad894727c223244f389ed13ca45d427387870e52168c479c61f11e6332a464c947143a2322479c2dd11e523264a388c90c164f844be9215142d25f605389470c164f84036861f0b46188c3c3872906b636dc479c2af054e02248d982cf08e2525c91648c98c16188c4a393e1014e01b41ad8a290f1a19c43c387290b46187c66582dd055e0a9ca1b808923660b3c5248471245a0f3c74040a7928e23249e182dd0bfa029c27388e918f1029e4a384b511924f0c05382dd1a9a386c4be8a9311e6086c0468e989c37182c3118787241650a470d4d4d9a9a27b2464c9471192251c91f53c3928e51c446493c31c37386c27388e91a6a25da70dc8cd12fa386c4da53c3928e12d4171821b20012326313878724164f0ca4188c924f9520e466897d136a14249ca54718bfa4f8491f8c7905c6258c273896a91934e3430588c8a787086ca14938d188148fe9f0927c92ff404470f82592151251e036865924424de40f68495128e0fa426785f50ab618143228c7705ba4bf41d5494780da4de4acd9220925724ac272891a923f247c2728938910b1e1c2fe95e48c4348fc37d45ab8c424d349f6891b0b5653ac4bf93c3125516ae2fe85092ad622144a285ab128d287650e84e728e151be3618c5d07fa261aa35d1b3181e0a9250eca3309ca2872a31c15f02b606cc09f543babf603bc0ac538f918a35043ca42439a02090c22752c19aaa4b0413a4c63848e27cc9c7951d0276318a98cc605263234caa17d551201550b6a6b943aa7f3077cb0381c12c494fae5e78be317ea34ac5d953e5819202ec03a94bd0f754e969d285faa78b021404080bb018e57aa689c89d1a261ef29d2c2150f79470693c8c00a35f46bc8e08530a41f054c9074df19e6a37c41298e08a7470b9c9d143b987724aaa9c8d39116150bde02882f6a7470b8c4d14937a74625242808936a74714242818ba4823317dc08c539d823624129c8d4d9278a52a29b7c2e72a914d9e24c8438919355c49f685051191032e2688c6d0bea032a4a5d48312954d1ea6486649177542caad88bb06fd1e662ff8798910f139427388868e231c443cb53338bb247c2639cc7308fd29deb018a7684a3035412845a788f2169a987c4d10bd653528dbc1b3022929c69878a71236d4c3e8898e27083a445a564d527260929c620f84191c51297e52f836f06da2b2252fca5f06d629c2939d17326610f1e1e391d9294129ce06a936e8d8729cc1b786c3159549ae8ae913b0832452a92dd5dd054d490e32a8632a47f140c5cec507173947c62ff9390a36f38b420d911ca32b08d421d518fac42443a8a1d1430171116622c83cca097253ca7493ea9c7318f400295a91c713fa6040808701760324a4548d991b23a32562c20126cd218e4318ac49c9b06940d3844d248e118a6fac0f9092a12e26ccc2c9236d365e046828487370e6c7264c99ac1e3c125a8cd9704a63662437d15d2276107c724486796a243fa431cbf512ba2c5c5f485ff1931212e32b8df49083006c208482d8d9a32fc1d547df8fbe490c6f3825720051f7e825884b1fd11eee4378863105a1f7c3dd884110cd463606e925aa10b3f8c750827d207d)) (q (ReplayFast.packedGroup 6 0x4b8cac248f982d22912479c6410c8a0eba466d4ef0c9d232e58d9451164923262ff88bd8c2616c46a444858d3e328424248bb99f6496a324c94d0c91221e4cd8d0c845308a404d46498c9211445ce409b8bfe026a442c0c3095e4652438c5ad0a41217e8d985bd01e6121a3e3d43b02b509ae9b3826a85b3035416c8b128e274e4c29044d5810a537a1cfd40b024e0fac1cf449da4164e1c41041dda94a1a62031c06300d9026e332919123e1018e0c3885f2bc2061c0f1818710be0d7430f85430de21e1c3c2875522f6018c43881dd1f460f3c04d41dd8a424ec44c889c1265e260a04dd4a5280207742f585f10bea17e4069938324a21272031c85f0de21e1c3aa81872bf20d74031821710e2026c3e383cf03ba1c4c06884d504e2093c39147c7a4e23e8c3e389da90e3049c0c3486d8bce191a031cd1f0a421dfc031485f8196085c0c386051087188c3c3875529a2152a411c02d260d20869a194c72b09196e21884ce8b3f44842b09068847b3d049dc4187830e01b2118c4ad07ca14a426784d70a624e049428480830f1bc40c3882106b61e34118865a830f1bc43c3920b0a42208c0c393db0b3e2ada0c3c521104620841ad865b0de21e1c90586591a9e140c5578d41030e08f48c3482391f239b429048218de21e3433892b50f8e1bc43c3920b0a424f6c4c147c78de21e1c3aa877f0a4214d468f86050b5a58e23ddc7bb09fe140c46647bb938a141c465479b8eaa347c290465b8e52085c37887870eaa152c1e7920b0cb655b2394c729014e4c623c7c7870f22482c9c3870b044d1dee1f584d68eb308fc52745b38b6615922efc5df2c551ca66a795bf0f291bae3028cd48cb7135c08d938e845708ac072877a8c93253449645f78a8221c2228c4ff08a116aeb2e9468895718ec2858531095a525400284ab25f9160e3078dfa817b0d7c05e4069809e01a22aec6010f35149e0d5928889730534b2f445f8c1e3242031c99100c6276a211c4e312cd0f1e26191ac8197032c1d080a72b7e1bc43c7873920de16b45f58bb1179a138ca3240cb8cb21bc43c6867101960d6c0f6929d06c63c9c1d543a18de21e34338837da56a14820aad3331a65032e1be95bf0c0a0df469c86f1269a17f44b280cb1a4e25aa065c0cb02a90df605386050de21e1c905837d08460f1c1bec37d136e032c1d0437d86fa26da211c0cb084654bc97a8d32884728ac4978a46878f1bc43c3920b0c0a34cc9ee952f0f8d0e8649789ce87230b8c2e8437d917a233a1b3c2e305090d0633982f582a2135a0aad5bf1a9e230c28489648197049c421922b28ce0544aae40a78c3e055406583670a72399c2d195692b72029c1af887305ea12d432d831f06f90bd60938c7e814f029c0aa80cb06ce14e49778e6707c6168cab482f5121a353a17ad3c51006187478c8871048e09b417a839102e60abc41194ab0c86318c9fc88bb068252e4500845f10ca4fc21c8cc651862358450342f585ea117c8be43678196108c0aa861f0bfa0e446a7836705da28743ac908b0de247dc9a6826311910d9e1b38397824e21a43218c7e86cf24ac30283670c450e4606585390c4e1e1c9a6920b24fa0e842ad8641072221a426b8899072e1e521d0c0a702aa032c29c927d0c4e1e1c905934d05e20fcc1f18391074218ec694920f0d1d0e8632488711ec6020405d80c501923ab425c85152a3623fa1cfc1e5144e06821cbc11b1aa50c262d68bb48197032c8cf8308872317f493e908b147a54bc46440cb8c3e055418480cb0cb617f430286230f0e1e349a68671072e0e4437d916b05da23242b18998872f168c1af858d14510e4606581550c0a188c3c385fd0df650449fa92292115032e184861f03ca467c0938c5909ae0fcc1c88a270b46032a1c8d2c91fda4d54b1e4243848649fa092c12520fd0dde61d853086cf17f49a688852ad6247a184c1550c0a188c3c6867106120fa426785f51cce34cc1b388fe86130c24302839128820dda1c8c6050c461e3433892b51a9e368428484e512790dde5cc84e516d10c260aa86270f1a19c418483e9099e17d43028e6727da160c1b3d17111150c2630285aa85db2f1c5c342eb8a261e7ca88421381aa485a0f7cf351be2378a0aac139233e05520eec86d09a9048e2fa812309a9055609c84230272029c0aa834303de168c30281dd1a8507be90f83e91aba156c09481210bee17a429e853b03de20848ec83c7028602ec29341ef8bea17bc9da41dd8bfa1bec9f0942d0dd623fa0aac0a702aa0ddc549415582720fa426785f51cce196405389f304024f7c68481ef0a2a0b24296839f2a3904e6053861f027205541ae81dd0b4615741f983e304260204145880f00520baa0eec94f02ab04e4053861f02aa168c1ad82ed0aba30c4109415582aa0d9c09c8659014e342460582010a5214c442f8397073e0cdca8e814109a104e60538139129e077409381e3191a351209cc0a70c3e04e42d1835b054e0abc4d992910a7235547404139814e055469a861f06860c24322863f027215721b3c8f31a9d0c2605381551a6a0d0c1c8836324960e8429c887106120d9c26784c910b6135a1b3c539249621c41b3925f245e57ea1d0c8f307410e4605381551a6a187c1a18e6f074e157431d813987e60f8c09c85390c9221c47b18309910e1eea09cc55d0b1a) (q (ReplayFast.packedGroup 6 0x1a4483a857f07ee0f0c333800524ce0deca9f9253072a20c4330865f24aa0ba23aed1b300ea030c07992371c711b6e2fe86da8dbb1864a2546db8c724f2c69946318c32162a2a0c6190c610c8630883212a1e480a254c5390b021864a1a92c701aa0b5c8ee931a87b7564496e40e981d22862065c217019504e6171823f2a6250a2074c0e9134e0f6c5ba40e98db6150409c8b730b6203a458d84a916e21b7440586510b822b6c6348c0306de2a0a36ec0e916361b6c2a08b6d02722dcc2d88b6f0a161b745af945516e91b7632b95f30b8235e236dc1390db62dca2a0c91d02722dcc2d886010a82269ca26850316d9150609c8b7301d22c6c2a086570db7473c5bb4541923a04e45b985b116da150496d8adb0b8245fa2a0c4a916e2168c07491df163503a656d8139290a12a45b882fd06d603a499c864d042e1ea43d893870e16089ca8c9327123a098416e8279134e168c3ee44a984463a1c5ba43fb844634e2066d3b101990f6e56d828185c605920edc22328ea1b6c8f987432872178495e413983b62c6c5ba8a1905022a0c09c94b316e104e654183db16ee28645b1962f02710f6e32b83c18c3216043174281963628642d6828116e238cc8378b768503088c992875b0dd21b2456d41db96ea16b417385cd0efa1c2c9938ada82cb086c14083db2a5d04ee1b694c1291103a62d68b74802b05946898015038e04ec3588585113a190432184d71d3a22d41e783eb0eba4efc32481db13e6081407441db8a160fec2ff86970e320dec0ed8d6b12e9076e119901b0782353209dc1650996554c68980150bf217c42f581db017a45cc928813b0a8205248b993310a1622dca85912718ba1b0453b86c309c23b8486b8ed482770d1c09d41db82ca142c689823310ce0dec1fd81db125a317480d41db9a26059443383fb0a82054c119850b0992076c41e84d7079e12a481a8de9083a4092254d2ff12550fee1bd82f10a1629a43d190b683b7219c2a081531a2608cc17881650a16076c32284d7079e1b74241848508860fec4b98c7d1255076e0a4815304660bc428584cb2aa6071c2fc85f10bd622d48b988b724a209c42e284a903b5219e689823302ca00542fc85f50be217ac1a3917718c6267432183df097222d425a917324a2219a4cec23305e2142c8559013125a1e8a36ec4b50db925ce86687a385ce267236ec23305e2142c8668e4704b240ba2efc5ff0c02287a2a0c4cb0972518a1fdd5c12059076e11986dd12be37a20b2c0151a26135c0b291ab0bd6195431991ed1b0a0f3c0f281df24b2132c8bc81492422071c2fc85f50be2076c90c920507f619ac6bf82cf054a12a42a085df1a9a278c60d8a788bbf54cc381895f0f451506152897314ba1b746c344a9854a3a2c6a690330b5a246456a8b4916aa140c2ef41658bd6077c8bc9211099217e42fa8a232a8e12a41ef816501aa125c9e944a9879e48443e184b10952091466d85410b52085c99487550a9652ec5348d5e8f471d54905854b275a27ba36ec7a30dba3b5420e8ecc8f473e9c20e8fae8dbb1e8c20e8f6b0dba3c1a3d1cf731e1e1b7604987a30db92676171899c9a27005440fc4c90bd617d42d58581286a132c2fc85f10c5e135c3208d7f20cd00562fc85f10bd6032400a85ab24a257b200ac0c9018e031405d85f10bd6005490886550c661714a788347103d005600a80251f7e34fca0586450c861ac468980269b0b03bc6064d839b0636241298d84844f1c2c37486f9044d3576aaf8a04845f08bc116802e9aab431483b8e3e9aa719042434d4daac6283c10d899c9a8b0ab415782c71fc9350e85a906504ae38b2602c6430c820bc418687fb055905c6a518170873721bc602839a823b022408e4d3985ce57ba69ac5011dc934a6300821b1edd349e2d092f29a1b0dec002487b90f64772685c6011edd3366093899b03ca0682657d4a92b8a3502652c56b19b132869b480a6992331642f5863498ff434c589d0c31ea11eb63d68b1318fe094c6f884db1b5531fe6f184db1b512c4e79a825904ae3ca23d6cb1309b63cb43d68dae98ab42c47a24c3b86f20b2c6524bc789b61b0a5dac29b05e114be9288e550a5d2e7617395828a8300b42a082150062336a335c0d50cd52e1e1bd800508861114a37866687970f2c9cb4b69859e4a6c1524b139be23ff255bc61b24852abe24790f49527125c2e34a3d8b82142c8c744a3899a10ea1fdc4a307f528a602f8a288c631604318452f893e14ba515c53d1176133a4f9c9f324b528a60fc82bb1e55287615689f380ce0aba4edce8f1f023a3c6858ee68ad3168c680824b0ad203044d44459899e0f8c42d440b8816116229ec5a30a7a08b42ad48bb8bea4bbc3de40e981d226a2103c2071175273e1f684d69383140c5f143e187c214f4add49b78a6e31521f0c3e110b644ca4d9d183014d264613e9086930716c4a26497d8b12401a4b2c2f112c90e7ea52899b073d25962c7900692c717fcac7494fa61631ca2efc5ff0bbe47c24a6d185022d251ea529402925b088c10f89628b334bfc73185988f8f088c9c9413ba2ee186c31a858b1e7e190c31d8641190a134426b85f909921f1c09d892d048e0ce416cc2d906fd24b626585f90f7a20ac029804d055e0ab4033815e9257088c290491f8c3632bc19b490d8dce1b841d692e7050a) (ReplayFast.packedGroup 6 0x122c23d87e11d420d44030905b08ca3ce426d905f1f823ce40888121024e05743568c0f1fc6410c01e86830cfe4a64a898a4305a64142132c2651d050d468d5905c867720f482a841901d2136c79c817d82fa4172089d54720a9044682c80d901f203b40798ea11bde00cc0889061022601bc0ff95368227044483080f31bde044c0ff905a85a7338c7c741ff883e1074829905f0b224152089c0f9208603b475080f31bde044483086770d02044c16981fe866b32547c742d388ca030c9cf41ff9a1e00f413b827b03fe3f8a089d05705a6044c82a42d38cea1c54088906101e637bc02d80ed1d4201e407b8fc101f2410c24595152a26157c8288ac120b9044e82b86770d02044483080f31bde03b475080f92086548c2c8811320a507fe169903e8223044482d411385c6308a088d05d01b203e407980ed1d4203dc7e0811120a637bc019841f0662044c33b8681208603040ff8f8f030602d4047903f04ee31220ffc67501f2410c15c80f31bde016c0768ea100f203dc7e080d903fe1c340d392471e7107fe05f80c10176123c246905520ae116c25891e2822719dc34090431fc633dc0ff8ef702fe060c7c7810b192a4172088c0f920860ae40798def00b603b4750803300f203dc7e080d919ca551c82a848f20b6107419886752a261c3482881a5034e3e3c79c8ddf01e603dc0af811101e603dc05f80bb2392044c19a882b077e082400042ff8a6a1662156c61506da16c4a23428f8b5a0d4c69086f90bb20a3a0ebc2e3043e075a147c7b111710a1e2e09110833f067c1308c5084430d9418d42198f52071c24e41b38c365422018c5770af61284018417d838246a20b9c2e527b1035e10d82e10eea1df436c920b0e160a14a1c831525060bfc04840af8eea45c203bd17b28a101b62f792f10b4601b4adc855507ce01dc23d91b3063d01de31f807700ea57f40608173055501de05780051ef64a3c224406dabb211942d1827700da4cfc03b822d050e154c147953f2b4a305424386d10886479c34a8667254e198cac3866108aa1a44247803f187a111a03bc06d267e18fc2f985ef0bce17c42d1837307ce21cc03b82af24ce02be239831e80ef11ec18f406d8bde4bc431f95d90b4601b41568cb302fa11ec607831e80db18fc2f785e72bb2168c2a9956500da01dc1558c15090e4d848f3849101f21a54348868501ae0074ac3865f0596164c2bf84450ac20d4495b407780ee02bc34a85ae80ef576413b80af2586473434a80052b0e197c33084770d164c840d280e50d2208842ca848d1452164a036c5a30aa6034c036802b2a724cac0e1847f0d2a01da036c5a30aa6559411695d904ee08bc32692c300da02bc0d180d3017e03442f785f1239a1a541e680050d16197c330847707ee0e4c0e18bff26421a340728d5704324eac2c940af8be20c7c93a91b280db06d40db81b3000a473420681df0bce17cc057833b00da025499b8587147910360da863f081a0e9a326c0d10aa618fcaec84650b460aac60a848726c2110c34a869108aa199c33195870cbe0184247803f057e1d8c23b91b1089117ee99e921a872b0e5458a431b8636046c9a186e124164b9c38187b711cd0c6e04f835f1946067c0e3831a88c74d0ca3986c8872b0e5452b435582d20d521cac39516b61a3c16e84630d9247ec8f982610c9a2edc2fd8ee30d99118e347839516b617ec23186cd85ca2772231c39516b60dac23188e70d1e4b9c10b82dd0c0220545db86cd0f2d118e10b868f04c209e44ee85fb04de118a347c39516b60dac1c4870b0f9d118e1ca8b5b06d617ec1af868f08c61c2c37c9533038e2082231c39516b60dac3d8962108c51f3e300839516b60dac1c495ef0e06482c9c3934311ce046c31c8261042e17ec3e7826f29da42045f947cf976e1b362808be68d1f2edc8f9864d94ae1804ab58be68bf70e545ad836b14ae256c11387b1119906761b5809f033a1c0c905938726864d14ac2419daa664c9c0e382dd033a20540b092be88c753bc3264395872a2b0c5fb861129f51136308836f24890d9ea14821b0dce0eb41b3441588963b4a1d5c21b28720b8c4864395872a078c1a1835d024e066c4a68c58872b295c58a895b0c022f4c9ea8be686e7156c31e85fa863329fc0318a6885d341e486582571c890b7e3d687de85af4ddc95942c3892a1f3a124c07d16b106b611181ac83f306b4ad0822312e106b6ad089d8812b006c3ae844905d2006c3ae802b005a06b404a85c11ba636942b580050d0a204c1244095835a0ba400d875d005600b40fc9267012a0b5a0fcc01b0eba06b42c986910586017c174802d0cc20b7c002868b06f654fc1ca848d0cbe56cc23b92df03f216549128e4d04ee3caa16fc01b005600b422182d79026199c124c66308321a3a0d6c01b0eba00ac016933f0d9a32fc124865f0cc20b7c222800501a2035416b92870886204c90d939f0d22199c18f8663089a1194030848f2b2606b4949845485d3006c3ae863f0c760ec4015802d082a0ba499f824d255a1b3465f82490ae2197c18c855f0d221984898844501a21a1403e928718ba486c18f92ab105a11348d5889e85d3112431f863b005600b42c982e91b4a56949c18c13088a001432f921b06e6317422682cd07560d440a48a5d063a118a174c593089217bc2f3802b005a)))) (q (q (ReplayFast.packedGroup 6 0x21e0a284170abe0cc412a86752502021c134825b085615c48244269891e583460e8f4684b70cc433b87010cea4a0485d8f492c9204ba043c417028a10c421390bf25021c542d4855f2a2a58347a58087077a100c42d415f8cc2071c2af82331fee05740af8e03006e038419882550cea020c38a856d0ae242bc851848f0802545460e83b1214a42ac850808702522b2426688468473071c11983170c160d2c3118ff702be1e346a6811b0ce21ed48b8896c83ff01042c787a305e210dc85380410b1e03ae21a82f4808307443d180af04660bc480390ad1a9a0d2c18b804103fe096c7a980eb02a208e477f40eb846642b412d8f53200e08740e38e11245a055c192824701d6049c394857307bd03ae070831704d201bc33a928101d649b2134c61d1a36105c20e90cf1caa431212dc32b029648b211cc21d26d603fc19986a1249e31e40c5811e83ff0bc43d180af0466401c6a6838d0e0a4d3431186090e0e19c48b889bc808308cc8038041071a1c149a686230c0e08e2020c31703fe08cc80380410473275410d8a4e808342b470881511dfe052c7a983330d42493c07f8233200e181c0208c271d7e46cc44e9466808301040c58d3283ff071c8568233200e01ac02d80e103fe055c7a9811b034e3fac11d83271a0242e484682bd0472293c3038c76847307dc10d89d50c0e4edc3e48e0f0f1a3cac2f087250b6507fe1958255209907463d18ccb015f0bc411993a303f225944be936b03a207fc9d18c79274602bc4b881dba7423ba2057d3a305e23fdc1a580af142a4ec477440afa006145c18b84170abe02bc28184ef0e6e19b452293b103b61b1c8da825a815f02bc1cf88e4815f4ec405741ffa74608cc0fc896503a24dac63c89c1073e255a0e8c233274607e44b2936b03fe1a5c0e88671072227620ffc94727f507460fc936b0d2e4ffc0c4867122e225c20d4d3ff0e25068e2c482a883132854a9e8b5682b337047c182571f09044e3ba85ce822302040428d091c6e1fb2087c6450c8222bc4794109a2823b74233915881cb030416695d68107417482c808323563f0205ac03506624bb452d4083866e415c82e80830916415482c80b5097e414a041d0590226418482d808303fe37bc072867320a50396089906120b6020c20b841920aa329482f40838226418404190510352416c82e833720ae01fc0848ef7022203946f7803501c20cc412486770cf60adc9b886810d76410c432810f037a3a847c7828b20b20604203878b20a5039608990610106414482e81c70212044407281a303124dc40ac88648347417482c806120aa042425f842d004220f2072d05d038e042406e80e520b23a848218081074a05660e081588313044c830808320a206a419b905700fe4d44340870d0d6a043c11c8ea0821f06a40848ef703124164612810f03a209dc821838505dd044e041905103520cdc82b807f02123bdc16280b520a6044c750803b01ba416413481a30493016c1244269816a414c82d905d082e09a46f7841d067509a60898ea120b2042477b80dd016a414c0419051058a06a482e833720ae01fc25f905500c24d4482f86810d2a0bcc6124113816a414c82e811119ca09a420b9059092a1e2c6b0847b022509a60419051058a06a419b905700fe042477b82391bde016c01a80e104934a2c1984239816a414c82e811119ca416424a878b1ac211ec219811386be39a48d284b6816b042466b409180b6107c070928b02f9020e0e3810902be042477b80b520a6417419b90570222044c83085230fd23a840418467012204047c7411382123bdc05a9053008641740e1811120b212543fb903f038e0cdc82b82bf02261f5404180811f1e066453d8ea10f66119c3b14113866e415c81f859520a60444821905f086e1a547f18cb10daa07549868cc6816b41640d1905920b602d420e8112816b03840848ef7006a41740e1811120b212543fb903f066219dc34082391d42062404780b504ee410c1658c08847319dc92786750d964a8407081091dee00d402d81c3022212543fb903f06c60cdc82b80810f1635843f482c30faa09dc0bf90611d1a0ac48218239049209a4658800b034a1e9a19dca0120a90cde08490590a1e135a19ac7c314950bce13b8fe304fe410c0449085058e044417942d3834a01ec030848f1865043e0728c38821304c4087905505a63ce408481410a56070490c4109821e4154249833523ba043c82a81091d090cd608790550856417a169c12d021e41540848ce505a60cd46f784cf0bd617e43559058866b01ac0ae42d382624174292905882fb00e4198410f8212414c82d81270262145c20c84cf021e05f479c84db09d61cc49408a43066a41720bec1310212414c82d8419024e145c0888141182e3f047c781431bde00e4070806f0cee19ec38086bb07aa2944232817c82134164169905520b619cc6f7841d20b219cc6f781271ac23a8416990551d0619ec35d870f20b6049c098851709d63ce4084814120ba32547c78a511f810b4eaa39058834719cc6f7417d9baa3a82098d0590262044482e8495097504c6098905529e615bc82f4131a9e6416c232817d20a610641d9833b20ba129c28681a3038606f40e083371f1e3ce408184db02621a8435487010dfe0f4c03184ec82fb05f41694265883a0992169c47320ae) (q (ReplayFast.packedGroup 6 0x272c332432790220f84540832711d60cc43008d4f151e1bec3ba833323ca0d249728a6e866712d42e8910305ce0d2453743318a0a189454343279502180428486fb0e060c9c08d83311a9e2a3a198d48d0dca29bc3dc8a86864f2a0430085090cca47cc9a18a5c864b1804ab58a84862301b41c142cb86220c9454482cb240e2c82192cae1064a248c1b792f90f524e1c974816916f50c961658b21062e1d94a618b8c85970b2c54482e727762e2a165c31122f20b2a188cd3117190106173804085972e0c50f85df15c20dac9d48923059614145b2831b135a0c1e1728301a46603a2165c5df04d10b0e29082cb06020b0c9038a4c860327b45198617037e0dbc61a42ff995234aa179d3bb0a410b2e29085ad141a0b2c8d38e7085970b9c50642c585fe0b2c52682f3141a25ac29081bf03ae291c71989ed06020b12089d24d02250bfe52482cb149a0bcc50688710a4225ac90389ed29521d3c3bb85ce85e721c44b582e30a420b2c526838505e20bcc52485370ac61ddc3a794a713da0d1ca3d42f38a4225ac43894cf148e0b2c5268581070a0bc417195bd0b5612d486742cb8a4255cc4b542c586de04ba161ca330c121882160d017215e0964712423187ca12b41188d53282a4a1450342bf8cd62fe212fc2e30436097ca1c413b856e0afc56782e713fa0adc53282c5161a04ec1568b08837f06fc1608b06837f06fc16185ab16190b0e15b82c513f90b0615b81bf05962c34160944905850af611193a70a950ade4fe81bf056e2c3415e811b0b562274583908b2a790af615b8b0d057a0adc58689fd037e16ac583822305ce0bbe2be8ee8857b481c56742b793fa0adc15e8af50c12188c3c3878d241619c418a821723062c1c3bf898d24de4ecc48142bd856e27f415e926f024e50b215ec9fd24de422c44e81be856f0adc15e8aeb294a06fa15ecaf50c12188c9a689fd0c0255ac57e42b7823627f430081bf113a2bac394942d15fa085cab593cd1a6506fe15e8b0d056e189c15e8b0d0bfa4d340df89030cc906fe9a682bd161a06fc15b8afd0bfa55ac57595d92926263215ec2b7037e2b7c1778acf240e0af41a4948d16122bd41fe85b121e6329488542ef85de29941c281bf02762c2417385d10eee1d3ca548b0a85df0adc1a382d98a16441a15bc1bf05b22c3415b9207159e0d1c36e8b0905ce16c428590ab1fb6443a15bc9fd05b22c340df82bd1612299409c898d289e422c16c8b0d037e0adc15ecc8302750ade5328601037e2c2411f8139131a0bbc5678349057a020c38482b685df2994a6e8b0885b32b7c2728af4837f06fc5868b07059756fc4fe41bf837e32141a485eb0bda17a48dc91c4837f2c1c16582c305de20dc1a3861b07be53cc79f8307048e06cc19e81bf05b10bbe58389fd04462c24567930305ce5202165cadf160e2bac1e889fd0446152c3aa87751cc90b0e16182c0858b187c1628b0914ca14e45b18ca0858b2c349c88a64858704ec15fcb0714ca2b3c53b93d713f904ee5328acf0a721604585948902761ea44c6920b057e56e2160cb0913fa541c0fd42bf842e4ebc4fe42bda27e321215bc65706b6168c6418349240e4c5c285944f07520e9c5328b01032a33fc727428f8b5a0b5a0afc15f13090a2e92093ee84df4864516426985ce57d2131d145091a454a12dd5450aad0906378878724160c543ca8d4e847314ec2ad421daaf638520ffc99306d6268a0fac25510a907462e181cfaba607346a6419f83f240520afc21f157d055621384a4826b16b417f4133ab760fb473f8122825f098c14740b799aa1482058c90507da168409494f3289e02869ba80a126fe396a057c35f013e067c13740ad8b6223da052ce2504ae42ba043d5791c4901061b585ad0c1e511a007c041010e02bc00782e318ee1764a568546810f010400780af014a021c66595bf084625aa052c233015e003c020941912c20b9c4b2839f118625a42818154810f0b9ca0c8960808335341738041001e088c01a4041815e182463b4035843e259a007c0af26d608cc17887a303a201042c4858f0abe003c043834b062e02947db814f0292054c7788f2d1bba00d426d8ffd084e135a01ac0ff006a105c09991db0cf601bc05680b119d20f5c2158ffc814b02bc00787a31a9a4a7c1c640878f4608cc1788ff71f8e35341c687030e0a482c9a686230bba1824043811b062228d2043c2331fee021cae9889d280e1bea043c23303ca02da007c0410b1e105c2c4855f03a21e8c057823305e207fc11c815f0696021c6ee8135066219d433b86bd0e0204bc796832b028a0ca47f08ef11ff20b04120800f2ca60292097c417066219dc3808675250204bcb06800d1ffa109c1ec8ffa826b00e4052cffb08624002043cd4d043a105c0af81c70abe021c0ab832b0652029419882550cee3bd43809049086210ac8229651208d02966cd8ded1c0a07d416082410d7e1c040528e0a816f227439440a5882e10c42158e072ca23822043c08701b2037407081cf1c163624ae9804f095a0292043c41702be05142af8087026a096c6d78e131c1215b4b0684db1bda1a9c35481f50cda1c7405b824084b70cc412a86752502096c2b690c72c1a3d5212dcf372c1a411a09ac56b0ae2384c12a904e810f105c0af81450cc2157c0438daf034e04d4704842b1c15) (ReplayFast.packedGroup 6 0x8c41c78a1a8643182466a83cf0c461e1c3aa8d1f042e1e148bd85a52aca0f7c2fb95bf27a22902176c30305da14d419085030c0a335431183cf0f0e1e14518953515e50c8618195bf11b50c0ea18826728420bb427283030a0602c44aa430396fe2f84451839f12dd0bb649e8503177d099e13382ed060652948cf940b282218141e78cd527e50c169a181be8607141427f84e709c603a4a528b9285db099c1768c59024e130426b830309ce0cca181c605079e33542fe8303060a26cc10b82c31a6e06fa182cbd723322e9a181c3ed29b5099e83785ad2819092690081c70342135c044872083970b9c48a41c98ff22d4412c82571ddd06360ac8dc504a6370a083c2e305ce2682082c2e3293503f617d91fd06da48e41298320819f56d49c6941a811718e43cc86e909b9017602e8ab90b562acc06794a506d2022a067c05d157216ac55982c30cde54f2045d53d0585017602e8ab3233e26cc1b482170db60b0a02ec187294a19bc68c400b8a0e183c28b8403064e119406783550b6216d42db81c928ae4f5496686fb0f2e1bf42c1920109c20dc41b5872f0e5a072c622800b069e060c293826708de131422b81d50b2e213c45292071031002e28383270c1e0d542da85b70392515c966858324020dc437e872d039631142d884e10d661bec397800b08e206341e796590236582c26f84c109a5002e28383270a2e183c23280cf06aa16d42db81c928ae4b342c1920106e21e5c97386fd0e5a072c62285b109c21acc02e80fd0df61cbc1b5866502fe022c04686b70492002c082810704ce13641818c171b9e1a947d443039eda1a946de426789be0ee42f24107a8ae13842db85b10c1e178c18184df2cb21d1c19f4105898e0c1408340fd82fe03f404681831f62305c7ba800b873219a4369800b020a099c1ac40fd88ca11c476b80911832391a02ec46502fe21648f1805d0a26126c24f80fd030611c41e780912cb23f5460c8e3a81fb03f41db8c171f5a37447d343b79ee237447b540fd89b619a47d380fd02e9017623281bd03820edc78f805d2c1619a40c6800b020a02342b343b782fe06040c185271dbe375473e41c98a2e142c193846506aa16dc2da85b10a2e183c28380cf1aca12d420b81c919821474533874b0926124439e8d511ab61e941db8cef2a29072628b84b5082e072c0e483bd092612446a88d5b076e01fc95543bd896a105c25d8ced01e603b468b8c2b189e016c74192a119e90d5630791ea819f16b46a4835510b2033c6b643559aee4c7c6b24327864e0d5420183e70f5251445fa840b17d10c9e1aa85070c1e0c9c2d694511a921ea42ff86010e7a1e9451f4327877a0d5430c8c85064e2d545a4840b8bfe4f52200c5ad23d251421dec3bd25ba10043d443bd877a100c1ca835508021ea497c840b0bfe4f545a392071559102e5a99207157510061de83550a0e1cf4ab687a517bd0f9e20185070e7a55b43d28be2877b141c2d8855f0a2e170445e850b1aed0d561aa85ab077a0d5499b85c1266e100c1ca923b0f521cf43d285b10a0e183c28b83e715620dbc2858d7725990f9e99b8403072a48ec3d4873d0f4a1ec438585b10a2e4f1c2858b4b0686443a1aac3bd0a0e0d54270828f0a321d2c905817f0a424e749a143e182360e4a1aac3bd06aa0dac1b784030c1e0f843d4864b28a22c945468b911c6641d21f0c3bd2416118c39e87a514350d56283845f266a1ea41aa920b09c2460c10b86c914350ef61f0832707790f86200850707c20f9c205840d25f21ea4ab69449175d1036a249207152d102e1f083e70802183c205864f25ba297cb1d8b308817141c3d487b12ada1c2c9e38b2e87c3141c1f08a172a7a0b2a1f0c50709c214643a5873d2ada1e945cf43bd8802141c0bf840b077a2c64270828f16650ef61de8e3307c1102e2d584008807141c8de44018a0e10040b487a519921cfc2d6934d1e122ee2200d1bd17490f9e91d87a90f561cf49a687a51e122e9428388c924761ea439e87a50b562e7a1dec3bd0a2e192420083e6877b0ef4499440182d21e94664873d0b621d2c2008b6687c3145c285864907c223b41b792f90f5224d437d85ad1aee369469d43e187c2145c324816919be33242d68a9887c3145c3248a9115d24be43d487ab0f5e55b49a6873907c2100c78485ab1749100e5b0840189c214621f3c3bd17410f864988b9f152a337c57643dba3ca18c492143d99852037c6c740238052008c1ef43d78a6653349ed43318662419a1e9c6011d6234f431c82dd042e1be47f982a687a30b9ca4843cd8d8629c407443bf87fa451a1dec60f28450ec63208a1d1fd90ea629f840a874b49245b4439f87d228aa0bec41f02f90e4e73f8dfc8723014c513438d80f246321c1c43510e50dce2f894f086cb10d4a3543538caa0d468f2917922ca14b45648437113643ec00b8dca83db07b49bc92211cea226c564433d8686442219dc60126c90cde3d48c92812b0254aab433389c603a2198c581095248942d1956080db18ec0364327839a0f6a192c35d191d0c46165832706222a041988a8f0de24d341924331866e23ac300833106650cde30085091a9e2a3c199c58128362a2a188c2cb11c60ccc2c08a8b0b620cdc4bb831114de484c67043378c02272ca2643118cae0c44165433391c62a3c378934d0c02))) (q (ReplayFast.packedGroup 6 0x4d4c170908881eb01fc1a390de816b0024055807f00f201f41bd80b501ea1f64404836d212e3b2c17290b3058e4cb207ac0ab016a01ec03e8c6f0df21ec407a92dd102d03d603d807d18de1be43d886f5075a0ebca0287e2816b01ec07a400980f6002405a80f590522034991938925f102d6055800901ea02d41c840f580f601f41cc87d8801302ac059800901e902ce05587db105201ec03e81bc801302ac00486af0166126c0e18703032651720e1c07900fa1b6462b419386c64784aff4009815601ec03e80090fb606f441440098166144403d807d0012064c1bd880906da3e520c9c07b00fa0d1c7c9400980f601f4a94836b0c1a18443078f9506f6070c1bf82d51f263e3419480091e3502ce03e80b3032620a40e9837b10120db484c41d3868e42520c9c0ab00fa03d403d81930c1e54a40dec3710fe9064e42680ab01ea02d61b580b481eb01ec03e87db0fb254a430787e2816b01ec03e83570dea0eb403c8c5681670d6405580b304e209cc06a933a816701ec03e8ddb105e3e62055c0ab0166142c03c807f1da102ce0598079015601f42858eae81670d6428580ab00f601e474440ab813e02ac03d8879116213e444b40ab815601fc03c846f066a1c9c39d92d0815701fc43f846d10e9001e0bf80ab000e02cc03d807f00fa145c32a837506be0894af99349037a0a541db8f970326064477d8fc501ea14c420b80b503a637fc35c84330d3a331484d41bd8caa0894af981bd04ea3aaa0dec3b700fe01e4768807900fe0edc1af822526920a4474b828d1d6e195419781bd00f201fc1298ea303ca0ddc298851f04b203cc6c643b7844a1954af98275a9325254511422580fe01e403e822504ea30fc1ac8c4a84eb0894a9d809f278254fc13a800501aa4e7a1bac34906e903d632a819122ca0ddc07a438f832a22b21bac07b00f201f41ba87f50fa21fcc62b86d725ce31ba1bac38f06ea20a41d786df0efa45c21d7c07900fa315a1d3c65510d10e663eb86112a510e46414947d10110e3e03d807f0fc61f6496b86f70e6a13f43f2437580f601f41b8c21b26010d2602e834886b34d5c2fd4349900a211496b86f50e5601f403f859d117d0cfe45f807f19510cd603f807900fa11bc633859c866715b4a9541a5834a3e7a196c37514710c1618282c286432b9c5b58b8112522e440b484f8862723e450142eda7320aba160cabf17da2f8c2268b1083eb07d4043404d89ae013452542bd84065622153c2231d0d099e723907b04ae43320f3cea51b22095c75e416f83ce05ba128c42702dd07ee12780d5065907b6167929b054d079e24f8a6b0b0a472a0f1c69f107a120209cd4fd13fd04c61b78012816f15442c540218822489c0104035816e00d451a40b7844602da067c1e7244e21ba02ec34900b902e62c980490eb9017619081fb0c0204c432b86330bd6481c05c81ed03c6033c0fd81ed017204c432b86330bd217b42f58637240e46e412885b1079e18041f2805d1a2a4b6454a40b9826216c40fd884b0cae18dc90381390aa602e411f8083255a4a6c16040b9981e361460692370171078e32b8637240e0d740f183131c8504e609882670cae212c9038138853711e425a4023804649a212fc34d299509465508f3d044625e41ad8c8683f7195c95c413985f608fc09c808305da0d6c65781fb13ad05562088413005a0942098c6570c6617ac26781310642099c32b86371096481c0aa8587086208cc1e7825f13aa260417d82bc84bf086c8074155826207b419086570c6e212c90392270b16154c0aa8ab5170a097c4e841558cae18dc425858b2c2e150c32b884b244e04c4190860104ce18cc2f385eb240e0a6c4d7831105f60b8c8fc961302a90a6e32b86370aa604c419086010c66179c2f5884b240e0a6c55189bf04bf0bec10d825f201a1074808429b89c2515c3b881558a0e466cada89328263195c1ad86330bce352c32b86371096162c1f585c102aa18cc2f3835b230e46fc189920705da0f3c0f685eb09a24db428589990262085c11b8205053623648eb8bf0826304c480982551c41055632b86330bce0d6c8c38637109607b4285941f0b1617042188154864f0b8c6cb41ed8cae18cc2f5920703da18da190c6570c66180ca7d85208627303c6c283ae85db1c2494d83a684cf195c319811b227d090610b824083bb17c4ad484ce8143513c47180a083371b6c29041258c7612ac29640a1a9e624141f685a102520282022c0451a9d02de10d89bc808b01141768501024a066ca0583cf03ba182405b41dd8dd62e620cdc267008a502c0f28cd913363164093847b0336368ca8d412584ce011409286c511c60b2c2728bcd1972077459d89bd05ca5242092c04504ce0c4ca0581e519b2266c4438c59024e04943de8335136608b41c84313808a467c176850128622ec2176c2ed008a1814a0583cf016f56fc05b42ed84ce0114176940b03ca33644438c590992132c18189b3045e0e42181c6050c461e3433892b517c10bb602282670d8a238c16584e517750116181826705da182427286230f0a45ec02294512842249c44e811b0a424d04483404589ca140c022942116fe227408d852126822c0a022c5030a1218243118787249a1d542728cd51a3e01141898261030e182431187870eaa347c10b872919aa0f3c26b84e50642) (q (ReplayFast.packedGroup 6 0x2a343e380cc82e7002408286570abe02541af818b017308fc05c919a812b02540b982e5070a01242af85c120ea51341788d1c82e7067404ac33f140a2654024860113050126004805d009201ee5028d5d19c10126024813102e626240248921062e041400483d700260b2c1b18c5d2bb202549b6404982e60024024898912ee0cec4ca807b22f207b203dc105001201ec192433b82e601240cec98906d6338203dc5b1001218fc328888100f631a44ca40498b62157c0828009033a0cec1af86470b821a446978049068e1d7219dc33b139645e4004433b96f2141c52a419d8012195432b819d122624845bc832314a9067600486570c86067400486570caa190c56c807b163e141458c407b8b62183403d419dabb20b2c09a8b25033a2b92153c5b105ce48c2134c2e52acd05ce2d885cf283a1dca082c10502cb0cfc50289f90a4201040744105854e0b2c19f8173164a1914320863d1a9626540828165158d05ce322863d054e0b2c2d086411a9609a44d28009054e190410d817322ee0332134c645001218f415382cb067e19046a585a10c0218e419d870b019a041413491f5038e0d5c4c1834916ce0d1c2a043578c8a190431e8d4b13110d2630086450d2e0eb410d8211050a342c044811b034223f2191d503044e1ec203dc36b00f6540a153c2a7125a0cfc08281da854f16941a482a706450d262a185a52a7a1a6448d433f80ba0022191cd672a790b869d882e31dd1002600483a100120b84adf82ca85c30024a1891cf01662e3a0f6c8c713550026512860100122dac5c88b81189a03a2004c00915cd04ce2c681328013002449481ed164e0dac18d9517136100260f68b270c022b9c1138e7b16d60b8457381ed164e089c3d89503072a002416585392b6e34e2190c6012c390c4638187b883db2b9c0f689b106222892170c503170107b65738b91144a0b841918b8903da0ca41904323972207b44948507144a180437d87a928a203a20f6cae719722e24512832317220b84aec8b6b0b5a07b2191c9b106230a045c842e185fa3de4165423991ca344448441bd9ade06f47498eb2833f08cc0cf422b87ca1202112c0b30b1908863e280910b3e44ba066c31113c902461108bcb045603341ca80a7042e28dc3008b97012255ac5de40cd86ae2cf451b80cd042e0b9c2e8877524161b2457b40cd819a08845e585a306ae2cf4447832307e60b8419f893b06be08e43168383233a0b9c1128661180e0c7a11cc5a304725554407433f84562e5c2848357167a28dc19bc60125c90c8e1108bcb06ae2cf451b860104562e5c066888f11d224ec28492e485c308ac5cb8357167a28dc30082e70cba584c0e38353178908ae1108bcb019a223ca214221869208848bc8bc5146e54f427f8bbc84432a8c1ab8b3d146e0334170822b172e2bdc110893b044e1ec4649422b86ae2cf41b68a370bfe0cdc3d487ab0f62482c37d86ed0e164ebc6a0850906460e24115838a866f0d5c6498b3c85c30d5c59e8aa305c22e5c4b1833685c30d5c59e8a3705c252245e842e186ae2cf406687a90f62482c385887d27c624ea066ca3705c22f2c4df8357167a03342d68bd085c30d5c59e89bf05c20cfc8bc8aa3146e086c0b9433f867e0e52170cbc5137e0d5c59e82e1146e18041acd61301ae45c21abc05d072a1bc43c68671256a2f4219fc33f146d0d261ca8a370de21e1c3aa82231a3e2f42032c2fb0c16497410b80a700ca420219fc6f10f0e482c9a6861f0c02086c18a811b18da2ef4ab58b970b1a44ca19cc21b1a790cd6abe89e284730f8c11c432f91fe1b6a194c06d2be102ce1d085390de21e1c9058ca1042e02cc18a811b120a1bc43c3920b065102ce1d086f10f0e482c29c8ca1042e02cc96789ce8167011405983a10de21e1c90585391942085c3648c41072e422a059c3a10a721bc43c3920b266e467c0598329842e1b2444c86da861f1684aa54091a3e64d343b3830e800f001c0484327800e544a0b3c00702cd0b56003870c8023001c00842d1a1d6154c80742c787de1ef2148d2f70495084e109800483db18042828d24831749240f640af844614cca9e93bd192e062c057427591761164268427380ba1622112c5a300da26d210cca730f3d084610d832683a7029c1f88a611941070e13d827f1fdd06f66b792a504fa3fda0c9c0d1027d03d607a80f3220503d6afd8f4f00e902d6176964a810b0b4404285db2ab102ce69380a6815f17243ad40ab8b5a257203fc09f2ab901f608d80ae80f70864a714079945e23940468970800f001c03c86230c0a001a03cc0790f0e1cf40554079800e01fc03e8c430de1001e03c876f0df20d2403d807d000e21446378832800f001c03c876d0e6a1c5c03d807f0a0613ec2ea879680f301fc03e80790b3a02ae03d807f114213f444840798e8a1be41a4807b00fa4b1442e8c6f107d001e003807f00fa01e43a0872b0b3a1f3203cc0070f8201ec03f84fd0f7d00262ff8638800f001c454833f000e01ec03f84fd1129001e1a48007016602d40048079068e01ec03f807d1f3642449a9836b21bd01e605a861b001202ac03f807900fa1f6407a836303260d1c762909103221abc7e78339070e0844a2d90a4832701ec03f807d065e3e5c9ac87f304363e2207ac07b00fe03d41a38f9a81eb01fc03e80f50dde) (ReplayFast.packedGroup 6 0x28b207ec50b22bd035e27f8020815f19649fc84d6813b100c5e6407f83d219641ad85a500fe57cc04f8cd1013a54ec11b935a811b00842818d4e804307b406b80af01fa214c0e9813b0012023462c940b0c4a049c59b83ed1686207c01084e1096a0efc5a341ed80ba02ba0edcba90011074e057808d2986035c05781d322f22d0a0e9c13b001202bc06b8517166e142c2708347220d04ee05785ab01fb02bc02e81ed01ae282c06b8b370c1e035c11194c51691035e06b80fd0e921dcc8bd92b3146103f643880d7819a023409380af2816316406b80fd153a04ec40d85ab07da189440f8009096a2aa4556922709c20efa09dc0d71555033611180cc81af035c09d81ed03b60234aec81d3096a142c05783472201076e05781db015e0d1c4e2850b1376138488341ed977610045f0413b81ae04ea0e9c5ab015d04eea58836b05ca18041ac82b681af45e4057c0d7015e1bc43c6867103da58b45a441318de21e148bd926081af04ec05780d70c0a0234111884281af035c09880af011a04ec69b821703a507b6a1880ae8263035c09880af160655cc4c54131815e0234aec80a7042e04ec69b813082770e840574131815e0234098835d0cb207a44418b02826302bc378878d0ce20234aec8131256a2e8a098c0af0de21e343388131256a2f6a098c92f015d035e18180af97d24ad43b9917b28a22f02046c0af03da02344a481310c02035c49b8639044e2c1206bc1ed015e2c140f680af129204c4046832307f634e41ca958b17c502be09d9179046223c432a81310c0208b4057934b2a7a1bec55587750782327455640af827645e4118808d0caa04c40578aad07822aac1fd8a62815f119409d9179046208b404688f1026216c405785cd1556035ca27897a8483341c3704231811a0db4116949f071108b6173808c82630234173813b03da29148bc82f313d502360468131045a2d12098c08d027607b45a5917914ea19541e08b4702622b32116c08d141604ec0f68b4b22f229d417d8f79169107b60f686f10f0e06744fd808d14161484022922883db07b451f80a10c0a07b431187870bfa1e5437d41ed8c0a07b44a189b3042e188c3c3878d24161c7c18a811b18da135c49c80b300120f3c2728421128907b60f68231289e08c43948217045a090428486da848321dc13a4231811a17f40508729042e1bc43c38791269a482c38583151ce60cbc36d931d165507b63788791011a2d141138afe82e7085c36d413b827605cc0468acd1222002c59b4173827605cc46e89fb001628c20b9c13b0642240449c82e7246504ee0468b43058604ec0b983fb17ad05ce161808d02762d0c4a081ed15520c8c3c78bd90de205cc5ee41ed844e1ec4a448bda83b716ac00441878df60c42046c05d011a41bc3788787030e14842d88be501662f840cec2232741061e02e9431011b06740c3835b115602341a187ee833b2f74582894900162f020c3c9cd148a2c141408be882cb4fec6a4408d82ca01740468be315622914a598be8811b01740b28a45156225240c389cd06ce02240468ba50b420fb48c1922526e9061e02e8165030e24dc52c86970ce24ad45f4418787c201740b2832927f62ac4a3c8a4482cb353c0c38165033a1e5403288c4833b0e4c194811b11be1ed41b4418782ca061c0ce806511ba0b0c2018a30833b18144788add1551061e0b2819d030e00220cecc6d0172046c12089b2830f061c4f5897b153a298c17e920c830f05940328a3113f613941b792fa82cb061c51f8aab02ca271c10d925c82cb0d6c51f894324ba1ed410b811b0e522eec2018bd70cb246242684105a5c20da2074c7bb11fe02e6118889c812b34f40df407b8b5a2c5a024c5ad17e10026004805d012a0124004816500f6195405c83c1059634e49c28b24812b01ec004917902ca012405c8ac723fa2972024c049164605940248105012a2b8c1b58307135e0d7c1e9804915c60c6c44940958092249404a850316f9025619b816480f701ec04a8009067e28141a3850b05ce42acb239100812b01240748009012a017459140e9833a025407482cb01724e843d488ca833b0024903807a81d300240b9807a812b012404a8ae300f6002407481738b023a72074c0b90596033617381da81730414004821720ce02e204ac2e7060101ee004805d012a2c7c066807b0596242c28385ff14de18446a485ad164901ee0828009066201ea066c095109201ec0048619020a0334165906d0b0214e412d83e3101e57548e940cd812a29bc50282fb0c021844592853501d251443d491a10f0102e611182ca812b541454380cd13ca54f427f8a8480f7002402e80491442012454580fd1645012619f809500f601244938b2506462b92024c07b0c02012437d87750ebe157c83a928d0b9a1de41298d3d158d025605c855f012a00242e09075050e0d1403d81730abe41d402486010ef105ce05c80090abe02542e09075050e0d14082835f03da4d24592817303390a1e004810506be07b49a482870b16576425a910483db0d1c697419d964a2c7458f9455163105ce04a95d9026a0b2a05cc09506be157c082818b017207b40ce817300260db4592419d809206720f6c0b92c4d05ce2dc823f0092157c2e094a919e61c4205cc1050abe02541af818b0012195c0b980b913c905ce0248173033b))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc402285fd12aa4d347398bb10b4a187c2c78d7323462d540988b0e8197057c4aa80070e522ec410b8509033502760af895517d6057c04e400f82e6003c0af81050a42032c58741058de21e148bd815f0c3e514408240cb8de21e1c9c3920b1a6e01f406541738de21e343388787241605cc95a815f0a4254bc4eb417382be2c3cab9898e801f187c007817302be14841e88a0e82e706243788787270e482c03e817283131bc49a6815f0bfa062401083d12ad62ec20c4c6f10f1a19c40af92b516a905ce0af8b0f07a22b42074c61f000e03a204dc0070c3e026a0b8c6c9042e26ca0b4c50100410596281802082bf56fc1d04141920e502448c41399a0a4f12099d1570916098a05ec5f118b101fe0998139017a01fa09cc9571622294c300802127aa2f3a099ca530c0207b2087d19718be352205eca53017a255c0878020817b02f41c2800e817b05fc0108957027204cc00380bc8273049c4ab413397664fac28088a680ff2d5c03f89d914a62fd41408b1080ff2fd49b5807f176600846268bce821f140c3008bf50df61ea4a288bce820b50c45e740b98012195451185312c7a12e413740a197fa3672042ca2d08760022031c063167628245659385167d018e0508b291412180459f806328a62ce432a83c1012234d4010406396822824042890f00c62ca4394850902e5018e0318b3b16821bc405c878680c72d04031809b844a322a042c0631682026c04280e9167502165a08605013602143c3924d270e482c3aa8a090efe265c03e8b4d15f103a605981328137026c59440b9833a282204dc063010a1e1c3aa800901362cec7908b3e81372d04042878d0ce202cca1b8090810b1bc45a04063968231c4042940b079e018c59d87551f462cfa03ec6c92686085c03e4085800e2d040318b3b0de21e1c905875514121ca410b931280c728245a08007233e26cc4458172800f001c03192090bd6227432a948729c1001e1f2940b000d01961bd822122a2261a003c06300ba48242f584c1113a16ac04283e5000e4aec31996290c86046c6fc80e90a16008405c810505860194809818b01350416285837b21ca404c1118a6881d300841b484ff11be252c2ae83b48173085c685924900cb0dec8728f9f01061b040b48138800f0f9403192090bd6001c31786412aca08f444e8151088210f424984c9055205140a7805d0a1617d4042837b1bf20714400824501ca3942003c063113a05440a2814f00ba142c90484c90be2046c2d5808507ca119420b85850c5a221403280b92aca31cc323823d085656c4074827706f637e461681c510020ac41368141000e343c92482a1052e079a003c4650e464ab494d938b020a40ac81a901d1f7a40942458006820b043c082414186f6392c7178dbd178e38f2087c0e12b3e00dc33a867705aa1c04131848b07aa44d2082cfcb04b23762074c89d282a578a05cc50b0b4a08cc03482c30a42026c9c988e11f79026e6a6895f25d6170a034cd0b28f2257a032c02109fe244c08283b480c701a4a528021010a227408d80630b42169407493fb26d61bf43cb873525ce0194087809b045202e40af86171385043e16188e514061e9451d40b98cca1d0c3cb809b0452057c4ef82fb0a8901965fa8a5312ae2c449a789d880c7227408d8069010a043c0a080632a0e5164707406382820214087806307ca529444e81290172396c22184cf0982046c01084ff00ca13d439f91f326f90196087802109fe050444e80b902360214032874d1a5225e20a0c10f113a01a4a5288df0bfa0f9409480b91cb6110c26784c1232e0082087d4a500d20084042810f058623945018cdf13e9043e08794a500d24fec1f2889d025202e472d8443099e130408d8021035a4c4427a410fa94a02c205cc3e52aca08f429e84cf098201a4a52808501d24dac01094e527f6218c16086fd0a6a1cd48c984f702ca4b341a7807a80d352941f2889d095a01a4087853d0171043e256808526f20dec1a5831921c103a60318045129649f204bcea717dd02161f284cf0bf217ac44e812929e6502c05880850466025c25784a71cb24e2c9ba8e5d22ee003c1a1810f2c360504735832d182206f407487d30fd61f1c3f3409787ca502c05880850466133c2fc85f50be217ac44e809700d2091c2fb817104565054060827080d353cc090885b00d22a9204bc08507ca502c05880970c8245dc007858902570d0c0cf80450679025ea7983e52816253c9ba408587ca502c05884cf29e622742d2818f010a11fc639932b02a2050c06a80d31cd60f94135827306fd02160c7812b07ca53cc2d29375012e0224ab283df2816227426780b10252046c25384ad08ea02140c483431479021602e91771d3a190c44d8085057a090a042c3470b8217e42fa907303660214391821703462364a0641a39a162364290418f82560f94a7985a526ea025c044956507be227426785f9281602c42fa85f10bd6046c123817120e611fc25384ad034658ec0c4d36b27f608e433286fd031247cc359818f0609068e1a1832d228504ae1f285a52aca0f7c44e84cf0bf2502c05885f50be217ac08d80210bfa187c37880450f0e4d34905812b048e05c423f84ad17f60c12095c89d0346054409541a3a9e60f940d141ed97ea2f3c9fe94be83a71214249945e82770fb400491ef0d3e) (ReplayFast.packedGroup 6 0x8f4044800702bf1834091c0210a16066c6bb8d4882230224003823d00fa14dc08880b5035a0f1c0104111847a01f429b860d0222166c3b4924d0e9e1dd42b281230b9a084c03e823d01120fa413f825f19ba407c23589b6824701f42cd876f0dbe3a7c6ac82531d8104460888e9f04f23b049ef82010a2a3b6a088c27d04f640249ef82010a2a40ea084c08904260fa42e0822d1af6086c08481110ab2048c170410980fa001c912815f21b6080417b845d02120aa20afc00702be117412f81092b56458212fc00705c606b20afc00701aa030c0698c49213a057cad5883902123b7413d81ac843708b42e092d5244a08d424991608113084c2c680890b8208b481e821b1426489c2ac421b847a16348aa81c303ce086c05a4089847a163410992250822322c181825f038602240f3425f815e3c2c87b92a302a2355460593788113489420882130b1a322c18180af042e022411e80b50b62070c8aa825f2295022617183150dce0eb4142808922ce01e2181c23d0b1a12d46b4914b038602d40cf81e90a0a260a180d53d001d084e11e8693001d049600385f1024a1344230814d1a59001602e863b0c3218cc2f88585099e13440a880050d3e084c3e540058bde186418f850f000a49dc990857e85ff3aec101940e85e71a7c23f81d383a612d2170c09d1a490b2e7638f9d030a3c0a0b8c2f10f4605c47f041d19a9a257c0e88e8a80ff3ab46c3822f00fd0b166308207005d0b066858f8509e23ffa15bc1e700c602d41728eb08347068c07481f91a790aa60d681a3050203a2143c3f309ad0a0e29683770a2909ce25a855f0b1a4582137c5b112b101e604e807881cb09bc13985a32bee0a0c13785a306524e7c65c9379050e4d7c139835b0aa610dc07291bb23450a1e139826f0b460d6c630839e85070324137839f04e7163413785a3045a17046be91a284df003c65c809d0bfe506c11e426b842202d473081ec81bf037c77e40afa442046c9bc80af190109a623d819880f3342c03c4263822a055a0efc4d103be581c98a8156811717fc04541f9801e088c05581f884b704d416b425187d248f20cdc4ff0a02066a121c0ab014f02cc43880a680df105c0374229882e08a2113c417044d089620b82248473105c1ff400987f20022118c41b001108be20e80088457107c00441d7883200220e1c3fd001104d62708008818f0344063412f8776094208ec2dd07b1039629e8568818f031c07241138be64f3a055c0210156044c03e40ab80fa02ac9b586fb0f5251440f341138156003c04e8501026a068a055c0ab00fa068c0f3810d8042112c17f40ab8456510a053c23900fa029c11e811328d9029e03e81890156062c086807d03120b8c11c811d025e178465c809d014e1e5c1218c52825f044ca5a411d8312174c2eb94b51a461dbc0b082430dbe029c08e8282821b01f40c481d7001e0b8c11c82c5004213fc23694550886068c003962f23de085c56292351a3a462a055c26906d61774097409d8462059405380b1001e01f429a809d015604343a992bc821b183c64d407f80fe043475482791d6904360e1899080db58bc29c8e7f00da08bc0868392849344ac26d8f64848b0dec85b8c7f0d8505c647a823f12a5057e21c926b0011033e0678008820b39042458e3a81970bf417d80ca81370aa404d407f9fde3a5413d8ffc80fb01f40af817105ce48cc082400f801e01fa04bc00f012d01ee007807a80f3003c03c40ab801e02aa121c00f06250446007811083ff003c0ff423d801e0e520fcc00f03f108e6007952c8463003c49b422d801e5882115c00f100d08a600784e8844f003c2764225801e13ba108c00f154d07b60078afa83d3003c5e441e7801e28ea0e2c00f15ad06f60078a9a835b003c4dc41a3801e28ba0cfc00f173506760078b348337003c5d6418f801e25420c5c00f142906260078a0282e7003c4fa4171801e2d720afc00f17a9050600789d28263003c55c4105801e2c5a074c00f15e1035e00789928197003c53640b5801e270a059c00f12e1029e00788e4813b003c49f407d801e027403e895d014e2c5c01088c1073e2f54205807e80fb14840078021013a32e45f784ff162e0d6c30086650c7247cc37c934300fa046c1248bb8814f003c58b85210c020084053895d27aa2f52053c00f0a421804004802119722fbc27f876b17a90276007852113be027400780b3014e07a458b852105fa277c05a8363075502d600780b3014e2c5c29082fd13be330c16e94af287102ce059800f01ae2fba059c00f0a42277c19c8b16814f003c053895d0a42277c63d83ad016208445dc40a7801e257428480b117710276170807e809316c4024408da3661a6c05a404585c60b9c4cf400f8de21e34338837d001e01146a7808d014e085c69b908a81370e6c004408d8136003a022c045013a0084378878d0ce21e1c90585fd13924ad4046409d801e027419480a7042e0114a18852128421b6a04ec045001e1bc43c8870b269a17f404e80b3028239cc04d8aee81670f448e780b315a5027600786f10f0e482c04e83d1239e05c40598a10813b1bc43c3920b001e05c42904045801e027465c9431008a029c10b85211a6e527456a409d81d2003a046c8d10a4254bc483400f82be003c04e808d12aa55cc467409da862057c007809d0196)) (q (ReplayFast.packedGroup 6 0x208c87f910114d643c426d85c1012216c488240118022440a021c5c1220900460078011201e02342c396290b824414024803f844621c2008c00f011a161c6828823252e08cc028802f03e60814101909300aa0174007808d0b0e341494b882300a200bc101808300be081484981f3046609dc7ce8435085e43ac87883b300b200fc00886cf0ec24384880837b2ab645e4b2a403f9f3a016415d827721fe00fc0218ec71e060a640a1814d214e3d647e884db05b6059c8709101091e148c8824059820604047ac81431e05015602e8277011a3e7470e93f7214e0c3414c86e31d8e438406d80330ec216ec0374051811a43fc7ce807100b2014402a8e1d21d63b1c1658f0301b6101a046c00f00ba05cc30c86dd0c6619043218187236602346a2800f00ba05cc36e81870c3218cc3208643011a403c92190ff05e2574c05390a6811b02341194187801e05cc8e190ff1c3a08ac11790eb21e204bc8804173a1fe061c0c581731c39062e0c385bf0106063c0c5900e831f061c20980c30b79062e0c580f104a6429a0c5c187108201d20c4c4a10b8d061e87890ff045e38740eb90eb2bf6017488190eb181e429c1a6858b220a0b442a98253010634041b285ad020d05ce115922721d5048e00786e523ca322c091416599f62184152415fa06e37ac11790268223489c958406d80da4ee2005c11100ba003c005865500c60b9c0af83c1146a17fc0b28c7882bf0174007806305ce0244156917913d10446438835480170b0c088800b058604d4283815e82e3003c2c583db0dca45548b18151045e394a0a0c2c327c2050409a815f90e20b5a0a0c05d00c627a497080908263490c007412b89ae048e0a780408173017400786192486459405c8c65029e0054268411180ba4dbc031400b801e017400585ab004204440918a0f0d262842091c10f024617fc1538a4e8247140c4388d48822358ec007400b801e01740888063284a284490882c3001627da088d505001e16ac00389ef13ce17fc2848111030e0b0a088c00f0b56003c90889f113de17fca0d410f8c1a183c048405d80ba003a086d461096903a6127824d01a200a409f40138122004c54f40d79b62386404380cb89b6024205ec0bd019638a4115911c8197075c1188e2c817b445c713822f222502d617887c5173a42da059d173238d02be70a900b04b2427a01ac00f0466017417881ef0fbe0b7c5ce80351ffe3a441328ddc813b08cc059809d015d02ce007823300ba0bc422d808523524014007823300ba0bc416f8b9c8157053c5a780aa815f3ef48d48fba813b0274007823300ba0bc421591a9015e2e740e4814505bd02be7ff8ef120063a447fe8ddd04ca0514589409d801e017411982f1013a4004007823300ba1e8c05793ff058502be007805d039a4ffc19a8fe6813b08cc178817120020b9c04e40ab801e01748b98a6729420212053c13517390276a9e88d6812f17a42f691b88113003c2d584b480fb0544067407ba292456c1178e46809f003c3178619019d0106007865522ca4d54141400f80f602ac300804f001e01f402095d90726027408d86fb0b5a34443ba85cd05ce0712020c04f014e022404b804102d2067a020c04100f9025e03e81ed021a03a2044c07b066e02aa03dc04f00f6062c3008063012e013c03d8089033a238c007408980fa01ec027810d00c501ee0108089016602bc0f681890c1e180403d8d48815f013c1b582b722de180405740b3811202d406b80b30c0245ba044c04f001e02742808089016a06b406b81ff0166183cac0864f05fa085c92b4089813a1404007808911c603a2044c089015f58dc0f340a7833a0444031408985fa0dac653407785da0132027c04f011201dc0558cb90c02025e03e809d297d01de04b804f011202cc05780d726861b8403b807c812f025c121809d009e02bc69440979972013a044c1e7009e02bc65c809d1a2207b2027c04f0042025c04481e703d20844300844c8113025c0448021009e53940658601014e043c098836f25f237dc3d4818f270e02f499195a30df60584130819b19a23b8c1d195f2821f04d427f828f00f9032e1618173026a13fcb0040a7809e025c01080a70262050497c94450f51029e06586010986539427f810f00f9025e0448021037e07b427f807b04b502260038021009e029c055860100fa066c37d80890f52112c2368096814f01f40cd80a70c0218e43cb80890df21cec225916d04d50446086807c809f013c00785a3014e168403e81110c0250f2088c2a90a0a0b0c0df82810281003e00781f91d0e01f2036c4c90f7a216c3bd404f80420d0c036804f0a16066c07281a300fa112ca4a90fc809f01b40278d75096a0d0c072c50b220101b6027861d000e039429c962f07da0bcc42f834303b6044403695db09920ea46238cb7097904461a183ed000e076c3a891a921ea43bc1188e208213387c876823121e50396003858f025602acaf0809d060102260cf81bd0b0603a2027c5c10426013c0728089000e08f4116815e811308f42c68c8b0b6217041394079819e154c042404f845a1704044823d0c1a084c03c8109000e1964636804f071d0426003812280f3042403c8110824b132426740798112001c1098217244a154403e8201015e487409292630bd617e401082a900f24de41e584148403) (q (ReplayFast.packedGroup 6 0x94e18f8dd71c16094c1c38df32b8638aa0e6c01b099a000409a8055024e00440cd814f028a01c40a8831f05ba36640978db91bae37cc0e688ef11b6350418e8834825f08bc12a9071025e41ea089c0110002006c0a88003009e066c038831f1c8a044c89b84cd044e40b412c82552196366483c42278aa6565a089c0010022006c0a88003009e0f3c02f40b58002004400d81510006013c02fc01103360544042831f099e04442fc857124a2142c15982e9227208ac72340038002006c008819f031e00440388151063e04a4090807d1c924574117822b229644ec1dd87cb2866133406480d502261ffa000c0030036017c05a80008087127c11f4001808636e418980011bad010e0a28010800337cc1138001047e127c72340019be60c7c031801101be071402186410c8600046f2423f846a1e7409242279c8a38ec21f84db01be089c0488731047e4a04b064313829e004205ac01b014f0544008405f8022006c0a8801b0006004418f8e490336037c02f80a680bb017405a40b380ba02ca188c05d28fd074602e81d0848b0174227400f80ba0912002c005001d04e602e8138808b0174022430d874e003a032c05d00c90c1e02e946e860b3a74007430380ba2e720b7c16f001d0c061e0800e820f017408341cb80ba072a17ec05d1a190bde02e83b085e7017493942f186a6003a177c351001d0afe02e82be85c301741e642db80ba0de20e7c05d039d0b5e40f800e85a301746024015801e017400a41b38366003a165c05d0f450b16254800e856f01745da42b380ba19aa156c05d06190aa636e800e854f01745c342a380ba591a14ccc91001d0a4655b800e851f247c007428d80ba2eaa144c05d23810a1602e8a728503017453b427f80ba1b0a13ec05d14bd09ee02e917280cf017403342798dca003a139d177001d09ae02e86c084cf548400742659446003a130d633001d097eb1a800e84b70174534424b80ba261a121c05d12e908f602e8fe4845b01746a6421b80ba3f6a10cd1ed001d084e8b2800e842301743fe420980ba0a8a0ddc05d03750806908800e83ff4abc00741fb80ba4fa20fcccdb001d07de9a4800e83e338d400741ed80ba4d720f4ccab001d079e02e888c83b7017460041c58d62003a0dfd1e5001d06f68e1800e835f01741b041ad8c6e003a0d1c62f001d067e316800e833b1954007419b8c56003a0c7c629001d062e30d800e83131864007418780ba245a0b9c05d14f9059e02e8b2c829b017446b410b80ba0dea081c05d03e1040602e838081cb160400740df8b0a003a06dc05d05e102362c3800e80d718d4007403d8c66003a01bc05d11f500060078c2f1046341410484410c8e18a4000400380ba003c01e8037000601ac00d8011088210fc02b83bb011a1904321862905e2001c2d5812702421334acb82c4811b003c02e866b239501d602e8c3a807b00dc01e90ce80e30d1c0074037801e00f400d801100e20d1c00785850b0e0044316862b000605140a780db1f86038401b959700e900de02e904905e2000c01b8bb5052e191a01bc05d20920bc4070830d0006023401b806f0cea1b2c0728c3b01bd039614682890c8d037e8318277208207dc3b081171f21036e00785850b0e0044315800300b64a6cad692ad0fe21c2412790011e9a3da486882b1006e06bc0378675186e43249c090cc814f07ec25187f0811b3f9c94d900080e300f4038800f04aa16142c3805f011a17443cd8774811b1d644f7408180ba0bc4119900080e30954177803d84ae006c01e800f0b560044ad6882305ba000c035907d0c5618b4acb84a302de099a01ec00f01c6006c12c90311fce16146808ff1056601c401683dd007901c60078585002218ac00180811cea133c3f8820f00e2109c18b832b0666042c79995af0a4e3e2a040c00f0022000c03584a3068e07ea03ac00f002205142c2862b0006133c3f884271fce41e48388f3b006e136c0284071841e0a4202fc00f068e004201ec00f000601ac008825920623f9c31585850496327c04280d52941006e789800f0036135c2688f0f0022109c7838347007a136c76f93151e2100f6007805d18d6006c00384d10bd617d42fc84d707d6161401e813d00220d1c02f8efd086a367c3168b9d04b20a84779405f8102339c94d82f7274900f6007801b09ae10d46cf80db0066109c78384d11e1e0044037867b0e1e089c26d8f111dbe0d1c98a401b801e0044789862d1e1e006c01e8f07045e367c6c28c0d017e030c298850d1e2100f600d8a011e21006e00780111e263c3c78281d71e0e08ac6cf871b1df2006c77e82b5236604f406f805f0c5601c40a9807502963bb40608edf034e02341e283c31e1a326401e8f150ad6062201ecc6b186e123433f8c21007a09dca158ef2811b3c3c782822b1b3e01d406181d723ba3c1a038c01b1dfa3c4c7878f050456367c0eb8f070e363be402582531de5006e02e8f051e263c3c1158d9f03ae3c1c3ab801b0cd64772031c5ab001d016602e821880ab01740314043802209540a88e48807f01744f094fe8023003c04691030b0a010c008900f007e003c04691030b0e161402a804922090156007808d220616142e04011801e0234b14801080a301bc33e82268023003c04691030b0e4a5c0088051037258d40724051801e023488185871eb2) (ReplayFast.packedGroup 6 0xacc07b879d085e0292056c083015a092c413808d0d26096a056cf572b1a437406590e2808f011c02580f105660ab43fd82db01ee086c16e801d010609dc0a18cad028e04fc0cc8a7b005609ac11a908f1f9a439cac68f011d8602b40c380dd00764eec34340af904e092c8724047812e001c04b804b01e2011c159823d053a0a7c03980af19da0042057c1e903e2028a039d655033a21b4098404b812e012c21b80108097012c04b81ad0c82190c15780e7008e001c14c80a28097025c003804b035a190c6a3809700e602bc102806c815f06b43218641053226a2052d4f500d5012e0258097011a10d411b80a50c82190c17680e7000e502c05140a79112042c13e90e0814b025c21a94f50079025e07b80a501ea06740df858b0b46025c17740a581ee029400881410b16067401e85eb014e56d415f40a781ee004475c80a7014a162c2a9801d1bbd02960df8140803b007405282cf021202bc0c482a9007a0af4a0740af803a029408482cf0e1249240168f7701d2503c0d680d9015e442c07d901121c621c48d98223011a096a06cd0f92146403486e887104b2088c70c825b011a46ca057c0d910e204ac80580af044603e48d9412b8b62092a06cd0e701b23d72052c01d014a042615682b31f910296084818b007a190c320806b0522029417f4109831601ac148812a803b04240c58291007a01ac3208643003a04ae68080df01e9007614682ab055a0acc00e801082130b3c1d28189055200f43208643197a0bfa053c0a702110436159810c81ef06240de80df007a067407a40f383ae08bc00890a10ce6380a06cc4db04fd029604680f4810f020c05280870ac24742019c2890066110c07a812b10b249e48558a9301b2018404140d9a15634040ba9295020d0186886843704ae3882019c16700c203d409581a10022216493c8cf121fa06cc41c882f155e0ae406c80f301ee3b247108137006601bc33a82d5064e06940dd90e483671704887413785b232d47e98fcf2caa126c288879f0a263df47e681c1051e3c8c12784db026e020a0d0d0ab10b200420bacd01049e33e40c5940f0079059e008885921e904ae06f81bc81eb03d4095412f85ce059a07ac12f02ea3fa400880f5113600641ef4175abf6057605d801b07bd04be097814180220b6475c84b5014e0fb42c590f7045e388a097c189007a190409781d3002104be16c80112bbe46a487a822f1c4104ae25a8010821b03c434d91b305a103eea9b924912fd03e60468048805b0934127802d25a503be0e0825e81db067429640b5acaa3222053c0a71c3208ac87440a783ae08bc70b409781de06740df803d1b0a16f462d407f9c56446c1179124804b449488d81d72229006e01080250236006c0798000804b006c0798011003601fc05a80f301ce134405f92c902ee276c187821308a2009416b8071021e050430086fb0f52192c2d6826e80ff030c00d80f3016a084c05f802d23ba039c03f87c3014e190432285a5012e13440d085eb02ee00f4139814b018602fc286820905c2017204bc07f014e190400d84cd01da054404b803c81db029c320801b02a206b2053c0c3005a006c079807f0f86039c995848280ff006c07980a709ad017e129825500fe383200dc01b00be030c06085c7019e03e4104802d081e02fc0148305027e093c07d851304420c1c6aa405f816a02fc076805f0036162c1f680c30b4200b420780852656043203fc2312181017e02f80c3096a02fc28680712201017e05f80c3005a006c20780b5005203ec03f813f0a26055c089811b00bd01fe03f80fb096a00a401680c3017e03040809539016a04fc0ae8157033e576c2028127035d03ee05f80b501db0674141407f8b16006e00d820d004a00a400c883b0186030401681cc803705d400d85a5025e03941198175003616940608271025e084410480e5004a00a400c883b016a17dc10a857100fe03ec23e808480ff030407685a700fe090c05e401b825e0394016801907ea06240ba8641007a006c042812b096905d60ba8247003200b40128803036605d4123802d018600940148019107607e4061930882eb030c01691dd041e02d405f8175099a098a0bac0b5018602fc0608029010a03e4076821f05da190c1af8175020202f4170c27f04d60a0c28a8ed9026a0a0210fc08501da03e409780e5018248dc05e825b0486087c03f823303de1f7c11781d71bc101fe16792c700fd09560eb822b1c11094e70390bb045e42f20a6c00b0299083e0128029003220ec0c480c3018200b491b9539041e07362e281f882ab0b7c170413b845a170c681895e825f06240128029003220ec06180c1005a47742e28574816b00b406191dd03d603dc07780c3238e01ea027c4cd0029006e0619610800740b411790208003004400d814f0426006c05a805700be004400081510006013c0cd8071063e04bc07284cd0046089c09d81390ffe0c2c0858281041e418c7158255203104eeae98311010104be00080110036054405a805f0586000c027819b063e162c093813b0a9a52ac17c802108a247e2089c10b05021f14009405f82260004008801b02a2000c027805f0022066c00d800102a20c7c2668227025e3794817822f14024082097c01b099a000409a80550022066c0a7807102a20734129822f04b204bc85f857102a9)))) (q (q (ReplayFast.packedGroup 6 0x68c00086430c820a34018955504e900c601a81890346000400b80110062053c26b84d1261e00540038c64806300040c481a30c8619041468031056607b479f80c6806306240d186430002190414680350062005caea8274806300440a780010312068c3218641051a052401b81910132046404f81d903c2054c01a819d0aee15ec01884a1104a503c2898021042e134416b804509fe420c0d4825a808b0a0402290b70a0204ba022c095058500de0c481a30c860004320828d006a0aac1678f3f006100d60388010806721ec03d402d80a60052005c01509a1002617380368003004406d802d006a000426b815100be0c0c30794fb020d0006005801100120944019854f00e200d4133802d0002142c089814b00f5002e008830d006600242a7819f00e200d4133802d241e0a9c0d78646801300440168033033e0004038858b0012257c11695d3061a483c2e182410016350408d84d103be0a0c0f58d95009d0026008802d004600cc2c58793079e00d40cf8001008a0c0c18882cb061a483c2ff854b0e321a5c00480b904260fbc0a793c9009e1342004c3cf0a961d543ba875322f61e2c28792ff0b9616dc2da80471d36379c811902908d2002422981d50d120b8c33c40478c1e011c02d822f1d2a40940f380ef0c9e3ee47988387034e0e32023cde309b637a40778da8808b004401a802d01b6400c7fe822f01020d046ee4035805a00cc00080db0222039411980351402551c13283112ba6401201ac011006600b408880e5046601c434f82fd0ad615c40cf819b0002036c267940b09ae17e401083730236053c29780d306220b0cae98177058100b60088033000201c4031800701be011401a842b084e008411f802d0086502c26b80d304ca046c0a781450152574c228809c808b03ac00840358022018c119803301be001c0cd800101b600d418895d3199e400c6ee82250e1e19ec0228431281602ac7fd817d1f6d011600080350622018cae98080806b004400380630066037c0cf8071061a46bc022963d042614a4130814f09a214541e480d5006901160088033033e018c11980df00e2036c21884d7029e051414180d1284a093c16f80908067004406d80470066067413c8201029e05142968043284a024402290c521aa136c7a9404b802210a417a4047802201c401982790432048c0a885eb031208cc2678111079e17040b8815f0092257c7fa892a8067000406d83110066322c04490ce8067142c11995d32071000600880710a2e00cc02380b10466000428581d1207100060088033035e011c0588007007a01c406d819f0b160014323805900463654afd85a70002046c268801502ae012c09f4059802200f400394f300e2135c010811b02a2505427f806903c6002c46182e300bd011e28b805900c6022402380010176006c08d82871495016601980db0022145c038805d0c02016408d802109ae13fc5fd83cf0df647cc38180610b86073c8fa822c80c3022c9d6405d802208cc038814d0016234c46182e327c223542e18ccd07390166008851700e201a40fd80cd27cd012e00880d301a20314119807102ae06e45ff81c1027640ba01ac24f0069011e0088517096a000408d84d7006601c4afd8047022a040c0ab40478066145c25a80010236134426480d323ba011c0ab80b300f5011e25a80010236134426480d323ba070403d403d800e0572019c011007a145c019850b024e502c03882430216011c0a491272a8e0172023d12710d6066201ec0110a2e00cc62c850b024e502c0388cad0486042c08b81d902ae19cc89340338022316401084ff0982049ca05851700e2036c285803305ca00f468b827f19a500f627f90d31a2e523c09a942702c2001c1f581c703fa4332019c5170a16036c171805521a604d40318233045a401200ec5b10611005e3218641059e0bfc164878904890046008801d002e06740df803d086253d200bc01d002e004421580070065005e00e80f7002201ac0c5804707ee005c8868059235202d40e080ac802f005c16c804709b601ac0c580f7049e03a4b2a8f5a808f007402380f7002200ae249823e802f00ac00b83032159007600e80f48057005c06d401d803a005c06d80f70056012c03081c30089018600b8302809703cc854402b802203dc75c90f4803b004429282f0802f007400b84930021005e00b802b000e005c14880330021007600b802b0522004400e800719d9011e0038166803b005c00e80830056004402380612155011e00b8291003a0baa015c29101e9009603f95fb0049005e00e8097008e012c00b80d3056604fc6ef9525011a4a5a00bc10b0096011c00e80f700ea0ab410d813f005608d400b8083285e07d4125401781ee012c04b8075055a04fc0158235002e00a4023930503da086c085801d056e0a5c11b8073011a02ba03ac10b0096011c04b801d01ee377c0539525046a023403a92970326171a03ac083043a021c125404b808e025c07b801d00960a143d08075010654dc0538235010e035c04882571e85012e02580f70b81012e07b804b014a08fa053d5251bbe023441140a58096011c06180d30926032c052930502b60a6404b80f70932109c9328195014d032e24f849304c9029608193048097007407b80ad012d011e04b80f7003a012c156821b05b6011c056804b012e) (q (ReplayFast.packedGroup 6 0x368c7bf817d1f41005600881a30bd613442678053001610cc8958f651c623f6411480e1034e1cc402892812afd00260858011002a002400e803b00a6135c268843103fd00ee003803b085621643e2403b8022068c2f584cf084a00f200ec015021600ec00881a30bd606242688111003900f612491208077042c013803b099e135c2f885f91caa00aa01dc0092a8e042c02c80298a1638bc8948017845e447a004c10b0022005c0768025001200a401684d1262a5892016c10b00220ddc0ee80270862133402b9241044e0c349b1812100220104000918302720a0c78c82ad02c900a613c801da242014c12440098216005c07680250022135c2678021050603440ed80290056358c1e48a9300a6042c62a811b061a00b4300810b003a0024281937a803b3444379850109e20074891402d85ce0532015d0d9017900a626b8011038a011c05e40258022551c092816e802f000c29291b700561f1200ac10b0022005c00180150a52010c0f58031004a00340424019822200c403f401784260056085850b224d00460008011002a00160068004802b00440318035002e0054003802d033a006401482ad19da0454289843f047a0b342bc80648053006400886410c860a340368015000e00b40ce82ed2b9a12ec07e401980221904321828d00da006400380c301a60acc1768c8d2826028a00ac011000e190c3208015047e032406180d305660004036804b00520bb401d8c3124360034a0940158c86190400a828d0001005600080110812000c0038063006a00b400a806d00963cfc00b80190aee00f42e280c101a2028c08a9662807b00ec00c8011000e00d4321863b002a190417682ad022a215c0ab84cd040d00ee00880070c8600b40ce86412816135c22082891f6a0bb2008c0350c8600b400a864100020a34008803b1e7e011400b8eeb2869004601e86410c860004146802d019e004408691b300ed01163208643006a0004146802d002a00ec79f80170af500f63208643006a0004146802d033a016415184b503a6322c1ef94f3007a005c17684bd08f6125c2bc809a807700b4320806325225584162403785f60db40018301006e14c412080591a82207408d812d02ad00de01b927b23f900de1b686110c024914010400f8b5a2af42d68173019a1482006c00307d20f741f58007001613442f884cb006a00c40278001027200bc007820504da082c033803700d2011401d800d245a1f7c21382df04fe0172022c0910496420c21382de801b01a400584d100020fac26583dd07d204e4017800f041608142f88007001a00ee033803118ca0a540cb802d2459003600584d100020fac26583dd07d204e4017800f00be019c1058205000e118413b804f0062000c0068235084e07fc13c864305ee09ea006c11d001a33f403786770d02493c01d8ed505be014201dc11d011e05fc0bd81c901260112006c11d020a02846c1800d02fe06140bd8044801b00ec04787830d06003407f92a91b7636d43d68238801f0f74003800b004213442f5800107d6132c1f48139005e017c23081f304ee013c018803509820f3c001806900c219040d184272b62042c00781b70a1614546d1851703ca035424482b318ca093c152821700e2016c6a1804900bb01ac702405bab623154024c04905720ad48354049823a000c6a182250e620b54024854b00b606ac0b1816b00ba36ca024c1cb0092058c7d2400f806a042c000804f00620084003800304ca04cc08984ff00e6080c127929b074a0ac4459800f00ea096ca9e803e80eb1f14723825901c63e1c6758f2e80e713442f580350006013c0858641000204e401885f90bea17c40108007274a0adc15080711c8e350c3e2806b985233f4028406980be002c2688001009e00d41f48003086210948d581ff002e0192030c0070016008426885eb00020fac1f48139009e00c401a85f90bea17c41e7800300d20184035864306be068c0858c65084e30a467e806f0cf61c3c038912500a208949b987c480e3092c12d827d0bfe49c428091d480d707dc323850b005a457a034d29b05664e94b208297005a191a030c007001600041f5803100c222cc632964f0a16391a030c3dd000e002c26885eb00020fac26583e9027200bc02f846103e609dc0278031006a0bb4321835f0346042c0d88427183e56c4082806100d601cc0348e0d023a01c2034c10b00d2136c08e827f1c0901ce6d68db31b4e360465d816d1b2501a626d806880e331d46e68e011ec23caa035cd9d1b1606146e44069821609fc6758dc680c3042c1358e2a80bf000c2e0405d985233f403786750cee1b2c340924f011e04f408f80ff1cee39e415d817880b7000c3a9917b0e7613dc280801d021e194a008c07d002101661a0801080a70514008404f82920042023c151002100c60a98010805b067c00840278336004200ac18f0021002e0a78010800700440a7803101be039400180050f86009c268802d14950016008814f09ad000e0088071002200c4002800b01be03940cf814f000200f426884d7230e04e400a82c7079e0a841498723047615c40858025007e096c11194f70d8e000c12e400b802200c406f819f000a011c000800b2be60bca023c03101be12d4005c0110062037c351814f03d2135c6b0800a808b056412c818c806f06d408040318312) (ReplayFast.packedGroup 4 0x2414080010426001c0088005003a03b4012805321b200b4267828301a2076c09480c50f7a0c34085837703ba093c0aa80b703ee06bc29e858a800f002414080010426001407680250022068c2f58189060e3f74186936304d613cc76781831f55001600482810022018c0e2825b049600140d182790bd6046c26783cf0a9200fa002c00900c6096c003827d04fe00440e2824b0bfe0a04000821301da009432d843700424c54141850101a20ab412782df042e4d1a000c00500120a04000800b04f1000600580090502004c0018111060e135c018830d0002162c6b083a50726154c15f81ee8027000c0048281022246dc13f80110a5258f4009851501aa07b4018858b049e01e416f40138006033c02382788013042c00a80090006044400980030031004e35191290062005c7174009802a042c009800901da0074012802b21b200b4718912b045e448200ec0ed09ae134498a96228027084c004c00900aa2a7c1618011006e004a00ac0090022018c0e2800701220054002821317862a7c5ca85ff0c2216c40b49222802b00440e2810b0012005400984b30862135c029865b086e10ac003800b0a5a0c3400082831b4637541d280d1055a2a4c6a18229003a1ccc78e8f251ebe3d141698f66803b08a4398870f250219ec5218dc701da))) (q (ReplayFast.packedGroup 3 0x1402c81572bbe0452002c0050002145c003810b0a16449c14d80110a1e0bf432380272482133400483ed18b206bc0118d6100ae009c11382a3054a135467d802e8013022414540078002001428b850b000e0024afd80bb00360132004c00104fe04d428b850b000a3f7c0038f171ae2009c0ab8cad022a3ecc05f80d3030200cc1358269096d001e000827f026a35c40138053008e13347258227003e40d43f88d9904b215c463f4005804e000428b810b099e135c2f885f9008e142c002827f026a392c89e823122b639548a64005a24e395405e400180220024140803f061a0084135850300020c04a9e825a8003) (q (ReplayFast.packedGroup 2 0x4dcc01080050022071403180010216001c13f825b0496130c01f939b0aba1d4c8bd800f2565001e28b912722523f5c0038e2f01c244b421884d72232014c01c803b00a1001e0088437086653d40d14005802200140d181890222000428b810b0a1644b413f8307026a453a002c0010a2e042c003850b224e) (ReplayFast.packedGroup 1 0x35000e001400180010a2e042c018800b09ae00340888028800f001400181c7000209fc12586130b62002c01084d70a36003409a40058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37093 : (runProg 6 (evenMask 217) (s37093,get4 s37093 0) p37093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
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
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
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
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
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
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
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
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h47 h52 h54 h56 h63 h64 h76 h84 h90 h93 h106 h107 h108 h109 h110 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37093 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4294 u90 90),(R Z7517 u40 40),(R u1 Z5 1)⟩,⟨(R u1 Z830 1),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1788,Z5910,Z1788,Z1788⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6825 u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4546,(R (R Z7628 u52 52) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5443,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1972 u110 110),Z6204,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3373,(R Z6922 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4971 u93 93) u109 109),(R (R (R Z7760 u28 28) u40 40) u47 47),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R (R Z5561 u93 93) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2356 62),Z6472,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3614,(R Z7128 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z653,Z5217,Z653,Z653⟩,⟨(R Z1604 u127 127),(R Z5685 u109 109),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2694,Z6714,Z2694,Z2694⟩,⟨Z3835,(R Z7302 u40 40),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4350,(R Z7547 u40 40),(R u65 Z27 65)⟩,⟨(R u20 Z878 20),(R Z5358 u90 90),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R (R Z1839 u40 40) u52 52),Z6000,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z6845 u28 28) u47 47),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z294,(R (R Z4635 u109 109) u117 117),(R Z7689 u28 28),Z294⟩,⟨Z1119,(R Z5475 u107 107),Z1119,Z1119⟩,⟨(R u71 Z2022 71),Z6272,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3424,(R Z6961 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z4995,(R Z7780 u52 52),(R u106 (R u76 Z470 76) 106)⟩,⟨(R Z1363 u28 28),Z5592,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6536 u28 28),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3663,(R Z7185 u47 47),Z3663,Z3663⟩⟩,⟨⟨(R Z704 u110 110),(R Z5243 u117 117),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1650,(R Z5727 u109 109),Z1650,Z1650⟩,⟨(R u126 Z2815 126),(R Z6744 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3878,Z7362,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4408 u93 93) u117 117),(R Z7573 u40 40),(R u1 Z43 1)⟩,⟨Z943,(R (R Z5392 u90 90) u109 109),Z943,Z943⟩,⟨(R Z1870 u108 108),Z6060,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u126 Z3201 126),(R Z6869 u40 40),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4716 u117 117),(R Z7714 u108 108),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R Z5499 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,(R Z6337 u47 47),Z2083,Z2083⟩,⟨Z3501,Z6991,Z3501,Z3501⟩⟩,⟨⟨(R u76 Z573 76),(R Z5029 u109 109),(R Z7817 u52 52),(R u76 Z573 76)⟩,⟨Z1393,(R Z5623 u107 107),Z1393,Z1393⟩,⟨(R u121 Z2548 121),Z6600,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3738,Z7227,Z3738,Z3738⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5281 u107 107) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),(R (R Z5794 u107 107) u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6765,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨(R Z4091 u109 109),(R Z7413 u28 28),(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4470,(R Z7596 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R (R Z5422 u93 93) u107 107),Z1023,Z1023⟩,⟨(R (R Z1922 u109 109) u117 117),Z6128,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z3319,Z6890,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z339 7),(R Z4946 u90 90),(R (R Z7736 u28 28) u40 40),(R u7 Z339 7)⟩,⟨(R u20 Z1193 20),(R Z5526 u93 93),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2247,Z6404,Z2247,Z2247⟩,⟨Z3563,(R Z7050 u47 47),Z3563,Z3563⟩⟩,⟨⟨Z599,(R Z5195 u90 90),(R (R Z7848 u40 40) u52 52),Z599⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5655 u109 109),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2632,(R (R Z6673 u40 40) u108 108),Z2632,Z2632⟩,⟨Z3787,(R Z7261 u108 108),Z3787,Z3787⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5313 u90 90) u93 93),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1744,(R (R Z5824 u109 109) u117 117),Z1744,Z1744⟩,⟨(R u57 Z2946 57),Z6798,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4218 u107 107),Z7490,(R Z4218 u107 107),(R Z4218 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4315 u93 93),Z7521,(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R (R Z5343 u90 90) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1797,Z5950,Z1797,Z1797⟩,⟨(R u57 Z3021 57),Z6832,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z247,(R Z4598 u107 107),Z7637,Z247⟩,⟨Z1104,Z5448,Z1104,Z1104⟩,⟨Z1977,(R Z6224 u47 47),Z1977,Z1977⟩,⟨Z3380,(R Z6929 u47 47),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z415 65),(R Z4977 u93 93),(R (R (R Z7764 u28 28) u52 52) u108 108),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R Z5567 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2368 62),Z6492,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3618,(R Z7155 u47 47),Z3618,Z3618⟩⟩,⟨⟨Z663,(R Z5223 u93 93),Z663,Z663⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5691,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6720,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3860,Z7314,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4371 u93 93),(R Z7553 u108 108),(R u65 Z31 65)⟩,⟨Z882,(R Z5366 u90 90),Z882,Z882⟩,⟨Z1848,(R Z6016 u108 108),Z1848,Z1848⟩,⟨Z3104,Z6849,Z3104,Z3104⟩⟩,⟨⟨Z298,(R Z4643 u109 109),(R (R Z7693 u28 28) u108 108),Z298⟩,⟨Z1125,(R Z5481 u109 109),Z1125,Z1125⟩,⟨Z2058,(R Z6288 u52 52),Z2058,Z2058⟩,⟨Z3430,Z6975,Z3430,Z3430⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z5000,(R (R Z7791 u47 47) u108 108),(R u106 (R u76 Z481 76) 106)⟩,⟨Z1373,(R Z5599 u107 107),Z1373,Z1373⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z6556 u28 28) u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3672,Z7202,Z3672,Z3672⟩⟩,⟨⟨(R u7 Z713 7),(R Z5250 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1655,Z5733,Z1655,Z1655⟩,⟨Z2825,Z6750,Z2825,Z2825⟩,⟨Z3882,(R Z7380 u47 47),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4424,(R Z7583 u40 40),(R u65 Z63 65)⟩,⟨(R Z964 u84 84),(R Z5398 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1876,Z6076,Z1876,Z1876⟩,⟨(R u63 Z3229 63),(R (R Z6876 u40 40) u52 52),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u71 Z326 71),Z4926,(R Z7718 u40 40),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R Z5510 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6352,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3512,(R (R Z6998 u28 28) u47 47),Z3512,Z3512⟩⟩,⟨⟨(R u76 Z578 76),(R Z5034 u109 109),(R (R Z7824 u40 40) u47 47),(R u76 Z578 76)⟩,⟨(R u76 Z1439 76),(R (R Z5628 u109 109) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2585 u54 54),Z6628,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3758,Z7241,Z3758,Z3758⟩⟩,⟨⟨Z762,(R Z5287 u109 109),Z762,Z762⟩,⟨(R u65 Z1703 65),(R Z5800 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6772,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4102,(R Z7439 u40 40),Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4490,(R Z7603 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1047,(R Z5426 u93 93),Z1047,Z1047⟩,⟨Z1933,Z6148,Z1933,Z1933⟩,⟨Z3324,Z6894,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z362 71),Z4953,(R Z7741 u28 28),(R u71 Z362 71)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R (R Z5534 u93 93) u109 109),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R Z2263 u42 42),Z6424,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3570,(R Z7072 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z609,(R (R Z5200 u90 90) u109 109),Z609,Z609⟩,⟨Z1556,(R Z5659 u117 117),Z1556,Z1556⟩,⟨Z2643,(R (R Z6681 u40 40) u52 52),Z2643,Z2643⟩,⟨Z3805,(R Z7268 u108 108),Z3805,Z3805⟩⟩,⟨⟨Z800,(R (R Z5318 u90 90) u107 107),Z800,Z800⟩,⟨(R u106 Z1752 106),(R (R Z5833 u109 109) u117 117),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u121 Z2955 121),(R Z6803 u47 47),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4234,(R Z7497 u108 108),Z4234,Z4234⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4324,(R (R Z7527 u28 28) u108 108),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R Z5347 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1815 u107 107),Z5968,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6837 u52 52),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z269,(R (R Z4607 u107 107) u117 117),(R Z7646 u28 28),Z269⟩,⟨Z1109,(R Z5456 u109 109),Z1109,Z1109⟩,⟨(R u71 Z2007 71),Z6240,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3386,Z6948,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z424 65),(R Z4983 u109 109),(R (R Z7768 u28 28) u52 52),(R u65 Z424 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5575 u93 93),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6508,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3633,(R (R Z7164 u40 40) u47 47),Z3633,Z3633⟩⟩,⟨⟨Z680,(R (R Z5231 u93 93) u117 117),Z680,Z680⟩,⟨Z1634,(R Z5703 u117 117),Z1634,Z1634⟩,⟨Z2731,(R Z6728 u47 47),Z2731,Z2731⟩,⟨Z3864,(R Z7327 u40 40),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4390 u93 93) u109 109),(R (R Z7559 u40 40) u52 52),Z35⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5382 u90 90) u107 107) u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1856,Z6028,Z1856,Z1856⟩,⟨(R Z3119 u122 122),(R Z6854 u52 52),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4659 u117 117),Z7698,(R u7 Z306 7)⟩,⟨Z1129,(R Z5486 u109 109),Z1129,Z1129⟩,⟨Z2071,Z6304,Z2071,Z2071⟩,⟨Z3446,(R Z6980 u52 52),Z3446,Z3446⟩⟩,⟨⟨(R Z515 u12 12),Z5006,(R Z7798 u40 40),(R Z515 u12 12)⟩,⟨Z1381,Z5603,Z1381,Z1381⟩,⟨(R (R Z2506 u108 108) u110 110),Z6572,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3725,Z7208,Z3725,Z3725⟩⟩,⟨⟨(R u71 Z733 71),Z5256,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1659,(R Z5739 u117 117),Z1659,Z1659⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6754 u28 28),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨Z3886,(R (R Z7389 u40 40) u47 47),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4439 u109 109),(R Z7588 u28 28),(R u65 Z67 65)⟩,⟨Z969,(R (R Z5404 u90 90) u117 117),Z969,Z969⟩,⟨Z1893,(R Z6092 u47 47),Z1893,Z1893⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z6881 u47 47) u52 52),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4933 u117 117),(R Z7726 u40 40),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),(R Z5515 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z6364 u28 28),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3522,(R Z7024 u47 47),Z3522,Z3522⟩⟩,⟨⟨(R u76 Z586 76),Z5040,(R (R Z7830 u47 47) u52 52),(R u76 Z586 76)⟩,⟨Z1461,Z5636,Z1461,Z1461⟩,⟨Z2599,(R Z6641 u47 47),Z2599,Z2599⟩,⟨Z3763,(R Z7245 u47 47),Z3763,Z3763⟩⟩,⟨⟨(R Z779 u12 12),Z5293,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1724,(R (R Z5807 u107 107) u117 117),Z1724,Z1724⟩,⟨(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),Z6779,(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64)⟩,⟨(R Z4191 u90 90),(R (R Z7448 u28 28) u40 40),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4506,(R Z7613 u40 40),(R u76 Z182 76)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5432,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R Z1950 u40 40) u54 54),Z6172,(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨Z3335,(R Z6899 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z366 71),(R Z4958 u109 109),(R (R Z7749 u28 28) u40 40),(R u71 Z366 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5540 u93 93),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2304,(R Z6444 u52 52),Z2304,Z2304⟩,⟨Z3591,Z7084,Z3591,Z3591⟩⟩,⟨⟨Z623,(R Z5206 u90 90),Z623,Z623⟩,⟨(R u63 Z1569 63),(R Z5674 u107 107),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2649,(R (R Z6692 u47 47) u108 108),Z2649,Z2649⟩,⟨Z3823,(R Z7278 u40 40),Z3823,Z3823⟩⟩,⟨⟨Z808,(R Z5322 u90 90),Z808,Z808⟩,⟨Z1757,(R Z5853 u117 117),Z1757,Z1757⟩,⟨(R u121 Z2959 121),Z6811,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4258 u90 90) u93 93),(R Z7507 u40 40),(R (R Z4258 u90 90) u93 93),(R (R Z4258 u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4337 u109 109),(R Z7534 u40 40),(R u65 Z22 65)⟩,⟨(R u20 Z868 20),(R (R Z5354 u90 90) u107 107),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1820,Z5984,Z1820,Z1820⟩,⟨(R u121 Z3046 121),(R Z6841 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z290,(R Z4628 u109 109),(R Z7657 u47 47),Z290⟩,⟨Z1114,(R Z5460 u117 117),Z1114,Z1114⟩,⟨(R u71 Z2016 71),(R Z6256 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3412,(R Z6954 u40 40),Z3412,Z3412⟩⟩,⟨⟨Z436,(R Z4987 u117 117),(R Z7773 u47 47),Z436⟩,⟨Z1353,Z5587,Z1353,Z1353⟩,⟨(R (R (R Z2475 u40 40) u47 47) u64 64),(R Z6524 u47 47),(R (R (R Z2475 u40 40) u47 47) u64 64),(R (R (R Z2475 u40 40) u47 47) u64 64)⟩,⟨Z3645,Z7173,Z3645,Z3645⟩⟩,⟨⟨(R Z700 u110 110),(R Z5239 u109 109),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1641,(R (R Z5721 u107 107) u117 117),Z1641,Z1641⟩,⟨(R (R Z2740 u54 54) u61 61),Z6735,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3874,(R Z7338 u40 40),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4398 u93 93),(R (R Z7564 u47 47) u52 52),(R u1 Z39 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5386 u90 90) u107 107) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1865 u108 108),Z6044,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64),(R Z6861 u52 52),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4695 u117 117),(R Z7703 u52 52),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),Z5492,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2079 u120 120),Z6320,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3471,(R Z6987 u40 40),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5021 u107 107) u109 109),(R (R Z7809 u40 40) u47 47),(R u76 Z522 76)⟩,⟨Z1389,(R Z5618 u107 107),Z1389,Z1389⟩,⟨(R u121 Z2535 121),(R Z6588 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3732,(R Z7217 u28 28),Z3732,Z3732⟩⟩,⟨⟨(R u71 Z742 71),Z5266,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1675 1),(R Z5748 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u63 Z2836 63),(R Z6759 u40 40),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z4074,Z7404,Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4453 u117 117),(R (R Z7592 u28 28) u40 40),(R u65 Z71 65)⟩,⟨(R u20 Z982 20),(R (R Z5413 u90 90) u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1898,Z6112,Z1898,Z1898⟩,⟨(R u126 Z3306 126),Z6886,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z334,(R Z4941 u90 90),(R (R Z7730 u47 47) u52 52),Z334⟩,⟨(R u71 Z1175 71),(R Z5521 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2191,(R Z6384 u40 40),Z2191,Z2191⟩,⟨Z3528,(R (R Z7031 u47 47) u108 108),Z3528,Z3528⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z5047 u117 117),(R Z7842 u52 52),(R (R u76 Z595 76) u108 108)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5643 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2610 u122 122),(R Z6656 u40 40),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3780,(R (R Z7252 u28 28) u40 40),Z3780,Z3780⟩⟩,⟨⟨(R u76 Z785 76),Z5301,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1736 u42 42),(R Z5818 u109 109),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u57 Z2939 57),(R Z6790 u47 47),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4199 u93 93),(R Z7459 u52 52),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4527,(R (R Z7623 u40 40) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,Z5437,Z1077,Z1077⟩,⟨Z1962,Z6188,Z1962,Z1962⟩,⟨Z3353,Z6905,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z370 71),(R Z4962 u117 117),(R Z7753 u28 28),(R u71 Z370 71)⟩,⟨Z1235,(R (R (R Z5555 u93 93) u107 107) u117 117),Z1235,Z1235⟩,⟨(R (R Z2319 u47 47) u61 61),(R Z6456 u28 28),(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨Z3596,(R Z7102 u40 40),Z3596,Z3596⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z5213 u107 107),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R Z1600 u93 93),(R Z5680 u109 109),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2662,(R Z6708 u47 47),Z2662,Z2662⟩,⟨Z3829,(R (R Z7290 u47 47) u52 52),Z3829,Z3829⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5328 u90 90) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1767,Z5878,Z1767,Z1767⟩,⟨(R u121 Z2963 121),(R Z6816 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4270 u90 90),Z7513,(R Z4270 u90 90),(R Z4270 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4306 u90 90),(R Z7518 u108 108),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R (R Z5338 u90 90) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1790,Z5930,Z1790,Z1790⟩,⟨Z3018,(R Z6829 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4590 u107 107) u109 109),(R (R Z7630 u47 47) u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5445 u107 107),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1974 u110 110),Z6208,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3375,Z6923,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z398 1),(R Z4972 u93 93),(R (R (R Z7761 u28 28) u40 40) u52 52),(R u1 Z398 1)⟩,⟨(R u57 Z1253 57),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u62 Z2358 62),(R Z6476 u40 40),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3615,(R (R Z7132 u28 28) u40 40),Z3615,Z3615⟩⟩,⟨⟨Z654,(R Z5218 u117 117),Z654,Z654⟩,⟨(R (R Z1605 u93 93) u127 127),Z5687,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2695,Z6717,Z2695,Z2695⟩,⟨Z3854,Z7307,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4354 u117 117),(R Z7548 u108 108),(R u65 Z28 65)⟩,⟨(R u20 Z879 20),(R (R Z5359 u90 90) u117 117),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R (R Z1844 u40 40) u52 52),Z6004,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z6846 u28 28) u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z295,(R (R Z4636 u109 109) u117 117),(R Z7690 u28 28),Z295⟩,⟨Z1121,(R Z5476 u107 107),Z1121,Z1121⟩,⟨(R u71 Z2023 71),(R Z6276 u40 40),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3425,Z6965,Z3425,Z3425⟩⟩,⟨⟨(R u106 Z473 106),Z4996,Z7786,(R u106 Z473 106)⟩,⟨(R Z1364 u28 28),Z5593,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2488,(R Z6544 u28 28),Z2488,Z2488⟩,⟨Z3665,(R Z7192 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z705,Z5245,Z705,Z705⟩,⟨Z1652,(R (R Z5728 u109 109) u117 117),Z1652,Z1652⟩,⟨(R u126 Z2816 126),(R Z6745 u47 47),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3879,(R Z7367 u47 47),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4414 u93 93),(R Z7578 u28 28),(R u1 Z44 1)⟩,⟨Z954,(R (R (R Z5393 u90 90) u109 109) u117 117),Z954,Z954⟩,⟨Z1871,(R Z6064 u28 28),Z1871,Z1871⟩,⟨(R u126 Z3203 126),(R Z6870 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4921 u90 90),(R Z7715 u47 47),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),Z5501,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),(R Z6340 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3503,(R Z6992 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z574 76),(R Z5030 u109 109),(R Z7818 u40 40),(R u76 Z574 76)⟩,⟨(R u76 Z1426 76),(R Z5625 u109 109),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2560,Z6604,Z2560,Z2560⟩,⟨Z3739,(R Z7238 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u71 Z751 71),(R Z5283 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),(R Z5796 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6766,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨(R Z4092 u109 109),(R Z7418 u40 40),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4472,(R Z7600 u40 40),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,(R (R Z5423 u93 93) u109 109),Z1032,Z1032⟩,⟨(R (R Z1923 u109 109) u117 117),Z6136,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z3320,(R Z6891 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4948 u90 90) u117 117),(R (R Z7737 u28 28) u108 108),(R u7 Z340 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5527 u93 93),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2248,Z6408,Z2248,Z2248⟩,⟨Z3564,(R Z7058 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z603,(R Z5196 u90 90),(R (R Z7851 u52 52) u108 108),Z603⟩,⟨Z1553,Z5656,Z1553,Z1553⟩,⟨(R Z2634 u52 52),(R (R Z6676 u40 40) u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3789,(R Z7262 u47 47),Z3789,Z3789⟩⟩,⟨⟨(R u76 Z796 76),(R Z5314 u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u106 Z1746 106),(R Z5826 u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u57 Z2947 57),Z6799,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4219 u107 107),(R Z7491 u28 28),(R Z4219 u107 107),(R Z4219 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4318,(R Z7522 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R (R Z5344 u90 90) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1803,Z5956,Z1803,Z1803⟩,⟨(R u57 Z3022 57),(R Z6834 u40 40),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z265,(R Z4602 u107 107),(R Z7639 u108 108),Z265⟩,⟨Z1105,Z5449,Z1105,Z1105⟩,⟨(R u7 Z1990 7),(R Z6228 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3382,(R Z6936 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z418 65),Z4979,(R (R Z7765 u28 28) u108 108),(R u65 Z418 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5568 u93 93) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z6496 u28 28),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3619,(R Z7156 u52 52),Z3619,Z3619⟩⟩,⟨⟨Z665,(R (R Z5227 u93 93) u109 109),Z665,Z665⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5694 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6724,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3861,(R Z7315 u40 40),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4374 u93 93),(R Z7554 u47 47),(R u65 Z32 65)⟩,⟨Z884,(R Z5367 u90 90),Z884,Z884⟩,⟨Z1850,(R Z6017 u47 47),Z1850,Z1850⟩,⟨Z3106,(R Z6851 u40 40),Z3106,Z3106⟩⟩,⟨⟨(R u7 Z302 7),(R Z4644 u109 109),(R (R Z7694 u28 28) u47 47),(R u7 Z302 7)⟩,⟨Z1126,(R Z5482 u109 109),Z1126,Z1126⟩,⟨Z2061,Z6292,Z2061,Z2061⟩,⟨Z3441,Z6976,Z3441,Z3441⟩⟩,⟨⟨(R u106 Z484 106),(R Z5003 u107 107),(R (R Z7792 u52 52) u108 108),(R u106 Z484 106)⟩,⟨Z1375,(R Z5600 u109 109),Z1375,Z1375⟩,⟨(R (R Z2502 u108 108) u110 110),(R (R Z6560 u28 28) u47 47),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3675,Z7203,Z3675,Z3675⟩⟩,⟨⟨(R u7 Z716 7),Z5251,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1656,(R Z5734 u117 117),Z1656,Z1656⟩,⟨(R u56 Z2826 56),Z6751,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3883,(R Z7381 u52 52),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4434 u107 107),(R Z7584 u108 108),(R u65 Z64 65)⟩,⟨(R Z966 u84 84),(R (R Z5399 u90 90) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1879,Z6080,Z1879,Z1879⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z6878 u47 47) u108 108),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4929 u109 109),(R (R Z7723 u40 40) u108 108),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),(R (R Z5512 u93 93) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6356,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3517,Z7003,Z3517,Z3517⟩⟩,⟨⟨(R u76 Z580 76),Z5036,(R (R Z7825 u40 40) u52 52),(R u76 Z580 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5630 u109 109),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6632,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3759,Z7242,Z3759,Z3759⟩⟩,⟨⟨Z773,(R (R Z5288 u109 109) u117 117),Z773,Z773⟩,⟨(R u65 Z1704 65),(R Z5802 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),(R Z6774 u40 40),(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64)⟩,⟨Z4104,(R Z7441 u47 47),Z4104,Z4104⟩⟩⟩,⟨⟨⟨Z141,Z4494,Z7604,Z141⟩,⟨Z1049,(R (R Z5427 u93 93) u117 117),Z1049,Z1049⟩,⟨Z1942,(R Z6152 u40 40),Z1942,Z1942⟩,⟨Z3325,(R Z6896 u40 40),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z363 71),Z4954,(R (R Z7743 u28 28) u40 40),(R u71 Z363 71)⟩,⟨Z1210,(R Z5535 u93 93),Z1210,Z1210⟩,⟨(R (R Z2264 u12 12) u42 42),Z6428,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3572,Z7073,Z3572,Z3572⟩⟩,⟨⟨Z615,(R Z5201 u90 90),Z615,Z615⟩,⟨(R u63 Z1557 63),Z5661,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2645,(R (R Z6684 u40 40) u52 52),Z2645,Z2645⟩,⟨Z3806,(R Z7273 u40 40),Z3806,Z3806⟩⟩,⟨⟨(R u76 Z802 76),(R (R Z5319 u90 90) u109 109),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u106 Z1753 106),(R Z5839 u117 117),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u121 Z2956 121),(R Z6804 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4240 u117 117),(R Z7499 u52 52),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4326,(R (R Z7528 u28 28) u47 47),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R (R Z5348 u90 90) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1816 u107 107),Z5972,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z3032 57),Z6838,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z270,(R Z4614 u107 107),(R (R Z7647 u28 28) u40 40),Z270⟩,⟨Z1110,Z5457,Z1110,Z1110⟩,⟨(R u71 Z2010 71),Z6244,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3388,(R Z6949 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z427 65),Z4984,Z7769,(R u65 Z427 65)⟩,⟨(R Z1312 u28 28),(R (R Z5577 u93 93) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6512,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3635,(R (R Z7165 u40 40) u52 52),Z3635,Z3635⟩⟩,⟨⟨Z683,(R Z5233 u93 93),Z683,Z683⟩,⟨Z1637,(R (R Z5717 u107 107) u109 109),Z1637,Z1637⟩,⟨Z2732,Z6731,Z2732,Z2732⟩,⟨Z3866,(R Z7333 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4391 u93 93) u109 109),(R Z7560 u40 40),(R u1 Z36 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5383 u90 90) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1857,Z6032,Z1857,Z1857⟩,⟨(R (R Z3120 u108 108) u122 122),Z6855,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z308 7),Z4666,Z7699,(R u7 Z308 7)⟩,⟨(R u7 Z1132 7),Z5488,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2074,Z6308,Z2074,Z2074⟩,⟨Z3456,(R Z6982 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R Z517 u12 12),Z5007,(R Z7801 u52 52),(R Z517 u12 12)⟩,⟨Z1384,(R Z5604 u117 117),Z1384,Z1384⟩,⟨(R u57 Z2509 57),Z6576,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3727,(R Z7210 u40 40),Z3727,Z3727⟩⟩,⟨⟨(R u71 Z736 71),(R Z5260 u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1663 1),Z5741,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 Z2831 56),Z6755,(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3898,(R (R Z7392 u47 47) u108 108),Z3898,Z3898⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4440 u109 109),(R Z7589 u28 28),(R u65 Z68 65)⟩,⟨(R u20 Z971 20),(R Z5406 u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1894,Z6100,Z1894,Z1894⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z6883 u52 52),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4937 u90 90),(R (R Z7727 u47 47) u108 108),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),(R Z5516 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z6368,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3524,Z7026,Z3524,Z3524⟩⟩,⟨⟨(R u76 Z589 76),Z5042,(R Z7831 u47 47),(R u76 Z589 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5638,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2602,(R Z6644 u47 47),Z2602,Z2602⟩,⟨Z3775,(R Z7246 u52 52),Z3775,Z3775⟩⟩,⟨⟨(R Z780 u12 12),Z5296,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1733 u42 42),(R Z5809 u107 107),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u57 Z2935 57),Z6780,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R Z4192 u90 90),(R (R Z7450 u28 28) u47 47),(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4518 u107 107),(R Z7614 u108 108),(R u76 Z185 76)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5434 u107 107),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1951,Z6176,Z1951,Z1951⟩,⟨Z3341,Z6900,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z367 71),Z4959,(R (R Z7750 u28 28) u108 108),(R u71 Z367 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5551 u93 93) u107 107) u109 109),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2313,Z6445,Z2313,Z2313⟩,⟨Z3593,(R Z7090 u40 40),Z3593,Z3593⟩⟩,⟨⟨Z625,(R Z5208 u93 93),Z625,Z625⟩,⟨Z1574,(R Z5675 u107 107),Z1574,Z1574⟩,⟨Z2658,(R (R Z6696 u52 52) u108 108),Z2658,Z2658⟩,⟨Z3826,(R (R Z7283 u40 40) u108 108),Z3826,Z3826⟩⟩,⟨⟨Z811,(R (R Z5323 u90 90) u117 117),Z811,Z811⟩,⟨(R u106 Z1758 106),Z5855,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u121 Z2960 121),(R Z6813 u40 40),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4259 u90 90) u93 93),(R Z7508 u108 108),(R (R Z4259 u90 90) u93 93),(R (R Z4259 u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4340 u109 109),(R Z7536 u47 47),(R u65 Z23 65)⟩,⟨(R u20 Z875 20),(R (R Z5355 u90 90) u109 109),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1822,Z5988,Z1822,Z1822⟩,⟨(R u121 Z3048 121),(R Z6842 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z291,(R Z4630 u109 109),Z7661,Z291⟩,⟨Z1115,Z5462,Z1115,Z1115⟩,⟨(R u71 Z2018 71),Z6260,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3413,(R Z6955 u108 108),Z3413,Z3413⟩⟩,⟨⟨Z440,Z4991,(R Z7777 u40 40),Z440⟩,⟨Z1355,(R Z5589 u107 107),Z1355,Z1355⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6528 u52 52),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3647,Z7176,Z3647,Z3647⟩⟩,⟨⟨(R Z701 u110 110),Z5240,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1643,(R Z5723 u107 107),Z1643,Z1643⟩,⟨(R (R Z2741 u54 54) u61 61),Z6737,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3875,(R Z7356 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4405 u93 93) u117 117),(R Z7565 u47 47),(R u1 Z40 1)⟩,⟨Z917,(R (R Z5388 u90 90) u107 107),Z917,Z917⟩,⟨(R Z1866 u108 108),Z6048,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u126 Z3195 126),(R Z6864 u40 40),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4702,Z7705,(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),Z5494,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2080 u120 120),Z6324,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3472,(R Z6988 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z525 76),(R Z5024 u107 107),(R (R Z7810 u40 40) u52 52),(R u76 Z525 76)⟩,⟨Z1390,(R Z5619 u107 107),Z1390,Z1390⟩,⟨(R u121 Z2541 121),(R Z6589 u47 47),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3733,(R Z7222 u40 40),Z3733,Z3733⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5277 u107 107) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1689 65),(R (R Z5790 u107 107) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2837,(R Z6760 u108 108),Z2837,Z2837⟩,⟨Z4076,(R Z7406 u40 40),Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4454 u117 117),(R (R Z7593 u28 28) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5418 u93 93),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R Z1919 u109 109),Z6116,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6887,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4943 u90 90) u107 107),(R Z7732 u52 52),(R u7 Z335 7)⟩,⟨Z1177,(R (R Z5523 u93 93) u107 107),Z1177,Z1177⟩,⟨Z2198,(R Z6392 u47 47),Z2198,Z2198⟩,⟨Z3530,(R Z7035 u47 47),Z3530,Z3530⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z5049,(R (R (R Z7843 u40 40) u47 47) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u126 Z1541 126),Z5645,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2611 u122 122),(R Z6661 u47 47),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3783,(R (R Z7254 u28 28) u47 47),Z3783,Z3783⟩⟩,⟨⟨Z787,(R Z5303 u117 117),Z787,Z787⟩,⟨Z1739,(R (R Z5819 u109 109) u117 117),Z1739,Z1739⟩,⟨(R u57 Z2940 57),Z6794,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4203,(R Z7471 u47 47),Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4530,(R (R Z7624 u40 40) u47 47),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,Z5438,Z1079,Z1079⟩,⟨Z1963,Z6192,Z1963,Z1963⟩,⟨Z3355,Z6906,Z3355,Z3355⟩⟩,⟨⟨Z386,(R Z4966 u93 93),(R (R Z7754 u28 28) u40 40),Z386⟩,⟨(R u57 Z1239 57),(R (R Z5557 u93 93) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2320 u61 61),Z6460,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3609,Z7112,Z3609,Z3609⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5214 u109 109),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5681 u109 109),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2663,(R Z6709 u52 52),Z2663,Z2663⟩,⟨Z3830,(R Z7292 u52 52),Z3830,Z3830⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5332 u90 90) u93 93) u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1770,Z5890,Z1770,Z1770⟩,⟨(R (R u121 Z2964 121) u122 122),Z6818,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,⟨(R (R Z4278 u90 90) u107 107),Z7514,(R (R Z4278 u90 90) u107 107),(R (R Z4278 u90 90) u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4307 u90 90),(R Z7519 u47 47),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R Z5340 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1791,(R Z5934 u40 40),Z1791,Z1791⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6830,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4594 u107 107),(R Z7633 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5446 u109 109),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1975 u110 110),Z6212,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3376,Z6926,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z401 1),(R Z4973 u93 93),(R (R Z7762 u28 28) u40 40),(R u1 Z401 1)⟩,⟨(R u57 Z1254 57),(R (R Z5564 u93 93) u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u62 Z2362 62),(R Z6484 u47 47),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3616,(R Z7147 u40 40),Z3616,Z3616⟩⟩,⟨⟨Z657,Z5220,Z657,Z657⟩,⟨Z1606,Z5688,Z1606,Z1606⟩,⟨Z2700,Z6718,Z2700,Z2700⟩,⟨Z3858,Z7309,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4362,(R Z7549 u47 47),(R u65 Z29 65)⟩,⟨(R u20 Z880 20),(R Z5361 u90 90),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1845,Z6008,Z1845,Z1845⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6847 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z296,(R Z4641 u109 109),(R Z7691 u28 28),Z296⟩,⟨Z1123,(R (R Z5477 u107 107) u117 117),Z1123,Z1123⟩,⟨Z2024,(R Z6280 u108 108),Z2024,Z2024⟩,⟨Z3427,(R Z6968 u47 47),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z477 76),Z4997,(R (R Z7787 u40 40) u108 108),(R u76 Z477 76)⟩,⟨Z1369,(R Z5594 u117 117),Z1369,Z1369⟩,⟨Z2489,(R Z6548 u28 28),Z2489,Z2489⟩,⟨Z3670,Z7193,Z3670,Z3670⟩⟩,⟨⟨(R u7 Z707 7),Z5247,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1653,(R Z5730 u109 109),Z1653,Z1653⟩,⟨(R u126 Z2818 126),Z6747,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3880,Z7369,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4415 u93 93),Z7580,(R u1 Z45 1)⟩,⟨Z956,(R (R Z5395 u90 90) u109 109),Z956,Z956⟩,⟨Z1873,Z6068,Z1873,Z1873⟩,⟨(R u126 Z3208 126),(R (R Z6874 u40 40) u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4922,(R Z7716 u52 52),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),(R Z5504 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2097 57),(R Z6344 u52 52),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3505,(R Z6995 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z575 76),(R Z5031 u109 109),(R Z7820 u47 47),(R u76 Z575 76)⟩,⟨Z1427,(R Z5626 u109 109),Z1427,Z1427⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6616 u108 108),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3741,Z7239,Z3741,Z3741⟩⟩,⟨⟨Z754,(R Z5285 u109 109),Z754,Z754⟩,⟨(R u65 Z1700 65),(R Z5797 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6768,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z4098,Z7428,Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4478 u107 107),(R Z7601 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1044,(R Z5424 u93 93),Z1044,Z1044⟩,⟨Z1924,Z6140,Z1924,Z1924⟩,⟨Z3321,Z6892,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z342 7),(R Z4950 u90 90),(R (R Z7738 u28 28) u47 47),(R u7 Z342 7)⟩,⟨(R u56 Z1197 56),(R (R Z5528 u93 93) u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2250,(R Z6412 u28 28),Z2250,Z2250⟩,⟨Z3566,Z7059,Z3566,Z3566⟩⟩,⟨⟨Z605,(R Z5197 u90 90),(R (R Z7852 u47 47) u52 52),Z605⟩,⟨Z1554,Z5657,Z1554,Z1554⟩,⟨(R Z2635 u52 52),(R (R Z6677 u40 40) u47 47),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3801,(R Z7263 u52 52),Z3801,Z3801⟩⟩,⟨⟨(R u76 Z797 76),(R Z5315 u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u106 Z1749 106),(R (R Z5828 u109 109) u117 117),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6801 u40 40),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨(R Z4223 u109 109),Z7494,(R Z4223 u109 109),(R Z4223 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4319,(R Z7524 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R Z5345 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1813 u107 107),Z5960,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6835 u108 108),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z267,(R Z4603 u107 107),(R Z7641 u52 52),Z267⟩,⟨Z1106,(R Z5450 u117 117),Z1106,Z1106⟩,⟨(R u7 Z1993 7),Z6232,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3384,Z6937,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z421 65),Z4980,(R (R (R Z7766 u28 28) u47 47) u52 52),(R u65 Z421 65)⟩,⟨Z1296,(R Z5570 u93 93),Z1296,Z1296⟩,⟨(R (R Z2449 u107 107) u109 109),Z6500,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3620,(R Z7158 u40 40),Z3620,Z3620⟩⟩,⟨⟨(R Z677 u30 30),(R Z5228 u93 93),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5696,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6725,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3862,Z7320,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4376 u93 93),(R (R Z7557 u40 40) u108 108),(R u65 Z33 65)⟩,⟨Z897,(R (R Z5369 u90 90) u117 117),Z897,Z897⟩,⟨Z1851,(R Z6020 u47 47),Z1851,Z1851⟩,⟨Z3115,(R Z6852 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z304 7),Z4654,(R (R Z7695 u28 28) u52 52),(R u7 Z304 7)⟩,⟨Z1127,(R Z5483 u109 109),Z1127,Z1127⟩,⟨Z2067,Z6296,Z2067,Z2067⟩,⟨Z3443,(R Z6978 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z493,(R Z5004 u109 109),(R (R Z7794 u47 47) u52 52),Z493⟩,⟨Z1376,Z5601,Z1376,Z1376⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R Z6564 u28 28) u52 52),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3677,Z7204,Z3677,Z3677⟩⟩,⟨⟨(R u7 Z719 7),Z5252,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1657,Z5736,Z1657,Z1657⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6752,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3884,(R Z7383 u40 40),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4435 u107 107),(R Z7586 u52 52),(R u65 Z65 65)⟩,⟨(R Z967 u84 84),(R Z5401 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1885,(R Z6084 u40 40),Z1885,Z1885⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z6879 u52 52) u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4930,(R (R Z7724 u40 40) u47 47),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),(R (R Z5513 u93 93) u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u106 Z2171 106),Z6357,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3519,(R Z7017 u40 40),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z583 76),Z5037,(R (R Z7827 u47 47) u108 108),(R u76 Z583 76)⟩,⟨Z1458,Z5632,Z1458,Z1458⟩,⟨Z2589,(R Z6636 u40 40),Z2589,Z2589⟩,⟨Z3760,(R Z7243 u40 40),Z3760,Z3760⟩⟩,⟨⟨Z774,(R Z5290 u109 109),Z774,Z774⟩,⟨Z1706,(R (R Z5803 u107 107) u117 117),Z1706,Z1706⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z6775 u108 108),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,⟨(R Z4107 u117 117),(R Z7444 u28 28),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4498 u117 117),Z7605,(R u20 Z160 20)⟩,⟨Z1050,(R Z5429 u93 93),Z1050,Z1050⟩,⟨(R (R Z1945 u40 40) u54 54),(R Z6160 u47 47),(R (R Z1945 u40 40) u54 54),(R (R Z1945 u40 40) u54 54)⟩,⟨Z3326,(R Z6897 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z364 71),Z4955,(R (R Z7744 u28 28) u108 108),(R u71 Z364 71)⟩,⟨Z1222,(R Z5536 u93 93),Z1222,Z1222⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z6432 u40 40),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3575,(R Z7077 u40 40),Z3575,Z3575⟩⟩,⟨⟨Z620,(R Z5202 u90 90),Z620,Z620⟩,⟨(R u63 Z1560 63),(R (R Z5672 u107 107) u109 109),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2646,(R Z6685 u40 40),Z2646,Z2646⟩,⟨Z3808,(R Z7275 u47 47),Z3808,Z3808⟩⟩,⟨⟨(R u76 Z803 76),(R Z5320 u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u106 Z1755 106),Z5841,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u121 Z2957 121),Z6807,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4248,(R Z7502 u28 28),Z4248,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4334 u107 107),(R (R Z7529 u28 28) u52 52),(R u65 Z20 65)⟩,⟨Z859,(R Z5350 u90 90),Z859,Z859⟩,⟨(R Z1817 u107 107),Z5976,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z3033 57),(R Z6839 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z287,(R Z4615 u107 107),(R (R Z7649 u28 28) u47 47),Z287⟩,⟨Z1112,Z5458,Z1112,Z1112⟩,⟨(R u71 Z2012 71),Z6248,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3390,Z6952,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z428 65),Z4985,(R Z7771 u40 40),(R u65 Z428 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5579 u93 93),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z6516 u40 40),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3642,(R Z7166 u40 40),Z3642,Z3642⟩⟩,⟨⟨Z689,Z5235,Z689,Z689⟩,⟨Z1638,(R Z5718 u107 107),Z1638,Z1638⟩,⟨Z2735,Z6733,Z2735,Z2735⟩,⟨Z3868,Z7334,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4392 u93 93) u109 109),(R (R Z7561 u47 47) u108 108),(R u1 Z37 1)⟩,⟨(R Z913 u84 84),(R (R Z5384 u90 90) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1860,Z6036,Z1860,Z1860⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z6858 u40 40),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z309 7),Z4674,(R Z7701 u108 108),(R u7 Z309 7)⟩,⟨(R u7 Z1135 7),Z5489,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2077 u120 120),(R Z6312 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3469,Z6985,Z3469,Z3469⟩⟩,⟨⟨(R Z518 u12 12),(R Z5008 u117 117),(R Z7805 u47 47),(R Z518 u12 12)⟩,⟨Z1386,Z5606,Z1386,Z1386⟩,⟨(R u57 Z2512 57),Z6580,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3729,(R Z7212 u47 47),Z3729,Z3729⟩⟩,⟨⟨(R u71 Z739 71),Z5261,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1666 1),(R Z5743 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 (R u56 Z2833 56) 63),Z6757,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,⟨(R Z4058 u90 90),Z7398,(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4446,(R Z7590 u28 28),(R u65 Z69 65)⟩,⟨(R u20 Z973 20),(R (R Z5408 u90 90) u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1895,Z6104,Z1895,Z1895⟩,⟨(R u126 Z3302 126),Z6884,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4938 u90 90) u93 93),(R (R Z7728 u52 52) u108 108),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),(R (R Z5517 u93 93) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6376,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3525,(R (R Z7027 u40 40) u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u76 Z593 76),(R Z5043 u117 117),(R Z7832 u52 52),(R u76 Z593 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5639 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2607 u122 122),(R Z6648 u52 52),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3776,Z7247,Z3776,Z3776⟩⟩,⟨⟨Z782,Z5298,Z782,Z782⟩,⟨(R Z1734 u42 42),(R (R Z5812 u107 107) u117 117),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u57 Z2936 57),Z6782,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z4194,(R Z7456 u40 40),Z4194,Z4194⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4523 u109 109),(R Z7615 u47 47),(R Z190 u84 84)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5435 u109 109),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1954,Z6180,Z1954,Z1954⟩,⟨Z3351,Z6903,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z368 71),Z4960,(R (R Z7751 u28 28) u47 47),(R u71 Z368 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5552 u93 93) u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2316 u47 47) u61 61),Z6448,(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨Z3594,Z7096,Z3594,Z3594⟩⟩,⟨⟨(R Z646 u93 93),Z5209,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1584,(R (R Z5676 u107 107) u117 117),Z1584,Z1584⟩,⟨Z2660,(R (R Z6704 u47 47) u52 52),Z2660,Z2660⟩,⟨Z3827,(R (R Z7284 u40 40) u47 47),Z3827,Z3827⟩⟩,⟨⟨(R u1 Z814 1),(R Z5325 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1761,(R Z5858 u117 117),Z1761,Z1761⟩,⟨(R u121 Z2961 121),(R Z6814 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4263 u90 90),(R Z7510 u52 52),(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4342,(R Z7543 u47 47),(R u65 Z25 65)⟩,⟨(R u20 Z876 20),(R Z5356 u90 90),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1827,(R Z5992 u28 28),Z1827,Z1827⟩,⟨(R u121 Z3059 121),(R (R Z6843 u28 28) u40 40),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z292,(R Z4631 u109 109),(R Z7687 u52 52),Z292⟩,⟨Z1116,(R (R Z5473 u107 107) u109 109),Z1116,Z1116⟩,⟨(R u71 Z2019 71),Z6264,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3415,(R Z6957 u52 52),Z3415,Z3415⟩⟩,⟨⟨(R Z461 u12 12),(R Z4993 u107 107),(R Z7778 u108 108),(R Z461 u12 12)⟩,⟨Z1358,(R Z5590 u109 109),Z1358,Z1358⟩,⟨(R (R (R Z2478 u40 40) u47 47) u64 64),Z6529,(R (R (R Z2478 u40 40) u47 47) u64 64),(R (R (R Z2478 u40 40) u47 47) u64 64)⟩,⟨Z3651,Z7179,Z3651,Z3651⟩⟩,⟨⟨(R Z702 u110 110),Z5241,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1644,(R Z5725 u109 109),Z1644,Z1644⟩,⟨(R (R Z2743 u54 54) u61 61),Z6741,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3876,(R (R Z7357 u28 28) u40 40),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4406 u93 93) u117 117),(R Z7566 u52 52),(R u1 Z41 1)⟩,⟨(R u20 Z919 20),(R (R Z5390 u90 90) u109 109),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1868 u108 108),Z6052,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u126 Z3197 126),(R Z6866 u47 47),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4714 u117 117),(R Z7708 u108 108),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),(R Z5495 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2081 u120 120),Z6328,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3498,(R Z6989 u47 47),Z3498,Z3498⟩⟩,⟨⟨Z531,(R (R Z5025 u107 107) u117 117),(R (R Z7812 u47 47) u108 108),Z531⟩,⟨Z1391,(R Z5620 u107 107),Z1391,Z1391⟩,⟨(R u121 Z2542 121),(R Z6592 u47 47),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3735,(R Z7223 u108 108),Z3735,Z3735⟩⟩,⟨⟨(R u71 Z746 71),(R Z5279 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),(R (R Z5791 u107 107) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2839 63),(R Z6761 u47 47),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨(R Z4086 u107 107),(R Z7408 u47 47),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4455 u117 117),(R (R Z7594 u28 28) u47 47),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z5419 u93 93),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R Z1920 u117 117),Z6120,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3317,Z6888,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4944 u90 90) u109 109),(R Z7734 u28 28),(R u7 Z336 7)⟩,⟨Z1182,(R (R Z5524 u93 93) u109 109),Z1182,Z1182⟩,⟨Z2204,Z6397,Z2204,Z2204⟩,⟨Z3531,(R Z7036 u52 52),Z3531,Z3531⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z5052 u117 117),(R (R (R Z7844 u40 40) u52 52) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R u126 Z1542 126),(R Z5648 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2612 u122 122),(R Z6664 u47 47),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3784,(R Z7256 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R u76 Z790 76),Z5305,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u106 Z1740 106),(R Z5821 u109 109),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u57 Z2941 57),Z6795,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4206,(R Z7472 u52 52),Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4534,(R (R Z7625 u40 40) u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R Z5439 u117 117),Z1082,Z1082⟩,⟨Z1969,(R Z6196 u28 28),Z1969,Z1969⟩,⟨Z3359,(R Z6912 u40 40),Z3359,Z3359⟩⟩,⟨⟨Z387,(R Z4967 u93 93),(R (R Z7756 u28 28) u47 47),Z387⟩,⟨(R u57 Z1242 57),(R (R Z5559 u93 93) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2321 u47 47) u61 61),Z6464,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3610,(R Z7123 u40 40),Z3610,Z3610⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z5215,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5682 u109 109),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2664,(R Z6712 u52 52),Z2664,Z2664⟩,⟨Z3832,(R Z7297 u28 28),Z3832,Z3832⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5333 u90 90) u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1773,Z5898,Z1773,Z1773⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6819 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R Z4282 u90 90) u109 109),Z7515,(R (R Z4282 u90 90) u109 109),(R (R Z4282 u90 90) u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4308 u90 90),(R Z7520 u52 52),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R Z5341 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1792,(R Z5942 u47 47),Z1792,Z1792⟩,⟨(R u57 Z3020 57),Z6831,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4596 u107 107),Z7636,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,Z5447,Z1103,Z1103⟩,⟨(R Z1976 u110 110),(R Z6216 u40 40),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3378,(R Z6927 u40 40),Z3378,Z3378⟩⟩,⟨⟨Z410,(R (R Z4975 u93 93) u117 117),(R (R (R Z7763 u28 28) u47 47) u108 108),Z410⟩,⟨(R u121 Z1276 121),(R Z5566 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2364 62),(R Z6488 u52 52),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3617,(R Z7153 u40 40),Z3617,Z3617⟩⟩,⟨⟨Z659,(R Z5222 u93 93),Z659,Z659⟩,⟨Z1614,(R Z5689 u117 117),Z1614,Z1614⟩,⟨Z2706,Z6719,Z2706,Z2706⟩,⟨Z3859,Z7311,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4369 u93 93),(R Z7550 u52 52),(R u65 Z30 65)⟩,⟨Z881,(R (R Z5365 u90 90) u109 109),Z881,Z881⟩,⟨Z1847,(R Z6012 u40 40),Z1847,Z1847⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6848,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z297,(R Z4642 u109 109),(R (R Z7692 u28 28) u40 40),Z297⟩,⟨Z1124,(R Z5479 u107 107),Z1124,Z1124⟩,⟨Z2057,(R Z6284 u47 47),Z2057,Z2057⟩,⟨Z3428,(R Z6972 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z4998 u117 117),(R (R Z7788 u40 40) u47 47),(R u106 (R u76 Z479 76) 106)⟩,⟨Z1372,Z5596,Z1372,Z1372⟩,⟨Z2500,(R (R Z6552 u28 28) u40 40),Z2500,Z2500⟩,⟨Z3671,(R Z7199 u47 47),Z3671,Z3671⟩⟩,⟨⟨(R u7 Z710 7),(R Z5249 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1654,Z5732,Z1654,Z1654⟩,⟨(R (R Z2821 u117 117) u120 120),Z6748,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3881,(R Z7378 u40 40),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4422,Z7581,(R u65 Z62 65)⟩,⟨Z958,(R Z5397 u90 90),Z958,Z958⟩,⟨Z1874,Z6072,Z1874,Z1874⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R Z6875 u40 40) u47 47),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4925,Z7717,(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),(R Z5509 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2099 57),Z6348,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3509,(R (R Z6996 u28 28) u40 40),Z3509,Z3509⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5032 u109 109) u117 117),(R (R Z7823 u40 40) u108 108),(R u76 Z577 76)⟩,⟨(R u76 Z1430 76),(R Z5627 u109 109),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6620 u47 47),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3756,Z7240,Z3756,Z3756⟩⟩,⟨⟨Z758,(R Z5286 u109 109),Z758,Z758⟩,⟨(R u65 Z1701 65),(R (R Z5798 u107 107) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6770,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z4100,(R Z7434 u28 28),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4484 u109 109),(R Z7602 u47 47),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,(R Z5425 u93 93),Z1046,Z1046⟩,⟨Z1931,Z6144,Z1931,Z1931⟩,⟨Z3322,Z6893,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z361 71),(R Z4952 u93 93),(R Z7740 u28 28),(R u71 Z361 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5530 u93 93),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2259,Z6416,Z2259,Z2259⟩,⟨Z3568,(R Z7063 u40 40),Z3568,Z3568⟩⟩,⟨⟨Z606,(R (R Z5199 u90 90) u107 107),Z606,Z606⟩,⟨Z1555,Z5658,Z1555,Z1555⟩,⟨(R Z2638 u52 52),(R (R Z6680 u40 40) u47 47),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3803,Z7264,Z3803,Z3803⟩⟩,⟨⟨Z798,(R Z5316 u90 90),Z798,Z798⟩,⟨Z1750,(R Z5830 u109 109),Z1750,Z1750⟩,⟨(R u121 Z2954 121),(R Z6802 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4232,(R Z7496 u40 40),Z4232,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4322,(R (R Z7526 u28 28) u40 40),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R Z5346 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1814,Z5964,Z1814,Z1814⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6836 u47 47),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z268,(R Z4604 u107 107),(R Z7643 u28 28),Z268⟩,⟨Z1108,Z5452,Z1108,Z1108⟩,⟨(R u7 Z1996 7),Z6236,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3385,(R Z6941 u40 40),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z422 65),(R Z4982 u107 107),(R (R Z7767 u28 28) u47 47),(R u65 Z422 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5573 u93 93) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6504,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3632,(R (R Z7163 u40 40) u108 108),Z3632,Z3632⟩⟩,⟨⟨(R Z678 u30 30),(R Z5229 u93 93),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1633,(R Z5698 u117 117),Z1633,Z1633⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6726 u40 40),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3863,(R Z7322 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4386 u93 93) u107 107),(R (R Z7558 u40 40) u47 47),(R u65 Z34 65)⟩,⟨Z909,(R Z5371 u90 90),Z909,Z909⟩,⟨Z1854,(R Z6024 u52 52),Z1854,Z1854⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6853 u47 47),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4658 u117 117),(R Z7696 u28 28),(R u7 Z305 7)⟩,⟨Z1128,(R (R Z5484 u109 109) u117 117),Z1128,Z1128⟩,⟨Z2069,Z6300,Z2069,Z2069⟩,⟨Z3445,(R Z6979 u47 47),Z3445,Z3445⟩⟩,⟨⟨(R Z514 u12 12),Z5005,(R Z7796 u52 52),(R Z514 u12 12)⟩,⟨Z1379,Z5602,Z1379,Z1379⟩,⟨(R Z2504 u110 110),(R Z6568 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3718,Z7206,Z3718,Z3718⟩⟩,⟨⟨(R u7 Z722 7),Z5253,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1658,Z5738,Z1658,Z1658⟩,⟨(R u56 Z2828 56),Z6753,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3885,(R (R Z7388 u40 40) u108 108),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4437 u109 109),Z7587,(R u65 Z66 65)⟩,⟨(R Z968 u84 84),(R Z5403 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1888,(R Z6089 u47 47),Z1888,Z1888⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z6880 u108 108),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4931,(R (R Z7725 u40 40) u52 52),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),(R Z5514 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z6360,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3521,(R Z7020 u52 52),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z584 76),(R Z5038 u117 117),(R (R Z7828 u52 52) u108 108),(R u76 Z584 76)⟩,⟨Z1459,(R Z5634 u117 117),Z1459,Z1459⟩,⟨Z2598,(R Z6640 u108 108),Z2598,Z2598⟩,⟨Z3762,(R Z7244 u108 108),Z3762,Z3762⟩⟩,⟨⟨Z778,Z5292,Z778,Z778⟩,⟨Z1712,(R Z5805 u107 107),Z1712,Z1712⟩,⟨(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R Z6776 u47 47),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64)⟩,⟨Z4114,(R Z7447 u28 28),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4500 u117 117),(R Z7608 u108 108),(R Z163 u12 12)⟩,⟨(R Z1072 u117 117),Z5431,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1948 u40 40) u54 54),Z6168,(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨Z3333,(R Z6898 u47 47),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z365 71),(R Z4957 u107 107),(R (R Z7745 u28 28) u47 47),(R u71 Z365 71)⟩,⟨(R Z1229 u84 84),(R (R Z5538 u93 93) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z6440 u47 47),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3589,Z7082,Z3589,Z3589⟩⟩,⟨⟨Z621,(R (R Z5204 u90 90) u117 117),Z621,Z621⟩,⟨(R u63 Z1566 63),(R Z5673 u107 107),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2648,(R Z6688 u40 40),Z2648,Z2648⟩,⟨Z3809,(R Z7276 u52 52),Z3809,Z3809⟩⟩,⟨⟨Z804,(R Z5321 u90 90),Z804,Z804⟩,⟨(R u106 Z1756 106),(R Z5848 u117 117),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u121 Z2958 121),(R Z6808 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4254 u90 90),Z7505,(R Z4254 u90 90),(R Z4254 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4335 u107 107),(R Z7530 u28 28),(R u65 Z21 65)⟩,⟨Z864,(R Z5352 u90 90),Z864,Z864⟩,⟨Z1818,Z5980,Z1818,Z1818⟩,⟨(R u57 Z3034 57),(R Z6840 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z289,(R Z4623 u109 109),Z7654,Z289⟩,⟨Z1113,Z5459,Z1113,Z1113⟩,⟨(R u71 Z2013 71),Z6252,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3405,Z6953,Z3405,Z3405⟩⟩,⟨⟨(R u65 Z431 65),Z4986,(R Z7772 u108 108),(R u65 Z431 65)⟩,⟨Z1341,(R (R Z5582 u93 93) u117 117),Z1341,Z1341⟩,⟨Z2454,(R Z6521 u47 47),Z2454,Z2454⟩,⟨Z3644,(R (R Z7167 u47 47) u108 108),Z3644,Z3644⟩⟩,⟨⟨Z692,(R Z5238 u107 107),Z692,Z692⟩,⟨Z1640,(R Z5720 u107 107),Z1640,Z1640⟩,⟨Z2738,Z6734,Z2738,Z2738⟩,⟨Z3873,Z7337,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4396 u93 93),(R (R Z7562 u52 52) u108 108),(R u1 Z38 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5385 u90 90) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1863,Z6040,Z1863,Z1863⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z6860 u47 47),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z316 7),Z4686,(R Z7702 u47 47),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),(R Z5490 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2078,Z6316,Z2078,Z2078⟩,⟨Z3470,Z6986,Z3470,Z3470⟩⟩,⟨⟨Z519,Z5010,(R (R Z7808 u40 40) u108 108),Z519⟩,⟨Z1388,(R (R Z5617 u107 107) u109 109),Z1388,Z1388⟩,⟨(R u57 Z2518 57),(R Z6584 u40 40),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3730,Z7216,Z3730,Z3730⟩⟩,⟨⟨(R u71 Z740 71),Z5262,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),Z5745,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 (R u56 Z2834 56) 63),Z6758,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,⟨Z4062,Z7400,Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4450,(R Z7591 u28 28),(R u65 Z70 65)⟩,⟨(R u20 Z976 20),(R Z5410 u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1897,Z6108,Z1897,Z1897⟩,⟨(R u126 Z3303 126),Z6885,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4939 u90 90),(R Z7729 u108 108),(R u71 Z333 71)⟩,⟨(R u71 Z1174 71),(R Z5519 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z6380,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3527,(R (R Z7028 u40 40) u47 47),Z3527,Z3527⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z5045,(R (R Z7834 u40 40) u47 47),(R (R u76 Z594 76) u108 108)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5641,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2608 u122 122),Z6652,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3778,(R Z7248 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R Z783 u12 12),(R Z5299 u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1735,(R Z5817 u109 109),Z1735,Z1735⟩,⟨(R u57 Z2937 57),(R Z6788 u40 40),(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨Z4195,(R Z7458 u47 47),Z4195,Z4195⟩⟩⟩,⟨⟨⟨Z194,(R Z4524 u109 109),(R Z7616 u52 52),Z194⟩,⟨Z1076,Z5436,Z1076,Z1076⟩,⟨Z1957,Z6184,Z1957,Z1957⟩,⟨Z3352,Z6904,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z369 71),Z4961,(R (R Z7752 u28 28) u52 52),(R u71 Z369 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5554 u93 93) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2318 u47 47) u61 61),Z6452,(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨Z3595,(R Z7097 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R Z647 u109 109),Z5210,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1585,(R Z5678 u107 107),Z1585,Z1585⟩,⟨Z2661,(R Z6705 u47 47),Z2661,Z2661⟩,⟨Z3828,(R (R Z7287 u47 47) u108 108),Z3828,Z3828⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5327 u90 90) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,(R Z5864 u117 117),Z1765,Z1765⟩,⟨(R u121 Z2962 121),(R Z6815 u47 47),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4266 u90 90),(R Z7512 u28 28),(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4346,Z7545,(R u65 Z26 65)⟩,⟨(R u20 Z877 20),(R Z5357 u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1833,Z5996,Z1833,Z1833⟩,⟨Z3071,(R (R Z6844 u28 28) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z293,(R Z4632 u109 109),(R Z7688 u28 28),Z293⟩,⟨Z1118,(R Z5474 u107 107),Z1118,Z1118⟩,⟨(R u71 Z2021 71),Z6268,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3422,Z6958,Z3422,Z3422⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z4994 u109 109),(R Z7779 u47 47),(R (R Z462 u12 12) u42 42)⟩,⟨Z1360,Z5591,Z1360,Z1360⟩,⟨(R (R (R Z2479 u40 40) u47 47) u64 64),Z6532,(R (R (R Z2479 u40 40) u47 47) u64 64),(R (R (R Z2479 u40 40) u47 47) u64 64)⟩,⟨Z3656,(R Z7183 u40 40),Z3656,Z3656⟩⟩,⟨⟨(R Z703 u110 110),Z5242,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1649,(R Z5726 u109 109),Z1649,Z1649⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6743 u40 40),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3877,(R (R Z7359 u28 28) u47 47),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4407 u93 93) u117 117),(R Z7568 u28 28),(R u1 Z42 1)⟩,⟨(R u20 Z926 20),(R (R Z5391 u90 90) u109 109),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1869 u108 108),Z6056,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u126 Z3199 126),(R Z6867 u52 52),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4715 u117 117),(R Z7713 u40 40),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),Z5497,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2082 u120 120),(R Z6332 u40 40),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3500,(R Z6990 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R Z545 u107 107),(R Z5027 u107 107),(R (R Z7813 u52 52) u108 108),(R Z545 u107 107)⟩,⟨Z1392,(R (R Z5621 u107 107) u117 117),Z1392,Z1392⟩,⟨(R u121 Z2547 121),(R Z6596 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3737,(R Z7224 u47 47),Z3737,Z3737⟩⟩,⟨⟨(R u71 Z748 71),(R Z5280 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1694 65),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2842 63),Z6763,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨(R Z4087 u107 107),Z7412,(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4462,(R (R Z7595 u28 28) u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z5420 u93 93),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6124,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z3318,Z6889,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z337 7),(R Z4945 u90 90),(R Z7735 u28 28),(R u7 Z337 7)⟩,⟨(R u20 Z1187 20),(R Z5525 u93 93),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2215 u47 47),Z6400,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3534,(R Z7048 u40 40),Z3534,Z3534⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z5193 u90 90),(R (R (R Z7846 u40 40) u47 47) u52 52),(R (R u76 Z598 76) u108 108)⟩,⟨(R u126 Z1546 126),(R Z5654 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2613,Z6672,Z2613,Z2613⟩,⟨Z3786,Z7258,Z3786,Z3786⟩⟩,⟨⟨(R u76 Z791 76),(R Z5308 u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u106 Z1743 106),(R Z5823 u109 109),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u57 Z2945 57),(R Z6796 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4208,(R (R Z7483 u47 47) u108 108),Z4208,Z4208⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4539 u117 117),(R (R Z7627 u47 47) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,Z5441,Z1088,Z1088⟩,⟨(R Z1971 u110 110),Z6200,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3372,Z6920,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z389 1),(R Z4968 u93 93),(R (R (R Z7759 u28 28) u40 40) u108 108),(R u1 Z389 1)⟩,⟨(R u57 Z1245 57),(R (R Z5560 u93 93) u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 Z2351 62),Z6468,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3613,(R Z7126 u52 52),Z3613,Z3613⟩⟩,⟨⟨Z652,Z5216,Z652,Z652⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5683 u109 109) u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2665,Z6713,Z2665,Z2665⟩,⟨Z3833,Z7298,Z3833,Z3833⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5335 u90 90) u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1787,Z5906,Z1787,Z1787⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6823,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4290 u90 90),Z7516,(R Z4290 u90 90),(R Z4290 u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37093 ok37093)
