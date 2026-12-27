import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s19603 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 138000521707546) (lf 90117) (lf 90117)) (node (lf 126456052375686) (lf 936859783905493024) (lf 126456052375686) (lf 126456052375686)) (lf 794711) (lf 126453166162006)) (node (node (lf 1155211) (lf 138004280098878) (lf 1155211) (lf 1155211)) (node (lf 9076653868811560468630) (lf 12349472856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1859763) (lf 100067101556790)) (node (node (lf 10537312389) (lf 7453376393276635529224) (lf 10537312389) (lf 10537312389)) (node (lf 15235326147) (lf 127557309087814) (lf 15235326147) (lf 15235326147)) (lf 3178773) (lf 15302311990)) (node (node (lf 270367) (lf 792723704437309462) (lf 270367) (lf 270367)) (lf 12175256455500754599946) (lf 3178841) (lf 15435874390))) (node (node (node (lf 1335435) (lf 1130514567882424352) (lf 1335435) (lf 1335435)) (node (lf 103915728511141) (lf 7453340379872779288612) (lf 103915728511141) (lf 103915728511141)) (lf 15504007363) (lf 94568469708828)) (node (node (lf 253969) (lf 630578720528236552) (lf 253969) (lf 253969)) (node (lf 12953559227) (lf 13960085592) (lf 12953559227) (lf 12953559227)) (lf 206716307161176) (lf 1409114)) (node (node (lf 12416376969) (lf 7453160222693544607756) (lf 12416376969) (lf 12416376969)) (lf 15369609413) (lf 3211553) (lf 1008908577555562554)) (node (node (lf 10625756950164884652048) (lf 1071957876451164182) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 5302214727) (lf 3424633) (lf 1130485978969063432))) (node (node (node (lf 4630814725) (lf 1130512369261789222) (lf 4630814725) (lf 4630814725)) (node (lf 105564995944592) (lf 882806693175001126) (lf 105564995944592) (lf 105564995944592)) (lf 9076870068535266394278) (lf 1008892084881113116)) (node (node (lf 1140957193) (lf 7453205256490795139080) (lf 1140957193) (lf 1140957193)) (node (lf 864796144299327646) (lf 108863999901766) (lf 864796144299327646) (lf 864796144299327646)) (lf 17249018081) (lf 126459138850868)) (node (node (lf 32437673615379) (lf 7453367388276404027404) (lf 32437673615379) (lf 32437673615379)) (lf 113812943986883) (lf 3391797) (lf 1116998268757950528)) (node (node (lf 11208532131) (lf 828753601236353050) (lf 11208532131) (lf 11208532131)) (lf 123709085556881) (lf 11543830614) (lf 1130485979237498892))) (node (node (node (lf 1237127) (lf 138002266718282) (lf 1237127) (lf 1237127)) (node (lf 169328347856932) (lf 909818390100131878) (lf 169328347856932) (lf 169328347856932)) (lf 7449927759) (lf 864793387331960872)) (node (node (lf 1812111379) (lf 882806691161735176) (lf 1812111379) (lf 1812111379)) (node (lf 106115288670369) (lf 936857586895470654) (lf 106115288670369) (lf 106115288670369)) (lf 3178761) (lf 8486367065097252634678)) (node (node (lf 15944730714125) (lf 909823891684802580) (lf 15944730714125) (lf 15944730714125)) (lf 128107132035271) (lf 3522881) (lf 1671254)) (node (node (lf 125355869642914) (lf 127553684307994) (lf 125355869642914) (lf 125355869642914)) (lf 5973401623) (lf 105562176700480) (lf 1130491477466808342)))) (node (node (node (node (lf 286739) (lf 1130514567479771162) (lf 286739) (lf 286739)) (node (lf 10994520702000933650442) (lf 7453232293481722200100) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 12913153246644708950046) (lf 737291)) (node (node (lf 1155085) (lf 138002669551686) (lf 1155085) (lf 1155085)) (node (lf 16711688377) (lf 891820490170613828) (lf 16711688377) (lf 16711688377)) (lf 991351) (lf 12215222326)) (node (node (lf 1237015) (lf 936859782294880264) (lf 1237015) (lf 1237015)) (node (lf 14161633475) (lf 130855843250264) (lf 14161633475) (lf 14161633475)) (lf 3162391) (lf 864793388808405050)) (node (node (lf 4228112407) (lf 7453232285785140805654) (lf 4228112407) (lf 4228112407)) (lf 112163810721930) (lf 3318163) (lf 1035951066443415642))) (node (node (node (lf 1597603) (lf 1130494776941264932) (lf 1597603) (lf 1597603)) (node (lf 846773498580123812) (lf 936859784173928484) (lf 846773498580123812) (lf 846773498580123812)) (lf 127558718603460) (lf 6863008536317934354460)) (node (node (lf 81605370723245044590002182) (lf 936830095480487944) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953559197) (lf 882809992917844030) (lf 12953559197) (lf 12953559197)) (lf 141303956185273) (lf 16644407416)) (node (node (lf 12416458889) (lf 936833394283855884) (lf 12416458889) (lf 12416458889)) (lf 8412634141899923931268) (lf 3162407) (lf 123157785346106)) (node (node (lf 12953329823) (lf 855766398478565398) (lf 12953329823) (lf 12953329823)) (lf 7449731143) (lf 3539321) (lf 1130494775062216712))) (node (node (node (lf 13221568645) (lf 138000521838634) (lf 13221568645) (lf 13221568645)) (node (lf 105564995944592) (lf 101166210547750) (lf 105564995944592) (lf 105564995944592)) (lf 9076870067985174806694) (lf 1116978477548650524)) (node (node (lf 10805715085) (lf 7453232278088559411208) (lf 10805715085) (lf 10805715085)) (node (lf 105015844192414) (lf 127556906319946) (lf 105015844192414) (lf 105015844192414)) (lf 3162371) (lf 837769592020877366)) (node (node (lf 85232590957989897477251082) (lf 936831195797438484) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 1035937878814244998) (lf 3424567) (lf 109957203279944)) (node (node (lf 11476983971) (lf 101166882177050) (lf 11476983971) (lf 11476983971)) (lf 1008921229322190992) (lf 136348502523956) (lf 1130496974353940492))) (node (node (node (lf 40134926016521) (lf 138004682637422) (lf 40134926016521) (lf 40134926016521)) (node (lf 1499191) (lf 855785095679164458) (lf 1499191) (lf 1499191)) (lf 16040902862) (lf 125357210992680)) (node (node (lf 12013707411) (lf 101164197281800) (lf 12013707411) (lf 12013707411)) (node (lf 9445602264933595545776) (lf 909831584239665214) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 3293449) (lf 112162400583734)) (node (node (lf 86322065875085) (lf 909828289731313684) (lf 86322065875085) (lf 86322065875085)) (lf 114912455598217) (lf 3342661) (lf 15034056800)) (node (node (lf 30239321546787) (lf 7453232291282698944544) (lf 30239321546787) (lf 30239321546787)) (lf 66526963769431) (lf 109960223178824) (lf 138000521674774)))) (node (node (node (node (lf 1138821) (lf 1130493677161185312) (lf 1138821) (lf 1138821)) (node (lf 102815948431523) (lf 891809494249029668) (lf 102815948431523) (lf 102815948431523)) (lf 141302345375905) (lf 15033491552)) (node (node (lf 112711552868493) (lf 1130534361910591562) (lf 112711552868493) (lf 112711552868493)) (node (lf 32439015923739) (lf 114362498285638) (lf 32439015923739) (lf 32439015923739)) (lf 974951) (lf 125357211877440)) (node (node (lf 84023517546408279781031942) (lf 114358336815112) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1459205866317692932) (lf 3293463) (lf 8486367067296275890234)) (node (node (lf 12819112095) (lf 909823891819020310) (lf 12819112095) (lf 12819112095)) (lf 112713566560397) (lf 3424615) (lf 136354743648346))) (node (node (node (lf 1409359877) (lf 1130511269615927332) (lf 1409359877) (lf 1409359877)) (node (lf 846773498580074636) (lf 936842192121839654) (lf 846773498580074636) (lf 846773498580074636)) (lf 1892455) (lf 100066027552796)) (node (node (lf 1695889) (lf 7305586267904576503816) (lf 1695889) (lf 1695889)) (node (lf 35738356244535) (lf 104465953390654) (lf 35738356244535) (lf 35738356244535)) (lf 140754200363192) (lf 12885426228)) (node (node (lf 101165137297544) (lf 828753600296828940) (lf 101165137297544) (lf 101165137297544)) (lf 47834058006599) (lf 3309863) (lf 1026930679088742464)) (node (node (lf 12953329821) (lf 936859783234404374) (lf 12953329821) (lf 12953329821)) (lf 16040730831) (lf 3383707) (lf 1130507969201946632))) (node (node (node (lf 11074183301) (lf 1130512369530224682) (lf 11074183301) (lf 11074183301)) (node (lf 3959873587) (lf 936853187238281254) (lf 3959873587) (lf 3959873587)) (lf 136904835899593) (lf 105564659515432)) (node (node (lf 11879456905) (lf 101166882029576) (lf 11879456905) (lf 11879456905)) (node (lf 21475368992) (lf 130855843856494) (lf 21475368992) (lf 21475368992)) (lf 3227907) (lf 8486340043499488362550)) (node (node (lf 6862900449933387776138) (lf 828750302298767380) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 48933166964805) (lf 3522875) (lf 1008916274136957000)) (node (node (lf 15235113123) (lf 114361558581274) (lf 15235113123) (lf 15235113123)) (lf 1728659) (lf 1008906381149601846) (lf 1130512367516958732))) (node (node (node (lf 9740205152083120300038) (lf 16846028984) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 105015777091751) (lf 7453376411968333201450) (lf 105015777091751) (lf 105015777091751)) (lf 2056439) (lf 15301558312)) (node (node (lf 14161207443) (lf 7305766411889671651336) (lf 14161207443) (lf 14161207443)) (node (lf 9445602263833815416992) (lf 936857587298123844) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 3244301) (lf 1008906378532274230)) (node (node (lf 846764701413228692) (lf 7453367392674450538516) (lf 846764701413228692) (lf 846764701413228692)) (lf 936859236700815496) (lf 3260743) (lf 737366)) (node (node (lf 88859811084653856798556166) (lf 855785095008075808) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1549291054346977352) (lf 1117002667811340360) (lf 1130512368188047382)))) (node (node (node (node (lf 1204359) (lf 138001058627616) (lf 1204359) (lf 1204359)) (node (lf 97318390292645) (lf 855785095276511268) (lf 97318390292645) (lf 97318390292645)) (lf 140752589553824) (lf 1117019160485757030)) (node (node (lf 7526974222789667537028) (lf 138004683096174) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9224227824150620029082) (lf 114362766721098) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16712130743) (lf 126455380754518)) (node (node (lf 10134659209) (lf 792714907673067532) (lf 10134659209) (lf 10134659209)) (lf 13758963909) (lf 3244315) (lf 13691732026)) (node (node (lf 855771900802187414) (lf 891813891356016662) (lf 855771900802187414) (lf 855771900802187414)) (lf 114362968260748) (lf 3482023) (lf 15302656096))) (node (node (node (lf 2483134469) (lf 1130496976098770982) (lf 2483134469) (lf 2483134469)) (node (lf 4228243495) (lf 114361021808678) (lf 4228243495) (lf 4228243495)) (lf 131407277777063) (lf 105563585773596)) (node (node (lf 1695879) (lf 7453178234893030866952) (lf 1695879) (lf 1695879)) (node (lf 34638576148511) (lf 107764488273988) (lf 34638576148511) (lf 34638576148511)) (lf 2105533) (lf 704564)) (node (node (lf 32437673631771) (lf 909823891147931660) (lf 32437673631771) (lf 32437673631771)) (lf 56630151012419) (lf 3244331) (lf 125357211172928)) (node (node (lf 1335331) (lf 828750302701420570) (lf 1335331) (lf 1335331)) (lf 1071971074416656582) (lf 10470121500) (lf 138002669043720))) (node (node (node (lf 188423) (lf 16845832368) (lf 188423) (lf 188423)) (node (lf 12550824099) (lf 936856485773213734) (lf 12550824099) (lf 12550824099)) (lf 136355080077512) (lf 837769590141796392)) (node (node (lf 14027202705) (lf 114361021562888) (lf 14027202705) (lf 14027202705)) (node (lf 106115691323553) (lf 7305793463174249873470) (lf 106115691323553) (lf 106115691323553)) (lf 3318163) (lf 864791189785149494)) (node (node (lf 837756402512576650) (lf 828753600833699860) (lf 837756402512576650) (lf 837756402512576650)) (lf 1477229061188665412) (lf 3350935) (lf 123158724870216)) (node (node (lf 1315073083908046852) (lf 7453376403172240179226) (lf 1315073083908046852) (lf 1315073083908046852)) (lf 14094467220) (lf 125356808921146) (lf 1130491477332590612))) (node (node (node (lf 106507) (lf 1130512370872401982) (lf 106507) (lf 106507)) (node (lf 105015642742935) (lf 107764488994884) (lf 105015642742935) (lf 105015642742935)) (lf 2056419) (lf 126459138850856)) (node (node (lf 1243008891726479364) (lf 1044939576281907208) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 5033746499) (lf 127557309071428) (lf 5033746499) (lf 5033746499)) (lf 3211535) (lf 125356540117046)) (node (node (lf 1302559) (lf 114359142121492) (lf 1302559) (lf 1302559)) (lf 1663051) (lf 3195211) (lf 15033172054)) (node (node (lf 127005875298467) (lf 936853186835628064) (lf 127005875298467) (lf 127005875298467)) (lf 6107521051) (lf 9060434006) (lf 1130491477735243802))))) (node (node (node (node (node (lf 155653) (lf 138001058578458) (lf 155653) (lf 155653)) (node (lf 22542605918217) (lf 114359947427872) (lf 22542605918217) (lf 22542605918217)) (lf 6107619407) (lf 704523)) (node (node (lf 1269899) (lf 1130534361105285182) (lf 1269899) (lf 1269899)) (node (lf 12953526455) (lf 15570763952) (lf 12953526455) (lf 12953526455)) (lf 1728691) (lf 100067101589558)) (node (node (lf 1286293) (lf 936857583271591944) (lf 1286293) (lf 1286293)) (node (lf 13624729795) (lf 127556637098054) (lf 13624729795) (lf 13624729795)) (lf 3195157) (lf 126456051843126)) (node (node (lf 2080595991) (lf 7453223278585886048278) (lf 2080595991) (lf 2080595991)) (lf 927853687049044106) (lf 3277145) (lf 1117019159478976598))) (node (node (node (lf 1597579) (lf 138002669240352) (lf 1597579) (lf 1597579)) (node (lf 97318390243469) (lf 936853187104063524) (lf 97318390243469) (lf 97318390243469)) (lf 15504007331) (lf 85767678754844)) (node (node (lf 385041) (lf 792714907404632072) (lf 385041) (lf 385041)) (node (lf 12685107373) (lf 15570960560) (lf 12685107373) (lf 12685107373)) (lf 25233924184) (lf 136350985551962)) (node (node (lf 10805747849) (lf 6125012663782550487052) (lf 10805747849) (lf 10805747849)) (lf 13758931077) (lf 3244321) (lf 125356808552506)) (node (node (lf 10625756967207516225564) (lf 7305766419586253045782) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 647243) (lf 3449251) (lf 1130488177992351752))) (node (node (node (lf 9463472261) (lf 1130514568285077542) (lf 9463472261) (lf 9463472261)) (node (lf 12886352044) (lf 891813892429758502) (lf 12886352044) (lf 12886352044)) (lf 8781695141208057757862) (lf 125354795286556)) (node (node (lf 2214731789) (lf 936836692550352904) (lf 2214731789) (lf 2214731789)) (node (lf 105565935583414) (lf 127556637884486) (lf 105565935583414) (lf 105565935583414)) (lf 17249018049) (lf 16643981364)) (node (node (lf 50031738707987) (lf 7453376395475658784780) (lf 50031738707987) (lf 50031738707987)) (lf 127007486189767) (lf 3424565) (lf 15302393920)) (node (node (lf 11476967587) (lf 7453232287984164061210) (lf 11476967587) (lf 11476967587)) (lf 1008921229322191048) (lf 109960223064116) (lf 1130488178260787212))) (node (node (node (lf 1368199) (lf 16846028976) (lf 1368199) (lf 1368199)) (node (lf 169328347856916) (lf 114360350081062) (lf 169328347856916) (lf 169328347856916)) (lf 1958118) (lf 102260353220648)) (node (node (lf 1812127763) (lf 891813890416492552) (lf 1812127763) (lf 1812127763)) (node (lf 141300197695665) (lf 891817185730150462) (lf 141300197695665) (lf 141300197695665)) (lf 3211529) (lf 105565330604086)) (node (node (lf 18143888187405) (lf 114361021661204) (lf 18143888187405) (lf 18143888187405)) (lf 114912455614601) (lf 3547567) (lf 126457528238170)) (node (node (lf 125355399856260) (lf 7453223284083444187168) (lf 125355399856260) (lf 125355399856260)) (lf 48934106488855) (lf 12885426187) (lf 1130493676490096662)))) (node (node (node (node (lf 548883) (lf 138002669191194) (lf 548883) (lf 548883)) (node (lf 1342097980609806346) (lf 936839992964333604) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 1843297) (lf 1138778)) (node (node (lf 9887580933094851559428) (lf 138001997561926) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 136352328261814) (lf 909834888680128580) (lf 136352328261814) (lf 136352328261814)) (lf 8121147495) (lf 112162669690938)) (node (node (lf 10256632915856606773254) (lf 909801897425715208) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 15235375299) (lf 3211543) (lf 864793389076840506)) (node (node (lf 253975) (lf 936839992024809494) (lf 253975) (lf 253975)) (lf 113263322349706) (lf 3342687) (lf 15033172058))) (node (node (node (lf 7158066364012550996100) (lf 138000521789476) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 792728653582860428) (lf 114360215863332) (lf 792728653582860428) (lf 792728653582860428)) (lf 127558718603428) (lf 7084369465202851627036)) (node (node (lf 1187979) (lf 792716006916276232) (lf 1187979) (lf 1187979)) (node (lf 12684992669) (lf 891817192172601406) (lf 12684992669) (lf 12684992669)) (lf 140754200477928) (lf 125356539822132)) (node (node (lf 828750302433935496) (lf 828750301761896460) (lf 828750302433935496) (lf 828750302433935496)) (lf 1630279) (lf 3211559) (lf 15302344762)) (node (node (lf 15100813471) (lf 1044939577221431318) (lf 15100813471) (lf 15100813471)) (lf 909391) (lf 3187075) (lf 1130496974085505032))) (node (node (node (lf 10000375941) (lf 138001058709546) (lf 10000375941) (lf 10000375941)) (node (lf 1466419) (lf 127555698212902) (lf 1466419) (lf 1466419)) (lf 136904835916005) (lf 15302098972)) (node (node (lf 11879456909) (lf 936839991085285384) (lf 11879456909) (lf 11879456909)) (node (lf 1581121) (lf 1071967774337515594) (lf 1581121) (lf 1581121)) (lf 3187075) (lf 837769592289312822)) (node (node (lf 85232590957989897410068490) (lf 828747003763834900) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 1035941177416278150) (lf 3359035) (lf 1008916274136924232)) (node (node (lf 12013854883) (lf 855780696558911514) (lf 12013854883) (lf 12013854883)) (lf 1008921229322158224) (lf 864791188308672523) (lf 138000521592844))) (node (node (node (lf 9740061023700435124228) (lf 138001461477438) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 30239992635415) (lf 909828291207708714) (lf 30239992635415) (lf 30239992635415)) (lf 3014766) (lf 109957203165224)) (node (node (lf 14161191059) (lf 127555697967112) (lf 14161191059) (lf 14161191059)) (node (lf 9445602264933595545760) (lf 114361960693822) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 3326217) (lf 1008918478931623990)) (node (node (lf 88521223348365) (lf 127555698065428) (lf 88521223348365) (lf 88521223348365)) (lf 128106595131529) (lf 3162439) (lf 1867980)) (node (node (lf 30239724216359) (lf 936839992695898144) (lf 30239724216359) (lf 30239724216359)) (lf 66526426882121) (lf 125357748445256) (lf 138001058545686)))) (node (node (node (node (lf 1204357) (lf 1130494776672829472) (lf 1204357) (lf 1204357)) (node (lf 102266125508746) (lf 909823892758544420) (lf 102266125508746) (lf 102266125508746)) (lf 17181712592) (lf 126459139121254)) (node (node (lf 112711552835717) (lf 16846028888) (lf 112711552835717) (lf 112711552835717)) (node (lf 1414164371814629402) (lf 108863463030854) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 974903) (lf 12886310976)) (node (node (lf 12282159251) (lf 127557308579848) (lf 12282159251) (lf 12282159251)) (lf 13490495683) (lf 3326231) (lf 105565599039546)) (node (node (lf 10671579287) (lf 96767090294806) (lf 10671579287) (lf 10671579287)) (lf 114912724033677) (lf 3285391) (lf 15435874394))) (node (node (node (lf 2483101701) (lf 1130512369127571492) (lf 2483101701) (lf 2483101701)) (node (lf 3154468903) (lf 101166882275366) (lf 3154468903) (lf 3154468903)) (lf 61029808136231) (lf 7084387479601361141788)) (node (node (lf 1302667) (lf 7453160220494521352200) (lf 1302667) (lf 1302667)) (node (lf 4362592315) (lf 1071961177267748926) (lf 4362592315) (lf 4362592315)) (lf 2056379) (lf 125357747929140)) (node (node (lf 101165808402568) (lf 7453232280287582666764) (lf 101165808402568) (lf 101165808402568)) (lf 56630151028807) (lf 3457321) (lf 112163071639616)) (node (node (lf 15100813469) (lf 8781559988681230073878) (lf 15100813469) (lf 15100813469)) (lf 13893198023) (lf 3441023) (lf 1130511267736879112))) (node (node (node (lf 13221666949) (lf 1130514568553513002) (lf 13221666949) (lf 13221666949)) (node (lf 12550856883) (lf 855775194571587622) (lf 12550856883) (lf 12550856883)) (lf 136355080093924) (lf 123156845821992)) (node (node (lf 14026940553) (lf 882802293115224072) (lf 14026940553) (lf 14026940553)) (node (lf 106115691421857) (lf 15570763864) (lf 106115691421857) (lf 106115691421857)) (lf 3252619) (lf 102266795671606)) (node (node (lf 711654513434574986) (lf 7453205263087864905748) (lf 711654513434574986) (lf 711654513434574986)) (lf 40136939708425) (lf 3244351) (lf 125357748076616)) (node (node (lf 8338730055520019054755) (lf 7453340374375221149722) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14161584277) (lf 125356540485686) (lf 138002669076492))) (node (node (node (lf 13490069641) (lf 16845832280) (lf 13490069641) (lf 13490069641)) (node (lf 105015777091735) (lf 936859784576581674) (lf 105015777091735) (lf 105015777091735)) (lf 2023651) (lf 126450683035688)) (node (node (lf 14161240211) (lf 7453340364479616499720) (lf 14161240211) (lf 14161240211)) (node (lf 1597507) (lf 1044943978355015748) (lf 1597507) (lf 1597507)) (lf 3260685) (lf 125356540084278)) (node (node (lf 846764701413228684) (lf 936856484565254164) (lf 846764701413228684) (lf 846764701413228684)) (lf 1044945627757707400) (lf 3342663) (lf 136347495645270)) (node (node (lf 88859811120682653817520134) (lf 909828290536620064) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1549304248956297302) (lf 13691314262) (lf 1130514567211335702)))) (node (node (node (node (lf 1335431) (lf 1130507970812559392) (lf 1335431) (lf 1335431)) (node (lf 103915728511147) (lf 891813892295540772) (lf 103915728511147) (lf 103915728511147)) (lf 140752589553824) (lf 94568469299228)) (node (node (lf 7527046280383705464964) (lf 7305541231908302716936) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9224227824150619963546) (lf 111062486286410) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16577781943) (lf 1409110)) (node (node (lf 12416376981) (lf 828743704692031500) (lf 12416376981) (lf 12416376981)) (lf 125907840344261) (lf 3277083) (lf 102260621885498)) (node (node (lf 1318945) (lf 909828289865531414) (lf 1318945) (lf 1318945)) (lf 112713499443340) (lf 3252619) (lf 15436906598))) (node (node (node (lf 4630618117) (lf 138000521805862) (lf 4630618117) (lf 4630618117)) (node (lf 7449468967) (lf 96768164036646) (lf 7449468967) (lf 7449468967)) (lf 128108608413863) (lf 1026930676672823324)) (node (node (lf 1695903) (lf 936833394015420424) (lf 1695903) (lf 1695903)) (node (lf 4228341815) (lf 127556503666756) (lf 4228341815) (lf 4228341815)) (lf 17181917372) (lf 123151745499188)) (node (node (lf 32437539397651) (lf 855785093665898508) (lf 32437539397651) (lf 32437539397651)) (lf 98530627489893313900199942) (lf 3260715) (lf 125357211205696)) (node (node (lf 2617548835) (lf 7453205266386399789082) (lf 2617548835) (lf 2617548835)) (lf 114912858317001) (lf 109960223064104) (lf 138004279656456))) (node (node (node (lf 319495) (lf 138001461411902) (lf 319495) (lf 319495)) (node (lf 12550824083) (lf 7453376409769309945894) (lf 12550824083) (lf 12550824083)) (lf 909415) (lf 864791188308672552)) (node (node (lf 7674638256168252833928) (lf 96766150770696) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 141300197744801) (lf 7453367415764194721854) (lf 141300197744801) (lf 141300197744801)) (lf 3449251) (lf 864791190053584950)) (node (node (lf 1286173) (lf 7453232284685629177876) (lf 1286173) (lf 1286173)) (lf 114912455614661) (lf 3375425) (lf 15302459464)) (node (node (lf 125905692565667) (lf 936859783502839834) (lf 125905692565667) (lf 125905692565667)) (lf 14094467220) (lf 12482723851) (lf 1130496974890811412))) (node (node (node (lf 221195) (lf 1130514569895690302) (lf 221195) (lf 221195)) (node (lf 9076653869361651925158) (lf 108864000622662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 2056403) (lf 15435874344)) (node (node (lf 10537312403) (lf 7305793433487435923464) (lf 10537312403) (lf 10537312403)) (node (lf 13356277955) (lf 1071971073677705284) (lf 13356277955) (lf 13356277955)) (lf 3244303) (lf 12214550582)) (node (node (lf 2214846491) (lf 127557308678164) (lf 2214846491) (lf 2214846491)) (lf 12175256455500754599946) (lf 3244363) (lf 1117015860944044118)) (node (node (lf 100066766635142) (lf 1044939577892519968) (lf 100066766635142) (lf 100066766635142)) (lf 6510305367) (lf 123154362794070) (lf 1130493676758532122))))) (node (node (node (node (node (lf 286725) (lf 1130507970409906202) (lf 286725) (lf 286725)) (node (lf 162730472685604) (lf 127557308776480) (lf 162730472685604) (lf 162730472685604)) (lf 745559) (lf 136348502523990)) (node (node (lf 1400971) (lf 138002669535300) (lf 1400971) (lf 1400971)) (node (lf 136902151184567) (lf 130854233178222) (lf 136902151184567) (lf 136902151184567)) (lf 1126035161941164210) (lf 1008906383632629814)) (node (node (lf 1220741) (lf 891787498916200456) (lf 1220741) (lf 1220741)) (node (lf 14161600707) (lf 127556905533514) (lf 14161600707) (lf 14161600707)) (lf 3227925) (lf 7379562422871689527354)) (node (node (lf 4228112411) (lf 792724803948953622) (lf 4228112411) (lf 4228112411)) (lf 927853687049044106) (lf 3342681) (lf 16643981398))) (node (node (node (lf 1335443) (lf 137999447425056) (lf 1335443) (lf 1335443)) (node (lf 103915728511117) (lf 7453367401470543560740) (lf 103915728511117) (lf 103915728511117)) (lf 128108474425541) (lf 85767947190300)) (node (node (lf 647185) (lf 7010429355525432049672) (lf 647185) (lf 647185)) (node (lf 12685107357) (lf 15570698328) (lf 12685107357) (lf 12685107357)) (lf 141303956299961) (lf 125359359361120)) (node (node (lf 12416458901) (lf 828747003226963980) (lf 12416458901) (lf 12416458901)) (lf 125907840311429) (lf 3277089) (lf 12482986042)) (node (node (lf 10625756967207516225552) (lf 7453340372176197894166) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 7449731147) (lf 3473785) (lf 1130491476527284232))) (node (node (node (lf 10000343173) (lf 138002669289510) (lf 10000343173) (lf 10000343173)) (node (lf 11879678096) (lf 909828290939273254) (lf 11879678096) (lf 11879678096)) (lf 9076843046387410583718) (lf 1035913683048022044)) (node (node (lf 2214731785) (lf 936838891573641224) (lf 2214731785) (lf 2214731785)) (node (lf 105565935583390) (lf 114362766786634) (lf 105565935583390) (lf 105565935583390)) (lf 17248821441) (lf 7379535399074901999670)) (node (node (lf 85231410240267290920763402) (lf 936859782563315724) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 927851487757353094) (lf 3522869) (lf 136352327729216)) (node (node (lf 12013838499) (lf 936839992293244954) (lf 12013838499) (lf 12013838499)) (lf 8265082710607389065360) (lf 9060401204) (lf 1130491476795719692))) (node (node (node (lf 1630343) (lf 16845766744) (lf 1630343) (lf 1630343)) (node (lf 1387137825643986964) (lf 1071971071664439334) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1958094) (lf 102260621656104)) (node (node (lf 10134659219) (lf 909828288926007304) (lf 10134659219) (lf 10134659219)) (node (lf 141300197630113) (lf 1044943977952362558) (lf 141300197630113) (lf 141300197630113)) (lf 3227913) (lf 1026930678417653814)) (node (node (lf 88521223397525) (lf 96766956077076) (lf 88521223397525) (lf 88521223397525)) (lf 128106595147913) (lf 3178821) (lf 1671258)) (node (node (lf 125355869642884) (lf 936838893184253984) (lf 125355869642884) (lf 125355869642884)) (lf 5839052823) (lf 12886040640) (lf 1130494776001740822)))) (node (node (node (node (lf 77978150488493595035746308) (lf 137999044771866) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1342104577880973322) (lf 7453250307880231714852) (lf 1342104577880973322) (lf 1342104577880973322)) (lf 6510288929) (lf 136348770959450)) (node (node (lf 9887580933094851559428) (lf 1130534361642156102) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1531963) (lf 107763951403076) (lf 1531963) (lf 1531963)) (lf 8121147479) (lf 12483657786)) (node (node (lf 10256777031044682629126) (lf 1044946173351772168) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 8338874188302428700867) (lf 3227927) (lf 8265006138411358617658)) (node (node (lf 10805829787) (lf 7453250300183650320406) (lf 10805829787) (lf 10805829787)) (lf 114912724082885) (lf 3490145) (lf 1117015860944044122))) (node (node (node (lf 1089541) (lf 138001058660388) (lf 1089541) (lf 1089541)) (node (lf 846773498580123788) (lf 828755801064947750) (lf 846773498580123788) (lf 846773498580123788)) (lf 125909249589412) (lf 819740899860201500)) (node (node (lf 1187975) (lf 828744803935240200) (lf 1187975) (lf 1187975)) (node (lf 864795044787617948) (lf 909831590682116158) (lf 864795044787617948) (lf 864795044787617948)) (lf 140754200477880) (lf 12214255668)) (node (node (lf 87970997764232) (lf 7453205258689818394636) (lf 87970997764232) (lf 87970997764232)) (lf 43435608825923) (lf 3227943) (lf 126456320278586)) (node (node (lf 123708011454623) (lf 936856484699471894) (lf 123708011454623) (lf 123708011454623)) (lf 14027448523) (lf 3219847) (lf 138000521560072))) (node (node (node (lf 11074117765) (lf 1130507971483648042) (lf 11074117765) (lf 11074117765)) (node (lf 3691421747) (lf 1071957877524906022) (lf 3691421747) (lf 3691421747)) (lf 128108608659657) (lf 126454307012636)) (node (node (lf 14026940557) (lf 7453250292487068925960) (lf 14026940557) (lf 14026940557)) (node (lf 21475369022) (lf 13960151128) (lf 21475369022) (lf 21475369022)) (lf 3195139) (lf 8264979114614571089974)) (node (node (lf 102814874558611) (lf 7453178241490100633620) (lf 102814874558611) (lf 102814874558611)) (lf 1035941177349128326) (lf 3391803) (lf 13422477384)) (node (node (lf 15235080355) (lf 909823892087455770) (lf 15235080355) (lf 15235080355)) (lf 1008921229187940496) (lf 900819990092513334) (lf 138001058463756))) (node (node (node (lf 9740205138888510980100) (lf 138001998348358) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 34638307581975) (lf 7453340383171314171946) (lf 34638307581975) (lf 34638307581975)) (lf 974899) (lf 123151745466408)) (node (node (lf 10403111059) (lf 1071957875511640072) (lf 10403111059) (lf 10403111059)) (node (lf 9445602264933595480224) (lf 127556100227134) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 3178765) (lf 13691699254)) (node (node (lf 103914654638221) (lf 7305766418486741418004) (lf 103914654638221) (lf 103914654638221)) (lf 128107132035209) (lf 3211591) (lf 15301558358)) (node (node (lf 56628540153895) (lf 7453250305681208459296) (lf 56628540153895) (lf 56628540153895)) (lf 66526963769417) (lf 1035937874518523976) (lf 1130507970141470742)))) (node (node (node (node (lf 1335429) (lf 1130496975696117792) (lf 1335429) (lf 1335429)) (node (lf 837764100167843978) (lf 114361021792292) (lf 837764100167843978) (lf 837764100167843978)) (lf 15101198496) (lf 1867915)) (node (node (lf 112711552966797) (lf 138004682899566) (lf 112711552966797) (lf 112711552966797)) (node (lf 1414162721943142426) (lf 127556637818950) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 7986798647) (lf 13423181896)) (node (node (lf 819742003734659206) (lf 1071971069651173384) (lf 819742003734659206) (lf 819742003734659206)) (lf 13758931139) (lf 3162395) (lf 1026930678686089274)) (node (node (lf 12819095707) (lf 1071953478404653078) (lf 12819095707) (lf 12819095707)) (lf 114362968260804) (lf 3408241) (lf 1117019159478976602))) (node (node (node (lf 4630585349) (lf 1130514568150859812) (lf 4630585349) (lf 4630585349)) (node (lf 4228243499) (lf 891809494383247398) (lf 4228243499) (lf 4228243499)) (lf 13208400242012121219110) (lf 837755298638151708)) (node (node (lf 1695883) (lf 936831194992132104) (lf 1695883) (lf 1695883)) (node (lf 4362592311) (lf 891820490707484740) (lf 4362592311) (lf 4362592311)) (lf 2105595) (lf 6040502324)) (node (node (lf 101165808386184) (lf 7453250294686092181516) (lf 101165808386184) (lf 101165808386184)) (lf 56630687899719) (lf 3162411) (lf 13691781184)) (node (node (lf 15101075617) (lf 114359276339222) (lf 15101075617) (lf 15101075617)) (lf 16040714443) (lf 3539327) (lf 1130512367248523272))) (node (node (node (lf 13221798021) (lf 138002669322282) (lf 13221798021) (lf 13221798021)) (node (lf 12282388643) (lf 1044939578295173158) (lf 12282388643) (lf 12282388643)) (lf 128108541542600) (lf 6040223784)) (node (node (lf 11879587985) (lf 891809492369981448) (lf 11879587985) (lf 11879587985)) (node (lf 106115691389105) (lf 130854232637528) (lf 106115691389105) (lf 106115691389105)) (lf 3260675) (lf 7379562420672666271798)) (node (node (lf 837756402579759242) (lf 936836693355659284) (lf 837756402579759242) (lf 837756402579759242)) (lf 48933166964745) (lf 3277119) (lf 13422510152)) (node (node (lf 1351717) (lf 855768597501820954) (lf 1351717) (lf 1351717)) (lf 1720516) (lf 12214951990) (lf 1130534357749841932))) (node (node (node (lf 900799099506311300) (lf 138004682702958) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101717107859607) (lf 909820589123387434) (lf 101717107859607) (lf 101717107859607)) (lf 2023635) (lf 737320)) (node (node (lf 1220629) (lf 936853185225015304) (lf 1220629) (lf 1220629)) (node (lf 4765294659) (lf 936859786321412164) (lf 4765294659) (lf 4765294659)) (lf 3293453) (lf 12214517814)) (node (node (lf 846763051944411276) (lf 936857584076898324) (lf 846763051944411276) (lf 846763051944411276)) (lf 1044949476249747592) (lf 3457353) (lf 125359358738518)) (node (node (lf 88859811120685952419553286) (lf 127555698163744) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 1549304248486510664) (lf 15302492295) (lf 138002669158422)))) (node (node (node (node (lf 1597575) (lf 1130511269347491872) (lf 1597575) (lf 1597575)) (node (lf 97318390292621) (lf 909828290805055524) (lf 97318390292621) (lf 97318390292621)) (lf 15504023779) (lf 85767947091996)) (node (node (lf 7527046286980775231620) (lf 7453115184498247565320) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9224218816401005428890) (lf 127556906254410) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 2039929) (lf 15302230106)) (node (node (lf 10805764233) (lf 7453151215494289850380) (lf 10805764233) (lf 10805764233)) (lf 15369576645) (lf 3293467) (lf 1008908577555529786)) (node (node (lf 53330676293661) (lf 101165136805910) (lf 53330676293661) (lf 53330676293661)) (lf 114362968211596) (lf 3375481) (lf 16644866168))) (node (node (node (lf 2483200005) (lf 138001058676774) (lf 2483200005) (lf 2483200005)) (node (lf 7449600047) (lf 127555161341990) (lf 7449600047) (lf 7449600047)) (lf 131407143297191) (lf 13691486236)) (node (node (lf 927828394321723526) (lf 693629115311538184) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 96111964126363120197550110) (lf 909835988728627270) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 909375) (lf 737332)) (node (node (lf 50029725442067) (lf 909828289194442764) (lf 50029725442067) (lf 50029725442067)) (lf 98531217785703672605851654) (lf 3309867) (lf 1035933474257322048)) (node (node (lf 2885984291) (lf 936836693758312474) (lf 2885984291) (lf 2885984291)) (lf 123709085573325) (lf 9060401192) (lf 1130534357481406472))) (node (node (node (lf 581639) (lf 138001864065092) (lf 581639) (lf 581639)) (node (lf 837769598262853778) (lf 936857585284857894) (lf 837769598262853778) (lf 837769598262853778)) (lf 7449927727) (lf 100061329932328)) (node (node (lf 1204243) (lf 127555161096200) (lf 1204243) (lf 1204243)) (node (lf 106115557171377) (lf 882809986475393086) (lf 106115557171377) (lf 106115557171377)) (lf 3482023) (lf 8265006136212335362102)) (node (node (lf 18143888236565) (lf 7453250299084138692628) (lf 18143888236565) (lf 18143888236565)) (lf 128106595147973) (lf 3408193) (lf 1117018065336205384)) (node (node (lf 125905692565637) (lf 909811793030365210) (lf 125905692565637) (lf 125905692565637)) (lf 1605780) (lf 12483387450) (lf 138002669142036))) (node (node (node (lf 352267) (lf 138002669486142) (lf 352267) (lf 352267)) (node (lf 9076653869361651925142) (lf 111063023878218) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 2056371) (lf 1409076)) (node (node (lf 1220755) (lf 936856483759947784) (lf 1220755) (lf 1220755)) (node (lf 13624713411) (lf 127556502880324) (lf 13624713411) (lf 13624713411)) (lf 3260687) (lf 1026943872557383734)) (node (node (lf 2214846487) (lf 7453178242589612261398) (lf 2214846487) (lf 2214846487)) (lf 1486230763019452426) (lf 3260747) (lf 126459138850902)) (node (node (lf 126455045701766) (lf 936856485370560544) (lf 126455045701766) (lf 126455045701766)) (lf 6510305359) (lf 15301926998) (lf 1130494776270176282))))) (node (node (node (node (node (lf 548869) (lf 1130512368456482842) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 828753601907441700) (lf 1400875) (lf 1400875)) (lf 745551) (lf 15301959770)) (node (node (lf 1663115) (lf 1130514570432561222) (lf 1663115) (lf 1663115)) (node (lf 16711622839) (lf 909831590145245246) (lf 16711622839) (lf 16711622839)) (lf 2023543) (lf 125356540788790)) (node (node (lf 10537312389) (lf 1044943974328483848) (lf 10537312389) (lf 10537312389)) (node (lf 15235342531) (lf 15570960472) (lf 15235342531) (lf 15235342531)) (lf 3277077) (lf 918839889582620730)) (node (node (lf 253979) (lf 828753600967917590) (lf 253979) (lf 253979)) (lf 113263389532298) (lf 3211615) (lf 125359358738522))) (node (node (node (lf 1597587) (lf 1130534359092019232) (lf 1597587) (lf 1597587)) (node (lf 103915460010125) (lf 7453376408669798318116) (lf 103915460010125) (lf 103915460010125)) (lf 128108474179749) (lf 10469408796)) (node (node (lf 385031) (lf 7453151213295266594824) (lf 385031) (lf 385031)) (node (lf 12953559213) (lf 130853695766616) (lf 12953559213) (lf 12953559213)) (lf 136905775456441) (lf 1867948)) (node (node (lf 12416360585) (lf 7453178237092054122508) (lf 12416360585) (lf 12416360585)) (lf 15369543813) (lf 3195173) (lf 1116994970223067194)) (node (node (lf 123705863954589) (lf 936853186164539414) (lf 123705863954589) (lf 123705863954589)) (lf 647239) (lf 3506553) (lf 1130493675550572552))) (node (node (node (lf 11074084997) (lf 1130534359494672422) (lf 11074084997) (lf 11074084997)) (node (lf 12886352016) (lf 114361558679590) (lf 12886352016) (lf 12886352016)) (lf 9076870068535266164902) (lf 10469720092)) (node (node (lf 9731940489) (lf 828753600028393480) (lf 9731940489) (lf 9731940489)) (node (lf 105565935550622) (lf 111063023157322) (lf 105565935550622) (lf 105565935550622)) (lf 141303889002688) (lf 918836590779252790)) (node (node (lf 85232590831888008332066826) (lf 7453160227091591118868) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 8486430125394151096454) (lf 3359031) (lf 13691846728)) (node (node (lf 15235063971) (lf 7453250302382673575962) (lf 15235063971) (lf 15235063971)) (lf 941365585509941392) (lf 126452897726516) (lf 1130494775330652172))) (node (node (node (lf 1122313) (lf 16846225584) (lf 1122313) (lf 1122313)) (node (lf 169328347742228) (lf 909823893161197610) (lf 169328347742228) (lf 169328347742228)) (lf 16040902862) (lf 105559156588584)) (node (node (lf 10403094675) (lf 114361558433800) (lf 10403094675) (lf 10403094675)) (node (lf 7121298999747529801888) (lf 936859785918758974) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 3260681) (lf 112162400550966)) (node (node (lf 88521223397517) (lf 855785094202769428) (lf 88521223397517) (lf 88521223397517)) (lf 128107132035269) (lf 3195205) (lf 136353133035610)) (node (node (lf 1368103) (lf 828753601639006240) (lf 1368103) (lf 1368103)) (lf 53332287348809) (lf 112163608911944) (lf 1130496975025029142)))) (node (node (node (node (lf 1106053) (lf 1130534358689366042) (lf 1106053) (lf 1106053)) (node (lf 10994520702000933650442) (lf 101166882258980) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 193520556769312) (lf 1035951068658057312)) (node (node (lf 1206973497100812292) (lf 138002669584458) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 34638576050203) (lf 909835988191756358) (lf 34638576050203) (lf 34638576050203)) (lf 8121147447) (lf 105564659728448)) (node (node (lf 10256777044239291965446) (lf 8781559980984648679432) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 1613893) (lf 3277079) (lf 1026926280639512634)) (node (node (lf 10805829783) (lf 891809493309505558) (lf 10805829783) (lf 10805829783)) (lf 114912724082829) (lf 3514795) (lf 1867866))) (node (node (node (lf 872488965) (lf 1130507971080994852) (lf 872488965) (lf 872488965)) (node (lf 846771849111306380) (lf 7453250308979743342630) (lf 846771849111306380) (lf 846771849111306380)) (lf 127558718357668) (lf 819740900128636956)) (node (node (lf 1302673) (lf 7010438362724686807048) (lf 1302673) (lf 1302673)) (node (lf 1564735) (lf 114361961480254) (lf 1564735) (lf 1564735)) (lf 136905708339384) (lf 12482723892)) (node (node (lf 101165808402580) (lf 936836692818788364) (lf 101165808402580) (lf 101165808402580)) (lf 56629748359235) (lf 3260711) (lf 136351925076026)) (node (node (lf 10805813393) (lf 1044943975268007958) (lf 10805813393) (lf 10805813393)) (lf 14027448519) (lf 3416479) (lf 138001058430984))) (node (node (node (lf 13221601413) (lf 1130511270018580522) (lf 13221601413) (lf 13221601413)) (node (lf 3959857203) (lf 7453340380972290916390) (lf 3959857203) (lf 3959857203)) (lf 136904835915977) (lf 100067101294632)) (node (node (lf 10805715081) (lf 936842190108573704) (lf 10805715081) (lf 10805715081)) (node (lf 175926223028256) (lf 15570960568) (lf 175926223028256) (lf 175926223028256)) (lf 3219847) (lf 1026922981836144694)) (node (node (lf 102815008776339) (lf 936833394820726804) (lf 102815008776339) (lf 102815008776339)) (lf 1646665) (lf 3440955) (lf 1117002666804428872)) (node (node (lf 12013887651) (lf 909828290133966874) (lf 12013887651) (lf 12013887651)) (lf 1728707) (lf 100064618528822) (lf 1130507969470382092))) (node (node (node (lf 9740205152082650513412) (lf 138002266783818) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11437512784544503578662) (lf 7453367404769078444074) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 811059) (lf 704552)) (node (node (lf 12013723795) (lf 7231979435594699227144) (lf 12013723795) (lf 12013723795)) (node (lf 9445602264933327044768) (lf 1071984267414585406) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 3195149) (lf 100061598629942)) (node (node (lf 720662262378037388) (lf 7453340371076686266388) (lf 720662262378037388) (lf 720662262378037388)) (lf 1044949476249747652) (lf 3227975) (lf 126450683035734)) (node (node (lf 88858040197222780681601030) (lf 909823892490108960) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12691900407449987498056) (lf 13422878792) (lf 1130511268676403222)))) (node (node (node (node (lf 1597573) (lf 138000521756704) (lf 1597573) (lf 1597573)) (node (lf 102266058326154) (lf 127555161325604) (lf 102266058326154) (lf 102266058326154)) (lf 17181712544) (lf 136354743771256)) (node (node (lf 6346382602072256233604) (lf 16846225496) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9224227824150620029098) (lf 1071965574777389126) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16712130791) (lf 1671340)) (node (node (lf 10805764245) (lf 127552476348424) (lf 10805764245) (lf 10805764245)) (lf 15369543875) (lf 3195163) (lf 112162669019194)) (node (node (lf 12819095703) (lf 855785094336987158) (lf 12819095703) (lf 12819095703)) (lf 936861435992506508) (lf 3457393) (lf 16643981402))) (node (node (node (lf 1409392645) (lf 1130534359360454692) (lf 1409392645) (lf 1409392645)) (node (lf 7449468971) (lf 909823892892762150) (lf 7449468971) (lf 7449468971)) (lf 131407277777095) (lf 102265050841116)) (node (node (lf 1302663) (lf 7305604282303086018568) (lf 1302663) (lf 1302663)) (node (lf 4362592303) (lf 114362364133444) (lf 4362592303) (lf 4362592303)) (lf 2056381) (lf 123151745466420)) (node (node (lf 1269787) (lf 891809492638416908) (lf 1269787) (lf 1269787)) (lf 47834057990211) (lf 3195179) (lf 1008911876090413120)) (node (node (lf 8265006124671624773776) (lf 127553415872534) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 16040714439) (lf 85770967367708) (lf 1130514566271811592))) (node (node (node (lf 73735) (lf 1130534359763107882) (lf 73735) (lf 73735)) (node (lf 12282388627) (lf 7453367402570055188518) (lf 12282388627) (lf 12282388627)) (lf 136355080093896) (lf 15301247016)) (node (node (lf 14027071633) (lf 909823890879496200) (lf 14027071633) (lf 14027071633)) (node (lf 106115691389089) (lf 130857454469230) (lf 106115691389089) (lf 106115691389089)) (lf 3293443) (lf 918839889314185270)) (node (node (lf 837755303000948874) (lf 7453223277486374420500) (lf 837755303000948874) (lf 837755303000948874)) (lf 48933166948361) (lf 3309887) (lf 1117002666804461640)) (node (node (lf 29139809902627) (lf 936856484967907354) (lf 29139809902627) (lf 29139809902627)) (lf 1720468) (lf 102263910252602) (lf 1130488178797658132))) (node (node (node (lf 1138699) (lf 1130511271360757822) (lf 1138699) (lf 1138699)) (node (lf 105015642841239) (lf 104465954111550) (lf 105015642841239) (lf 105015642841239)) (lf 2023603) (lf 125359358738472)) (node (node (lf 10182836931262867980292) (lf 855758701897170952) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 5033730115) (lf 114362363347012) (lf 5033730115) (lf 5033730115)) (lf 3162383) (lf 1008906378532306998)) (node (node (lf 846764701413179532) (lf 936859783100186644) (lf 846764701413179532) (lf 846764701413179532)) (lf 1044949476249731208) (lf 3162443) (lf 1035951066443415638)) (node (node (lf 88859811120685952352403462) (lf 7453340377673756033056) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1549304248956297288) (lf 1671307) (lf 1130534358420930582)))) (node (node (node (node (lf 1204363) (lf 1130512368859136032) (lf 1204363) (lf 1204363)) (node (lf 95119232770189) (lf 1071957877390688292) (lf 95119232770189) (lf 95119232770189)) (lf 15369789603) (lf 125354794876956)) (node (node (lf 139275) (lf 936825697433911304) (lf 139275) (lf 139275)) (node (lf 9224227823600260169882) (lf 1071967773800644682) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 25233924214) (lf 126455380754522)) (node (node (lf 12416458903) (lf 936830095748923404) (lf 12416458903) (lf 12416458903)) (lf 13490495621) (lf 3178785) (lf 12482953274)) (node (node (lf 10625612834976808796176) (lf 127555698081814) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1695823) (lf 3408249) (lf 1130480481410842632))) (node (node (node (lf 4630683653) (lf 1130507971215212582) (lf 4630683653) (lf 4630683653)) (node (lf 106114751766673) (lf 855785095410728998) (lf 106114751766673) (lf 106114751766673)) (lf 9076870068535266394310) (lf 85767947468828)) (node (node (lf 1187857) (lf 1044919785072312328) (lf 1187857) (lf 1187857)) (node (lf 106115691405495) (lf 114362498351174) (lf 106115691405495) (lf 106115691405495)) (lf 210014640652350) (lf 136347495645236)) (node (node (lf 50031738724379) (lf 7453340366678639755276) (lf 50031738724379) (lf 50031738724379)) (lf 98531217821735768159698950) (lf 3375413) (lf 12885639232)) (node (node (lf 2886000675) (lf 7453223280784909303834) (lf 2886000675) (lf 2886000675)) (lf 123709085556937) (lf 15301926952) (lf 1130484879725854732))) (node (node (node (lf 1122439) (lf 138001998282822) (lf 1122439) (lf 1122439)) (node (lf 29140480991253) (lf 936859784308146214) (lf 29140480991253) (lf 29140480991253)) (lf 909391) (lf 125356539822120)) (node (node (lf 1543675923) (lf 855785093397463048) (lf 1543675923) (lf 1543675923)) (node (lf 106115557105825) (lf 7453376422963449479230) (lf 106115557105825) (lf 106115557105825)) (lf 3383707) (lf 1026926280371077174)) (node (node (lf 18143888236557) (lf 891809493175287828) (lf 18143888236557) (lf 18143888236557)) (lf 110514274869385) (lf 3440961) (lf 126457528238166)) (node (node (lf 94569074278532) (lf 1044946174559731738) (lf 94569074278532) (lf 94569074278532)) (lf 5973401671) (lf 105562176667712) (lf 1130488178931875862))) (node (node (node (lf 614411) (lf 138001460691006) (lf 614411) (lf 614411)) (node (lf 9076626847213796245654) (lf 13960151216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1859795) (lf 112162401255478)) (node (node (lf 10537312403) (lf 1044942874816839688) (lf 10537312403) (lf 10537312403)) (node (lf 14161584323) (lf 114362497564742) (lf 14161584323) (lf 14161584323)) (lf 3293455) (lf 123157516910646)) (node (node (lf 4228128799) (lf 7453205264187376533526) (lf 4228128799) (lf 4228128799)) (lf 1486237360290619402) (lf 3293515) (lf 1867862)) (node (node (lf 1035927981061849222) (lf 7453376406470775062560) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 794715) (lf 126452897726550) (lf 1130496975293464602))))))
set_option maxRecDepth 524288 in
private def p19603 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d9a5f2cbe517ce1efc0ae87c297cf058c0af87d697cb1f643fc81610f892f7e2598bde97c712cc144828705852f8605d846497bf0b2414182c497972f2c3ef817b0fc12f7608580e301be1f5a230c05b09fa14bc054846103ed2e4610580a9172214da29ac5ab0a692f6e4298b3910a12f663e8802f01192f5e2cd852c97ab042c3f34bd38a462f462cd84e497631edc59c87b480ef12cc03b807b00fa1ff441c8195176121064218b3910812f3e06e80e3179d073613081cd05252f3e5c087fc8fa3021c59c83870fa20e3c4444bcd82521eaa5e5c17d03061fe25e4c3e10ee11c0e22d8702978f12cc23e847103222e1c13f82c889df16b42774bc5809a025a295c07d00b606fc5d9820b0a562f0e2d68536974b2e942964bc180b62eca5dfc17b02be02a404684f70b5613b25dec0810086025a5ddc4b30e592ee625b811d176f04640b84bb5896e010c022817496eb0eb45ba44d389a613ec05445298a522ece0df81f096eb02045ba433f85f20f9419f4bb19696009410b4baf874a0ea44308b3910bd2eb617c83f90701079604181e4975703740718b810ffd2dce0358003021518860238b228afb15f442c8b9b00c612dc2598271170e0b240fd80b30176065401481730716205c40087cb10c2057c1fc86208afb018c2be81c116e52ea62cd850c974f14345d2c59b09f52e8e03d807d0ffd2e1602681de96ff02040b58b6696ef16ac284457d8afa018c5b9c1fb04e221625b4c05917092d760358b5981522da4270483387ca0442418c06304e207ea2bec4b70102132c1148113002a00a441880af017605e404b838b02b621240128b8100fa20cc400886101c60eac1fc837f0afa051a43ac5930a3520c625b8081099608a425a84b3058a0b24138883105e206c404b4833896620cc164827104f21faa419c1970fd120c625b84b5096602bc0648b588f4f20c43d383531065132e2598b72822712dc2598b5d099602045d1811310ea08a45b9c1c9042d21d6089823f10e92cae165819e847f12cc16a82710585044e5d18837099608fc23d88470226080c3de889900be010c03a830d86d60f52089cb73108e21a40898b5d0996087442b823300fa016c2598b65015213ec269852d16da09a45954113908e2d742658869043a215c1198ba308f211f40e98b8f104e20dc0dd8081047e12cc06287bd112a010c0898197032a1fdc40780e3061a2cae5bb82c2861b016c1348b7e8227017c259847d08f611e423882c9058a02f416a83ad075e2c5c13f830d02262caa5d1c4cb16ba088c4344b9d859609a41614b938306042a5b8c1671719133e2d585288997132c0598ba289971f545ae8b9b171e209c0618079173a215c5c98ba3016e065c0ca87f7101e057c071805916ca2dc45c180a90466211c0fd82690216142428584cb099e147c28b81a107fe051a5d1cb5d173612cc5d14b9396ba2e6c2598b9317472ddc1624b938faa2d745cd8b8f104e00945c0880f02be2e7442b84b7045e0704423823300b600a40618b7100f202ec0cb838b0fee22445b280e307f22e4a5d0c5ad0a2d2e763ea8b5d17362e3c41380c316e201e42598219042e20dc012802900722e04407815f011613b42658515173a0b1405d819707161fdc44880e3173f0fe40a34b9d96ba2ddc5cdc4b7173312cc1168231172f02145cc423f96ba12dc25980ab015e0b1411f8b97045a08c45ccc1c3042d2e5e0668894972b0e3c44a456b8b5615aa5c9c1470152145c5c8c5ad09f12e3e0c884b305b20b122bec51b0b2615f25c1c0e300b22e0a5c6c4b31717020c0aa4b8989660b225b0c47d08e20184031827f16c12e1e259819105ae0b125c2c0e301522e0e27b84f909f6132c26784d30a3e145c28681a1028e0fec0864b81832a2d2a5bfc10b03de2df628785930a5d2dee085806b0a1216ac2704b798b5a140a5bbc2d510e92dd61c7838689b313642984b6b8a6202a426c84fe83cb12cc5b541e183c200540f24b7396e2209c0bc84b3058a0b644344b7182f212cc0bd817d101e1fdc5b7c08316d52db60df81ee96d703b40ac4b698b5613da5b3c04b012d2d961d383a316c7223459c889096c312cc05b82c896bf02bc1644597838207ea26ec4dd0b2d2d76434824516b7036444a4b5985e20b125abc479008e01242164b5580ca0bec1a44b53802e2d4601481de969f012458b4b4d863a0f525a5c4b30a7f020c0ac44df8526152c26f859d093d073629f854a8397072c0e684849693113c2554b478b3e2d162d7854096870c641ea44db8b42136c2af82cc96831264261828509592cfe0e2802a8ab7137c2ad45b18ab6151e2d885468a87150c16784db0abd14fe2d8853e967b168c2a14b3b86420e521e6c4c109550f0e1e180b107992ce604383b306060e2a59bc4c109610a7625982a305392cd6259829c96670a9c25d4b3180ca0d12597c571165b164c2874b2b816a02e401541c5838a071c2424b2980ca0ecc1a24b2780ca12ac24b834c964b125c2574b2380be0db403a4b2180be034403a4b1f80be0dac03a4b1d81aa0b841234411882212ea58dc3f90f6d0e0e04382fd07052c661d7806506b60bec1a34b1780be034c1b4807487070e341d68382962b0ebc1b1834496270aac25d4b1189822c3e14384ac961b03cc0a944a1891e1282585c3cf07a200aa1acc33506b1) (ReplayFast.packedGroup 6 0x20d601988348f4f12dc3e0817302e2015c033806b00da080c3d38835906a18dc43047a7809602ec0598b39070e0e2c1c887a7012a2d425cbc4b703361f040b9815b02f2015c3fe807b01c60adc286859b0a32051c1fc884316ea211221ec43d08d12e06232884696f70eac2328b6496e708f442b4b71886207f25a5c2cb048d10e605d843908d113a602b84e90b1214c40f78009000a2dea274c05709d214445b94b2b87562d92418cba503e920ae25982b30d95204625e88568fb7205410a88108f8702bc06280c1102230543e247c1826e04aa3a2c5af0f811cfe1d183a70fe62ce43f8472f96560902389c0bf018a03043fc87c30d870b8431346b189662fca357c0e3030601f4147826d028a0adc354cba90a31156e2ad87128d27162429e468d896620ac5cb884889ff06fc27f82bd051e155e25e8465101d13fe2a985570b36162429684ff03ee02a421883ab08ce2d9210ac1c3042919f61c588608cdf070c11645738ab215ca2f1c0cb0b5e20e411a883f0bb70b5412345af810212cc10e82128b4313e4054454d810a132a2a5c15b02be1bec3e642158966021410c82148a832f4c0cf4533838220c2203c0570182022c0368bd109e10ade071810a850b0a3c10442058966081212fc0630b2d08160ca82c483af01f4104412b84e2073433781d7056e0a1412f81e508fa11c426f85a50b3214cc0958195040a0a02095c271039a019c15b82850256079423e8471080e2f7c1404407856e19bc0e6827103ae0a1412f84df0b4a1664299820583ce0812142c1e5010612dc23e8471031a2dc45cd828504f90ade0eb8271039a019c15b840702560a0c4158155810612dc2598241015e032c0aa8b4b01ce05da203c27103ae0adc04184b3031a05540d881af048220aa15bc271039a0adc0ef81e508fa11c401281c117020a0215bc083096e12cc0098051009a055c0ac818d02ed0a1614084cb163a08b20ebc28504e2073403384b309be16842d1855f056e075c09582830d5e1ac415982cc856f09c404181d5031a2dc45a58025080e12cc0e681e5056e19f4346854b05061a4a142c1d504e2079404181cd0966097c0c68b4b16e2009415b86b9080e1a34354854b050a1a4a203c4b70966085c11742b788fa11c413e8b8f10b1097e13881cd00ce097c09582870d85097e0e6827100ce04ac143828309661d142a5872e83af07540e6827100ce04ac14181e5010612dc23e84710966137c0eb85a1049e097c2d187130d1a157c16682af0502132c39f822f17e21f6a0ebc66f039a09c4033812b09be16842d1855f0b3e16bc2a6854103ae0754141805703ca020c134847d08e212cc1318c05018a178c16682af02fe0adc1598bfb05021c942ed873f080e02a427d859b0a1a132c3f380df17a91cfe25b8c1c8bc712cc2f1873f0e260a541498235041605fc29b85ad09f2101c0544c0584e207940e6826909661f8416880df0bc61c4c14a8293031608d46024c1d840e306e1148c19845e2f9e06582468257079423e847102562f9c13e4c178b5e1532604c5090b56140407c4c0180ae03140be819f02162fe65d4852297df164c29d4bc5815e091a138c27110011f5e25a8bee84e32f145fc8bc5039a11f42388c01178a09c460487d6981b01941d78bdd85f60d125e2cbc5048d2f2e29e858909e92f1606c880a8da71fec31bc0cb0c4f088c1204271839a200c1418271100209d606a824684e3200c0e687f904e205fc5e58273100909c640084b701ea05c440181cd0506189c5f286fb0ff602041348271100a1b4c13a87df099601645ee87ff1746143c11a81bd0b2618da369c1cd10060a0c33787fd0da6080c31cc1210f4509c640084b701ea05c440181cd0506189c5f286fb0ff6032c134827104e61ff43ef824100b606ec5ee821d0a1e1ffc5d18593046618de29d820a8c4f12cc31386390c6e152e12782b30a951bee04080cb04462f122a7cbff0abd07360e6854f05761bec2028c0c89af14f4006858909ad3056111824498270c842164c118026010c0bb8156981b0aec37a4c09896e12d408d811705d5301e23287f6971315142b185a909bd07360e6854f8966153c39246ad89660b54161454f880a1c7a0e6c1cd180e1bea26fc489093d073635682510a9e075426f81cd0d61137e26f886b1712065440144df89260a2426f8c0897df10341f084170ef1153e24982510cde2fbc149854f0b46152413781ed181211e46068c0b181f1e4c3c0c4050f0130363c784050efd302e225842a8d731af420286b897df124c24f859f0b5e15345f744df84a2137a356c6ad04a2152a604c797080a1e12603c4050de93016105810b18072ea429c46ad8d5a093c2a54c01850609f25ffc5a30b412e6e5c78b9a8cdf19d4202866e97fb093c1314bf7842e2132394c4b30e4a0ffc394455b859612cc2ad8bf697f712cc34682b30d251b4e3fe880508fa11c425987df050209b42ad86d297f30b54401455b85760acc371454b85260b342ad854a97ef0ad43694bf5849e09821d2c87b074a220a5f9c195059107960c981e497e3020c25980e702d2055a5f7c25105760a4a5bfc0c916fd2fb61d8846497d7093c26f4b1b96361e8a5d5c3b1017920ce02c88511756062c4194841874e0e8c4204be98966065c13982c8977b031c5de4be781ce2e025b3c0af0166)) (q (ReplayFast.packedGroup 6 0x16b429b87c1000215345d1820c8d1b0d54449467d963a09f2104c20902891966147814b04130024104455580ae043215ec0010a9a2f844088be102561f04000854d17460e9c0bc80570a6202a427c85ad0a6e0a3c1048be102560a3c3e080010a9a2e8c1d3817900ae14c405484fd0b26155421c80af016e06e42a6853103f609a45a582bc8b9702bc12245578562067a298c23516e5142627d859b0ade0bcc014805706a62dc419e44ff847e1faa21cc00109fe216c2be843910cd13fe43380010872139625e886883eb00042a6884d0f822e8c0de820a83e313dc054402d96ea21ea000c0bb08ca00040cb802d034f069c11d823d107d069e4238239110500b60d38001032e1f040bc80b300ae12cc0168847101e220c5b2807b015213dc2d584e103e2215c10b81c316a220da0f8c7c1101e01ec0bc805716ca02a427c85ad0a6e0a3c0df8208835b1f545ba8894805b069c000819703e206b40fa802d09fe1394101868c89ff065c25e882889cb0eac0bc805700f6065c0888433097a10c405d80b7016612cc43c884d042e00a41a641f58002065c3e081f3897a20120d6c1f10f8206b440041f182560eac0d38001031e05e402b807b015213dc2d584e1035a07c44098b510fb507c61d581a702f2015c03d80a9035a13dc2d584ed0002065c25e807b109a16bc41a87ce835b0eac0d3817900ae01ec05484f90b5a14dc000819700f612f441f88290415042625981091035069e000818f032e1f0425980c501821fe440d88170f8a208c2d78b75102a0426410828f00ef0fe4392400180021f040bc80b300ae12cc3ef87e500f601dc39f81090fce085c01481c30fc6080c5f087f70476069c08880c10e8a1fa20d3c0bb016e10c4219834d0fe104465b581f08213000405d8c0700021f94119873f00ee1f043ef807b02f2015c25e87ed178e1f840628b9080ef02cc25981b9037e085c3f3400188fa11c4084800100ee139428482af0502069c27f82af02121f040cc80e304da08e405d80b300ae12cc0f9828f022207d40f78431037211a410b8810822305e429885890a2204442008405011606b437b44ff8f82118605d8556834f09b411c87c102f202ec02b8203034e1fe440188010ff60b8410a87130b9613fc3ff41a7840609b411c81790176015c03d81a7102e1f0c3ed81bf051e0af42a985550b36164c296846103ee202441341a7840609b40f9828f0d1a1964170808b027e0ffc31581a70db919664258215105907ce25981f30d9514260008509103621ac42d82e10cb114260848001178e02bc40c85db102d139627282cb000204240578659178e142232cc0af048e216a272c077021211f423882af050213922f1c2b30cb11426123881689cb09b441582b303e712cc20286c883d70ad436441e9856a20aa03bc0bb00ee2e02045c4b30db60aec38540778002204c0848bc7005b12f441f400181161e9c000802d00ee09a4356883c80ef00b404587a7000221045e780770f821ff406281790176015c15b8c010a1e057c2c987c709fa16bc0548839046e2e02016c7a7011620ec000c0c50f8205e405d80b300ae07cc3e68873005a148c292859b0b261344272850d0a5a13f4000806b03d607a4400807b01c602a400683a305e619f2000c0c502f202ec02b8001000600bc086850903d602a41f283a30fa22182284c0c5017602dc02b8071069e1a341198bb307ca10c41a5885e805b1f340f980c502f2015c0cf815b100e142428785ab0b26138427e880d00d600b40178035015e02cc3e5885d0bc6218a406c0c50f8205e402b81eb100201ec0548863175e2fb4434480782f203140d287c100ae201c206880c90e71f3406287c102f2015c5a884e109ca16ac2cd85090a460694400880782f2038c200810c8f9b07cc13480c50f8205e402b86ad1006038c3e6882d16a213842d58509021a0f8443947cd8f82200c03d80c502f202ec02b82150a96212c0cf8b8304661494054859307460e9c2798bd910dd07ce3e087cd1002200c16a81f28f9b05e4062805700f6038c15b8c010a12143c0ad815f0b56164c0f984e109fa14bc5a8880705aa1f325a8c057040600cc03547cd8f9a1bec4164885851e0af2045c4b30596022c13482c30f4d20a605984b3037206fc5fb47a7833604243e081988bc70e4c04c408b859603143e0817900ae1e9c0f987fd00f60adc284850f0b56164c27684fd108202a44428829006620ec41e85e301161f1a442c7c10ffa01ec062883b0df61f1c41ac02f011507ce3e080af03e6091c40041f382f207cc062805700f60adc284850f0b56164c27084fd0a5e2f143e58807005e080c0354809886211a2045c15f01151b4e42b8215106d07ce0628179015e015c369807b056e142428785ab0b26138427e852f03e6080c123880782f202ec34681bf046602a40fb8baf086211a443447a78596066c3e084b702e62e5c369807b096e066c3e0817300ae05e436982b70a1a166c28c80e302b62e7c3d341f3818a05e405d805709d201ac119823b000a00cc34681f30b5e10c423488568da703143e081790da613a411988010b5e1ffa369c7c104061b4a3d3c7c102f2015c3d385930a1e0adc087880916720f9440347a78336031427388350f4d1b4e3698800906b12dc0cd87c102e602ec0598035106a0e1c5ba83911109) (ReplayFast.packedGroup 6 0x13dc10185ab103220b428f854b033d1f1e00081a709660b1416a83b110e11f1641880a88d1b08cc5b641a7834e21f406c802d00021a34232873f10f20194305c60b01791cfe3e0883f0def11e4238832b0ded1a360d3887d107e00b423c8471075e0ec439f8878834f069c29bcb2b073e11920d3c53708ca069a29bc537034f069c34647c3897a2252346c4bd030a01ec02b80a9005a12cc0d6813c8a6f061403d8057076a0ec41db888f108a222417c8239015213ec2cd856f0a6e1a3419e47a78b5a15e23c9c08501790e1e04383868e7f1f0437bc4490da710cc3c945af8f9e16bc426465981522e9c08644d78196132a1c5c0870715134e5b080bc8997018c05e44398fa616bc42a438990ae16bc3ea423f8162091209ec4f70b56138442b80850996211c5a886d2821309b4274402d821219640168389027a15f442d413d82121964016838900020d1443e823f10e100b632c8001087204f406280c1005a1e9c1a28b8f104504f609e810908721f0411b865916722cac0c3807b00ae02a427d859b0dee217c296808709a60e0c1d6838b05e6116c26b46f782122cac03d8187027a10e43e0823700ae02a427d859b0a5a196459c8001068a134c4444345810e0d12269c2370002015c259884510fa06fc21982c904d207da21cc1090cb20e2625e8869010e000444a8345875a036421c838a827b042400084b30dee0d142a6813d109a0b24162857d04d209e41658b8f0fce205407183e5180204fc38f434589a6042437b87c10cb2000425983450712069c11d82c510760b5441e4389810e12cc10b802907120e2c1d6821308e22ce423c84491656061c03d8057015213dc2d584ed0e7e1f4c04a845b177604fc32647c18226220a269c6f70cb22ce40848b2b030e01ec02b88571072213411d834509a6143400084b3059209a441987e717d2212a3d3c4ff16ea218a37bc65902120d1437b87458a9a20421a2c087000212cc05f80c1068a085c00d80bd075a218c2d787d28def042415781a70cb22cac0c3807b00ae02a427b85ab09da12f437b473f805e023a37bc08700f612cc42b82170052070c1c48837172a00cc04787d48cb304241fc865911211ab605882468cb3000425984bd10f60b1443782d510c114de218846289ff03043e544d780ae15bc19e835310b9001e2598085042e006c003410997da0422003c4b7096602141098217017a070c0034109821210f61fc888e8873007405e4109876a1192003c0cd04610006095800709661c940008007021206440c7828f0fda2f2443f40018176000423281090322153415e41ad851e1c92003cbe10212064400380c1005a06b41fc837e835b12f40d6437f897a2242016c87d0f9e0fe401643458f9221541fc8b7510a5042600380c50002205c084823f1031042600380c501821f144118b7500021534084881483eb088c5c2417980ae00cc0de84d7041d001e003812a82771fc4428887901c60a3c0a54007800215340038be1017604ec21e8113046e10e411f884a800f2f840008439027613fc0fa87c10a9a2e8c0bc805701520dfc11f853716721f04000854d174605e402b80a909f216b42bc84f70b5613840fa8007070221ba003c0bb016e015c1798007068a0d3c0364537827621b21bfc4f90b5a15e429b8517174605e415e8659097a21e459c837f10f5196632c8882857b204442641f582760af40c881f48aab0fe43f9453187f22d8a21ec531046a08dc43c843d110514c62a6884d10a210f429845098a621e9a15ec5550002153409d813d0f820af40cc8509022608dc27f8ba302f20fe43568b3910422da43f946ad82761f04000854d174605e440f8b690fe1155609f87c1000215345d1813b09fe05e402b813d057a06642848113046e1ab40544509887200043e08199047e04ec05d843d10d913fe05d8b7a857b04ec0cb81f597c2050c1fc84bd16c5050e43c8b3907f221ea09ec3f917b504ee0958143027612cc39281430e8a0e9c5f087c1000215345d1817900ae0664089813d015208dc2aa80e30fcd04f609e81430a1104f60a18745074e2f8409e85550ded050e3a282bd032207d43f683e510f60fe43b8413b82761d141d38be10f8200042a68ba302f2015c0a184ff0152066439f811289ff1d1415e84390f8200042a68ba302f213e42d68517028e038c27f87ec828704ec3a283a717c21f04000854d174605e402b81430a12155405447a7909a08dc4414555800215343e08179017602cc02b8199022608dc3f383e507f21554429850f0716164c17982fd0ae20cec1a9884e8a1313ec2cd850d09ee16ac28f8745087200043e0817900ae12cc0cc823f103214240cf8b9d056d14263a283a7000202ec05b80b307f21fcc1c5850905fa1fba3a2c2bd074e2f843e080010a9a2e8c0bc8057032e21344418237015213e42d6857903ea2eb443d41f58f8200042a68ba3074e05e402b82bd17c2220c4268237015202ec05b80b30716142417e887682770af409f813b03ea063c0c887130fd907d65f081f50226065c000854d0dee1cfe11b87e70e270f943b846f783ea065c21c8001047e0e9c3e0854d174605e402b80a909f6166c28687eb07ca15520fac15b057a0e9c5f084390f8200042a68ba302f2015c4268883103608dc0af80a90f9e13e437d85ad105e14dc0fa46ad89f2))) (q (q (ReplayFast.packedGroup 6 0x11f423883f9025610e4045402d896a01dc25b82e9005a069c0948344834f00b410a837e8333069c3db402d80ee06645f084b7010a12cc1098217038608c400d80010f5a031c01680bc833301dc0cc8860834f04a4437419980ee085413c8199034d0af625b84b502520ba20d3c0770002069c58d811f025509e61fc812b00022f32054c4fd0151085625a84b700ee0bb40d6847d08e20fe4095808b02420a020d6c0010f5906661fc8129025712dc23e8471096a09ec174808a80ef01dc0958461100904ae0958077035a085400087b1033204a44354215815e063c0a141f380b61aba0f4c28f04f106b603b812b10f602ec23282bc825701dc09580bb08ca0dfa095c47d08e204ac140807703320fe40d4808a825701dc05d8465096e11f423884b5031e0d14090827b05d60fe4045407780ee06b40f9880e80ef12cc03b8085042e006c00081e90f62034405e812b065615e2095c077040e07a42d78215105e00e441f805b035a0e943e0887b00f612cc0428217037221e417c843302561fb4071800d099a16b42b6833e8257000409587b083d306b42598077010a085c00d801508fa11c41c483b9040a034409580bd050210f43fa889503d21c0a269c36500e910f6068834300e90ee606c83af017904ae03b8085096604ac10b4389896601dc0428217003606b41a280d1017a0ee423d8015162e0f521a2c001097a1ef20d6cbed101611941db8bed10fa2fb403b80850966085c102812b111e11c423e828117da1fd41fc81ad03d309b442241ad8dde0f941f0888a8257009400d847d08e2048413d811480ef00040d6827103d204ac03b87b101a221ac094814380021ec41958065028621f41b18075008a010c5da8be50c8d01de1bf828f096601da095c1ad04e204ac43d82bd87f213ea095c1e9035a09c409582bc859318a415a8632857b069c02f834483d30af40d6cbed101604ac0d681e900ca0edc5f681a701a202f443e84b3051e17720f4cbed08fa11c4140887d17da12cc14781e9059215541fc8843110e09b41f286c88593022c0da84f683d312d420c843d09ed069e23e84710502000425987a90f421ec458d81a6835b11f4238828100021eac426885310721f9c02f80d104da06b41db85d5017906b63f3885107ca0fe4377412b835a09c4164811d035a04ac138838906560b24269881b028621f41b18bb903d2191c0af87ce89a709c425e828f065612cc4138531112a0d8c5dc81e90c6a057c3ea438985920474238847908920b2425b84b3071220fc43c87c10e7e10cc396813f176e19321c4c061068b12f42388479089203441c4834511290e2625e8898868b0db422a8b5700e90b2600084b30f620a3c58d8724825704ac08e8bed040904ae095846484f30fe427b420580021ee20d6c1ad057907a602180d100c201d20d6cbed10a904ae5f6885502561ab209ec3f910dd04ae5f684b50832000425b82eb0c72000409581210f6104ae000828f02422c6c27b40a58b26141a034c2050d620b5413f402d8762218a000c0010255001e2b584e0800300040168007017e0314052813d09fe205c4318081035a0b2442f867500d207a43aa41ad87622e1c269413d814a001c062854a814b06b409e802d0cea01ec0168007014a06b41c480010a12018c389857904f20d1443d83810af6166c2b782f900ae01a419d83df10fd142601681ad071213ec33a81ad005a001c13c80690eaa0d8444044fb907e1f0423c847108921b4c43c44f98ac61584168438987120a3c01684b30e4910e608f8280871306b409e8007018216bc00380c1035a12f41c442798f8621f20f4c36110cd06b65f680070182218c43e8439051e00b425a841309ed022e0f4808a82272ce42244007822600b400084b310c609e40d6857d10760b2442f83af000e212439286750522080c42c8be30d7a1e5c272cb8904c10b262be883b0dee21a213cc113027a06b60898bed10c5069e147826d0d9504f6272885a822714dc0c381a70a9a018c016807b0002015c259813d0a122e3c16282c9059609a413c81ad08ca044c27c8237015213ec2cd850d0c16175a27cc00110aa20543f380d901c602f4600808102be1f220d6c07b00ae13e40d68237015213ec2cd850d0bae0ebc3e245d780ae0adc3fa4509827a069c2a68063005a00042eb84650e26142415e47138c1621f2284c4b30a11175e0d684bd0af321f41d78878835b06b444a83af111913e642a83af10a106b61d883b7111104f6016813d035a119427c41ad827a069c00084b3059209e401681ad09f3044c389813d034e000425982c904f21534016807b00ae1fd43f38345046e1fcc05483810f4e13e20d6c3b10e261fd209ec1a70a9a00b403d800100ae06b4232813c8a130a3c2eb84bd16b602f20d6c1a70a9a00b403d800100ae1f1c09ec509015213e42d68579027a21f41a2838110f504f603d8057015200b425981ad02791f1e25983b110fa06b442a47c5856e1fc21c0c2f907011c6e3c584010ee113de259872108021c6a09ec4bd0279069e29b81a7005a13dc2598001058a0b545b088710c17036430544f7830e069c2598001058a0b5427b886d075e21c22a5c00109660b1416a8b8f103113de3e381a7022612cc00082c505aa20f400081a709660b2413482c505aa0b2c5c7807b00ae08ec21980a90f8a) (ReplayFast.packedGroup 6 0x294006462185f6084a305c1251279175e0df84cf0a6a07bc0eb82690b3507360a281cd03ad175617d83468b5f032400085ab158916b60ad80f88b5710440db45a3875e084a2cdc28d0581089e02680c9044e05b404b459982f6057401884b48b2f109c0f04593884e0e4c17d83288b1b06f4019858c8b230574070803109ff13fc0354039807206f42c7c08d1796082a180c50501f10bfe18082ff09091636105853917a201aa2c5c129148916260b0857c8b0b04844c64583824a083a2bfc411079515f607081e48a5f156c2978b2d0aa915ee0928a448223016c0884579891e2faa203c0c3177d05e603e817883cb08d40f2428580fa0a1203cc079080d050e0be814289a7019426943b980ca0ee2295c2330a5501ae02b806a80df015c037406d80ae01b2038c05700e1051603d814483df016c0f7408f80f2023a105c07d0415051e03d8146829701ec0a5433d80ba0cf21bec07f06f90cee02e833a829301ec0a441f780b607da086c0590219043e02c810e82170164085437b80fe0dea046c0790119083603e820c8aef168c2c845498b461522268c59b09a114162cd850483e316ac0f844c98b5613222b1c5ab0aed15862b185608aa3158c2a845458ac615122bac58f0b1915c62cc85748ab315642c5456f8ab216122b4c5590ad1159e2c985828a4b164c29244cd8b5a1332293c5ad0acd13562d68526801b135400644d189a20032266c4cd00191326264800c896b031402b84b48ab7016c346455581c601645c9446182f611822a9c497169115360328b14813b020404e409b8102026a0fdc06303f50e16043838483ff018c0ff41fd80c607f2100c0630401085e0428216853312cc14c434780ca0d1a08ac061022902660408098812f020404b407580be01d214fc4b3053d0a6e259829a852f12cc14b454b81062c320a9c08302a50546041815082af020c0ab434980ca0d221a5c065069501a61bc80688a8300045d8453d86062ca229bc047164114c606986208a5b00043de452980021eda290c0010f69146e00087b28a2f00043d5451580021e92287c0010f411436000879e8a1300043d1450780021ec2281c0010f75069e0d38a8689ff138c2d6850301f113f60908aac89f72b9c1b18ade89ef047c55644b58a8201aa107c8a702c222720d3c1a7139a28dc533807b030a0a3c11c81bf041e14f42c4851d14fa047c4f7846102362582230c07b01c205740a2443d8412067a21cc43902be057448e4439925a05844a944198242273a1d2c121023225a21c4c9f302ba25a20f2c07d030a0a3c0f28144841301f429285210b2616b429d851704110e062628b3286ff25bc1a6c12715590d160948aac867f166c28682b6865704a453542ef8252273a15bc18500b609b415b41a7834e2a1a176c3fb03410b9e02d82e7069a138421885ab0a510b9e0358071006a0d3c5ee8ada84f304944b741a7946e069c13c42bd80f6056c0b58145050703844a34279939a08e402d807b030a299c14781bf041e14e42cd850d056e2642138c2f3067210c41cf8a8f042701941a641e5841e07365f7851a834f09b44c8415981ae0f1a0aac23900b606144428b6d0a5a166c2a9413d85de12e4173412b948a0376136899a80d300b423e847101ba079403440dd84e200b45c784b507f2105c38d40778b561452016c02d026e11f423881e500ee09f40e64077827a01dc09481ac80ef04f442d813d10c204f40958063096a12dc176802d035a01dc093815500b2062406e80af00ea0d3c1d181590fb2209406f83e10505056625a8417096621941f0840d0e6e0acc38e40dd805a04f425b81ad02aa062402c807700c6020c2598b8d02b205dc06e80c700ea0d3c10981a704f20a0e086850f0b2615c44318b1706c6207440f82f7067509e61f088248427018c0d4c39f0179069e0aa813d0fae21920aac13d005a07943f4414381be042a09ec12b00c600b40f2808308fa11c4259813d031a0564012867d03f504f6095854d00c600b40f284b708fa11c425a813d05d609f40aa8597183104f60168137039a050c068813c8287081406c813d8506091a09dc0010f5d04ae016813703ca11f423882810399022e068824680ef011404184b709663042016c271005a21ac01681a700ed00b603b812b005a04a408e847d08e209f409e808a805b01dc095802d057904ae0d6802d80ee11f4238814303d20474094827d025601dc0f4812910de00b403180770a9a050c0f4847d08e212dc1098279045e010c08e80d5025209f40fd81b9040201d404081a909960e7c1a1813a84f3035412241e981aa07a412342138252084a09dc235030a00b42a68ba3050a14f42c4851d0afe0fe41c0813a842b063c05e421380c611f42388597023a09f20f4c00105c21eba0a1c02d00ee00042a687ab0252212a03bc07710b600b40a18745096a0a3c20b872882872fb44318077800201dc3d8887b01a20fe40a1887910fe0f7c3b8407780ee0dfc5f6888e80ef00b40f4834501a2091c068854d096e12d417580770f86084c117824484270344031847908e2010c03a828306da0d8c21f820083d300b45f684b5083215340f4885480ef018c1418596805b01dc0168800834f000409487b0805b00b403b885a8333017c0238074825712cc147855a805b069c0168001033100b601681a700ee)) (q (ReplayFast.packedGroup 6 0x224093843904161a4c27a808d006e00ec4b88b4f12ed08260b0812312d1052611981bf04120bbc0a4892d02f6046421c891d01c20734146893d04e7065c16a8273058105260cb8233037e016c09089f302f60522177c5db052208cc0df820b0a722ea44cd80e3021a0f84563429182f6060c4bf4209823a08220a1c19105b208cc0df818301c6073414682c104d2050c2aa4209832204a44cd8233037e016c0c1893d0293017c03e8081017a0e7c5c84039814a00e406880d9121100e6004803913a622e407bc2ef01ee26ea0a1c50b1786082a07bc233037e082c29c8ba901ee10644be40f780b609b40a1894d024e273a01cc009046606fc03e805b014a08241a2817906fe05241198039074a288429b84fd046600e40bc81bf134a038c0e68291069a269407189f702f225bc01b80f715d22ddc27d43a5837e16240f983a486ff022411981bf02be10e446089f7051e075c29c8ba9056e04644bf4345837e0ff41a288f30b1207cc2bd4345868a06fc2c481f306fd0ff60448233037e05841fe88f3041e0a3c0eb853917520adc08b88b287fb0d1411981bf051e075c29c8ba9056e0dfe08e8123128d0856095855a8413002411981bf00fa016c1bf821502f21abc0a4c8f311820a3c10481d7034214ec5e188750b420ff40a446af80121abc27e86af0d92269227dc10d07c613ea364c9f701c605e431c8ae88d7b0b7412446af837e07940f980e1074b0e944a38127133515ee4598117114d0eae55681bf03ca03844b4437f801208cc0df807d00b608540bc837f11e60a3c0eb8bc30b420e7c1d58465121d0dfe0bc8233037e01f402d820b178616840df8233041614e45d4857b13ee05741bf457b873e0adc232845f136604845654215801208cc0df807d00b615ec479889d051e061404081d70a722f0c5d485a1056e0e7c4598061042915ee0048233037e082c29c8ba9023a04a455682b7133514760c28183134905e60c2817b13ed0026052800901b2297a004c0a50a3a002201ec0d9078d002601e88c902f224cc060802f145e270c527857b001213b40464241859609022bdc9c302f224cc0af816113d215ec4ad4179814a032c0bc851d8bb629120bcc179145e270c527851d138628bc35789e9149e08d40bc803d11920314147843d059605ec10481a10012138405280cb00f601b435e862714111af61a7840b00ae06f40eb8bc30b420e7c1e58a5e8d630b641234179814a032c52285db014a056c4e186af13d205744ad803d119203140bd86fb141229140198a2f037a015c03d8a4f046a0a3c142853917862f442d0806d02f2038c08d898882f30d3c1cf8a2f02f20bcc1968b3114b51abe0528b1d1489162e00484e100d61476001800503c90026147823500ee14d4106800903ad08361478185028900f64e180a5007a291449980d1145e08342ed8a4e841b0834093895a841b05840708235051e06140a2851d0d26083201ec0a5138628bc2c589e9148a1abc01e8a4e887b05ec21e463785ea0cea01ec2d501a201ec0218637024e048403a8a0912b626240de803d01c2016435880a30416297c29c836306d2134452d82f514ad1ac64c4895b02ba0384530817b0c711abe147823502f6010c093895b01c205740e681b9037a282411181de814b029453e468d81ca045225ac19700c22eaa201c431068d0c06017815f0969069e03a8ac906da2b12052c1a7014a28dc4e68a67127208cc0df830113de057c201859b11ad100e0938939146e08cc4e689ef02be030c01c8961006e28dc119817b037e03840e6829100f6016c15780f716ee01dc0f881470806043409089908603273449c812911ae0c04092896086030584070802f01820c04278808c8b3700bc060858e89ff0584070802f018213fa16bc0e302f609c631a8a72844f034c59141a982c203e2052c1a7055e02040528529146e273453388d700b606fc119807b044e27bc0bd80c515320334138820314262a742cd82d7132201840cb811b12c203840ae81cd052203dc0d481f08b37013401a8a8b0726109c1b383290052078a16bc0e3018a05ec03d859b05ae01b42708b7703e21324086839f05e60cdc5988a8e85af01ec0bd80e30b36284c16b8a9a8cfb0ebc59840f78a02147c07b819f0b270984297cb450aba0b3216bc35706aa2a2c547804d0b2509c6062817b00f60b5c03584e316f209c44c8811b12c203840ae80f884e301ec071827085af08cc0df805b006a2a2c105852b0a722f0c2188bd10b422c640388333151d09c611981bf00b601ac27084cf03e213241388bc0844f273403d8a67046606fc02d819101920b5c08f8125132225840c180e300622a64297820314262a7411385ab02b60734146859b0afe0ebc1d882c1151e2a7c1f28269086604345be81f68b370d841b38a8f15362a2c1f182f5021a2cb4006452f83062a6407182d7032208cc0df852f04d2166c03785d709c1166e16b81910cfa056c2cd81cc8cfb1a34027867c8d1b032404c83930cfb2a6c1ab8a8a878b0ebc1e2457f819215fa33ac0af0589193617d8b308c8f00a419440a5818e010c54c8a37139a299c02d81bf00f604a44f7812712c205740708b4f00ea2a2c1b1803f014a2a3a31cc40d07c206845fc810c8c6b0da41b18a6f14e200fc1f180f90c6704345bb85008c5300fc052c2f501f2) (q (ReplayFast.packedGroup 6 0x214c5068109126a271c0c2823900b625740708161021e0adc4c6807901b229ca03cc9c710a62834084893512ba058403d811f13da00bc03c808d069e13b427981f10a4a0e7c0d08a7308160f2a087c02f18110426065813880d7271c5368185047204244c68155126a00bc03584e309de02340b0810e82ab29b411c89c7030a04244c6810f04720614084898d02aa0384018806b09c201dc267814502f20ac40f781b9037607d45064179823e16644f64155823e27b40ae810f82362572038c039138e0294466807114d603440908127021e26344ae89350d62060c071803702c227b404684f109da13cc5d480770a4a04341768146821f049c4ae80d1074a27b40ae8121131a010c03a82d714e901c60528039119a00245368a6b138e049c038895d126a00dc0b0807d0a160adc2c2407d89de0232038c12712ba03840c280d1008604840948075131a27b453a815d04e100e600480a5007201c403e89cf05aa276c06ec0d9048d01f611981bf00fa043c49e80dd01b22b1206ec24705b203744f9410f8bb603644a280dd01b20354500407d846601f427081bf069902a60308197017901f60658b5117ce0b5460a8a1c80e301c44e9807d02fe06244dd808992fa047c4e7407d807201c4052800902aa274c0448927005e08cc0df80a9139e05e411981bf023625f4136820b069e08cc0df807d00b614e45e18ba917ae168408781f7073e0cc4218834b13b105e64dd8927046606fc4a681630b3502264e989cf124e00bc11981bf024a0224054c06d069a1382044c9cf124e00bc4a68089069e08cc0df807d00b609b406f810b0a16144459684cd09b202a4179832d03ee0e7c20189d882ab274c065815502fe26ec0bc8203137e1b0c4e7417982fe26ec0bc84e116a201ac4df80310df605ac4a64179846606fc26785350ab60ae40eb41558196274c0008155137605e410189bf0272273a0bcc9cf046604244be81bf02f2083427084e7099e14d4292855b0aae075a106c06b0062046c4a641798466056c37d858d137d05b616e84ba82ab273c065815504061b0c4df415593a608cc0848089823e25f2038c009014a01c406580d501b22b9c11981bf051e075c29c853b175221d415b8089041a03844bb89b102362b12044c43904e624840af897e80e301c40c2817909ee1472038c039001201c41018233037e02940448155155a24fc0b680dd13ed05b613c81610b3505560528009007201c41018089046606fc14781d70a7214ec3498ba910ea13d415b815502da0924139820d0006046c046893c84e7046c1a2893c849324844bf802f066505b621c820d00060384046891c82ab002411981bf051e075c29c8ba9056e029401c8071040602240a08117024a266a0a0c141023e055449e4141924216244a34089800202245108aad0273088c09c86bd097504e61718248811308cc0df807d00b60a3c0eb85390a762f0c5e88ba910ea14942d082b7011204e40a0820d00060384036816d04e60b2c313834f073e278c0d0840b079628a2139c28f087a090608d89f282db254c4ab819f044609020a0c15b0df628744f1815d0236255a09cc0010272056c0b6820d00060384036834f02d60e7c2bf897682731bec08f8a1c81130a3c4c186fb0446056c15e872f12fd01c601c8009046606fc052808900e206140bc8273127e00bc03584e109c614d45bc81d70272050408b80f912dd09ce0c28179046606fc1398b7f12de0384018806b09c2138c29a8b7903ae04e407c4071814a002401c8089046606fc173807103ae0a3c49f802f00d6138c2778b79060225bc08b89f70667057c0464071846601f402d853917862f445eb85a100d601c45e0839f006a00bc1a78333086225042ea894285cf0294004803901120cdc5568337046609cc17389f70b22046c4b743398b620b32173c061046606fc03e805b16fe25bc070803100d6138426781f109922f041cf82f306720b9c56f4337846606fc03e805b051e162c0eb815b0a722f0c37d8bd117ae16845a8806b00e22f041cf8035069e0ccc2188a250baa289a180c0e1035105562c48968811308cc0df8089134a0a3c2c581d702b614e45e88b5100d6260c01783fc8113147411981bf09d209b40aa89f7011224fc06ec15f0b350226119851d09d209b407180dd14420224313415584661474274826d155a038c06e8a210112189c49f84ff04f1037611984e904da06fc03e805b00662d442708b77099e07c4264810d17820e7c17983370862084c56f4089859608cc0df8089134a0a3c2c5815503ae056c06e853905c22f444bf8b510602260c1fec6fb1241022611984e904da2ab417182dd011109ce111858d1441022600084ba807300240528039011209cc45c43a581a21ac2139c0d104e6091a148c6b1137509ce16a89ce811308cc0df8089015e034406580d5113a23040af817b052222cc472811b04e6229c14680e103990a460bd8233037e038c0e6828d058a0b54472408981120a421bfc8b311ca0bbe08d8273114e0a340eb853b10ea118408f88c08523176c47241498b06050a044c14901121ac4148819702420bbc08c816f06fe05ec4f9437f8466017c0df807d00b6082c2dc8bc3017a0e7c2d0434d8a6a082a177c12106890a463588233037e0a4417783451336038c4f98639158d0d160af89f285df) (ReplayFast.packedGroup 6 0x17c00e838b00d301a42944403869e0cba1fec41d085501ee03d840687b3109c05f43ab968a099a1c8c44708e6110a198c42706610e2604a839c814b0bd4052437f87ce16f219fc33f06fe112c1c4437f87220f9c1bf433f867e0e26007801b03c602b40328061048e0eac1018a11130228541f1838906fd0cfe2258451067d0eae056824700be23641c485d303da184a1d2c2f506210e7e1578280872317440f6860e871302e4056844f079509ae14385bd0b9e1714101826d04d6164a1bfc5ff0b9e07b42de437b896604aa1b9c2cd0ac216d20e6c2ab03990d360568246868b080c507433f8b9a07b42f6433d80ca018c19bc41d08890cce0328a7a8663003c00d81e2865f02e405683ca865b11fc24181d286570a8c14c430b85ea0d4419d4307802e0074011802906032c2c1ec42f387220bbe17e838485db072c0fd42e7854a12ea0a5c3f902950b96185848481e303c408a42df82b60a3409f8b8b11750b66063807483cb0a840f241b580c2017c0da812c85af0dcc2d1837685ab06443c94295883a0a5215fc2b5059d0af64638a4106a6290a132c0f504c90ae626184ac856f0c741b94295889a10a2148c02103f50a3e1df841a850725444a5815f123505b6171816c84f30204042822c84e70204042822e84e3093413142498102020c0818174848308b405582468467004401081e283fb15140fe422587960e6210ac16302ba24a20fec5a9093d07460e481fc839f073c0e88484841f05fc1558098841b03641e4409b8196087404d420b892212fa104c56f09d507de1fc837a83eb00fc07c405980b219620a2c0df02c2060c0a286a9021907ce02a802a83e3064c076811483df032c04d41e5857e094c14b41cd812a05da0dfc1b50986105a0d3c1b5082d068e26184ba82a3039c0a8418986320f720c2c47f085105fe066809a82f3066c20b4155863a0f720a4c4c50825050e239842c8283153c167413982060f5a095c2a30975042e12782948213013c04c40bf80a2078a052c03506a60cf4003806c813f02245498357151102261a98355151901f6058846480e30344035c049163d016e11981bf0b1d00e61838305090900260528039017e002402d88cd018a27b4429810e80b7002401c80a1017e016c4f680c3126a29cc035812714d501ae4f689c712ba03840ae8a6b0086048403a898d0c6a29d202dc32b001300e405080a3017e002405281bf00d6000406280c100b626ec4ed892700fa01c44a68b7f02d6089407b820b0b5614e40c8818f024a2f5c10a89d280e301f4040803100e20b640c883b90bae2764270806f06aa277203ec001040626fc08489ce80e3274c044826d01be156c5be810a80b700e403580c1018a028c00480a500b624b44a2860b00e224fc16c80dc80e306fc14781d70a722ea415b814080b700e403580c50012029402d809f00e201f416c819116fe05ac09282250b5d027e0008203013e2dfc1118b1d143901c602d803900d6031400481bf014601c44fb828f03ae14e45d482b7048225fa038c1bf041614e45eb855b022e04940958aac80b700e403580a500e2016a04fc9e3021227ca038c0c500e201f650089f305aa0372038c0bf0d61016e01c806b018a00240df809f0142028c02d80a500e227dc4a98a01051e038401881d7039a14e40ad8bd117ae134437d82f313c6080c0378bc1069e0cbc218807913fd01c60358001001206fc01c80a101460294038820300fa2ab44b48a1d051e038437d815b039901f603e80e1027204245104139837e0a3c0eb853917520adc0f2815b0df6047c4c1407d8212255a038c03900d6027c0518009014a01c458e896901c200c403e8aac821f091c07bc2e505be12ea03ec1bf00b60a3c0eb853917a22f5c268806f17820bcc1a7832f08622af403cc3af068d01c60df8ae7051e075c29c8ba9056e26c408f8ac480d700e405f8009014a01ac45c80f713a601c449380c3052101c64ed8043017e2c8c4ef406b80720024052806b00e201e403e889d01862304472811b029222ca03ec1270246043a03cc07100f2239416a80dd121101e60258127017e069a038c1bf014601e4038820f113a030c460814306fd01c6038807d021f24f406189f280fb01c408e893d0412050c4cd407980f2229c47280a3014203840df82ef116601f45d4810d07c2242a03ec0a30a72082a03cc1bf0142028c05f80430d6201c44f98075158a0db44b4824702ba082c165853b0a4a068c2068b0480e302fc2ed406b801200e4035807111ca028c08c807c80e3028c093811b021d01ae00481bf0072028c035807100f2055409c83aa82ab055407081e5127e030c4fb415592a6030c48e4139837e027c05f805b0242010c03a813912de03845738b4f06c62b6c3148ade827306fc0f9828303c901e60048039014601ac1d58009037e00e4051806b025201c6479857d114d01ae0df813900d60a3c0eb853917520adc038807902420e2209cc13900fa0474472407d837e01f209cc11f0252043e0df88f311660a3c15b8c0303ad01f61058539155a0cfc4cd4079914e0574460407192fe05744a3406b92de05744fb4039814a00e40358a6b05aa0374539406b807229ac01c89c714da00240388853014a01ac1018a0d021224d403c810f00fa0adc08d898c80fb00bc03e850a821f057c09289ec80f3))))) (q (q (q (ReplayFast.packedGroup 6 0x178c32d425784aa095c0154575856a0aec3304345812a0e620f5c2b303d503ae519834511a103a607480eb090915b62258497088909ee143827a8ab7093c12686cc8ab30acc1054557875616522aac319077e0f741ce816b0829153e23a83d48a930f3c2a1c31507a909fe260827e8a7702bc1634539892e13045a4428f89820a3a1dec3c1077a02f2079c42101e513be2778786876b0c6427c42e5876a0b941c5449396f215b200ec493003908960408087015602d411245218a220a5a28ec5210a3914a60c283d48a4310041ff86b48a3b1aec20286b685370a6414d80850a21146604180850535144612c825b005506be0d78177018e04b2287c41f03a51326264839a8a0b0e6c280c0cd079513fe246848f0de1106620c83ff0d4113f622584ae897f0dcc25f44fb888a11041dbc3b71661139612684e4883310643c54407880e128a27cc10307b90fb61f483ed0e9912461ff849089ef126c211848489eb10141ff877a89e711fc23a81f908910afe0ce82be80ab015402883da89b7136c24f44f183f61122277c4050ee913b60ce84d885cf12cc173448b83360b42184c48b093d0986126826085cb0c2417244e9809a026226cc2b50879134e0668098870b0eb41c244d1892e1122267c0b10715133609f863a89930e2c1d6839c894302ec163449188021db20d1c2a7034511be1f683eb0ef1042e09b810a88c30abc1374447898212ea221cb8917f903b60c980ed02a510f62a18270886b112c20e840e883310143bc440f892e10fa203c3ab0b3d100e202877687b3005c0f141b5836a04ca1e3c4490882113c598414182821282192c32506ff0774216420b88b6082a1a6c0190b85085e0e48216867f03140d0433388c21242198c1b3082d0a1611a828485730a2415c432f81a2134a179c4b302ae009c5c580bb0716065401642d980860b62171c0f504cd0b7e1ea8475095909fe1df841284d7009400981e2841f120c13f41b58d1a04d20a5c91308862c020a2c04306da0b6207cc48505fe03ce211802a816f03cc29f408d81f228d200ec45b097e16cc2a4857704de11bc21a401980320234030801d06aa0d3c02f850f136a0b8c4c9401d80c2017c287834f116a0b8c4554019803a03d4030805f025a007407a8145036a066c046801906aa052c1f280b70bbe128c27c85a8816f02dc03183e50c0a177c14385cf056a0b1c1358a52828b007400c808d0062037c0a580f5016e02b4030805f028a0f94047850b0c0a04b45bc82890b5a06da0a2c08d07ca007400c808d06aa03d4030805f0bf6128c09685a7033602862ba840e80330234031805f041e0f8c0508447119600642fd83ed029617ec3028289050e0cfc1bf4019811a083c1a8805f014223f400e83e301ea02e405b806100be00642fc812d036616dc0a982df1176051444f82f305c30fe448440a1803a083c04683e301ea018c03080a10336100c20581b50bbe0b8430283d708ea120c19782cf055e0a0415a85ce865f157c5ff84de85c30f8c06f849d07e616045bb808e841f007407a806100be04b402f8911011a00741a780b9015a0f2c06f80b7015a017c00c800f0816062c1d383e5011e144c0d985590b6e10240a988bd02c20fe4450890b071e02620d4c0df011d052e02f801d01ea03de0308130811f062c1f2810c811b0074030808d00be03d4098408d81ee023400e834f00ca052c0d48a91152a019402f8521041e24dc0608063146a023c2718b5106622842047c0c1006213bc047420f817202b4007857f0726083a0d4c01d01ea0f720a5c2e1069903e61018a1081ef0074050c0f501ed023600e832f00be019403080f5016e0064046889b014222dc0a981670259028602f806500c222c407a808d1136037c05c8183021a142c5d080a10b6e17e41ee813f05e6052c48040a180be019403088b101be060c086850b16f22e84046889b0172056c07c8147007e23ec17983f91201023602f806500c222c406f808d116e060c31981a8811b00dc02f806500c222c406f80b70032054c0ad80f90a0214145bb84f1021a0284046432f80be019403088b107c224120d4c03703510b76282851881ef017c030812c813f11d41eb408988fe0f6a00ec05f003a022421e80f7013e2444199805f07be0cbc2fd812505b90cce032805f1205027e032809f15210cbe0928414813f0d545504089803a0184197809f06aa264c00e832f013e0d54552809f003a0cbc199840306aa25941f2834f017202b420383c707b2022204fc01d00ca01844c7801d065e0ccc201834f017202b4032895f013e2a4c20383e1152a0f641e34411893e2d1c1314333865e0074540835506650cbe00e805f11a2100c00e805f11b60cbc00e841900ca017c46a80ad069e02e41e3840700be0f7c1a888d307b3006c1ec839304621702203c4b9080d0cbe00e805f11450b8e056832f01ba0e0412240f780ca03dc4ba835512f103de02f88a8803b0b8c00e80f708790b7620688c281ef0b741a6401d897200741a780b9015a0f2c20b80f701b90b8e00e834f017202b4030805f05c610f41e58411026510f6032843d157e0d54566444780be110c48942e3888e0b8c1a6449195e60d5c581446186a60d5457e4447803a12ea221c355160d10f602f88e68873241c1a888fe8833017c46e4407824a105a00ec0b900c6) (ReplayFast.packedGroup 6 0x177c030805f0592171c10782cd0b3e16a42b082d103362d1413180f502590b3624f848d0bfd0b262ef83090b52158400c806500c6018415bc2cd055e0a042418b4c851f0064032849b051e113419e428f81ee019414782870bbe185c26d848d0bf90a3e031806500c20abc30780190b1a113412985df0566176200cc0190bdd083e0318061049611b41674065851e006410785f10b9a00642f480190b7602b4032806300c2091c2f5856d059217b2147c28f09b2019402f82b689b30a3c07b845105150a3e2fa84d901ee0a2c14785ae89b303dc092818902aa17d221ec2ab012a08c21a6c3e513250b260f68985146a0f8c51d40b9815a091c05c806500c2116c2338748841f0b2407bc34d00c6018421e80f7041e2d0c2f940f7887a171402f8061026603dc0cd80f50bbe13642e7443d80ca16b41f0858e869b00642f5834d00c2018c10780190bf2179a1a6c0190b9a177c030805f0b0e0abc0988133069a03d40cd843c8b0f00642f485df056a01842c3899707c62ac23a2c7451435161e032806300c2161a3aac49709591d4622d8a848e93265454b83e3154d161e2c389a28e8b10cc50f45e18e8a26a22efc5df080a178207bc05f01ed14a6228831d0a5103a624c8b0e80a303a41e9805082c3011403a415f8e9205840af89548e931b0c0ae892e852f0a8c14b474587ca0f84571473f87be266239bc191036d1cbe02381e28e5b01340f140e387c2038a394ca05081a2c1a020cad70082292a2d3c3e30b4d1c9659780e28e2703641e5448187be0f844d1444988ee120422043398072112211cc5f908fe304a09fc13f047109be158833904dd1c4617d83d4821b0044086470f851604ba209c4b9082518ae315852285931274145425184a20b22315cba901c5094615982bb0c5508e61588250846b08e411a8a2c8af705742bd470d81de0bfa0c1c0fd020a00aa0bdc17b03051b8606c86e08d9f0a1c36744d78102135a2d9c0c10b650c2e1ef830a85b7057416d46d982d61b62073c16501cd18e60c98b6e8213033408443c7892e0f1a27bc25509ed0ff63a484010ea10e6629e8c0d07310d6e1ad83c480a3014459f4183818618e2071c18301c5083e23a820e86530ff4194835506a223f21fecaff15e20d5c48141078982104a07fc10701fe03ca19bc497066e097c1fe4703850e1bba346c1f903a503c6078868d07ad0c4e18983d48def10746094141856209440ae81408ddf113c59246e187620f2a309c17702de0a9405b403980722cc219dc3a7081a0f7c19d861307e107de1d181f68dbf02ac05981b689a7012c26940e781ce1b760c681528db30324369c04b01311b460f586d88d9f126425746cd855605c2365c3bf07391b263b784010f1109f623a848304f907ce03181f2848b0aac0a68b35043e05ba10ec3950736033404b40cb8196087412241f3838207ca362c1c904be08ba361c91f12321efc48d816d01b91af61d884668d7703645d546b786c219f2279c25509e613da35ac0c500d915be289856f07e11ac618283da85ff065c08a41f385fe07ca357c35f0cb105461eb813902a10ca657b835312210a0e19482828d531aa436f82bb0e1d1aa615a82b30d9d176e2ed82b505661b42349c6dd05761c320cac2a30329002e005833a832b0a740ca82968cc30acc15a86cc8aef0ad42bb465b81a2196602480748b83020404185c08c8f0c842c9463b810a020c129829c886b02d423284348c73057c0d0422b848e08aa044c3210112304a1bfc32706fd18d611780cb013118ce20f81db182518a619080950992040c1834627843a2ef2309c56b0b01001e00385a682130e4c0844611819a031c1ba460f89360a02305c211053917ee00a86468bf30c841ea45d191ba28f41018a168a4300a4010801b002a0a9429042fd89ea0bf401643298bf20ca42e845f982c617422f1c16302ba248a2edc71105761b82137c49503da09ba2ebc3af0695175620980d7082d174e33e801700e91746495815d12490ca60b089b885230a4405e410d80460ca2071c0e30219170e0e280be8b830aa40b9450981ce054a179c2f30a1116f605481328b730f8c1f845b786b630322d9c02f00d90a4e00985b284a3094414945b3804e0ca220dcb4f0835161e521826d155515f6260841a87671bec10e81d283f7107460541c9839207ea181c3b30606084a1b9c36300e9082e1b9820a88131ab423341478812051c5d08586808310cc561400d85ee010400641ff839607fa0c5c18b07c215f2185c3a70615169e1d082f906750b6e070817b028d0b4e16d82d30975028605085a68b632acc2198aaa8b5f184420083ff0bf116b6032806113320f7c4ce4003800604322d5c3e51485168e463843311c509be12882b104dd1636032806300c2126c2c68481050115b620e806500c615b22d0c45b08d50a5618e82948b37130419844c589322c420d3c4c5034d043e066810e8b3305f42be45938102021c1cd45918666245a2c7c3e51581163624d8444873f28fc10188de859f0e7c26d417982f20b3a2c1c0750259093e1278582860f0c5c183458b897a28622c4c083010a2cd22c2c4b902ed15fe043857e8b070acc149457f85fa00aa2bec0df021913d61c5802c82d313d43b984010f19059e0b38169026915ee15982ce84af126c12b84848aef0acc36245758aea)) (q (ReplayFast.packedGroup 6 0xc040ac83b109e1043629c82810bf502ce00883cf08ea11fc294844b09f60f44241847b07ba07cc0fd4011890611ec23a80b5002214a401c8434802302d405980ab08f611d40088539098212b423283ed050e0a42008c01100421b7c12484f90972154c112810c8a23033c03541718ac215142a8817083bb07740ed802a853f083c14f450989ba2a4a283c08b0461079e25c8243178a02f4117411385ca044a03cc2eb00f2079a277c103065a06cc0bb44e9982610821d3c13908ea12ba005cb770ad60f941d3800b011d13761f083df131d13665e282c0899b12cc161802d06f2141c164854085fb126417e442f864210ba0fec1fd04cd08561bf81cf07a9018e108806282bf057c4de815f042a253a20fc3d5062e060a1bfc41f03b610b20e7c47f06fe02b20e2c1c5039d0b3e16780ad062e0f52265c103098f0c841ee439984721082193c53d07320e6a0e7c1cf064d1246108852086070c0c1ca448b8b9604f21ecc02907b1121e572843314a90b5616a831288470c7c1ee441b83da1b02031c4230835012e025806288df2d3c21cc12707b90146058807d00a1013e080804e862b11bc18a44218eca10143b0441b84aa1a3219ac1a7013d0b260f582c9066a176a1fec1d118350ef625d81770366131a1cfc39f1431074e0e984848457021404080ab045508960c482250159074e0e980ac872f04a420d408d811a235209ac04d02690c0e181836e870f10841ca43498cc21a4a0c7c18f01e10cce19982bb056a1c1a199c6c705661b5a0f5c6d1057607ac38443278c6a08a217ec4c10959090601682fd0481021e0408087015602d41de423f847e1c4a191c3f91219079e0f3859085d72c1c57c8357122507360e68acc8563130c3aa4261802e0d22127c0e505d509061ce838683cf0ccc21c41cd91ce0d5455f417f810e0e5a050c0a1011105060bf84148143191c1908307099201341588633012e02c4066838b1675027e0508141093a0ff404f86ec82e3093c2bd8bfc8143027c37f81710c621b8c05083e90de902860ce80a1094505c604f86ed028218a434441418e02027e04f81410d72123c24f824d082203d42cf8b4504c2075404486968283027c353413f810a0204120409f827e11240b8813f0e86123c24f859d0a8e167c60b86b9049a104407a84e503aa12740c4864b07ae0f7419181cd013e1dfc39583eb0281073624182a30b12079a09fc48f0e6a127c2cf8b450d7209c407a84e503aa09340b8859d0a8e305c1eb83dd0ed60c9c31e85f703ce1d9409f871882e3123c243849f0b3e16a45a2856102e2073435c417182e21da42008760890f179439a81030e8611b604483210c66077415843fd847211240d7832105162d4c1fe83dc88c3127422b444d85b201c411843fd87fa1322198c1030546162419881828893191c221c63305aa17e2210c30306e1100e151833087fb2d9c5bf8bbd03690cc612c8211166a065428441af835e0cb625c833082e3040c24e81b30e1e07c40b884b9082d06be0d9810302aa05c41ee81f1064e06bc2c141e7815a120c196821103ce118414b427584ea10f21a2c45315a50a3e1c4828f06890cb6056821106590cde1a48305860a0f520a7c01f029d09de13b870c830f015c5ae4147830e051a12dc44b066d091612d824482a302dc0a8400d80fe00321f6c47500a1024e00b809300a613221e6c3d309090ef61e5839681ff04e427c80ff08ea0d7c22242ff82061b320f7c4b9045104d611181ee81cb04cc17f813501ca04ca19ec48308ee0bb4224431387ae0c4c0c1420b892213ba0a7c2a3004e004c105814f01710ce636483ff080506160c2822884af0c5c12b42cf815a0b3a12bc41d064e095a0c2c4e90459036e19081850bf1027604e80da862b0fb43ac404f809e05da184c0690359095e056825686030b541eb83d5062a060a16ac3cf015a060c19183dc85a3108c16840ff88fe03fc1eb42d188fe1084167c18307ad0b361e78710855308a4396822c82e70ff41ff84050e9504de155809502e5027e04f8757013e10143a7409f813e1c5437286b305760b342bc409f813e1c5415486e50d660aec2bc8443026e03d40d88170859b13343a942c98aee1b542bb82bb0e090ade05683d6839b09c407a848b039901961558064813f1c543ae8731013e1b92028c47f09060ce2007c00f00a10ac600783008307003c0c140ff801e03fa079c00f01e50a6e00786ba84af003c12b4291801e0a42147c00f0afd0a0600783bc841f003c288420b801e0a6a07cc00f01f103de00782d4817b003c3c940b9801e02f2015c00f005502b60078b0a813f0ac424784da80cb02541174063801e02040158b0b0a85018606c84ca80bf03d4208401d958229242198ad4801f003c2d7401b83da0072007c1a7001d006604f83cc801f00642df801b001e03dc032801903c60a3c14380ad00c6017c12384530ba10066107820b051e121c24f85a509ba00642d085fe8033083c10584870bbe127c2d485610b3e2d1400c8473051e018402f80b90b8e0b440cd812d01ea099c0ea831d0859083e07b8065051e0a1c30c860501730a3c05c420b803201942ef806300c2082c5a2855d056d082e10782c9051e03dc03282870c32177c031806104960a04157820a8593006407b8065050e083c2e4826301ea0552107c28f00ca) (q (ReplayFast.packedGroup 6 0x2ce4172804b06de13cc22940e197fa01da06fc0af0cb102e615c84750bf21baa054c6fd0d0a1124375401f804a007c18040a78a960f5a052c31d0429028e323846c809f1a9c0d984f909de0cb4265804f0281023e2608416810707cc335407f854e10b4226824e80f70c641df839d16fe105201ec6ad007901de39084050e39019625982a5088e106202ec44b00b90166101874480af0a845af403f81420c840828549089200ee2648097099e0872018c2ab012a01ec03240238b4623b2006c45305ad002e22d867a800f001c00680e7148d001e00380231482002c46383571491001e523800b118e001c4f3883d006216cc01d4031845e291400680311662009c0118a4105ee001c4f384e10ac607dc4e0818d02a606cc0b94031801a0ebc523402383d20032005c00d04f6002c1ee400d800e279c018811d1486231c0068a47004608bc5228a43000e279c41e8207007724c40878a328063290c1178a4505f20e84018850b0f4e0df2018ca43130e002c0d48958801b0d545244007948e29240188a41045e29140058959001a270403f83a30302001c02b88c7025e03b431c8a4b054a066c0a28176801b03840ae83f903ea0b7416d400782ea001c00688c7007e00ec2e98a42807f0d8c011400d800e003407380238076290a006c031001629040068a430d6219f2006c0a3045e29141d180a508621af40d640078146002c4ac8031148200fc1178a4500b2261c00688c700ee008c52182bd000d008e0ba83af0cfa0d2c01180a9149628fc21b823d149901de00589590062290401f834f00da139c2b38a49081a0fc2006c22f148a00c452082f7001a0d3c1b18a4306762922006c059130e28cc0188a410016256400680e11382020c0c983b914861d341a88a48801b01644c38a330a6e281c05380a3006229040c0822f148a002c4ac817500ee28b411a8237037a28fc526800d096a1b8429280830102102c2f181a080ef01644c38a33006229040058959010a01dc526823d147e065c1dc8a43011e038c524408f801625640ad81630c4e24c203bc22f148a0e8c005895905361b840c9840b138205740a340598062290400589590b320164463811712620b64005895901be08bc52283a3069e0d8c0478a4280b32cb42738ba90a46028c00589590062290401f818102ea019c03682bd069e0ebc1e5840b02c20692018c1810016256410f8077130e048c2cc8ba90a4600c4051819e806301dc4c381230016256406f8031069e08bc52283a3030201fc02c80c51466196c4634077969e231c03b89c10106064c52480c502ea086405c4077918e03140058959043e08bc522818107f20b6c03b851f033f067c0b0c2cb01ba28ca018ca49043e06040058959081a058401886b517a60cfa10fc00b12b2056c0b18109126104be005819b025d015e02b8357018a2d6410f408f811e0f9428985730c6d09ee0ba86ae845f002c523838307b908a60c58b2f06150866005895900620eb41d78a4514860d541ef8007800e01b2091c5b70b55045e005895901be058c01b8c090b31038e185849303e900ee1ef8a48801700ec07189870016045c20a400b8016290c1d781231662002c52182190609048e0058a4301cf0d8452540e384322904524817501c60d3c1ab812281c7039c4e08a490076102c1f0856f01c5039e0738a4907c2002c5218219148200ec205817513ce105411488c7043e139c2b383f0845301141b9421f806a1ad2005c2191482292401d840b06a2087c4c385b90016160210fc219148229241a8811713ce04644638035018a01b42718527074905ee315817a8433291c0f48a4314922d3c4638355148e2d3c4638103021224c40f48a430b66139c2b38a490076102c1ef83f083d316dc5234161969e231a091c161118d00ee5238175024607a4520803b078a290c524821786a20f7c3a6403b83d2290410b8a4505ee048c0ba834f1492040c369893100760c442b285690ad613ac2d988c706c6046452185a7130d085e0918175042d07a6091817503d2085e1d683c883d307a41b488c7069e048c0ba835b1486292452282f907be0cec10b89e70db224c20f4c3c30247048c52185490d6e292a091ca490246279c0f48a4106a20bd419d41e98246279c524838d148a0be40f48119118e0d5419d421786aa081a0f4c123149604cc0388a32824729240f48393071a24c45228123022e231c4c3835507c6081e00385b283d3292452080e7022e27044c383e10e4a0c2a0d6c45d149905d652380d91465042e24a82b508b612fa03dc175040e042a034c49904f5017624b84aa805b11e402e842b08520c6c016839305b20812016c4b7005a196c5cc402d83d200b418485330275017602e80690432109c10f81ad073901a6259805d042e12dc23c842d0636113403d823100d207a61c6820480f70e4c102405d88f212dc02e822f085a08a41c9807104090176314805d0df601ec0d6c531035901ee23d8205061a0b6202ec427096e18a4116839b073a2fb41bc85310a5a14342a0851b05e6145c02e83a9007608dc03d81e90a2909263c184050f290896575822511e9091e24085e0844b0d54570414787f2051a0fdc49709f907ce202874c82b314ec123410d87be0f944db40b38cee0ffc33840118166082c00880b307ba11d40d584c50a7211fc08385b7021a) (ReplayFast.packedGroup 6 0xfda04fc03107e5025e0188784812b116c3cd409385b214dc0764079801a1a5a034c0b10966048a025c07901c500c60188421001a012c04b40318d4e00c41058069027a02943b5849d08b2185444b83810e860c040858255014e1caa034c00d084100c609786a70d721dac26f859f182e2d14018872b012601a4135814d04ea04da049c49d0ed612cc04a82ab077901a607a809304ce0754034843d04220374147409187fe00b2025c00d093a012a03dc233045501a61518c1a80bf0a8c12981db0422143c0f283fc809b0ca41b880e280771ce401d87328097017c06d403197ea2ff40ea8030801b0034004c27f001100360048529041500260c480f5001a012c004807b012201342ad84ff08210136006820b00f600b40488069001201341fd86808123003428e407b801a05a2034c3190b260b541bf820b001b0c640c483bf001a01a41bf807a80d3012c1df800902920b0c14586a9155d012e1da83190b2600fc0c482d508061a9a004c31909f200fc00486a6801b152407e8183009605fa004c31909f200fc1ea85490312027c0048395070e0e2c0938119017609f40c48319060615241ea8483066203dc1624009813e003418c8549099202442c9830109f2062407e83d509060cc40ab803f020a0eec1df838f02d2015c07486cf0972089c004808307f90026143802d090611fc1d98069010a00241fc89c8813f003418c84f9007e1c0c3ce400d8632164c180854903120f54241833109f200fc23f847b08ea03d4016849d09be02942cf8b45001a07e40898395077e03841fd86b917fa1c7a006c189001a049c1a2400d8a920c64006409781ce051404b8537008e04f404f81df054e09e408740e7828a025c023813d0052076c03a80b101a60e2c59d8696812f039c04b803f0279052e19383af0a01051e19080e3167614f419440e7828e04f40a280e7084e0cd404f8503078605b45514147827a05140738427066a0f0c56740e7828a07541ee80f5014a039a04bc13d028a052c05284a30b3e2d140a3809f03aa06c408185c1060e07741228096829704f40d78418828f132c09e4145827a108437b8461085d050615f861a827b027c097c1a70415042e159813c805b1e3c350802d0c521d9203fc2b5168a15740bc402d80fe1a7438d807f005a1314260814b00ba1a0c347810b0d3d00b601686a280ff00b438d807f09821e5a03fc37b005a1c6c0a5812f0e821c2c26286db0e760174333807f0e7904be01681410e4e00b40a282490d7e04bc3244145805a18343c8841d0ece0c9431982ce82831e3c02e81410caa19cc332812f0c39050638d805d098a11240a286e8805b1ae424481410c860e640ea8147093e167c2d28b450ae2099c07a815507ba18fc01680e3061e0fac1ac86448283050401d842082831a9c0a0860708420c0412a84df0b52052c39d80a702e21c8a053c301004a00542a48331042202cc0ca80a6828f18940a381418296050437c414b834e1c6a0a3c04d0c5d051638b826f0ec501ee03d8188828309a404f413d8912136a097c55902e216d2050c58b143d025e0a286b881132c141fc89e080bf00b422b4051848e013c2438aee809f1df434c860108861d7a026c24d091e13940ea842100be0222016c02d0966107424d8253090a013431d8063039d013634b8295005a12cc20e849b04a612142748321079e12cc24d84c9009a077c0fc8051012e013c20c406383b6018a016c6b9083a137c2cf8b4509d207540a0802d04ce03d405084df0b3e2d1409e402d8d72137c2cf8b45083a13a40ea8bf50bba107427481db03aa1ae426f859f168a073c097802d09be167c5a2814482830504314841d09d21ae426f859f168a07540a2cbf50e3104be20e849b04ae04bc24241418d72137c2cf8b45083a13a40ea814105c6131a0a0c6b909be167c5a2841d09d204f60ea8bf50d1504be241824b04ca0f6a091c67504810396072818682230394088411788ca10fa087c1cf083e0f5a07bc05708a5011602280d3159d011603a8659008a2aec4b580f715862b4c17a835104520cec4cf811d13e903de03a80170a9a2b3a076c0b90e5d021604280f70b7900c607a803081cf101c35c40e58c12101430140e181c2147205cc66f046102ce015820f0c15015602a81e280b3016401140a989221062024c3dd00920ada041c1c10e5901fe15d801a80ef052c5aa82ea80af0a2426184ad08ea2d0402b81bf00ee17e405c84010dcd01de0df805716821bcc20080a880af03b408b82b1098612c45a08057021e01da02bc0710a22039c0358057027901de26184b10166045c21381bf095a11c403f81a3098612c422880830562045c5aa84ad08e211d407282d301060ba41508123044a0aec03b84010cc5048e2fc83c281cb08fc0e6407f898612c422884ad08e62d0407281b500fe122a059c1bf01da0ac45a0810f0165007e00f8292822f130c16f410f83da080400340ed8562069c19c40e780e2144417840a581ce069c052810e80771124265803a814b0fac04f80e7093a0294071c75b0e8e112434a40a581c61dac2fb80a50d2d038e2aa8b430632120c01f80e2807715240508321020a00ea073c0e701ea043c1f480ed03aa0e643cc410f8efe1d84224869a81db12340fe851c81cf10840c4831481c70f541e8847b08ea0f741df83950d96)))) (q (q (ReplayFast.packedGroup 6 0x40c038806b024a06bc0ab402b835e157c017837b0ca6193c0a0802a805f05dc0d781db023e03f44d3802f13f100160008071002e049c007811b024a052c0858071024e013422a8431086e10ec01a88fd13fa2bec4d68a5902fa031411d845f02220014072403580e2049c08280351186232c48a817d0476117c05f81110186236444f80cb0a56233a05fc1b9037602fc4624035821a00d45018a63161205f4062823b08be0392085c071024e042c0264139800201c400b8127001e052c01cc07102f6049c026820502060f5429e8483005a00e405d81dd0a962a840b4810d02d9042e02e8176820b22d408689b481fb047c57f809715d5003e000801700e2060c0ac807100d6049c102810501fa05344898b07021e04345808af905f619341db83d3016a042c07c4001802e01c40938001002e003c09c88b4801f00040078017020e24440f488c3005f0f84206866c801f000400b802f03ce003c0f481ae801f04e445a81e9001e230a09cc11b00e1003e48888cb00e2003c016878107c210340f6806b0de1003e465820502ce01c404a819f027212e400788c4828b084c310814483d3049403841e7802e049c038402f80e2005c093800112260254017820080af015c39b40e980ae03a20abc05702ad03de02b80f683cb015c60d406980ae01a203dc05700f5025e02b82c880cb019404b41e18d9e025a02ec05d012d00f602b803c83bf015c0f34011812e015c00841dd80ae1ab20edc0570ae9076602b8bc483af07ec04b41d580ae13320e9c3a7012d04fe02b813e81bb015c06e41cf80ae12820e6c0570691071e02b81ea838b015c19940198032025a0e0c05704a106fe12d8096837b015c35441b780ae176a0d9c0570d21022e02b808a8363015c20441af8afa025a0d6c0570ce906a602b853a834f0f1c04b41a589a2025a0d1c40f012d06862cd8096833f154c04b419b966e025a0cacb25012d064e02b82ac831312c404b41878956025a0c1c4a9012d0606260809682f7129c04b4159894a025a09ac499012d048624b8096823f015c16140c180ae06da053c0570581029602b82c68137112c04b4095889e025a040c057048501b6228809680cf12bc04b4033895a025a015c0570ca1003e04b80bf07b208cc0e3837709761294007400180ae025c03680330002019c00b807106ee0dd402982fb010212e42528243001a14a408180fd07a6170c0154081812e015c3568b2680df015c0ac406d80662a8a035c287012d00ce04b801700e201bc1438097089e114403884a9094e0004092809513d6031401985c300d500ce02b8a39048600040198221097500ce02b8a39048603143568bc500020204019806d09c214d40528a31013606f426c828d03ae119c11b8a64814b086c25d409b94a2120c5188297037a0a1405b89c4812b025c227820081030804505406f80de020404b844f08a200bc20d86aa810301bc1018557012e11ac2278451012901be04b844f08a201bc32b83ab0b2a11ac22d867880df020426a84e300dd02060dd803303b101ae04b80710236113c253800107aa07fc1ae8a0b14c629744c5803307c6024a017c097050e01c200bc97b012e1f7400b800d07ae11d423f848307ba0c7c227802f0d8601c414389630102026c100813503a500be0358955002e0f741b588a9018200bc1ae897512f201c408f806d1292139c1f18567014d01ae00b83dd06d622a4060802f12f201b42738567081a029200bc07112f625e400b818112ea043c454851105b201ac09089550d8602bc4a483e307ae184c1e88153129e10340bd418180ae005c32686ad12c5005e4b1805712e625ec4bc810d1152085c4ba832f002e1ab459841678a52025a01dc057007504e60388203024e244a049c06d0412029a038cacf012e01c422886ef08c60254568406f806601ba03ac2fd012d01c604b805700e2125c0fd84ad097201d416c80930a0e015c1218a7e8127024c0f0407580ae025c0388497095a07ec56688e7021a043c55b8abf003e00b4326853d022602ec0a981390206059c008858480e32b3403880750302239a03ac07501a229fa03ac07104c201d2038cabf159a043c4738217159e2adc0388a7e830304345aa8ab682ff00a40bcc20f04220a5a0bbcb55066d02b6056831282eb04940474107820e025a0b9c40507fe190202bc057012d05c628283c282db0b8445d416995ea0fe44eb416393420f8456a401d803a0f8439f401b809e1bc400d866c804722b4471802302c30f8c027415d82ba0584478810d15c5058610b80e311ed057656e88ef021e2b620adc8df1562043c0868aab16aa2aa2074c24301d1055e30f86690cee197c276865682ab025c29483c2829b049c03b414b812e12ac24b8076811f023c04b404981720122056c3cf015a060c211414991d22ae40718ac0828b0f3c1ea413d855207040f7413782960f0a097cabf021e239a015c273038a00aa089c1131589048e19188be82270fe44e840f181e204b2037c34f00dd01b61a7806c80630d3c01840a7869e029a052c34f0149038e1a980e2821f0d54071410d86ae038a031c3e701c5017e031805e821711f419e40f780760ad432e40ed821a26bc1f08b0281d32a1c1fc89ca80ef01dc07140e785ae012a04bc02d080a025a070c405005900c601883ee814f00c41fa40a58062) (ReplayFast.packedGroup 6 0x2c0f88009039e06a413b811f010a0a72005c0090016073c0d4811f054601bc0348133017a04c400e805702d608b200ec18106f5002e005806108c5002e030800b003a0512011ca8301d601b41ec401d8016002400b80b5016202ec1d78341003a008c0da813102ca03ec08080b303a6005c1ae8389005d00761d781068017017c00380610086002c00e4023818206d200ec4bd1509002e02f8061002e00740038043001207640ee8037017a0a5c23b80390046002c033820300da0284111802a8017002c0b180f6806f076406a81b4805707740ec80bd052e120c23b8259006601540ef4009802e018402f802b03b207740d880d1014a02f40048037008e007414b847704b200cc03381df00da1cba023c02b002e0774030862106ca011a00ec0070086071c00e81b68087265c2d88aab02c22ac201bc009005603440ee81d9017a029402f8007023207c408e811502de0a0c0a781c114d227c44b3893b018600dc02d40418082303a004c017001a005c01580d100860774004820d00e100260d08009013100ae00b802b06da01c2015c02b002e062425c8231018e010c00681d3013100ae00b800d0056062425c8279002e01cc02881c3015901460c484b903a60612023c54f00cd00ae023801700da0dac0f1802b097202e4063800d09f20262017c11f038a2aba015c01706d6153c019401780c2005c01780450302066c22a802b082d00be01f85370cb600cc0c48473085a115200bc06100ca01c40288455030200cc23a80170bf200f200bc06100e2175c017805102760604032845516260424213805f01d608c4151811f002d01960cd805080c300d4032405f80c2017c0e4807d010e04840eb8033010607ba043c05f040101ee005807a80bf018402f807d83b2077426b405f80c201f409a80330972019c03a805f027901f609a806700ea074406580950089018603e813500ea00cc0338039097204fc04381d1012a10ec02281d903ba022c030812e810f04fc11681d903ba0184038407d8402048401984b90d8901ee0ed8ab280d306440cb8132805f00bc0a4403f83ba00fa032c121032a025401981810089018e10b810f00e229e45a788d080bf01b40224053800e2a142198a7a809b29ec022804b00720f7c02780710d7a1d42025c09503290116025804d00a6021c0388045044e005418040538cb2000605580010601014603880390bae0f0c017832108aa2b0c08788ea809b013409b8070809b00e453d810f11a1012e1e18070807f034429b82d903bd00e6540803581ba01c2017c02f11c6043455a402f842e043c470400f823e003a015c0cf0302066c01985110332050a00fc8f515c2043c5754001800200b2007c05101da071a000c00f01ea007c0698000801f007c00780d3018e0f5c05786130a96057c0d78172804300d4029803911b5007e015802900420054025817900ca0054010801f009600ac0148179009a003c047803f00c5007e00f8455005d012e017801f08aa00ac0d4805f00961062031c3c30139013600f802f0056008400a84550102017c0d4817e805f007c01780770786012e0c085d4805f036c00f80290096003c2fd8077005e0364066804d097202e420c404d803e00a402585fb00ee0e3405780b1005a03640158347004a0b9c0a981230112043c54a402b803e00ac058846700ee03640d68029068e02bc01281e1022a08040288097152900ae007808f0056007c22a8321016200a41a3804d071605c201cc0e3152500ae015802d004a02c4014801f068e0f0c02680af0a7e0bbc0358112805f0f040d7402b815e02c4014801f068e003c0128063005e0454096803901ea00aa017c02f00c60f0c0128029016202bc05384f5001e0454099812d030618cc25d81030325018e007808e805f115400fc01f03f200a40588021004a0054079807d034d007e0588029166200bc00780af003e0f4c078401f805e007c04d81a902ba06f40d48021004a005407980af005201f40d281c9053e14842a54053842e043446a403591a62a240878a8c805f0084012801501e604840588029035213d40e58465034d007e0908021004a005407980b100522cc408b400f805202c4598800f01ae033c0588465004a008400a807701e6068a007c0d7019e013400784270731003e0078454802f076c0ad400f81ae033c02680c900d202c40128021002a0484079800509ee0bb423281a4800b0f4c008400180e2005c09281af002e04e4029802b00e20004093800f029605ec002806b040a00d404d83d3003e00bc352807b06f603e412e811f039a072c52888f50406288a01ac00100e2005c09380350272014c015800f029605ec08d806b040a11540a38425062e0f3401c85f7041d00e608f81cd048e006a01ac13900022d52015c02b000201c400b8127001e052c01c807102f6005c0928127040a0f4c0178035081a279201ac01707a60004031803b020601c40bd8005024a046c0358127040a0bb401a88b51186232c0ce862d0c4609c4136852e806b080c20689ea805701c40008017024e003c0a5817b000a01ac102891100562bdc1e9802f1456080c1768a62805f109c2e1402b800201c400b8127001e052c1878038800b01c40008017024e0494007814b02f61ae4081811b00d60814017805d000a10941e6824b04c62cf4015402f802e)) (q (ReplayFast.packedGroup 5 0x1dd2001c001033e047c070800300360d9c1ee8021082d000e000818708ea0f5c1ea802b00420da457689ab11f227ec01880c502fa16040498b770005001e0bb8027003d00060028001000e0026019801c800f0004003800d004a060400b8009041a022c1ba4009802e000425c813f015a00540088009000e003401281810172184404c83c905fe0dd40f880ff08c6003c05482af0e52004c00d4017800212e409f80ad005200540068011016202ec0e781dd02f202e40a882ff0131001e0008023028a02d400280ad002e00cc00340238972008c09f80048047001400083430022009401182d10012119422040078002003425c802509f20f741bb80dd09a602e2000c011097200940118005027e0004168802f00120b3427d4001800212e4002813f004a01dc003803f05b20122017c4b90022001409f802500460b440048444800312e40088005027e00940c0802f01ba0f0c09b83010a92000400480b907960e4c1d8839101cd00d6005805d082e02443ba4033801a0c743b54007829a001a017c46f000d00ae08d8006804f04a400340258306001a011c159000d00860928006803b001c09283dc8027142426e834c8017001c092800a802301ac003400b80220f5a002c007010201e400e800507ba049c0104005801602440098597000a08e43b4400b811e00b400584050075002e00381a100f20494005802d0356004c002818300d600740df839703aa12ec18b8597047219fc20982b5070a02940744005800e01e40098183012201ac22a868703661a9403f86b904e203d41eb8005082d0076009807902ee026c3534017800e0d7c21c4013800e004c0ba80188027024404086a501b60554551400b800e0f5c1e883dd00d607c436e854b01be04b2000c00d0001002625c81c904be0792003c071000e00240c0819b00660d9c2a74009800e00240388361006a0132004c0351505001e00380810012018c5404009800e01c404080610bae29ea003c009000e077403a804d000e0ebc03840078012002c03a8071000e00341064007801204d4033800b00e20d8453d800900be001c01c800b0096004c1ef804f08662a12009c0090016012c234400b80ea00d4022400980be005c004800b03e2007400980bb03ba0454077832b0046076c53b402381d62a0c036826a80270074005800900be0184015802303b206c408a80270426004c03d8007073e01640db401380c2002c00b802303b204540138213002600940d8805f03c601b4020402380560074004801700be018401b80230426119c017403788c601ea017ca7700a606da015c01d001607c400b82a30a320a6412c80ac803b) (q (ReplayFast.packedGroup 2 0x76c22a82010146109c01e808c800f000c08381cc8007047c0708003001a002c0c78177001e002c003400f804200b41ee83d70706004c00a8027001d005657483f913a9004e0c680b6801f027c2c08b77001e043c4d1818b12d9003e457818b1149003604780e1000200d400d400381c2059c0018009035e) (ReplayFast.packedGroup 1 0x184b3000204ac00240038022024400181cd011e002400181cd000e008400c40078042000c003800b02ee025c1ee8027000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19603 : (runProg 6 (evenMask 217) (s19603,get4 s19603 0) p19603).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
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
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h40 h47 h52 h54 h56 h63 h64 h76 h84 h87 h90 h106 h107 h108 h109 h110 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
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
  have u111 := (R u47 Z2401 47)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s19603 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6252 u24 24),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z7474 u40 40),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,(R u63 (R u47 Z2407 47) 63),(R Z4604 u107 107)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z6596 u52 52),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1393,(R (R (R Z7693 u24 24) u28 28) u108 108),Z1393,Z1393⟩,(R u121 Z2962 121),(R (R Z5213 u22 22) u107 107)⟩,⟨⟨(R u76 Z477 76),Z6863,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u65 Z1695 65),(R (R Z7825 u40 40) u52 52),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3412,(R (R (R Z5495 u50 50) u53 53) u117 117)⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R Z7204 u24 24),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,(R Z1897 u53 53),Z3725,(R (R (R Z5807 u53 53) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z6328,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1113,Z7533,Z1113,Z1113⟩,(R u121 Z2547 121),(R (R Z4929 u22 22) u109 109)⟩,⟨⟨(R u7 Z304 7),(R Z6727 u108 108),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u126 Z1530 126),(R (R (R Z7723 u24 24) u40 40) u108 108),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R (R Z5288 u22 22) u53 53) u109 109) u117 117)⟩,⟨⟨(R u76 Z580 76),Z6911,(R u76 Z580 76),(R u76 Z580 76)⟩,(R u106 Z1755 106),Z3470,(R Z5559 u109 109)⟩,⟨⟨(R Z780 u12 12),(R Z7256 u28 28),(R Z780 u12 12),(R Z780 u12 12)⟩,(R u7 Z1990 7),Z3860,Z5964⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6424,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z7589 u28 28),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,Z2661,(R Z5022 u107 107)⟩,⟨⟨(R u7 Z335 7),Z6787,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1600 u87 87),(R (R Z7750 u28 28) u108 108),(R Z1600 u87 87),(R Z1600 u87 87)⟩,(R u126 Z3302 126),(R (R Z5403 u50 50) u90 90)⟩,⟨⟨Z611,Z7010,Z611,Z611⟩,Z1792,Z3564,(R Z5630 u109 109)⟩,⟨⟨(R u65 Z840 65),(R Z7322 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2071,(R (R Z4218 u22 22) u107 107),Z6036⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6512 u24 24),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z7619 u108 108),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u63 Z2842 63),(R Z5102 u84 84)⟩,⟨⟨(R u1 Z392 1),(R Z6840 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1649,(R Z7777 u40 40),Z1649,Z1649⟩,Z3351,Z5438⟩,⟨⟨Z657,(R Z7122 u24 24),Z657,Z657⟩,Z1850,Z3619,(R (R (R (R Z5721 u38 38) u53 53) u107 107) u117 117)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z7393 u52 52) u108 108),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u47 Z2196 47),(R Z4438 u109 109),Z6176⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6272,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1044 u22 22),Z7495,(R Z1044 u22 22),(R Z1044 u22 22)⟩,(R u47 Z2423 47),(R (R (R Z4635 u53 53) u109 109) u117 117)⟩,⟨⟨Z247,(R Z6636 u40 40),Z247,Z247⟩,⟨(R u76 Z1439 76),(R Z7705 u24 24),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u63 (R u57 Z3019 57) 63),(R (R (R Z5218 u22 22) u53 53) u117 117)⟩,⟨⟨Z493,(R Z6869 u40 40),Z493,Z493⟩,⟨(R u65 Z1703 65),(R (R Z7845 u40 40) u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z3422,(R Z5512 u107 107)⟩,⟨⟨(R u7 Z722 7),Z7221,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1922 u109 109) u117 117),Z3756,(R Z5818 u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6352,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1124 u118 118),(R Z7552 u40 40),(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R (R Z2607 u118 118) u122 122),Z4952⟩,⟨⟨(R u7 Z317 7),(R Z6743 u40 40),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u126 Z1542 126),(R Z7733 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z3115,(R (R (R Z5308 u22 22) u53 53) u117 117)⟩,⟨⟨(R u76 Z589 76),(R Z6927 u40 40),(R u76 Z589 76),(R u76 Z589 76)⟩,Z1761,Z3498,(R (R Z5568 u53 53) u117 117)⟩,⟨⟨(R u76 Z790 76),(R Z7261 u108 108),(R u76 Z790 76),(R u76 Z790 76)⟩,(R u7 Z1996 7),Z3864,Z5980⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6452 u24 24),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z7593 u28 28) u108 108),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2665,(R Z5034 u109 109)⟩,⟨⟨(R u71 Z362 71),Z6812,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1605 u87 87) u127 127),(R (R Z7757 u28 28) u52 52),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,Z3317,(R Z5422 u107 107)⟩,⟨⟨Z623,(R Z7048 u40 40),Z623,Z623⟩,(R Z1815 u107 107),Z3575,(R (R Z5672 u107 107) u109 109)⟩,⟨⟨(R u65 Z849 65),(R (R Z7343 u24 24) u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z2080 u120 120),(R Z4306 u90 90),Z6056⟩⟩,⟨⟨⟨Z160,(R Z6532 u24 24),Z160,Z160⟩,⟨Z1341,(R Z7643 u28 28),Z1341,Z1341⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z5121 u50 50) u84 84)⟩,⟨⟨(R u65 Z421 65),(R (R Z6844 u28 28) u108 108),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1654,(R Z7783 u108 108),Z1654,Z1654⟩,Z3357,(R (R Z5456 u38 38) u109 109)⟩,⟨⟨Z683,(R Z7131 u28 28),Z683,Z683⟩,Z1857,Z3641,(R (R (R Z5734 u38 38) u53 53) u117 117)⟩,⟨⟨Z919,Z7417,Z919,Z919⟩,Z2248,(R Z4478 u107 107),(R Z6192 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6296,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1054,(R Z7515 u24 24),Z1054,Z1054⟩,Z2500,(R (R Z4658 u53 53) u117 117)⟩,⟨⟨Z289,Z6672,Z289,Z289⟩,⟨Z1464,(R (R Z7713 u24 24) u40 40),Z1464,Z1464⟩,(R u63 (R u57 Z3029 57) 63),(R (R Z5241 u22 22) u50 50)⟩,⟨⟨Z519,(R (R Z6874 u40 40) u108 108),Z519,Z519⟩,(R (R Z1734 u38 38) u42 42),Z3428,Z5516⟩,⟨⟨(R u71 Z739 71),(R Z7242 u24 24),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1957,Z3787,(R (R Z5826 u50 50) u109 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6372,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1128 u118 118),(R Z7573 u40 40),(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z2613,(R (R Z4962 u53 53) u117 117)⟩,⟨⟨(R u71 Z322 71),Z6757,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1554,(R (R Z7737 u28 28) u108 108),Z1554,Z1554⟩,(R (R Z3123 u108 108) u122 122),(R (R (R Z5348 u53 53) u90 90) u117 117)⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z6961 u28 28),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,Z1770,Z3505,(R Z5592 u50 50)⟩,⟨⟨(R u76 Z796 76),(R Z7278 u40 40),(R u76 Z796 76),(R u76 Z796 76)⟩,(R u71 Z2013 71),Z3881,Z5996⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6468,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 Z1248 57),(R Z7600 u40 40),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2706,(R (R Z5060 u22 22) u84 84)⟩,⟨⟨(R u71 Z366 71),(R (R Z6829 u24 24) u28 28),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z7762 u28 28) u40 40),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,Z3321,Z5426⟩,⟨⟨Z646,(R Z7072 u28 28),Z646,Z646⟩,Z1820,Z3596,(R Z5680 u109 109)⟩,⟨⟨(R u65 Z856 65),(R (R Z7357 u28 28) u40 40),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u121 (R u106 Z2119 106) 121),Z4342,Z6076⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z6552 u28 28) u40 40),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1372,Z7667,Z1372,Z1372⟩,(R u121 Z2954 121),(R (R (R Z5166 u50 50) u84 84) u109 109)⟩,⟨⟨(R u65 Z428 65),Z6849,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1658,(R Z7798 u40 40),Z1658,Z1658⟩,Z3375,(R Z5474 u107 107)⟩,⟨⟨(R Z701 u110 110),Z7146,(R Z701 u110 110),(R Z701 u110 110)⟩,(R Z1866 u108 108),Z3647,(R (R (R (R Z5792 u53 53) u107 107) u109 109) u117 117)⟩,⟨⟨Z940,(R Z7444 u28 28),Z940,Z940⟩,(R (R Z2264 u12 12) u42 42),Z4506,Z6208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6312 u28 28),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1103,(R Z7522 u28 28),Z1103,Z1103⟩,(R (R Z2504 u110 110) u111 111),Z4702⟩,⟨⟨Z295,(R Z6712 u52 52),Z295,Z295⟩,⟨Z1496,(R (R Z7718 u24 24) u40 40),Z1496,Z1496⟩,(R u121 Z3048 121),(R (R Z5280 u22 22) u107 107)⟩,⟨⟨(R u76 Z574 76),(R Z6890 u24 24),(R u76 Z574 76),(R u76 Z574 76)⟩,(R u106 Z1749 106),Z3445,(R (R (R Z5538 u38 38) u53 53) u117 117)⟩,⟨⟨(R Z754 u111 111),(R Z7250 u28 28),(R Z754 u111 111),(R Z754 u111 111)⟩,(R (R Z1974 u110 110) u118 118),Z3830,(R (R (R Z5839 u50 50) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6404,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1146 7),(R (R Z7583 u24 24) u40 40),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2646,(R (R Z4987 u53 53) u117 117)⟩,⟨⟨(R u71 Z329 71),Z6773,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1565,(R (R Z7744 u28 28) u108 108),Z1565,Z1565⟩,(R u126 Z3203 126),(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117)⟩,⟨⟨Z602,(R Z6986 u24 24),Z602,Z602⟩,Z1777,Z3521,(R (R Z5619 u50 50) u107 107)⟩,⟨⟨Z811,(R Z7297 u28 28),Z811,Z811⟩,(R Z2024 u111 111),(R (R Z4108 u53 53) u117 117),(R Z6012 u40 40)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z6496 u24 24) u28 28),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1279 121),(R Z7607 u40 40),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2718 u84 84) u120 120),(R Z5088 u84 84)⟩,⟨⟨(R u71 Z370 71),(R (R Z6834 u24 24) u40 40),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1640,Z7769,Z1640,Z1640⟩,Z3326,(R Z5434 u107 107)⟩,⟨⟨(R Z651 u109 109),(R Z7097 u28 28),(R Z651 u109 109),(R Z651 u109 109)⟩,(R (R Z1839 u40 40) u52 52),Z3613,(R (R Z5689 u53 53) u117 117)⟩,⟨⟨(R (R Z887 u22 22) u50 50),Z7377,(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z4398 u50 50),Z6112⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6576,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1384,(R (R Z7689 u24 24) u28 28),Z1384,Z1384⟩,(R u121 Z2958 121),(R (R Z5178 u50 50) u84 84)⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z6854 u52 52),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u1 Z1672 1),(R (R Z7810 u40 40) u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3384,(R (R Z5482 u50 50) u109 109)⟩,⟨⟨Z705,(R (R Z7163 u40 40) u108 108),Z705,Z705⟩,Z1871,Z3663,(R (R (R Z5798 u53 53) u107 107) u117 117)⟩,⟨⟨Z958,(R Z7456 u40 40),Z958,Z958⟩,(R u47 Z2310 47),(R (R Z4590 u107 107) u109 109),Z6236⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6256 u28 28),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z973,(R (R Z7479 u40 40) u108 108),Z973,Z973⟩,(R u47 Z2412 47),(R (R (R Z4607 u53 53) u107 107) u117 117)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z6600,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u76 Z1426 76),(R (R (R Z7695 u24 24) u28 28) u52 52),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u121 Z2963 121),(R (R Z5214 u22 22) u109 109)⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z6864 u40 40),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R u65 Z1698 65),(R (R Z7828 u52 52) u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3413,(R (R Z5499 u53 53) u117 117)⟩,⟨⟨(R u7 Z716 7),Z7209,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1919 u109 109),Z3729,(R Z5809 u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z6332 u40 40),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,(R Z7534 u40 40),Z1114,Z1114⟩,(R u121 Z2548 121),(R (R Z4943 u90 90) u107 107)⟩,⟨⟨(R u7 Z305 7),(R Z6737 u24 24),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u126 Z1535 126),(R (R (R Z7725 u24 24) u40 40) u52 52),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z5290 u22 22) u109 109)⟩,⟨⟨(R u76 Z583 76),Z6919,(R u76 Z583 76),(R u76 Z583 76)⟩,(R u106 Z1756 106),Z3471,(R (R Z5560 u50 50) u109 109)⟩,⟨⟨(R Z781 u12 12),Z7258,(R Z781 u12 12),(R Z781 u12 12)⟩,(R u47 (R u7 Z1992 7) 47),Z3861,Z5968⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6428,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z7590 u28 28),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,Z2662,(R (R Z5030 u50 50) u109 109)⟩,⟨⟨(R u7 Z336 7),(R Z6788 u40 40),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R Z7752 u28 28) u52 52),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,(R u126 Z3303 126),(R (R (R Z5413 u53 53) u90 90) u117 117)⟩,⟨⟨Z618,Z7016,Z618,Z618⟩,Z1797,Z3566,(R (R (R Z5639 u50 50) u53 53) u117 117)⟩,⟨⟨(R u65 Z843 65),Z7326,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z2077 u120 120),(R Z4266 u90 90),Z6040⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z6516 u24 24) u40 40),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z7623 u40 40) u108 108),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R Z5106 u84 84) u107 107)⟩,⟨⟨(R u1 Z398 1),(R Z6841 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1650,(R Z7778 u108 108),Z1650,Z1650⟩,Z3352,(R (R Z5439 u53 53) u117 117)⟩,⟨⟨Z663,(R (R Z7123 u24 24) u40 40),Z663,Z663⟩,Z1851,Z3620,(R (R Z5727 u38 38) u109 109)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z7405,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2198,(R (R Z4455 u53 53) u117 117),Z6180⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6276 u40 40),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z7496 u40 40),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,Z2454,(R (R (R Z4636 u53 53) u109 109) u117 117)⟩,⟨⟨(R Z268 u22 22),(R Z6640 u108 108),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z7706 u24 24),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u57 Z3020 57),(R (R Z5224 u22 22) u38 38)⟩,⟨⟨(R Z514 u12 12),(R Z6870 u108 108),(R Z514 u12 12),(R Z514 u12 12)⟩,(R u65 Z1704 65),Z3424,(R Z5513 u109 109)⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R Z7222 u40 40),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,(R (R Z1923 u109 109) u117 117),Z3757,(R (R (R Z5819 u53 53) u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6360 u24 24),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1125 u118 118),(R (R Z7557 u40 40) u108 108),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R (R Z2608 u118 118) u122 122),Z4953⟩,⟨⟨(R u71 Z318 71),(R Z6753 u24 24),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u126 Z1546 126),(R Z7734 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R Z3118 u108 108) u122 122),(R (R Z5321 u50 50) u90 90)⟩,⟨⟨(R u76 Z593 76),(R Z6936 u28 28),(R u76 Z593 76),(R u76 Z593 76)⟩,Z1765,Z3500,(R (R (R Z5573 u50 50) u53 53) u117 117)⟩,⟨⟨(R u76 Z791 76),(R Z7263 u52 52),(R u76 Z791 76),(R u76 Z791 76)⟩,(R u47 (R u7 Z1997 7) 47),Z3866,Z5984⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6456 u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1235,(R (R Z7595 u28 28) u52 52),Z1235,Z1235⟩,Z2694,(R (R (R Z5043 u50 50) u53 53) u117 117)⟩,⟨⟨(R u71 Z363 71),(R Z6813 u40 40),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1606,(R Z7758 u28 28),Z1606,Z1606⟩,Z3318,(R Z5423 u109 109)⟩,⟨⟨Z625,(R Z7058 u28 28),Z625,Z625⟩,(R Z1816 u107 107),Z3589,(R Z5673 u107 107)⟩,⟨⟨(R u65 Z851 65),(R Z7344 u24 24),(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z2081 u120 120),Z4319,(R Z6060 u24 24)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z6536 u28 28),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1355,(R Z7646 u28 28),Z1355,Z1355⟩,(R (R u56 (R (R (R Z2903 u24 24) u40 40) u52 52) 56) u64 64),(R (R Z5130 u84 84) u109 109)⟩,⟨⟨(R u65 Z422 65),(R (R Z6846 u28 28) u52 52),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1655,(R (R Z7787 u40 40) u108 108),Z1655,Z1655⟩,Z3359,(R Z5457 u38 38)⟩,⟨⟨Z689,(R (R Z7135 u28 28) u52 52),Z689,Z689⟩,Z1860,Z3642,(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117)⟩,⟨⟨Z922,(R Z7418 u40 40),Z922,Z922⟩,Z2250,(R Z4490 u50 50),(R Z6196 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6300,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z7516 u24 24),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,(R (R (R Z2501 u108 108) u110 110) u111 111),(R Z4674 u50 50)⟩,⟨⟨Z292,(R (R Z6676 u40 40) u108 108),Z292,Z292⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z7714 u24 24) u108 108),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u63 (R u57 Z3031 57) 63),(R (R (R Z5243 u22 22) u53 53) u117 117)⟩,⟨⟨(R u76 Z522 76),(R (R Z6876 u40 40) u52 52),(R u76 Z522 76),(R u76 Z522 76)⟩,(R u106 Z1740 106),Z3430,(R (R Z5517 u53 53) u117 117)⟩,⟨⟨(R u71 Z742 71),(R (R Z7244 u24 24) u108 108),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1963,Z3823,(R (R (R Z5828 u53 53) u109 109) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6376,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1141 7),(R (R Z7578 u24 24) u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2632,Z4966⟩,⟨⟨(R u71 Z324 71),Z6758,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u63 Z1557 63),(R Z7740 u28 28),(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z5357 u50 50) u90 90)⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z6965,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,Z1771,Z3512,(R (R Z5599 u38 38) u107 107)⟩,⟨⟨(R u76 Z797 76),Z7282,(R u76 Z797 76),(R u76 Z797 76)⟩,(R u71 Z2016 71),Z3883,Z6000⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6472,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1274 121),(R Z7601 u108 108),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2714 u84 84) u120 120),(R (R Z5066 u22 22) u84 84)⟩,⟨⟨(R u71 Z367 71),(R Z6831 u24 24),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1635,(R (R (R Z7764 u28 28) u52 52) u108 108),Z1635,Z1635⟩,Z3322,(R (R Z5427 u53 53) u117 117)⟩,⟨⟨(R Z647 u109 109),Z7076,(R Z647 u109 109),(R Z647 u109 109)⟩,Z1822,Z3609,(R (R Z5681 u50 50) u109 109)⟩,⟨⟨Z859,Z7364,Z859,Z859⟩,(R u106 Z2171 106),(R Z4346 u50 50),(R Z6084 u40 40)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z6556 u28 28) u108 108),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1373,(R Z7673 u40 40),Z1373,Z1373⟩,(R u121 Z2955 121),(R (R Z5167 u84 84) u109 109)⟩,⟨⟨(R u65 Z431 65),Z6850,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1659,(R Z7801 u52 52),Z1659,Z1659⟩,Z3376,(R (R Z5475 u50 50) u107 107)⟩,⟨⟨(R Z702 u110 110),(R Z7147 u40 40),(R Z702 u110 110),(R Z702 u110 110)⟩,(R Z1868 u108 108),Z3651,(R (R Z5794 u107 107) u109 109)⟩,⟨⟨Z941,(R Z7447 u28 28),Z941,Z941⟩,(R (R Z2265 u12 12) u42 42),(R (R Z4518 u38 38) u107 107),Z6212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6316,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1104,(R Z7524 u28 28),Z1104,Z1104⟩,(R (R Z2506 u108 108) u110 110),(R (R Z4904 u22 22) u84 84)⟩,⟨⟨Z296,Z6724,Z296,Z296⟩,⟨Z1497,(R (R Z7719 u24 24) u108 108),Z1497,Z1497⟩,(R u121 Z3059 121),(R (R (R (R Z5281 u22 22) u53 53) u107 107) u117 117)⟩,⟨⟨(R u76 Z575 76),(R Z6891 u28 28),(R u76 Z575 76),(R u76 Z575 76)⟩,Z1750,Z3446,(R (R Z5551 u107 107) u109 109)⟩,⟨⟨Z758,(R Z7251 u28 28),Z758,Z758⟩,(R (R Z1975 u110 110) u118 118),Z3854,(R (R (R Z5853 u50 50) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6408 u24 24),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1148 7),(R (R Z7584 u24 24) u108 108),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2649,(R Z4996 u50 50)⟩,⟨⟨(R u71 Z331 71),(R Z6774 u40 40),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u63 Z1566 63),(R (R Z7746 u28 28) u52 52),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u126 (R (R (R Z3210 u110 110) u118 118) u122 122) 126),(R (R Z5390 u90 90) u109 109)⟩,⟨⟨Z605,(R Z6992 u28 28),Z605,Z605⟩,Z1787,Z3522,(R (R Z5626 u50 50) u109 109)⟩,⟨⟨(R u1 Z814 1),Z7301,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2057,(R Z4142 u84 84),(R Z6024 u52 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6500 u24 24),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1280 121),Z7612,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u63 (R u56 Z2830 56) 63),(R Z5089 u84 84)⟩,⟨⟨Z386,(R (R Z6835 u24 24) u108 108),Z386,Z386⟩,⟨Z1642,Z7770,Z1642,Z1642⟩,Z3333,(R Z5435 u109 109)⟩,⟨⟨Z652,Z7101,Z652,Z652⟩,Z1845,Z3614,(R (R (R Z5694 u50 50) u53 53) u117 117)⟩,⟨⟨Z897,(R Z7383 u40 40),Z897,Z897⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z4407 u53 53) u117 117),Z6124⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6580,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1389,(R (R Z7690 u24 24) u28 28),Z1389,Z1389⟩,(R u121 Z2959 121),(R (R (R Z5183 u53 53) u84 84) u117 117)⟩,⟨⟨(R u76 Z467 76),Z6856,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u65 Z1689 65),(R Z7811 u40 40),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z3385,(R (R (R Z5484 u53 53) u109 109) u117 117)⟩,⟨⟨(R u7 Z707 7),(R (R Z7165 u40 40) u52 52),(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1893 u38 38),Z3665,(R Z5800 u107 107)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z7459 u52 52),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,(R u47 Z2402 47),(R Z4594 u107 107),Z6240⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6260,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),(R (R Z7481 u40 40) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,(R u63 (R u47 Z2413 47) 63),(R Z4614 u107 107)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z6612 u40 40),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1427,(R (R Z7696 u24 24) u28 28),Z1427,Z1427⟩,(R (R u121 Z2964 121) u122 122),(R Z5215 u22 22)⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R Z6865 u108 108),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R u65 Z1700 65),(R (R Z7838 u52 52) u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z3415,Z5509⟩,⟨⟨(R u7 Z719 7),(R Z7216 u24 24),(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1920 u117 117),Z3732,(R (R (R Z5812 u53 53) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6336 u108 108),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1116,Z7540,Z1116,Z1116⟩,Z2589,(R (R Z4944 u90 90) u109 109)⟩,⟨⟨(R u7 Z306 7),Z6739,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u126 Z1536 126),(R (R (R Z7728 u24 24) u52 52) u108 108),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z3104,(R (R Z5292 u22 22) u50 50)⟩,⟨⟨(R u76 Z584 76),(R Z6922 u28 28),(R u76 Z584 76),(R u76 Z584 76)⟩,Z1757,Z3472,(R (R (R Z5562 u53 53) u109 109) u117 117)⟩,⟨⟨(R Z783 u12 12),Z7259,(R Z783 u12 12),(R Z783 u12 12)⟩,(R u7 Z1993 7),Z3862,Z5972⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6432 u40 40),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z7591 u28 28),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,Z2663,(R Z5031 u109 109)⟩,⟨⟨(R u7 Z339 7),(R Z6801 u40 40),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R Z7754 u28 28) u40 40),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,(R u126 Z3306 126),Z5419⟩,⟨⟨Z620,(R Z7022 u40 40),Z620,Z620⟩,(R Z1813 u107 107),Z3570,(R (R Z5648 u53 53) u117 117)⟩,⟨⟨(R u65 Z845 65),(R Z7327 u40 40),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2078,(R (R Z4278 u90 90) u107 107),Z6044⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z6520 u24 24) u108 108),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z7626 u40 40),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R Z5107 u84 84) u109 109)⟩,⟨⟨(R u65 Z415 65),(R Z6842 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1652,(R Z7780 u52 52),Z1652,Z1652⟩,Z3353,(R Z5448 u50 50)⟩,⟨⟨Z679,(R (R Z7124 u24 24) u108 108),Z679,Z679⟩,Z1854,Z3632,(R (R (R (R Z5728 u38 38) u53 53) u109 109) u117 117)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z7406 u40 40),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u47 Z2207 47),(R (R Z4456 u53 53) u117 117),Z6184⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6280 u108 108),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1047 u22 22) u53 53),Z7506,(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,(R u47 Z2461 47),(R Z4644 u109 109)⟩,⟨⟨(R Z269 u38 38),Z6652,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1447,(R (R Z7708 u24 24) u108 108),Z1447,Z1447⟩,(R u57 Z3021 57),(R (R (R Z5231 u22 22) u53 53) u117 117)⟩,⟨⟨(R Z515 u12 12),(R Z6872 u52 52),(R Z515 u12 12),(R Z515 u12 12)⟩,Z1706,Z3425,Z5514⟩,⟨⟨(R u71 Z733 71),Z7232,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1951,Z3762,(R Z5821 u109 109)⟩⟩,⟨⟨⟨Z35,(R Z6364 u28 28),Z35,Z35⟩,⟨(R Z1126 u118 118),(R Z7568 u28 28),(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R (R Z2611 u118 118) u122 122),(R Z4957 u107 107)⟩,⟨⟨(R u71 Z319 71),(R Z6754 u28 28),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1547 u90 90),(R Z7735 u28 28),(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R (R Z3120 u108 108) u122 122),(R (R (R Z5323 u53 53) u90 90) u117 117)⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z6940,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,Z1766,Z3501,(R (R Z5577 u53 53) u117 117)⟩,⟨⟨Z794,(R Z7267 u40 40),Z794,Z794⟩,(R u71 Z2007 71),Z3868,(R Z5988 u24 24)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6460,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 Z1239 57),(R Z7596 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2695,(R (R Z5047 u53 53) u117 117)⟩,⟨⟨(R u71 Z364 71),Z6823,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R Z7759 u28 28) u40 40) u108 108),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,Z3319,Z5424⟩,⟨⟨Z631,Z7062,Z631,Z631⟩,(R Z1817 u107 107),Z3591,(R (R (R Z5676 u53 53) u107 107) u117 117)⟩,⟨⟨(R u65 Z853 65),(R Z7347 u24 24),(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z2082 u120 120),Z4322,(R Z6064 u28 28)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z6544 u28 28),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1358,Z7654,Z1358,Z1358⟩,(R u57 Z2941 57),(R (R Z5158 u84 84) u107 107)⟩,⟨⟨(R u65 Z424 65),(R Z6847 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1656,(R (R Z7792 u52 52) u108 108),Z1656,Z1656⟩,Z3372,(R (R (R Z5460 u38 38) u53 53) u117 117)⟩,⟨⟨Z692,Z7138,Z692,Z692⟩,Z1863,Z3644,(R (R (R Z5790 u50 50) u107 107) u109 109)⟩,⟨⟨Z926,Z7428,Z926,Z926⟩,Z2259,Z4494,Z6200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6304,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1074 u117 117),(R (R Z7517 u24 24) u40 40),(R Z1074 u117 117),(R Z1074 u117 117)⟩,(R (R (R Z2502 u108 108) u110 110) u111 111),(R (R (R Z4680 u50 50) u53 53) u117 117)⟩,⟨⟨Z293,(R Z6688 u40 40),Z293,Z293⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z7716 u24 24) u52 52),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u57 Z3033 57),(R (R (R Z5254 u22 22) u53 53) u117 117)⟩,⟨⟨(R Z545 u107 107),(R Z6877 u40 40),(R Z545 u107 107),(R Z545 u107 107)⟩,(R u106 Z1743 106),Z3441,(R Z5526 u50 50)⟩,⟨⟨(R u71 Z745 71),(R Z7247 u24 24),(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z1971 u110 110) u118 118),Z3827,(R Z5830 u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6380,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1143 7),(R Z7581 u24 24),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2635 u52 52),(R Z4971 u109 109)⟩,⟨⟨(R u71 Z326 71),(R Z6759 u40 40),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u63 Z1560 63),(R Z7741 u28 28),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u126 Z3195 126),(R (R (R Z5382 u90 90) u107 107) u109 109)⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z6976,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,Z1773,Z3517,(R (R (R Z5604 u38 38) u53 53) u117 117)⟩,⟨⟨(R u76 Z803 76),(R (R Z7283 u40 40) u108 108),(R u76 Z803 76),(R u76 Z803 76)⟩,(R u71 Z2019 71),Z3886,Z6004⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6476 u40 40),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1276 121),(R Z7603 u52 52),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2715 u84 84) u120 120),(R (R (R Z5080 u84 84) u90 90) u109 109)⟩,⟨⟨(R u71 Z368 71),(R Z6832 u24 24),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1637,(R (R Z7765 u28 28) u108 108),Z1637,Z1637⟩,Z3323,Z5431⟩,⟨⟨(R Z649 u109 109),(R Z7077 u40 40),(R Z649 u109 109),(R Z649 u109 109)⟩,Z1827,Z3610,(R (R (R Z5683 u53 53) u109 109) u117 117)⟩,⟨⟨Z864,(R Z7366 u108 108),Z864,Z864⟩,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R Z4356 u53 53) u117 117),Z6100⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z6568 u28 28),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1375,(R Z7674 u108 108),Z1375,Z1375⟩,(R u121 Z2956 121),(R (R (R (R Z5168 u53 53) u84 84) u109 109) u117 117)⟩,⟨⟨Z440,(R Z6851 u40 40),Z440,Z440⟩,⟨(R u1 Z1663 1),(R Z7803 u40 40),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z3378,(R (R (R Z5477 u53 53) u107 107) u117 117)⟩,⟨⟨(R Z703 u110 110),(R Z7153 u40 40),(R Z703 u110 110),(R Z703 u110 110)⟩,(R Z1869 u108 108),Z3656,(R (R Z5796 u50 50) u107 107)⟩,⟨⟨Z942,(R (R Z7451 u28 28) u52 52),Z942,Z942⟩,(R (R Z2266 u12 12) u42 42),(R (R Z4530 u38 38) u50 50),(R Z6216 u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6320,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1105,(R Z7525 u28 28),Z1105,Z1105⟩,(R u121 Z2535 121),(R (R Z4913 u84 84) u109 109)⟩,⟨⟨Z298,Z6725,Z298,Z298⟩,⟨Z1498,(R (R Z7721 u24 24) u52 52),Z1498,Z1498⟩,Z3071,(R (R (R Z5286 u22 22) u50 50) u109 109)⟩,⟨⟨(R u76 Z577 76),Z6895,(R u76 Z577 76),(R u76 Z577 76)⟩,(R u106 Z1752 106),Z3447,(R Z5552 u107 107)⟩,⟨⟨Z774,(R (R Z7253 u28 28) u108 108),Z774,Z774⟩,(R (R Z1976 u110 110) u118 118),Z3858,(R (R (R Z5858 u50 50) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6412 u28 28),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1149 7),(R (R Z7586 u24 24) u52 52),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2658,(R (R (R Z5008 u38 38) u53 53) u117 117)⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z6775 u108 108),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1574,(R Z7748 u28 28),Z1574,Z1574⟩,(R u63 (R u47 Z3231 47) 63),(R (R (R (R Z5393 u53 53) u90 90) u109 109) u117 117)⟩,⟨⟨Z606,(R Z6995 u28 28),Z606,Z606⟩,Z1788,Z3524,(R Z5627 u109 109)⟩,⟨⟨(R u1 Z817 1),(R Z7302 u40 40),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2058,(R (R Z4154 u84 84) u107 107),Z6028⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6504 u24 24),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1282 u90 90),(R Z7613 u40 40),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u56 Z2832 56),(R (R Z5093 u84 84) u107 107)⟩,⟨⟨Z387,(R (R Z6837 u24 24) u52 52),Z387,Z387⟩,⟨Z1643,(R Z7772 u108 108),Z1643,Z1643⟩,Z3335,Z5436⟩,⟨⟨Z653,Z7112,Z653,Z653⟩,Z1847,Z3615,(R Z5696 u50 50)⟩,⟨⟨Z909,(R Z7384 u108 108),Z909,Z909⟩,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R Z4408 u53 53) u117 117),(R Z6152 u40 40)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6584 u40 40),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1390,(R (R Z7691 u24 24) u28 28),Z1390,Z1390⟩,(R u121 Z2960 121),(R (R (R (R Z5204 u22 22) u53 53) u90 90) u117 117)⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R Z6858 u40 40),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R u65 Z1692 65),(R (R Z7813 u52 52) u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3386,(R Z5488 u50 50)⟩,⟨⟨(R u7 Z710 7),Z7182,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1894 u38 38) u53 53),Z3666,(R (R Z5802 u50 50) u107 107)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z7463 u40 40),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,(R u47 Z2403 47),(R (R Z4598 u50 50) u107 107),Z6244⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6268,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1023,(R Z7491 u28 28),Z1023,Z1023⟩,(R u63 (R u47 Z2415 47) 63),(R (R Z4628 u50 50) u109 109)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z6632,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u76 Z1430 76),(R Z7699 u24 24),(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z3018,(R (R Z5216 u22 22) u50 50)⟩,⟨⟨(R u106 Z484 106),(R Z6867 u52 52),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u65 Z1701 65),(R (R (R Z7844 u40 40) u52 52) u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3417,(R Z5510 u38 38)⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R Z7217 u28 28),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,(R (R Z1921 u109 109) u117 117),Z3752,(R (R Z5817 u50 50) u109 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6348,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1119,Z7546,Z1119,Z1119⟩,Z2602,(R (R (R Z4948 u53 53) u90 90) u117 117)⟩,⟨⟨(R u7 Z312 7),Z6742,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u126 Z1541 126),(R (R Z7729 u24 24) u108 108),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z3106,(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117)⟩,⟨⟨(R u76 Z586 76),Z6926,(R u76 Z586 76),(R u76 Z586 76)⟩,(R u106 Z1758 106),Z3489,(R Z5564 u109 109)⟩,⟨⟨Z788,(R Z7260 u40 40),Z788,Z788⟩,(R u47 (R u7 Z1995 7) 47),Z3863,Z5976⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6448,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z7592 u28 28) u40 40),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,Z2664,(R (R (R Z5032 u53 53) u109 109) u117 117)⟩,⟨⟨(R u71 Z361 71),(R Z6808 u28 28),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z7755 u28 28) u108 108),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,(R (R Z3315 u120 120) u127 127),(R Z5420 u38 38)⟩,⟨⟨Z621,Z7047,Z621,Z621⟩,Z1814,Z3572,(R (R (R Z5659 u38 38) u53 53) u117 117)⟩,⟨⟨(R u65 Z847 65),Z7337,(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z2079 u120 120),(R Z4294 u90 90),Z6052⟩⟩,⟨⟨⟨Z141,(R (R Z6528 u24 24) u52 52),Z141,Z141⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z7637 u24 24),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R Z5119 u84 84) u109 109)⟩,⟨⟨(R u65 Z418 65),(R (R Z6843 u28 28) u40 40),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1653,(R Z7782 u40 40),Z1653,Z1653⟩,Z3355,(R (R Z5455 u38 38) u107 107)⟩,⟨⟨Z680,(R Z7128 u28 28),Z680,Z680⟩,Z1856,Z3633,(R (R Z5730 u38 38) u109 109)⟩,⟨⟨Z917,(R Z7413 u28 28),Z917,Z917⟩,Z2247,(R Z4470 u38 38),Z6188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6292,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1049 u53 53),(R (R Z7512 u24 24) u28 28),(R Z1049 u53 53),(R Z1049 u53 53)⟩,(R (R (R Z2480 u40 40) u46 46) u64 64),Z4654⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z6656 u40 40),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1461,(R Z7712 u24 24),Z1461,Z1461⟩,(R u57 Z3022 57),(R (R Z5239 u22 22) u109 109)⟩,⟨⟨(R Z518 u12 12),Z6873,(R Z518 u12 12),(R Z518 u12 12)⟩,Z1712,Z3427,(R Z5515 u50 50)⟩,⟨⟨(R u71 Z736 71),(R Z7241 u24 24),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1954,Z3763,(R (R (R (R Z5824 u50 50) u53 53) u109 109) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6368,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1127 u118 118),Z7572,(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R (R Z2612 u118 118) u122 122),(R Z4958 u109 109)⟩,⟨⟨(R u71 Z320 71),Z6755,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1553,(R (R Z7736 u28 28) u40 40),Z1553,Z1553⟩,(R (R Z3121 u108 108) u122 122),(R (R (R Z5336 u53 53) u90 90) u117 117)⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z6941 u40 40),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,Z1768,Z3503,(R (R Z5582 u53 53) u117 117)⟩,⟨⟨(R u76 Z795 76),(R Z7276 u52 52),(R u76 Z795 76),(R u76 Z795 76)⟩,(R u71 Z2010 71),Z3875,(R Z5992 u28 28)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6464,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 Z1242 57),Z7599,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2700,(R (R Z5058 u22 22) u84 84)⟩,⟨⟨(R u71 Z365 71),(R Z6824 u40 40),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z7761 u28 28) u40 40) u52 52),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z3320,(R Z5425 u50 50)⟩,⟨⟨Z637,(R Z7063 u40 40),Z637,Z637⟩,Z1818,Z3593,(R Z5678 u107 107)⟩,⟨⟨(R u65 Z854 65),(R Z7356 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u121 (R u106 Z2117 106) 121),(R Z4334 u107 107),Z6068⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z6548 u28 28),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1363 u28 28),Z7661,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u57 Z2946 57),(R (R (R (R Z5161 u53 53) u84 84) u107 107) u117 117)⟩,⟨⟨(R u65 Z427 65),Z6848,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1657,(R Z7796 u52 52),Z1657,Z1657⟩,Z3373,(R (R Z5473 u107 107) u109 109)⟩,⟨⟨(R Z700 u110 110),Z7139,(R Z700 u110 110),(R Z700 u110 110)⟩,(R Z1865 u108 108),Z3645,(R (R Z5791 u107 107) u109 109)⟩,⟨⟨Z938,(R Z7438 u24 24),Z938,Z938⟩,(R Z2263 u42 42),(R (R Z4498 u53 53) u117 117),Z6204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6308 u24 24),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R Z7520 u24 24) u52 52),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,(R (R (R Z2503 u108 108) u110 110) u111 111),(R Z4686 u50 50)⟩,⟨⟨Z294,(R (R Z6696 u52 52) u108 108),Z294,Z294⟩,⟨Z1495,(R Z7717 u24 24),Z1495,Z1495⟩,(R u121 Z3046 121),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117)⟩,⟨⟨(R u76 Z573 76),(R (R Z6879 u52 52) u108 108),(R u76 Z573 76),(R u76 Z573 76)⟩,(R u106 Z1746 106),Z3443,(R (R Z5534 u38 38) u109 109)⟩,⟨⟨(R u71 Z748 71),(R Z7248 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1972 u110 110),Z3829,(R (R (R Z5833 u53 53) u109 109) u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6400,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1145 7),(R Z7582 u24 24),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2645,(R (R Z4975 u53 53) u117 117)⟩,⟨⟨(R u71 Z327 71),Z6772,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u63 Z1562 63),(R (R Z7743 u28 28) u40 40),(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R u126 Z3199 126),(R (R Z5383 u90 90) u107 107)⟩,⟨⟨Z599,(R Z6985 u24 24),Z599,Z599⟩,Z1776,Z3519,(R Z5618 u107 107)⟩,⟨⟨Z808,(R (R Z7288 u52 52) u108 108),Z808,Z808⟩,(R u71 Z2022 71),(R Z4086 u107 107),Z6008⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6492,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1277 121),Z7606,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2717 u84 84) u120 120),(R (R (R Z5082 u50 50) u84 84) u90 90)⟩,⟨⟨(R u71 Z369 71),(R Z6833 u24 24),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1638,(R (R Z7768 u28 28) u52 52),Z1638,Z1638⟩,Z3325,(R Z5432 u38 38)⟩,⟨⟨(R Z650 u109 109),Z7089,(R Z650 u109 109),(R Z650 u109 109)⟩,Z1833,Z3611,(R Z5685 u109 109)⟩,⟨⟨Z866,(R Z7372 u40 40),Z866,Z866⟩,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z4392 u109 109),Z6108⟩⟩,⟨⟨⟨Z194,Z6572,Z194,Z194⟩,⟨Z1379,(R (R Z7688 u24 24) u28 28),Z1379,Z1379⟩,(R u121 Z2957 121),(R (R Z5172 u50 50) u84 84)⟩,⟨⟨(R Z461 u12 12),(R Z6852 u108 108),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u1 Z1666 1),(R (R Z7808 u40 40) u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z3382,(R Z5481 u109 109)⟩,⟨⟨(R Z704 u110 110),(R Z7158 u40 40),(R Z704 u110 110),(R Z704 u110 110)⟩,(R Z1870 u108 108),Z3661,(R Z5797 u107 107)⟩,⟨⟨Z943,Z7455,Z943,Z943⟩,(R (R Z2268 u12 12) u42 42),(R (R (R Z4540 u38 38) u53 53) u117 117),Z6232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6324,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1108,(R Z7530 u28 28),Z1108,Z1108⟩,(R u121 Z2542 121),(R (R Z4915 u50 50) u84 84)⟩,⟨⟨(R u7 Z302 7),(R Z6726 u40 40),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1499,(R Z7722 u24 24),Z1499,Z1499⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5287 u22 22) u109 109)⟩,⟨⟨(R u76 Z578 76),(R Z6896 u40 40),(R u76 Z578 76),(R u76 Z578 76)⟩,(R u106 Z1753 106),Z3469,(R (R (R Z5555 u53 53) u107 107) u117 117)⟩,⟨⟨(R Z779 u12 12),(R (R Z7255 u28 28) u52 52),(R Z779 u12 12),(R Z779 u12 12)⟩,Z1977,Z3859,Z5956⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6416,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1222,(R Z7588 u28 28),Z1222,Z1222⟩,Z2660,(R (R Z5021 u107 107) u109 109)⟩,⟨⟨Z334,(R Z6777 u52 52),Z334,Z334⟩,⟨Z1580,(R (R Z7749 u28 28) u40 40),Z1580,Z1580⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5395 u90 90) u109 109)⟩,⟨⟨Z609,Z7003,Z609,Z609⟩,Z1791,Z3563,(R (R (R Z5628 u53 53) u109 109) u117 117)⟩,⟨⟨(R u1 Z823 1),Z7314,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2067,(R (R Z4166 u50 50) u84 84),Z6032⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6508 u24 24),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1296,(R Z7618 u40 40),Z1296,Z1296⟩,(R u63 (R u56 Z2833 56) 63),(R (R Z5096 u50 50) u84 84)⟩,⟨⟨(R u1 Z389 1),(R Z6839 u28 28),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1646,Z7776,Z1646,Z1646⟩,Z3341,(R Z5437 u50 50)⟩,⟨⟨Z654,(R Z7121 u24 24),Z654,Z654⟩,Z1848,Z3616,(R (R Z5720 u38 38) u107 107)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z7386 u52 52),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u47 Z2194 47),(R Z4434 u107 107),Z6172⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6588 u108 108),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1391,(R (R (R Z7692 u24 24) u28 28) u40 40),Z1391,Z1391⟩,(R u121 Z2961 121),(R (R Z5211 u22 22) u38 38)⟩,⟨⟨(R u106 Z473 106),(R Z6861 u52 52),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u65 Z1694 65),(R (R Z7823 u40 40) u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z3388,(R (R Z5490 u53 53) u117 117)⟩,⟨⟨(R u7 Z713 7),Z7196,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1895 u38 38) u53 53),Z3668,(R (R (R (R Z5803 u50 50) u53 53) u107 107) u117 117)⟩,⟨⟨(R Z967 u84 84),Z7468,(R Z967 u84 84),(R Z967 u84 84)⟩,(R u63 (R u47 Z2404 47) 63),(R Z4602 u107 107),Z6248⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19603 ok19603)
