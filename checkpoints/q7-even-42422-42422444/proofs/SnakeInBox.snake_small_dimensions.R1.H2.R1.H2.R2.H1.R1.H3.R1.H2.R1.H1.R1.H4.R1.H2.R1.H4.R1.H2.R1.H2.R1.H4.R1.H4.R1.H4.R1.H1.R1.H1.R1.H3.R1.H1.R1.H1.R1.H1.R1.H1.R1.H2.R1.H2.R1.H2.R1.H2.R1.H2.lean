import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s14907 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 6051198665889813790732) (lf 90117) (lf 90117)) (lf 3288719403) (lf 61029808136231) (lf 954857686116761644)) (node (node (lf 1663115) (lf 8191246162823429537812) (lf 1663115) (lf 1663115)) (lf 12819325087) (lf 3178761) (lf 112155286831158)) (node (lf 116558702747794) (lf 927853687049044106) (lf 112159514787892) (lf 7822338331533634011208)) (node (lf 6509830175) (lf 14295802005) (lf 981870486713958428) (lf 5903633718300100444168))) (node (node (node (lf 1335431) (lf 7231817308207136849932) (lf 1335431) (lf 1335431)) (lf 16040452267) (lf 60480320978986) (lf 900822184887795764)) (node (node (lf 1302667) (lf 6494019608349008805910) (lf 1302667) (lf 1302667)) (lf 15235342531) (lf 3195173) (lf 1008918473160097846)) (node (lf 50031738707987) (lf 6375989323) (lf 125353654517814) (lf 8486529204579442917448)) (node (lf 2886000675) (lf 50033282596890) (lf 8855337961075482624028) (lf 7305604282303086018568))) (node (node (node (lf 2483200005) (lf 6051207677487115059220) (lf 2483200005) (lf 2483200005)) (lf 1466419) (lf 16175194287) (lf 1008916274136809524)) (node (node (lf 3288604689) (lf 7305649331493499338784) (lf 3288604689) (lf 3288604689)) (lf 7822338331541218279556) (lf 3162439) (lf 7822320309438543102010)) (node (lf 15944730714125) (lf 15101190349) (lf 918844284206678088) (lf 8486511196778003169364)) (node (lf 10847144907794593103878) (lf 1008928926708908190) (lf 900814488306352172) (lf 8191093033839028895752))) (node (node (node (lf 1122439) (lf 7010483405318030360596) (lf 1122439) (lf 1122439)) (lf 1531963) (lf 1859795) (lf 1008926169741606964)) (node (node (lf 12013707411) (lf 792726999885283370) (lf 12013707411) (lf 12013707411)) (lf 13490512069) (lf 85770967089180) (lf 1026930672914726976)) (node (lf 6375596059) (lf 1728595) (lf 1026943869671735392) (lf 6124949611188743929864)) (node (lf 90067113590792198824411146) (lf 15504023779) (lf 900814488306450476) (lf 7010555456314998652936)))) (node (node (node (node (lf 286731) (lf 7010429357724455305228) (lf 286731) (lf 286731)) (lf 3154468903) (lf 130857387704518) (lf 981879283881033772)) (node (node (lf 81000833945388945089052676) (lf 1071938082557460500) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 4362584096) (lf 3260685) (lf 125351036977206)) (node (lf 450583) (lf 42336231399437) (lf 123154631229492) (lf 918844282260521032)) (node (lf 6509830161) (lf 64877494943766) (lf 85769020932124) (lf 6493929528659879837704))) (node (node (node (lf 1597579) (lf 7305631306099873546252) (lf 1597579) (lf 1597579)) (lf 1450033) (lf 1974445) (lf 109955995140148)) (node (node (lf 1433735) (lf 7305793441184017317910) (lf 1433735) (lf 1433735)) (lf 55530505150531) (lf 3309863) (lf 116555346772022)) (node (lf 120407194837147) (lf 7449862223) (lf 900822189384204346) (lf 8043735291414593568844)) (node (lf 12013854883) (lf 122060489244826) (lf 8043735265026314502172) (lf 6272613635771236352008))) (node (node (node (lf 13221568645) (lf 7231799298206673846292) (lf 13221568645) (lf 13221568645)) (lf 3959873587) (lf 1974385) (lf 1080973869248479284)) (node (node (lf 1187981) (lf 8191237162221244547104) (lf 1187981) (lf 1187981)) (lf 8412670172896167501956) (lf 3195211) (lf 900822187169611834)) (node (lf 720662262378037388) (lf 16175079629) (lf 1026930672914726919) (lf 8412724223781565628506)) (node (lf 1035923583015338118) (lf 794656) (lf 1008900880973856812) (lf 7231871349203642138632))) (node (node (node (lf 1122313) (lf 8191075026037589147668) (lf 1122313) (lf 1122313)) (lf 105015911276715) (lf 974951) (lf 1080983764853276724)) (node (lf 12013756563) (lf 13490512009) (lf 954848892238331932) (lf 981901273039798336)) (node (lf 10805829783) (lf 14698586323) (lf 1080990363735162982) (lf 7305541231908302716936)) (node (lf 783720904639398026) (lf 1035953273856082082) (lf 1008900880973955116) (lf 7453340364479616499720)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8191020978444014092300) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 7449468967) (lf 62129454243941) (lf 4295409716)) (node (node (lf 7527046280383705464964) (lf 7305631311597431685142) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 5033730115) (lf 3244303) (lf 954873077803057206)) (node (lf 2214780949) (lf 1679563) (lf 131950724382772) (lf 8412670170690432434248)) (node (lf 88521290514576) (lf 1745097) (lf 954848888547180572) (lf 7453160220494521352200))) (node (node (node (lf 7158066364012550996100) (lf 738667311682322444) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11215908654132681342992) (lf 131956697825452) (lf 123151745286196)) (node (node (lf 1695919) (lf 8191246163922941165590) (lf 1695919) (lf 1695919)) (lf 55531042086981) (lf 3260715) (lf 119853881704502)) (node (lf 120409073868947) (lf 1958095) (lf 109955995140103) (lf 8412724216084984234060)) (node (lf 1351717) (lf 6510338139) (lf 954848890023739420) (lf 7453205256490795139080))) (node (node (node (lf 11074183301) (lf 675621314945531924) (lf 11074183301) (lf 11074183301)) (lf 3557179428) (lf 7584202800) (lf 112157300195380)) (node (node (lf 11879587985) (lf 8781541979780278698016) (lf 11879587985) (lf 11879587985)) (lf 927851487757353094) (lf 3309929) (lf 981886980462428218)) (node (lf 87971467526284) (lf 16174882961) (lf 1035937874518523976) (lf 1035947768177016922)) (node (lf 1450149) (lf 1843361) (lf 94562295398444) (lf 747672311913824264))) (node (node (node (lf 1138699) (lf 738671709728833556) (lf 1138699) (lf 1138699)) (lf 104466155454618) (lf 1949918) (lf 1080987063388209204)) (node (lf 29139004465171) (lf 1646729) (lf 1026915282369413164) (lf 1026940568519524416)) (node (lf 12819095707) (lf 981901281160872082) (lf 7379472334386467536924) (lf 5903624711100845686792)) (node (lf 26941055131685) (lf 57181383442468) (lf 8043681230626878980140) (lf 8191246156226359771144)))) (node (node (node (node (lf 1335429) (lf 6051207673089068548108) (lf 1335429) (lf 1335429)) (lf 12819243183) (lf 1621357445551800420) (lf 123151745204276)) (node (node (lf 1187975) (lf 6272631657866327261206) (lf 1187975) (lf 1187975)) (lf 14161584323) (lf 3195163) (lf 109958276907062)) (node (lf 2147663892) (lf 13758931085) (lf 109955995058183) (lf 8412697192288196706376)) (node (lf 123156108132496) (lf 52232909840411) (lf 1080949679992602652) (lf 6125012661583527231496))) (node (node (node (lf 4630585349) (lf 792710507210866700) (lf 4630585349) (lf 4630585349)) (lf 11879686289) (lf 110620845065368920025317422) (lf 131948912050228)) (node (node (lf 2214731789) (lf 6125039693076896153626) (lf 2214731789) (lf 2214731789)) (lf 125907571875973) (lf 3211569) (lf 1080987063388209206)) (node (lf 8043618172539877081226) (lf 14966972615) (lf 116557292929088) (lf 8486484175180238897236)) (node (lf 15369347237) (lf 15101321423) (lf 8412724189696705167388) (lf 6493992579054663139336))) (node (node (node (lf 73735) (lf 7305604288900155785236) (lf 73735) (lf 73735)) (lf 34638307581975) (lf 811091) (lf 1026937269984591924)) (node (node (lf 1812111379) (lf 7305703376888051138596) (lf 1812111379) (lf 1812111379)) (lf 57729259987013) (lf 3342703) (lf 918844280247222336)) (node (lf 4228128799) (lf 1080977173958426768) (lf 1008922874092453972) (lf 5534653800828964536328)) (node (lf 1400875) (lf 6778806339) (lf 1008900880973873196) (lf 7305676339897124077576))) (node (node (node (lf 614411) (lf 792714905257377812) (lf 614411) (lf 614411)) (lf 35738356244535) (lf 3195139) (lf 900822184887795766)) (node (lf 117108525670547) (lf 99739700883462732043010058) (lf 9060220980) (lf 123152416636992)) (node (lf 14966841503) (lf 46734747664404) (lf 8486276978811053899804) (lf 7305577260705321746440)) (node (lf 26391299309580) (lf 1892455) (lf 8855337969871575646252) (lf 999873891047030792))))) (node (node (node (node (node (lf 155653) (lf 6124985642184786214924) (lf 155653) (lf 155653)) (lf 3288719399) (lf 4353927054535982596166) (lf 8855392013067104190508)) (node (node (lf 1155085) (lf 891794097059708948) (lf 1155085) (lf 1155085)) (lf 105015844126878) (lf 3211529) (lf 116553870213174)) (node (lf 116558232961156) (lf 981897982156300426) (lf 116557561364532) (lf 8043699260418551283784)) (node (lf 4362346525) (lf 117112082825364) (lf 1008892084880834588) (lf 6051207670890045292552))) (node (node (node (lf 1597575) (lf 7305604284502109274124) (lf 1597575) (lf 1597575)) (lf 12819226791) (lf 58830449360938) (lf 981886979388424244)) (node (node (lf 1433739) (lf 7305703369191469744150) (lf 1433739) (lf 1433739)) (lf 14161633475) (lf 3162407) (lf 981901273039798326)) (node (lf 85231410240267290920763402) (lf 7449731147) (lf 126452897726518) (lf 1026930673317609544)) (node (lf 12013838499) (lf 122610245066907) (lf 7822338307344378200092) (lf 7453178234893030866952))) (node (node (node (lf 9463472261) (lf 6124994653782087483412) (lf 9463472261) (lf 9463472261)) (lf 3691421747) (lf 16040911055) (lf 1026930672914726964)) (node (node (lf 9731940489) (lf 7305676353091263610912) (lf 9731940489) (lf 9731940489)) (lf 8412634141899923931268) (lf 3227975) (lf 8043681238323460374586)) (node (lf 18143888187405) (lf 16174932173) (lf 954873081225707592) (lf 1008922871877861460)) (node (lf 10847144912193109417990) (lf 794718) (lf 918828887084269612) (lf 6272640657369000624136))) (node (node (node (lf 1237127) (lf 7231844334202947633172) (lf 1237127) (lf 1237127)) (lf 34638576050203) (lf 1859763) (lf 1026940568519524404)) (node (node (lf 14161191059) (lf 7305793455477668479024) (lf 14161191059) (lf 14161191059)) (lf 13490512069) (lf 85771235524636) (lf 109958276907072)) (node (lf 4228112407) (lf 696403) (lf 1035951068658057312) (lf 6272523563778688778248)) (node (lf 90068884478223274941366282) (lf 15369789603) (lf 918828887084367916) (lf 7305703361494888349704)))) (node (node (node (node (lf 548875) (lf 7231790286609372577804) (lf 548875) (lf 548875)) (lf 4228243499) (lf 130857387704486) (lf 8855419034664868462636)) (node (node (lf 81000834017446539126980612) (lf 5903651740395191353366) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 35738289045536) (lf 3293453) (lf 7114063926)) (node (lf 86871553228934) (lf 5167988804) (lf 125353654517812) (lf 8855355999663247949896)) (node (lf 6510092321) (lf 64876689539094) (lf 1080949679992504348) (lf 7010438362724686807048))) (node (node (node (lf 1335443) (lf 7453205258689818394636) (lf 1335443) (lf 1335443)) (lf 35737416622125) (lf 1876173) (lf 112155286831156)) (node (node (lf 1695879) (lf 8191237156723686408214) (lf 1695879) (lf 1695879)) (lf 46734412161093) (lf 3326247) (lf 1080980466318344246)) (node (lf 102814874558611) (lf 1695947) (lf 954865384912748602) (lf 8265096220299510841420)) (node (lf 15235080355) (lf 122060489179290) (lf 8265096193911231774748) (lf 6493974564656153624584))) (node (node (node (lf 10000375941) (lf 7305586274501646270484) (lf 10000375941) (lf 10000375941)) (lf 12550824099) (lf 62129856913457) (lf 954875276826345524)) (node (node (lf 10805715081) (lf 882793494874718240) (lf 10805715081) (lf 10805715081)) (lf 1630279) (lf 3342667) (lf 8855337977568157040698)) (node (lf 87971467575444) (lf 15101173905) (lf 1026930675263766600) (lf 8486511200076538052698)) (node (lf 1368229) (lf 1843423) (lf 1026915279751774252) (lf 7305658325498614562824))) (node (node (node (lf 9740205138888510980100) (lf 720657311219318804) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 105015911276699) (lf 7986798647) (lf 1026943867054456884)) (node (lf 14161240211) (lf 1646789) (lf 94567328563244) (lf 1008922871206674496)) (node (lf 12819112095) (lf 14295916739) (lf 774704901304713244) (lf 7453115184498247565320)) (node (lf 837764100167843978) (lf 1876069) (lf 94565114052652) (lf 7305793433487435923464)))) (node (node (node (node (lf 1106053) (lf 666609717644263436) (lf 1106053) (lf 1106053)) (lf 7449600047) (lf 57731273498697) (lf 109955995058228)) (node (node (lf 7527046286980976582794) (lf 7453205264187376533526) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 5033746499) (lf 3260687) (lf 981894675969933366)) (node (lf 1543675913) (lf 13758980237) (lf 102263909990454) (lf 954873079279550536)) (node (lf 1008894837821505680) (lf 1843401) (lf 981870486714056732) (lf 675614717875765256))) (node (node (node (lf 1089541) (lf 7305676342096147333132) (lf 1089541) (lf 1089541)) (lf 11216124826914795126800) (lf 1957999) (lf 125351036977204)) (node (node (lf 7600842271574581133446) (lf 891795196571336726) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 46734412128261) (lf 3309867) (lf 1080983764853276726)) (node (lf 6862900449933387776138) (lf 13893198023) (lf 109960223064128) (lf 8855464088253328293964)) (node (lf 55528894341157) (lf 53332690034767) (lf 8855392004271011168284) (lf 720650714149552136))) (node (node (node (lf 13221666949) (lf 5903651739295679725588) (lf 13221666949) (lf 13221666949)) (lf 3557179412) (lf 1974511) (lf 1080976068271767604)) (node (node (lf 1319057) (lf 909815092638990368) (lf 1319057) (lf 1319057)) (lf 8486430125394151096454) (lf 3342697) (lf 8412724206189379584058)) (node (lf 1302559) (lf 16175079569) (lf 954875280248963148) (lf 1026943867457142880)) (node (lf 1351817) (lf 1859683) (lf 900814488306368556) (lf 8781397851398063046664))) (node (node (node (lf 106507) (lf 747678908983590932) (lf 106507) (lf 106507)) (lf 104466155389082) (lf 1949886) (lf 125351439925300)) (node (lf 3557007381) (lf 1663051) (lf 1035922481624170540) (lf 119853881704512)) (node (lf 14966579355) (lf 1744981) (lf 7822194192156302082076) (lf 6124985639985762959368)) (node (lf 26941055131661) (lf 55531914428452) (lf 8265042159511796252716) (lf 891787499989942280)))) (node (node (node (node (lf 1597573) (lf 6272568601973985820684) (lf 1597573) (lf 1597573)) (lf 16040468655) (lf 13282160193960349040712) (lf 7113982004)) (node (node (lf 1302673) (lf 6493992586751244533782) (lf 1302673) (lf 1302673)) (lf 15235326147) (lf 3244315) (lf 1080973869248479286)) (node (lf 1269787) (lf 1679501) (lf 109960223064118) (lf 8855419050058031251528)) (node (lf 123156108116112) (lf 51683154083914) (lf 7822320292945868685340) (lf 6272586614173472079880))) (node (node (node (lf 1409392645) (lf 7305793435686459179020) (lf 1409392645) (lf 1409392645)) (lf 16174686381) (lf 13503521126143398363182) (lf 918844280247222324)) (node (node (lf 3288473613) (lf 7231844337501482516506) (lf 3288473613) (lf 3288473613)) (lf 125908377247941) (lf 3244337) (lf 900822184887844922)) (node (lf 1286173) (lf 16040714439) (lf 116557561364544) (lf 981901274113589332)) (node (lf 1026915284114751620) (lf 15101321375) (lf 1008892085552283676) (lf 7010501413119470108680))) (node (node (node (lf 188423) (lf 693635713455046676) (lf 188423) (lf 188423)) (lf 531458844581576742) (lf 811059) (lf 1035944469373550644)) (node (node (lf 1812127763) (lf 792723701350400036) (lf 1812127763) (lf 1812127763)) (lf 40136939708425) (lf 3252619) (lf 954873077803057216)) (node (lf 6375612447) (lf 1080987069697327248) (lf 116557293109332) (lf 5682227753418909384712)) (node (lf 58827831877675) (lf 7181492323) (lf 1026915279751790636) (lf 7453250292487068925960))) (node (node (node (lf 1155211) (lf 7453367392674450538516) (lf 1155211) (lf 1155211)) (lf 96111964126363120197550110) (lf 3252619) (lf 981886979388424246)) (node (lf 117108525670533) (lf 99740291233317385788735498) (lf 9328656436) (lf 1080987063388209216)) (node (lf 1318945) (lf 5704810516) (lf 85766202359836) (lf 8191020976244990836744)) (node (lf 11611185293) (lf 61029942616135) (lf 8043699245025388494892) (lf 5534689831825006821388))))) (node (node (node (node (node (lf 286725) (lf 6272559594774731063308) (lf 286725) (lf 286725)) (lf 4228259887) (lf 131407143526567) (lf 8265123224305089069100)) (node (node (lf 42334217805837) (lf 909808495569223700) (lf 42334217805837) (lf 42334217805837)) (lf 35738356162593) (lf 3178765) (lf 119852807749686)) (node (lf 116558702747780) (lf 981897982089117834) (lf 119855827861556) (lf 8265060189303468556360)) (node (lf 6509830173) (lf 6376022087) (lf 1026906483658752028) (lf 6124994647185017716744))) (node (node (node (lf 1204363) (lf 6125039685380314759180) (lf 1204363) (lf 1204363)) (lf 16040452263) (lf 1974501) (lf 1008908577555300404)) (node (node (lf 1695883) (lf 792716004769005590) (lf 1695883) (lf 1695883)) (lf 15235375299) (lf 3211559) (lf 1008922871206674486)) (node (lf 85232590957989897410068490) (lf 6375989319) (lf 126453166161974) (lf 8855464086054305038408)) (node (lf 15235063971) (lf 122610245001371) (lf 8412634117704157593628) (lf 6051252706886319079432))) (node (node (node (lf 10000343173) (lf 6272568606372032331796) (lf 10000343173) (lf 10000343173)) (lf 3959857203) (lf 16040911023) (lf 1035937872303685684)) (node (node (lf 10805715085) (lf 7305703374689027883040) (lf 10805715085) (lf 10805715085)) (lf 8412670170696942895236) (lf 3293511) (lf 8265042167208377647162)) (node (lf 17594132414484) (lf 16174932169) (lf 981894679258415176) (lf 8855446078252865290324)) (node (lf 88859811120685952352403462) (lf 6510329888) (lf 954857684640104492) (lf 6494001586253917896712))) (node (node (node (lf 1368199) (lf 7305631310497920057364) (lf 1368199) (lf 1368199)) (lf 34088820293674) (lf 1728691) (lf 1035947767908483124)) (node (node (lf 12013723795) (lf 999906876395864132) (lf 12013723795) (lf 12013723795)) (lf 1646791) (lf 85771235541020) (lf 1080973869248479296)) (node (lf 6375596055) (lf 6107603027) (lf 1035953267949748324) (lf 6493884492663606050824)) (node (lf 102816082665643) (lf 15504007363) (lf 954857684640202796) (lf 7453277314084833198088)))) (node (node (node (node (lf 286739) (lf 7305577262904345001996) (lf 286739) (lf 286739)) (lf 7449468971) (lf 127008761233574) (lf 8412724198492798189612)) (node (node (lf 95118293082253) (lf 6125039690877872898070) (lf 95118293082253) (lf 95118293082253)) (lf 4362469408) (lf 3162383) (lf 131948912050230)) (node (lf 10134634630) (lf 5167988748) (lf 9060565044) (lf 8043735289215570313288)) (node (lf 123705863954589) (lf 64877494845462) (lf 981870486713974812) (lf 7231799291609604079624))) (node (node (node (lf 1597587) (lf 720652913172807692) (lf 1597587) (lf 1597587)) (lf 62126769446957) (lf 1876141) (lf 116553870213172)) (node (node (lf 1433759) (lf 882787997316579350) (lf 1433759) (lf 1433759)) (lf 55530505183301) (lf 3162411) (lf 1008926169741606966)) (node (lf 120407060603027) (lf 1695943) (lf 1026922978950807610) (lf 8855392030659290234956)) (node (lf 12013887651) (lf 120410617757850) (lf 8412670146501176623132) (lf 7231844327605877866504))) (node (node (node (lf 11074117765) (lf 7453160227091591118868) (lf 11074117765) (lf 11074117765)) (lf 12550824083) (lf 7584202856) (lf 981896874993221684)) (node (node (lf 11879456905) (lf 7453376406470775062560) (lf 11879456905) (lf 11879456905)) (lf 6912811079) (lf 3318163) (lf 8265096210403906191418)) (node (lf 87971467575436) (lf 16174915729) (lf 1026930672914726923) (lf 8855446081551400173658)) (node (lf 1450151) (lf 15101321377) (lf 94565113954348) (lf 7453232278088559411208))) (node (node (node (lf 13490004101) (lf 6272631656766815633428) (lf 13490004101) (lf 13490004101)) (lf 105015911211163) (lf 974903) (lf 1035951066443415604)) (node (lf 7748434236364146507923) (lf 13490495625) (lf 94567328645164) (lf 1080980466318344256)) (node (lf 14966595743) (lf 14698569923) (lf 774704901438930972) (lf 5534689829625983565832)) (node (lf 837765199679471754) (lf 57731139018789) (lf 1080958476085624876) (lf 8191237149027105013768)))) (node (node (node (node (lf 1138821) (lf 8781316788803793485836) (lf 1138821) (lf 1138821)) (lf 11879702699) (lf 62129454243913) (lf 116553870131252)) (node (node (lf 81605370723245044590002182) (lf 8191075027137100775446) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 13356277955) (lf 3293455) (lf 1008916274136809526)) (node (lf 2214780937) (lf 13758980237) (lf 9060220982) (lf 8855392028460266979400)) (node (lf 123156108132508) (lf 15034122440) (lf 1026906483658850332) (lf 8781325793804024987656))) (node (node (node (lf 872488965) (lf 765688909446594572) (lf 872488965) (lf 872488965)) (lf 11216124835161333678096) (lf 62129856929895) (lf 126450682822708)) (node (node (lf 1187857) (lf 8781541974282720559126) (lf 1187857) (lf 1187857)) (lf 55531042021381) (lf 3326251) (lf 1026943867054456886)) (node (lf 8043492070650799079562) (lf 14966972619) (lf 109955995140107) (lf 8265123246295321624660)) (node (lf 10773132750418740527108) (lf 6510338127) (lf 8265123215508996046876) (lf 8781370829800298774536))) (node (node (node (lf 13221798021) (lf 6125012668180596998164) (lf 13221798021) (lf 13221798021)) (lf 29140413874196) (lf 16175194289) (lf 981901273039798324)) (node (node (lf 1450129) (lf 7305676355290286866468) (lf 1450129) (lf 1450129)) (lf 1035941177416278150) (lf 3285391) (lf 8486511182484352008250)) (node (lf 2214846491) (lf 1080987069697327304) (lf 1026932874287022156) (lf 8855464099248444571744)) (node (lf 1450121) (lf 6913040483) (lf 954857684640120876) (lf 6494019600652427411464))) (node (node (node (lf 221195) (lf 6494019607249497178132) (lf 221195) (lf 221195)) (lf 102816283967642) (lf 1818814) (lf 1080989262411497524)) (node (lf 5704491029) (lf 58829979623499) (lf 94567328989228) (lf 1080983764853276736)) (node (lf 12819095703) (lf 5704925252) (lf 8043555121041219354652) (lf 6493920521460625080328)) (node (lf 24741897609229) (lf 57181383196708) (lf 8412616112101741101100) (lf 8781541966586139164680)))) (node (node (node (node (lf 1138823) (lf 6493929530858903093260) (lf 1138823) (lf 1138823)) (lf 11745452199) (lf 61030076604459) (lf 131948911968308)) (node (node (lf 1433745) (lf 738672809240461334) (lf 1433745) (lf 1433745)) (lf 13624729795) (lf 3277083) (lf 954875276826345526)) (node (lf 50031738724379) (lf 1695823) (lf 112159514787894) (lf 8412724213885960978504)) (node (lf 2617548835) (lf 51683154083866) (lf 8265042150715703230492) (lf 6493947543058389352456))) (node (node (node (lf 2483134469) (lf 5682272796012252938260) (lf 2483134469) (lf 2483134469)) (lf 16174686353) (lf 16175194343) (lf 954873077803057204)) (node (node (lf 2214731785) (lf 7305631313796454940698) (lf 2214731785) (lf 2214731785)) (lf 117111747289221) (lf 3309887) (lf 954865381221597242)) (node (lf 18143888236565) (lf 16040845519) (lf 125353386082368) (lf 8855419056655101018196)) (node (lf 1368103) (lf 14967070927) (lf 8855446047466539712540) (lf 7305649318299359805448))) (node (node (node (lf 319495) (lf 6125039689778361270292) (lf 319495) (lf 319495)) (lf 531458844581576726) (lf 679987) (lf 116555346772020)) (node (node (lf 10134659219) (lf 7305793448880598712356) (lf 10134659219) (lf 10134659219)) (lf 57729259986953) (lf 3187075) (lf 981894675969933376)) (node (lf 2080595991) (lf 1080987069697294480) (lf 1026943867054456839) (lf 5903588682303826657288)) (node (lf 58827831894059) (lf 7181459523) (lf 1080958476085542956) (lf 8191120055436793167880))) (node (node (node (lf 1269899) (lf 8191237155624174780436) (lf 1269899) (lf 1269899)) (lf 11732417495893667069982) (lf 3260675) (lf 1008908577555300406)) (node (lf 85771907383428) (lf 120410416455883) (lf 109960223064116) (lf 125351439925312)) (node (lf 2214846493) (lf 14295916741) (lf 900805692213329948) (lf 666607518621007880)) (node (lf 792728653582860428) (lf 61029942616103) (lf 8043735273822407524396) (lf 5682263784414951669772))))) (node (node (node (node (node (lf 548869) (lf 6493920523659648335884) (lf 548869) (lf 548869)) (lf 7449485359) (lf 131407143297191) (lf 8486484153190006341676)) (node (node (lf 80999653353768227677749252) (lf 999880488116797460) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 4362584112) (lf 3195149) (lf 123151745286198)) (node (lf 3691241495) (lf 1679437) (lf 123154362794036) (lf 8486421118188385828936)) (node (lf 53330676293661) (lf 6375923735) (lf 1035913683047710748) (lf 6272568599774962565128))) (node (node (node (lf 1335435) (lf 7231844329804901122060) (lf 1335435) (lf 1335435)) (lf 16040583343) (lf 1974477) (lf 102261695397940)) (node (node (lf 1302663) (lf 7305766419586253045782) (lf 1302663) (lf 1302663)) (lf 1613893) (lf 3227943) (lf 1026937269984591926)) (node (lf 102815008792731) (lf 7449731143) (lf 131950724382774) (lf 1080973869248757832)) (node (lf 11476983971) (lf 122060489244874) (lf 8486421093999130017820) (lf 6125039683181291503624))) (node (node (node (lf 11074084997) (lf 6493929535256949604372) (lf 11074084997) (lf 11074084997)) (lf 3557187603) (lf 1080995317645164718) (lf 109958276907060)) (node (node (lf 11879456909) (lf 7305793446681575456800) (lf 11879456909) (lf 11879456909)) (lf 8412670172895966150788) (lf 3162443) (lf 8412616119798322495546)) (node (lf 86322065875085) (lf 13758963857) (lf 1008916276754251848) (lf 8855464092651374805076)) (node (lf 11745419427) (lf 6510329888) (lf 981879282806980652) (lf 7010510420318724866056))) (node (node (node (lf 1630343) (lf 7453205263087864905748) (lf 1630343) (lf 1630343)) (lf 34088820293658) (lf 15168323762) (lf 119853881704500)) (node (node (lf 14161207443) (lf 999907975907491910) (lf 14161207443) (lf 14161207443)) (lf 13490512009) (lf 918820095219302428) (lf 1026932871938015296)) (node (lf 10805829787) (lf 745555) (lf 126453166194790) (lf 7010393326728413020168)) (node (lf 6862972516324592599178) (lf 15504007331) (lf 981879282807078956) (lf 7305766411889671651336)))) (node (node (node (node (lf 548899) (lf 7453151215494289850380) (lf 548899) (lf 548899)) (lf 4228243495) (lf 130857387475110) (lf 1008900881645305900)) (node (node (lf 112710479126669) (lf 6493974572352735019030) (lf 112710479126669) (lf 112710479126669)) (lf 4765294659) (lf 3211535) (lf 918844280247222326)) (node (lf 10604437638) (lf 13758980293) (lf 9329000500) (lf 8265096218100487585864)) (node (lf 123705863938193) (lf 1843413) (lf 900805692213428252) (lf 7305586267904576503816))) (node (node (node (lf 1597603) (lf 7305649320498383061004) (lf 1597603) (lf 1597603)) (lf 62125695672337) (lf 1679533) (lf 119852807749684)) (node (node (lf 1695903) (lf 7453376400973216923670) (lf 1695903) (lf 1695903)) (lf 55531042054213) (lf 3195179) (lf 1035947767908483126)) (node (lf 120409073885339) (lf 1827023) (lf 1080966174479351866) (lf 8486484170782192386124)) (node (lf 15235113123) (lf 1826911) (lf 8486457122796149047324) (lf 7305631303900850290696))) (node (node (node (lf 13221601413) (lf 8191029990041315360788) (lf 13221601413) (lf 13221601413)) (lf 102266595197074) (lf 62129789796400) (lf 1008918473160097844)) (node (node (lf 1187977) (lf 891800694129475616) (lf 1187977) (lf 1187977)) (lf 98531217785703672605851654) (lf 3228009) (lf 8486484160886587736122)) (node (lf 86321998758028) (lf 16175079625) (lf 1026930675532202056) (lf 1026940568922259546)) (node (lf 1368201) (lf 15101321377) (lf 1080958476085526572) (lf 8191102041038283653128))) (node (node (node (lf 900799099506311300) (lf 6493992585651732906004) (lf 900799099506311300) (lf 900799099506311300)) (lf 104466155454634) (lf 16040845503) (lf 123152416636980)) (node (lf 1220629) (lf 13490495625) (lf 918828891312324652) (lf 1008926169741606976)) (node (lf 10671579287) (lf 14698569875) (lf 774704902110019612) (lf 5682263782215928414216)) (node (lf 1417261) (lf 57181383442500) (lf 7822320301741961707564) (lf 7453376393276635529224)))) (node (node (node (node (lf 1204357) (lf 5903633720499123699724) (lf 1204357) (lf 1204357)) (lf 11879702695) (lf 62129454227529) (lf 119852807667764)) (node (node (lf 1187979) (lf 720658410730946582) (lf 1187979) (lf 1187979)) (lf 13624713411) (lf 3326223) (lf 1026930672914726966)) (node (lf 2214764553) (lf 1679557) (lf 9328656438) (lf 8265123239698251857992)) (node (lf 1008894837821505680) (lf 1794139) (lf 85769021030428) (lf 5903651732698609958920))) (node (node (node (lf 2483101701) (lf 7305703363693911605260) (lf 2483101701) (lf 2483101701)) (lf 16174686383) (lf 62129856929839) (lf 7114063924)) (node (node (lf 1140957193) (lf 8191264178321450680342) (lf 1140957193) (lf 1140957193)) (lf 125907571876035) (lf 3178801) (lf 123152416636982)) (node (lf 8043618172539944263818) (lf 16040714443) (lf 109960491499584) (lf 8412697198885266473044)) (node (lf 10773348923200854310916) (lf 15101321435) (lf 8486484144393913319452) (lf 6272631650169745866760))) (node (node (node (lf 1105927) (lf 7231817312605183361044) (lf 1105927) (lf 1105927)) (lf 3557064724) (lf 1974449) (lf 1008922871206674484)) (node (node (lf 1204243) (lf 765702103586127908) (lf 1204243) (lf 1204243)) (lf 1646665) (lf 3309935) (lf 8855446063959214129210)) (node (lf 2214846487) (lf 1008919579920498832) (lf 1008922873824018516) (lf 5460866824533992112136)) (node (lf 96768164659336) (lf 7181475939) (lf 981879282806997036) (lf 7010528434717234380808))) (node (node (node (lf 352267) (lf 765693307493105684) (lf 352267) (lf 352267)) (lf 1564735) (lf 3187075) (lf 131948912394292)) (node (lf 5704687637) (lf 58829979639883) (lf 9328574516) (lf 1026943867054456896)) (node (lf 14966579351) (lf 5704925204) (lf 8264916049926136627228) (lf 7010429355525432049672)) (node (lf 26941055082509) (lf 125909249589412) (lf 900814490588217388) (lf 8191264170624869285896)))) (node (node (node (node (lf 1204359) (lf 6125012663782550487052) (lf 1204359) (lf 1204359)) (lf 12819226795) (lf 60480320979018) (lf 102258876825652)) (node (node (lf 1695889) (lf 7305658333195195957270) (lf 1695889) (lf 1695889)) (lf 14161600707) (lf 3293467) (lf 981896874993221686)) (node (lf 50031738740763) (lf 5302214727) (lf 123154362794038) (lf 8855446071655795523656)) (node (lf 2885984291) (lf 51683154018330) (lf 8412616103305648078876) (lf 7010456377123196321800))) (node (node (node (lf 4630618117) (lf 5903633724897170210836) (lf 4630618117) (lf 4630618117)) (lf 1080961229026328720) (lf 16175194319) (lf 981894675969933364)) (node (node (lf 3288473609) (lf 882790196339834906) (lf 3288473609) (lf 3288473609)) (lf 8412670172896167502018) (lf 3350935) (lf 7527172404258653405242)) (node (lf 18143888236557) (lf 13893214409) (lf 126452897726528) (lf 8412724220483030745172)) (node (lf 10846928735012479320070) (lf 14967070879) (lf 8486529180390187106332) (lf 7453223270889304653832))) (node (node (node (lf 581639) (lf 6493974571253223391252) (lf 581639) (lf 581639)) (lf 531454995955236886) (lf 64877763379250) (lf 1080980466318344244)) (node (node (lf 10403094675) (lf 7305703380186586021930) (lf 10403094675) (lf 10403094675)) (lf 57729259970569) (lf 3219847) (lf 1008916274136809536)) (node (lf 4228112411) (lf 1080987069563076752) (lf 1026943867054456843) (lf 6051162634893771505672)) (node (lf 58827831861283) (lf 7181459491) (lf 8264979109117012951084) (lf 8781415865796572561416))) (node (node (node (lf 1400971) (lf 882786897804951572) (lf 1400971) (lf 1400971)) (lf 12819325103) (lf 3318163) (lf 109955995140150)) (node (lf 954848892909928580) (lf 120410282221763) (lf 109960491499572) (lf 1080989262411497536)) (node (lf 4362346527) (lf 14295916693) (lf 918820090991247388) (lf 5682272789415183171592)) (node (lf 1433647) (lf 57731273252903) (lf 8265096202707324796972) (lf 5903624713299868942348))))))
set_option maxRecDepth 524288 in
private def p14907 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3dc27449b9907a1fec09f883e936f092448dc46d123526d6012801501fd26ce0778252936301ec03e814c935f0da41d64481863e12024d6c36506ed06be0ed8264835b06b40d784669357119c0d78274935301dc1008494934f02ec060875c934b0cec16a49a3808e01ba2aac3650739152e1eb83f28a83152c2a082af0aa9152e15882ab0a95268611682868467107411942f987320be2245c1f3091512d625f84b4933f0144081448b810e122c2d8499d80fe087c059499b86360244214835a933303a409c47958f2a10743c844af833e07d42d84231840208c425785b0932f0c9c1fd82ce932b05c4136821f0505264e1b1837685930f541f8410581be04ca080c105002e040215fc2bf00360b224c8c0c90121263e1218250931b0da41c1498b825e0ea24c4c18b0791261e07d8382930b0da41d3497f888210fc4bf4983888202ca0c7c18f031a02ca4c0c277051125fe1a980b288470f5c211497d80ba131449d847f08f600240e042e3852a0b8c168448185260b74167848100d522960b680d30985228e45282dd114509ee1028285092a12f413d482b92fa1ec405b882a92fb02f405c876a92f7086c22a8331088d25e6099813701d60e9a119c1f1033e08ca4bbc3970781259e0b0896692eb086411f42a185420a7c23344a3894607024b9c2e505a925c621f847092df0f3c0cc496d81620d5a4b5c179050525a6131815f0245256e10c817912b5259e19284de92cb0ce41684959865a25624b1c09d01360a0a4b0c32d05a1257e124826692b30a54168494f805e0b0a484c20307fa112c48481c092832504141494b834606ea4a0c22708e124e605882828467080411981e28633032418c8090895b01dc0f8819f09590a6e14d829908cd24a61558374920f070c25482ce8af3017448344ad840212b2260c0730981137e02e892889bb01742bc4155817205520f0c07703c1136e102894a85f701e417d44d980be250226bc209127101ae02c806a824701d409141bf80ba06fa045c0730115078e03b81e2824b01d409242cf80be0b3a043c073010d071602e81c4838701740e142f980f20be2044c0730111133e26d84ce89a713744a744c789ba131a25fc4bf09b1134625f84d2899b133426b44a1899a134223cc4df08f111f626f84a0802311f4008447988f20042488c05d12b123ce03f891086bf01fc1af409180f60242478c06511e50c060408300839301940e441ed80fe07b20f3c07f03cd07a603f81e883d701fc0f542d380ce0b4a037c06100dd024e03d80928217018c085433380fa23c209ac07d026904ce03e813285ab019c16a429d853a0cca0cdc049033523b603288ec895b12b40f140dd81ba0436031810c90cf219c09f813d101d219e415814110cd12e610280c1050a08c2087c06302d2043a257c4b9095d25761e68194924f0b941ae44bd899a12f2265c4bf0995241e49381db120d23de03980bb03ee00f40434493809223da0e0c05d03810256249809492b70354261c32f01651306261808a846f08dc05944818982120217dc29305f515e62bc809492b30824493495781aa255a264c4df0991255e03f821501650c0e0408302891b016404a848d09ba1204035800512510c16040830492ab019410b80b292a711b422f4497892e02524a8c095091a1374240806a85f7107417d447785ba016423b494f891a0252494c9290381253602880fc92970a1411a45798af2070a497c011012a24bc23c44b3899a12ca4a4c0b106b9130e2618094891f123c04a41e184c607824a3c36707620e722d8c07703c1122e25984cd091516262d8865d01ea16222d8c0f301ee16c224ac495012924161228252895b12b44828230928b0cc40594943848a09424a0c1a108020712253c4db094d24fe069893d87a20662119c4af097208ca243c4df090d248e4918232927301dc02e81a11272078c252892d89be12ba2bcc92d094d135602e893882ab055409f80950112130e24684dd090912462bc8587036616fa23dc491012911de04a848d092211dc23d848109861354035493b89b6130a254c4a9099a131249cc1a1038124de0ba893580c6043a499c0b3004a042a25cc4df097124c6040832b016524b626d849089ab001c167449d89aa1272483c9070461128e49684a28933137c24c44c189ba1302497c4df091d04de03e8136925b1374240447f88fe12a2495c3d7083d24a6254809508fe1252493c1a1037d24961188923812a12dc26e848c916b0e04081413980fa04e20d5c43d08e506a60d481ab08cd227e45a889f07fa22ca490c0d3032d247e0c58288923b061c144491b8212097248cc27104e6092c0f4491788ce2456015802d07d1244e047818f029924460d7822103d1243e236810907110d7e10e81e886ab0d5404f835e921b0d8c1ba490b802e00b416049098466241e251890589ba12da481c09b013e0f02168c06705a1240603080cb00dd069605280ab0061068e0d181a508cd0cce033833305a123fe03080d305e201ba47ec0e306e10bb60b683c08337032c03082ec832b066c04d819491f70cbc1ae48f9865a019c170829505a50b9e030832d05ce0b4a43dc29d052a21ea47bc061019e0bb6176806e91eb0bd41cd43a185ea0e82479c40711d923c6075813491df092413c826491db069c10e81c891d70ec4474c3670735) (q (ReplayFast.packedGroup 6 0x242181c303060200bc151898b03d51f4600c801b03d202c418047c9825e0eaa3cbc32b06011e36097877b8752119413a4773813a027c0f4802f060114fe19e8221016514f6097853285c7102c204833905c6072c1fb40938192024a25cc1f1097107160d081c4800b03ac002453386d20ea21f3c17302090d7e1f38030834f069c1af422f80ea036c0ae892e80af090c22f403f904608bc02b803f0a660b741e88063022e225a299c22f00ae0b5c3b9878c845f015c299853d00ae0b7416d8849079608ba29ec0570a66212402b806107960e1c3f682d90ff114e61b283748a670e1c01c44c1894a0702259c3cb12ed115e2d884b3135108be1c388e480af015c16b886082b708b41464057807e056c077853d00ad056e02b8117007d02ae03b81a108f1015e055806100ce018c3c7803f07a2015a055c03f00c2019c031878f014e026408881990f5d015e08887ae807f0b5c29985391092019c030803f00ae0f443d7405780c2015c1e887ac80af018416c83d10f6500fe3cb853910921dec03380610f921fac3f9806700c20b5c01f87d10ed100fe0ad82d7017200fc054806700c2008402b84570852114c29f87e303d21fd43f782030fb20ca41fe822e80af02ac054809900ce018402b802106b20c1c217831103d21fbc3ec8321041213040f981f50fc607443de47d18156026418d87f106b11f263bd88490a720e1c3c6c06300c21e3416c87928f2f14e4424806700ca01843e587c905b21f4229cc79705be213c16b806700c622cc4308538811707dc045486187a214ca3cbc2d70a66019c424884f00c622a41e88796909f0b7416d877b1092018c1c388ac909b076c477484985ae1dca414c1a109bd12be10484ae89ab082426a47738156026418b877306b11fc6009842913211f9e14187e68ef700e43bd806700c221241e587f10ff20b6441487ec909300e442482db05be019c1e588e690931dec424803890530e04414484985ae008c009884907020b1421582c09093018c1e583d111560454464477b8ef6019c42488808ef70b5c3bd82dd110e0f2c299477b80c21dec424c3cb007120a600f80130205055603a815489931324252482385ae14ca3d3c7a7117a050441447a7828604f44114797822a231a29ec06700c614f444847738046004c2138425058514fe05580230a7d1d763ae87710eae04fc3b7475d8ee61d740a087968ee7050c09e875a87eb06cc1fa453f884e0c0229cc115119d14ce055809906ba109c1ab45238026008421583c7885e06ea189c12f029500e6189803900ce0194030801f00260f1c299818b0a0e14fc3b981030a721e9c29180f7111a1dec237840e8ee702ac04c806700c601841c8854702121e3c1ae82cd13da158a29fc06500c6018408487848a670c4c1e3803900ca018400f801309f21dcc29f8533020614e43d389e88a67019c0318061072214cc08489ea8f4f019c030801f0026040c29c80f70ef20ffc3be477389f20c4c1e3803900ce0194030801f0026103c4f687a7020614e407b877b0ee611bc29147a7815602641c8835c8a47018c030801f0026040c29c80f70eda09643bb43c78a3e062c28a43138072029c04c81990156019c03280610f4e1ecc3d783ff078e148c4f6835d07220c4a1e3c0a70132066401c806100c60aee084878080730aec01c831386260f1c2ab435b8452075a189c01f0026040c05380990332019c032835b01ee2194435885d07fe2234189840e86b70f1c283431380ca018c434883f10ba11bc4308259078a147a01cc89f003e004c15d8103014e02640cc80ab00ce018c05e88a3114e22344f68115022e212c427885105d60d6c1e08849060e00e4240806b109a120c1d28313090e1fec4dc8088914f019c0328063022a045c421884b07fe2142451c547031614ca44fc2bb05ae0e52446c5630a7e15460c583c68577029c04c81990156019c031839106ba27b42a882bb0ac614fc291818b0212225c16e889085771544055809906ae0d7403380630576223416688b2911b154405380990332045403382cd119d0aee05380990332019c16e82df0576045446383810a7b044c43242bb85be0b74209806700ca018c4588891113e22a422a846f0576228c45382850a79154605380990332019c03280630a8e14cc28d855103160424446889707fe22424f6c06700ca10f420749eb859a1e3a4f4c0f70ee514e62ab818b0a71279e1f0840c93cb03cc4dc449f81ee264a244c20309bd021e0ce82110381003602180c300dd00161d181388007098c0f980050246000c006848a800b127c24e84b309120784002808689170804245416580b6059424a44d7854a119a0e2c209038908be03c841d0342137c0e084d7095608bc25f843893c705340a880df027116b619b82a5060116162c280f301ee16b22c2c58501ea1962499c0631265278621e847093bf0abc4eec3d707dd276e0b5899c93b305340a5804b0121275e20983d507dd275621a83db083d0ade15b82b90061128e251806a93a703d44c949d188d60f6c22f49cf84ee11ca4e6c3d508bd272e158837491d70bd447549c981ee094a4e3c1b903f926fe12189be938b090c12949c3804a005407e49c180f601f40a749bf81e6094a4dec3d707e126ee040807d076e0eaa281c08100fa26ba274c4e901ea03cc28144e989c6) (ReplayFast.packedGroup 6 0x18bc35b86108bd708b44d0827713fe11ca2f2c24b04d228ca1a3c3d708410af60ec812f068e0da429e8503075a0af41d782ff007200c40474347872a0cfe19f81d90722109c1a385e50236127c2f582b7134d17ae4a386e88bcb287c2f24347825e0d1a19fc5eb024e04bc19f80b10c550cfe2f5812f0ce60cfc0ec468188e60cf423a467380720ec42824523884e018403280990a4608fc0eb433f824e01f419f462b84fe0f0423a408f85fa28b44fa827504e20064010802b043e06b414080b306d2023a17ec3bd05fa0eaa2f5ca1f0722179615c824d145224fc44f43478572093444f817b08ca262c1d783c485730ae44fa433f867e0d1a2f1c02f06e1117e4f7837486e706cc12841d9808207641b989890df90dce0ec804113121b9c475845f0de107660ec89890c6e17ac26b868a83b30dcc33981d90d02262431585e3055a0c2c2a582f3036617942f3812f135d18ae316862f0c560da409782ad075a0bcc18546818ce60dcc0ec83d70d02272c4f989810d3927ce34984d70be11a7634e870c939718fc31e89818a7a0ebc2a846818dba1b6c31485e10cfe0da40d989f283b326240ec4255878a0ebc4c0847483b307644e582550bc7178c26b8680939718ac12ac2ad140d07661eb86db0c521b642f0867f0366090c0ec846504a90dce3398372921b1a642fb84d70c8d108e157853886e70dcc020869d0846272c4c4890c946f127c321490d8dce243437044238846272e4c489ca942318fc50186929397127c317442386ca272c1b289ad06ea03dc157863a83b30bd421181d9073d19ce508867300820e4434e86550bfa1cdc26b86a2942319cc02083730d3a220624f872b8cc62324326469d825e1dec508898b075a27d41de83bf049a0c044408a188ce7010433983910e5623ac34e4a1584860d9c4a94673946e285424f8a390ce5285651b8365142928e61588538946f0adc24f862a946b27d413a802b005e0dc40d64a3388e608840f44a11803200ac062489f82960534329c04b0205170e07b837a8083286c02086530cae170c215845e8cef2644452814c8ca7170c097842b06c6194c1df837701de2862329c12f06060eaa2e1c42b0b85173605783568b87109450d80410b8619bc330864f0cae19c41b285c90c6208b450845c38b86173433b889f0c6d036621980d908e1170e2e185c70cd218bc5048433086a11c433282e387c20b8a2e1c65311d618ac44f85c2946310cc1d78470913f08b444f4a1191ea0ebc50b8286939f10cc4e74a09845a114215bc3b10aa1031608180c48083286c02083950ef6262c15b88bd875e00e23bdc12f0ef501060208a1b084a22f4350849f134d28061d78a16934f227c39e822d0bf922f645e842b11d61dcc34ec6b70d3922f63b9872b8d521ade1b383b1121d1a8624f86e8873f0bd41d0839f08b20ebc4d343e3845a113a15cc019005628c2020c42b1436109435b8041025e0f8c1ca86a10486094c12880ef0362031415c83f68d43127c35240418856286c020824304a603dc2ff872b0dd61d1439a822d05ea0a1c13b8475075e22f450040418d4a1a843568a1106ca09dc02088f48d6f286c3a186b71407090c4e4477b88ca0dbc4fa801914610ade50f812f07c6286c2338a091316093450182b71432267c1fb477386ca27b222fc12f07920f0c0bd83af029a1dec3b983aa87bf0cd4180416181de052a06cc3af078501061d784748023263c020824300ae0f7c47a845f074205841ee80d9002124361b28928829f0aac48640118246127400840c58296053c0628090809301240eb43e388c60f8c4fa4a318206289a501c0a1140528be04b80a506b928b603e802713e928ae2128354943710ac2128a1a93af0cd44eb4a29815a0a0448c46538ca619a44758676944f28641388a2582d6052a511c27104e601fc0184a2180fa01fc1394a1f812e02840cc89b0825704ac4fa4a1d82f60a22018c24b049a00c250dc39106a928660a5814f018a066250bc27708e928561d888f4942705cc5014a118d7217644d08686941f088423948f384de23cc2334a0d8d5a0e843504a0b852e0c02504c24b07c6119a503c2f506152816206840b06770cec1684a03815a05e448c4a018486094c14680ef02f6052a4ffc433089d27f60d883f693f70f841fb49f989ae1ac24fbc4d70d6d27d613a8271043e07a24f9c24304ab09541f982a701de0e0a4f8c36900a30154028838293df0ac4157870893db03dc1bb41d98236076413a49eb836626f24f4c46308111e361c3881086071e3418189d7866e11c24bfc97f08e1128625084c493530a0423a44cf899e11ea44fc18b0519023e047889e846f08f411b49a788e2266e219841e89af06cc4c742a38546135a4c3c2b106150de6129845d06f1239e0d8825091930d8c4e548bd82360e7a456c03f0a8d22ae0c283c8915306142ca42bd857a261a453c0df01f9228e0158138868f0d1c059489f8206053a446c02d1103006c081486981a60532430c241023609c2427c2cd08052126157890c89fb00fc27e4543807e150a411c41713bd1fe6172840e8feb059c0cb4187830e0f22001c2050005122e05d848a8fe30ab44eb408b807a022a055c05d01551fb6064899a83c3082c0f044db8182136a17dc31f05f5136610684d88fa302fc4d3400582e600123b9c7730fa2))) (q (ReplayFast.packedGroup 6 0xc242b0857907da0f1c3de4579814200942b1c10b0abe14822b0c0a1004a042c28e855f82121e3a254c0a1004a042c3c781090a49108e017802d049d10561d282ec84a3116c12843e784060702143c279050d0f661d683e7074d0d0600c894e85c70b8c23842a982e6108a0a1c4150681024602c805b00be1e3a045c47112b611ca021c0430121003e0268990800f07dc0078007094a121c23e808b036e0f6415483ee827b050c09e881e88bb0ffc1078906871712a426a42d5865a0b5212ec25d08ba0e2a2aec55d028204f4413455d9042050c45d455b8ab620322abc5571005156e432813f10b1155e42a813f10b9154e01580fc86570c3c1954547872e04d228fc11510a10b8617089588a2b026c057835886570cac505445f82ee24d201cc03908be1dd2283c83d022a1dba118c19f03e208c2256c807100212b4402429b805e00b4127829a8a0b011408144f981960662260c935021a026c00b806e801725f4167800b001e137a055c0ab098113861db83a8871301540dd42a584ba28041c4426788c20ea41d682a507bd07960f28010815301644a84099819e01840bc84c280c70bc406783cb073900e608b8115108d004e27080630152029c01c83af076211d413b850709fa1414009828300c6029c04c819909f20c4c1334507821200e41d7847504ee11b4121825c89c322f428a8063142e247a009c01f00260e4408143858226045c44a427b8362075a133c91d09c1019e122826680cb044c08887b280c70194031801f0026019c456827b0722155c283810301ee210a13dc1090a3d019e28f810900ce00fc1c8854680cf141c00f80130aae040c07b803900ce0194031885110960ffc2b1840d07a60e1434e851e811702ec045415982b209ea2a0c1dd0af103fe029890b01fd14f6238822708e9148e022806e898f05ac113848581a62512145c22d051510fe21f8982867f0cc423840c380fa01ec04b80a1067d0246061809088bf045c088878888af05440a680df133d113e0b5814883cf228c0f3442382f209c2181c12d06050f9604d85cc86df05c409c41a586de04b40d283df075906961d383a9060204b40d2439f82520ea218cc0e708cd013e0278318873b0cbc1ab4373844a0722071c3731431038607080e308cd0dce0b6814a867f06640a4430386de0ea2158c98b0f9203161b68300804300441c780c5004109be097889e824f0f5c4a940c5824e0044218824d018a227c135818d88a611ca062c24d02c20f340c68475002609ac062418d831a0f344bf4161802a040c4e0412782c200441c9812706c60ac2093c601024e19720b0c3030022109c1208465067e0e4c0b0826f06e60d941eb8539055e1a742e943738b9e208c2e0426f86e60d941eb842312a6184a0b0c1610c16208c2f84161873a05841378692873b19a4411863e867f0edc4c543038022109c12083030c060cfc2ea4341886a213a19fc46d07260cfc2f7430387260d041b583030366105c4de436b89ae1a421a0c65f0c2a18f4236833f882e042419f430389ae1aaa158c375055e2432137c1b3055e152a095c2b10255008e13f844108e50086011802104dd049e26b86a88043008451a8127023628b41818367002210c41c9845f0ab60d02181c367002210c41c98021146a049c08d8a2d06060dd42a08341873a0ebc4bf4303873a0ebc4bf83a10aa509be011802104de0c0c2fe88c90bf50c0e4fc81b300220f5c1f9839307e22204156872884df0084395865482570abc381405787ae015a011c021002204ac5168a350046049c137827f0a460bf2137c8f308e5008e093837100460bf413f8a0f04dd0bf61a58341016500860088a2d025e0edc13889f513521f2413f80210606244c17e80b286bf11841b58a0486b70f941af425b84b60a1c0de835a85ff131c24242b9937a113c0f8834683b3080422b416186c60f5c34e408f82360582020c2b1055e1c2a008c2ff03b2010404787310ea6157c2ae813b04c21ad415c87490cd6090c129836708da0042047c1d900820bfc37b860d084e1d54116808f0ac20e7c13b8286873f14f45098474811f076402082ff011e1bda17fc1d905fe183c4fb866e825700ac09542ff85fe0ae4093853d04ee046c0ec85d90bca0e7c0d9898f04a21174506439f8cc20e7c32745d987ae17243028a150bb1179621385e513421ae426b86708bcb0f5c34386ef142a18c229ec4750d020f0217fc1d905fe14f412085e504e6287c315827701de094c48d86188a7b17b41bf8a2685ff0ae41eb81d9146a090417f853d04a206cc30285d906ca1a7229ec5ff09ae1a9217fc6610c32195c1b28952857304bc17f853d025e0ae450f8241136618aa29ec12f0bce0bfe1b4853d0a060eb41d7862b007217b407d85e5006209cc17f827f0ced179e0ec86570bce18644c5846d02120d8c1d783888d6f127c39b469d8486254a345c27710c11a2613b89a08c57052c50c80ad02d624622f6c9ab13e9179e1b4877a87e31a4c501870c83b326240ec433f84ba273c2264315882e0af606c844c811f04bc04784650bca0eb4139831504ee28740a641d98c5607642138041057a1bfc2f684d70d190af6315833f03b2010415e83f10d12090c1e4825302f603bc18d815087e30fc42f3867387620f0a1f8c1b304a2116c12183f1082e19fa315c2bd1312) (q (ReplayFast.packedGroup 6 0xff40b080010012128a105c10b0ff50786046815083a3109c4ec419981660cbc4b84191832207d40f8881c832320640f9889a82ff05fc2b980f70ad505fe07980f50b890586108848c828316bc07b8586822303a40994107819e148a05bc015004e08ec0dd40038006029401482d105ca000a051c1f503e621ba001c003014602dc05080250216025c00a807d01fa064403481070226045c44541078a0e214a051c0a3016f26c40508097033200941c781608147028404b8191014a028c0508097016e13a44998503072201c40408113022e0e1444988910732041a05bc015004a03f4040807b00fa044405c8867014201ec012807d016e042c4dc810909ed02de16e80b70a6e0e4424f853a816f028c03d802703061ffc05b803509020fe41ff81c910b9044627189c509c9041e16e854480e302940508503071e0f0200ec1411049000e0018097014601c400e8425047d01c62168002803b000c00e8071020e025c00a807f00fa074c03782ef04ea118c1fb40db8362263a05cc7a70ab501c60018111003a05fc08381d104c2028c01381c901420204038802500fe01f408580b903c213cc10580db0fc61f943ea879d0f8a1e2418f82090342057426f40db8122000c1f5808100e201fc03e822b03e608b406d879b0fb61e1c20c815d063e133a105c08100f601c403f807d0ec61dac3b4875b0eca1d843ac81a1063e057424441e180f6082c0f0876907fe1d82105c7e307fe1f120f0c091014a028c040807100fe01f406d83fb07fe1f0c3e687990f0a1f4c0f98201063e057422384491245036e048808100fe01f43f787d90f421f2c3c78209034207cc0ae80db09ea16c40ec84b105ee127409241d18146009c0bf81c90a2e13ec12188e703ad05fe00181d113ce04440e784ed039605fa0e8c00307c210340e78003003a028c05083e1081a0444141827700fe01f40e58275048205fc275846d04b505fe03d807f02bf07840af875f03e21d920afc1f303ea1ee200ec00302be00740148025002a009c03e847303a20f8420681cb1446093c0bf41d188e602940518425088d05fe0518029002a009c0eb81c9080a27ec233842b06fa0bac160415f814a028c04b801508e601bc0e982ef084a27ec223411180f601fc4e34003812a000a083c0a301420a0a055c015004a03f4050810b00f601f428e84e70a0204244f24095812e0054178806e80bf20041f6880a8007000c08880a3004e0724040807f00be02543e680ab0fa60fec2b34095814200941ff85250216020403f856702121e543c3405f80be0ffc2b283ff0a4a028c01381c901420204012807f0216025408487870f220c7c149838b059d025616c84170ad2159c2a5845504f5017e01280a10146009c0e4805f02161e1202fc0a3004e072404087cd063e01ec3b0807d0f3201fc3e1805f014a028403880db02ba0e1c3e7846f0f8e082c13183cb07820e5c092849d012a02ec4bd87c481571f0c20e87d280070444083817f08ea06ac03f807d04e60284012810b07f20204038807f00fa000c0e681d1057602ac3cd87db0fae08bc3e187b702be0c7c0ce820f09bd02ae040807b00fa0d3c3b387e90f3e1e2c3e387bb0526036c10481a1007a02aa1a7c08100fa098c3cc87a30efe0c7c14982590a42149c20b845c857714b429784170a520e4424f852a80070284012810b07f201f405c82bb00061f843ce878904c60424289400387f202e415d80a1004a042c04b807b002a01f41a7839307220664081814909d21db43b787710eae1ddc0ae8002869f0f2c5174003827e000a15dc05f012e0204038807f00fa1e6c3ed87d70faa0c7c149815f040a11ec49d82cf05ae0f2c47d417f8356028404b80250a16144427d841709fe0e4c0cc8509021613dc0c582ba820f044405180a100f6009403f807d069e041c141817f039607340fe810b078e11bc204846108c617b21e3c3c7033e1f041c38782878f01fc3c383870fb90d3e0bf81cd0173028403d80b90eca24fc3e840b9817602e449f87aa845f028404b807b00fe1d8c05c893d0f51041e1e38293063e017c050807b004a01fc03e81070f361d8c1a7846f081e1f7c0e587b7039a00f408587d50f0e081c117434f80fe041c05080250fba042c1c38786820f0f1c18f810702ff103423180a3014201fc03e82750505041e02f80a3014201ec012807f03960a0c0e6810b03fa041c3b287b90f1207d41a7410780f6041c0f981f10ebd041e05080250216098404b84ed09d613c40ec802102fe041c0c88780878f028c0508097010201ec03f876b0fb60f1c20881cb0f7e073401e819f03ea0a0c0fe87e504c213b4278848b030600840c887b0882301fc04087db00fa1e8c1fc80710f9a103c10481a108de259c3fb43c7810201ec050893f105507863b187b703ee1f52088c111078e0fe403e87a100fe1f6405180a1002a009c3e5840d0342135423184a5125a10443de81bb03de09d40f087e6882301fc3ec81a100fa1e8403d8769014602840fa84af03c209843f343c781420094085878f00fe1f6403d81cd03961f8c0fe87bd03e20d3e08484ea8223028404b8029004a005425483c70822042c3c781110f5e06641a4834f058504460128015022222d43bc4411814200942b180a1004a1044085855f0a4d0f1e03d876901021fbc00a80270fd6) (ReplayFast.packedGroup 6 0xb403c880f066a01da02dc06b102200cc3fe802d0162016c03c80bf901e01de1d2830480b700dc40180a70ff6016c018847b094e01dc40a82211222201203bc0cb101a00c420081c2806f00dc10e880500ee00c410b880700d2029c3fd805b044620240b18495097a02fc3ff828502c6042413e40c180661ff4065880d072e0e9417d880e817f00dc10e880500ee00c410b880700d2029c3fd805b044620240b184970996089440a80b100d6204401987fd019620341e680bf05da203c1cb82fa817f0cd420a403780d6204405387fb003e0094000832f006d01d600f8025000202d4261405f80661ff4016802b00ee01e4402880f066e07b409883048067017c03a8815014e1fec00f80250002086c0198075102a029c3fd80cb101a0cf43c6406b8196203405383870ff5017e065880d014e1fec03a881500d602fc401825900be2022035c80700d6202403a8815014e1fec065805f101901ae06080690056035c075810b00d6201206bc0a70ff6007c012800101d903060348075102a02fc40180a70ff60574065880d0062035c01680b1044e0884404880504b2098c06080eb024a0c7c1cb8305101d01d605f8803014e1fec0ae80cb101a00c42008327022a048c403806900ea096407388088247045405880cb101a02fc40180a70ff6057406b8001042a0864402880904c609641c384d91022129424c84b30249045608a80a70ff6042403ac0cb101a0c9c05387fb02ba00c403a80bf1006100426e41158196203405387fb003e009400080b501660cbc3c640bf805602fc08a8069100e085c0e44115817e045405387fb02ba01d4065880d0062048c40a81cf10261d5c1fd847682770cbc1e583c0824702fc0158372822b032c406802b064e0dcc40a40bf817e204a085c0cb101a029c3fd807502ba035c01883871022016c247849902b2048c3ff813b12b903ae065880d014e1fec03a815d01ae00c41c3881100b6123c24c896904c604ec0ac895d0ffd02fe08d80cb014e1fec00f8025000203ac11280bf01db0c7401bc037016502fe05380cb023603ac11280bf07f2029c3fd815d00ea032c4068031039e11dc3ab40eb93d2102423080ec81cf086410f8807100a01a400440d1839e200a066c0a70ff6007c012800112b60354404895504b2200a065c32d005a0b9416840c18936129c0d08259037d02fe00f8025000202d44a240a7800224d2035c26103d900de06980cf0ffe04543ab4031806e00c440a820703c500c601b81ff00560724221803703fe007c012802b000202cc01881ed100a080440380a700d6096a053c23d088d00c601281ff003e00dc0168017005600c405381c9017b101423340a7805a009400f8017006200dc0ff802b01ce03ac3fd81c9080e2034138805f870e11bc4084037803e200c108881500020cc41044033819a02cc3ab80d10419002e10d89448003002c403800103aa1d5a005c0010eae0bc404d80371006080c40980010eae02b4249806f1346017c00c801b006620040ce800b0382129423e81b703de07c40f4880480170fe41ff82e710190006409800b017a1ffc0b487fb02da20441c3880d017e201c057809b0002205417283d100b311541ae400b814e00dc4018153018220341ff82dd0016083c02c8808818300dc40180a702a60a3c407807905ca000440a810b101203043fd833b005a0432060c20f04b213741fc89a4815306b40f640a7814e2044192880d06420a4a053c17702da032a01bc153014e1ffc023816702da05ac3ab87fd102220240008075102a07340e58813100e200405f8205006d029e1098153022a000405e87fb102a05d40b781770396073440487fd1022204c4008807040a01d401bc037014e203416e83250151029e20382e505a901a606080bf0ffe011c3ab405982ea05e43c687fa80030a5c40980af01360164401821107fa00043fd81150ffe05b40b58811101209640e184ab097e0e1c21d83d1101a112449340018422054c0b487ff017a08d4000405980b201a40a98165014e042c3fd880902de05a43fe87ff00ea02f426984b703350a5e1938323101a0a4e407828f85ca0a7211ac2d705ba0b7c4068959101505960b2816b0ffe0454109c1cf0ead05960e7875702ca01d43fe8167041b04543ff41658eae20241098153022a1ffc0e681cb02da201c4098801102202fc22580370652059405484cd05ba0b7c21d880d10160fe447c41e3839a201a0cdc1cd100e0a142258234821705ac08540a7815e026c0538757041a084c402880913b6042e0ba80cb82161ffa043c80b051e078a023c1cf008e021c149880c810f032c408819b1016011c4018813000601841ff82d9051e0c9416784c508fe13544028221010e1fec0b48484810f032c3c640478926205414b881310060ff4023880100be021c25584d10831011e02388fe852f204c225822a85270ba4480801b067501ae03580cf0ead01ae0cf81b1080e203440983f9016a027c01b82dd00d61204241880f01aa11f440381f1036e017c14b830f0601042e08a87fa81cb042c072831884f70454105425b8396200211dc1d31001033603080cd016508261018209100e255c40240cb81960f3403182f1084e23ea117c3ff102508ae0ea880683c70fec405805f05b2265c250841a82c308340f184b50871002603b88288003)))) (q (q (ReplayFast.packedGroup 6 0x82062c34901770edc27080c5075500fe01f80bb024e10a42f7811d0db5049e01f80bb024e109c0b7c8c903fd04c634a84d70c81049e21486e10bea1c8c0ed88ef0d2d00fe093803f0db602ec21785ef023b1c4c0ed811c807f0e5401f83b708ea09dc05d8131007e049c05d818f02dd07160ed8420831f0edc23a8277031e0d8c217837507da250c31489a10b81063e02c8433089905be1db847504ee1c94370842f134217d20b4c979075504c64db869a824f00fc09883af076e049c1e1870e824f049c0b488c90db105a6093803f02620edc1d788c90aa21c12098c127026202ea0aac9890e1d04c623a8277026226dc348413188ea09dc46489b70d1d049e05d803f024e0ebc1db83c30e39049e23a8277136e1a5a08fc2f3125502ee0aa86c0807f00fc213803f01761c4431e842f06d617ba05dc03f0176047c093871b0ee61922093c127142210bc09887730c5104c629c83ed128617044d082790c25049e38c87730c85047e361836513da188205dc03f02aa10bc05d871b0dba17c43498279134102ee0b480bb0dca17e434d884d0e4d02ee05d8249023e178409886e2823f09241b282791342049c2fb40bb86ca0c1c33f811f0a320f8c11681e308660c8c23984710d3209dc1d781db13ba10dc14580bb0aa905a639286e10bd617d20aac62101ee271433c41318572273c0d7411f885e174a08ec8ef0d2102ee0fc82b502a900fe05d803f0e061afc38083650e12047c35f868f023a1c1c21e812b826204860b7840f0672034208fc36513c21c1c347811d8492274201fc11d0e1a1c4401f8712823b02ec464871906ca04744f083af11ea1c8a08ec71906ca1c8439183db023a05a4238411d85ea266a05dc0bb0e061c041b289ed0c7502ee05d811d0e1a04ac1bd80f70c7d047605d811d007f0bd44958433007e11c208ec0bb0e2627bc29c40bb84021c44391871905ea0d94392854d0a920e8447a811d023e04841d789d50b3e11c43908433038a063c20f81df03ba1c741ee830b07660c3406c82b3017624ba100c6c90d8e1b0436182f5130d063e009854f08e2035c23a8227031e14541ac80c913c507fe3478a030c75079e01585e283c70f8c518839a83c30e6445f41d58e3a1a5426b85f283a30e7c05f41c588ea11c413b843304ca116c210413784da04da0a1c3db028500fe1d788e88027004c27e81c50a8600fc501851a80270e4c00941c5871e004a0e1c249048a18620e0c45f126e11d20dfca01071901de03b88d2836f06dc4578321116106de192831f116d06d61b386e8835b060c41f40d981b211420d2c3cb06a9068603f853e822305c413581108337026c057835c832306cc4a140a3814600020bbc0d506b905be231840a82d30ebc47a416780f607f20b2c1830b65058e13c895e82c321ac0328896825b04b437c81830b7505762c7818b0b3905662d683a682af288448c415382da25ba0a7c02b029d0506230814080430fac010403d81aa00f2018c0d50061053e00b81a482830db4502401f852a007a07dc26d013602741b781e701be078207cc0fb01f20d6a098c9e1019a06aa096c1850316165a02ec05d0cde262431b412584f226da091c42f002103c61de897080bb01741db866706ce0ebc487861a80e709fc139405d8a1a143c1c9838f08ea14f4323865d04ee053c32882fd0502186c4db862680b30edc238403d86620162003c19d00ba07dc01e8073094a001c243847d08f223dc0da824701e2094a029c38100a5020e04181911035045650185ee8217042403a40ed84460722075c279123d02f605e81a9049d01060208715055a1cb2073c0f301ee164206bc3b9088611c2029c053111a0b12041c083032222640fb88a081a30a8416840cd844625aa065c50501be0532060c14101ea03cc32d40bf928211d2053c6c503161aea050c32105f1021e0a6804b029501e604b80a1032d01de4168309119501d6079811880d710a40e8406982f206aa030c1830511017e016801b01f9016e02d80f501ee162a02dc5b301e6197a01bc037107220c40f88834808f10a42178358806f00dc47081f511b500de0fb81f311ad00ce0b8844e8063086c22a823e801310740b0400180621d5c004800104f624fc3ff40318456074c4098033102a000c03080cf000200c419680b310020344409844b03fe01a402387ff07fa06740e08909094e07c425d880509b6087c40440339026000c03080cf000200c419680b300d208a402387ff00120894110822710062014404828503a6200425682310a8209641054031819e204c00180470ffe0184000880d006200cc40a83310166089411082271006201440484d5094e12ec25c823a80672034409844b03a6124c0434031819e204c001806100020ffc1fd8803102a08944a2401f853e0e0a005c0d50015002601680cb101a00cc3fe8009063a0c9418f80bf1021002601b880300d62044065880d000200240348075100e02c41e580cd043608541e08815100a10040e284c90181002605387fb00d6204401987fd003e009400481570ffe22941e6809d01620bb409687f4801300dc401805b1012032c406822f006e200c01987fd006200244ca880480b7032c40680a70ff600dc401825900b601dc40a805f045e00c401b84dd100501de01b880301962034018840109ba01ac40880330ffa) (q (ReplayFast.packedGroup 6 0x76c23a4061806e028c2c2841700b500b606280d7076e0164222816f1376051405d802d060604bc075402d818a05bc4dd8059088a05140ac80e501ae0edc05d803f0192033c06a80b507260e3c23a8277022200b4233823b0236265413081010282072c0fe820d010605fc048803902fa042403085d082fb20fc4228841036e05f40ec420d83fa020c2b58573140615b20b7c0c507260edc23a89e102e2145418883aa818b26ec1db812b08ea14f4106835302de05c4062420d876e06be0958226828f233c46582db0f6500b6016897881bb0b3406e413f801a148c0a44087829a021c064813e8197010c06541138096037c0a380fc805f00bc00d81ba80af195c0d785ff0dd61a94216873f08da042403a85ab041a1d0c02b89c506c203bc0898125143204bc366420d88da1cd41b380570e8506be37586a5041a1b3413c8249035e1d0a106c2170e8a08341ca4217845a07bc1468011030616aa106c20d0e8206ac4f081790d4a1bac2ac81250d9a008c02a420d8dd6083436681250d49083632b874307b61a94011855900aa0a0450a8475077e1cd2102c3cf073904fe18d80471321022609f8088838f11c44b58472822f085c106410f838e03b2009c12700250286067835c807700ec2be80f50c7900ee10280f30b3500d601a803b0ef90226148830901420bfc04440dd82120b5c16a88b3021e037426088cf1106045c3f942458c6219c411685c884430df416240838106028e0518220844b00642a942098c92082438a8a030d35082634d82090d9600841c7871f02161684216801084131b9434d82790c92091448d4201802a0892065c0cb02a10616100818504121bea0e4c45f039211d207cc0f9070508fe11f82d905be1eba0f1c1e305a1013602687ec839305d40e441a384d626620b6c1e7034505ae0b5816d08e9033623980cd08e108fe46382dd0f5908f622a808a84770a8c3cb4237813a25b210cc21908e505760ae818503061b7a015c03d0115005e01580170375089e1138470843b07d446f40a38002028c0fb8874803f017c00f416788260872047c07f02cd019e482808f00cd07660cf81d8846b0d041c441ff819e0d6209bc46d03fd03ee07d8136805b00b43cb423182a2037c1b7422f88460a8a082c05f0209023604688688457079c0d4422986c60d9c2d44211882e0842113c53d088d089604b806e843b0b3410e420d92ea11ca0e4c45f017d03b60e480ed041902e605c82dd0eb9044e1df839e807300e442f87ab0226223a110c0a310d9087e15582af0b4905860c581830aed020e041811302bd01960b080650ef908761ea8402842f086c11f41f983f21d1a07fc38101fd05860b081170a3d085605c875d05b615740008215027e215a10ac86305b62192032c0650f25067620389a4832702740568192800f067400383e684270c5c1aa4211855e0fbc22c8374805b00b4099420f93c210f4090420d844a11ca0dac3630369082e0c285e88413060c1004207829e09ba102c0f501ee15f2101c08d007d04c60c18130840316640c585bc827304e40c188a90ded04de0b8813682a7034c0a9414f805a053a0a1c469028504e62ca818b0b7104c60c58582820b04c418080af020a04e2088c465022213820ffc10904b904f614082a908e904ae197833e80130c8c004401d81720ffc2ab813d003a22e2088c3b7022211d2094c43d02562782075c0eb02520edc05f41f985561cca0acc461076e056402c41dd87c2279c14a8a0483ab0f944904189869a0d0c01f4181922a038209cc533066a04c61b483d880ab0d141a8803e8093015402440d986d2036208dc32d01a103664f8894a804303640988021071e004409c811b0d2a16740d0864080eb060c03a411b830e046a09cc67f0272163a098c0d9004207e409886290cfe135c2f04131871e262409885f282c70efc23a81710a6504e6314810b0dbd036621480d8823f10a4008410b830a042a06cc0d9004204e4370858f071e1b7c0c283c5075e0ec423886dd0866261408f86e2827300841c78139030e1a544df8640827300841c780d90b3a046e0ae82548027004c23940eb86de04e41dd847481b303640ff812306a9038e4c4871681b307e4071862901b217840d989430d7503660fc80e30dca07fc36f85310a6a1aec0f786e307920f0c0c08189075e0ed406c8471124a10cc0ee834681c707e40ff80a701c603ac08d83af02c606cc4c781d18aa21a5208dc0eb08ea09dc48f81d481c7038c010836902360742071c021085e03ac48280ef01c6077a0b1c1250ba5046e1d7802106d210bc0b1811b04ce0eb4233842307bd058e1e1816281c7038c002838301c60a6c1618173002e04e2075c64101d6184a053c6c5014e09520ffc38f0041058e36281630d29077e23a81df017d07e636386e1024a1a5a0f1c42301a1077e0b88a248343060c08540138026068207cc01301f1076e00984c68333004c11b418f802624c2005c013001505be00981988117004c0454155802610fa0a2c01305f9049e009899c823b004c45240b38026256a01fc0130165008609386db02aa049c36d803f004218f42cd80f303060184129868b02890086093803f0e2218f4010871307ae05bc08e870c82df0d9c34e8690824f049c4e9849f0af9049e01f8a37004205ba08ec3b70f92275c1584021885e) (ReplayFast.packedGroup 6 0x7f421680a7011a034621782be814f078c068826903ae23c4239408d81c60e3c2168393011600840fe802d07960f441a5847501f602340808215045203940e08065014e087c1ba40f3807e049c50740e387260e3c006842f0122022e016808b02ce075a053c0570222105c0b2409187260f2c064833f06b101d61b884668037006400d83e880b301444a5403b80b201d401d842b1455016602c8685071e029c317407580b201d4378405d823e0d5202cc0590076008403a866300ba19541b189290856193202ec05913120e3c042405982b6016402e842d0bad017602c815b00ba10b41c78a030bf9017602c815b131210b4302405981e6056c212812501c601741c7815d048604242368a0300b2097c0a182cb037a279c39c405d80ba2624356405d81e607bc02e801101c60b5c42689890121056e03a89890e920e3c35b40f380ea1d3c079842d0c1103ce35880750e9e1094092822d01e60a1c36840f383de0174008838f14061cea02ec0f300ba0e3c0ba81830b52056c501858c82eb03cc1c786a102b50176079838f02b6017408c810902bb127c351415b8b0203cc1c789d30ca903ce079815b02ba26fc042415d81e6056c4df81870c5d056e0798685030e1ab2079c593131216d202ec0f301ee16a201dc2d701c5008601081750411008601d805d00760084216815b086610d4171864482b700ec3148a090b8100ee0108425085600ec1aa802d071e038c08ac7730221029e50181108077008421282090076029c4d0827708ea0ebc0e88021084a082405389a104ee11d41d7842b005a0e3c071849f06ce1c4c47a8700814f008421685d3007700842168243014e094c01d80f30ae100ee01084250412090c129815b00760e3c0ae40a7804210b40538115131217ca08ac38f0229029e0108243084a0824216822d050e029c008802d01c60d9c06240a7814e0e3c24f86c082eb1094010405780ae00b439b83670cb21a9c12180c480af015c4c4811082cf08ac07641618462053209fc57f01ea192a09dc05701ee2412088c0670d0604441ca40678726019a088c62d048600b40da80c588da042415240678c5a015c062839505ae044435e83c307920ebc0bd847504ee019a088c123022103162c8862d018a1a0a088c6db022216441c988ab00ad044636d811101c60e4c3398056822300b402b83c902f6081a085c98900ad004e1dc801281bb1154238409b839a083a03ac09b021601d407184270fe2193204dc0e30216104c04d817d022206cc06e411182fa04444c785d68223038c03a84d7084e044434f410b8136042c332409b813604ec03a410b813601d4085813b82762782085c07502fa038c3a886070366109c0b0854a813705f403a80e300d2026c23a8473077610cc09f84130cca1abc0c9874b0022042c2db413f80ea01a40be813f0cca1d444f58606827f026c239843301c611a40b340dd81ba175a04dc07500d205c40b5809b02fa038c16b8179050205d423884330326104c1ea81910b8e175c0d180ef01e6019409f8574834705f44e285c68323068c30b81910cf5068e26b805d038a188a0c9c6cf0ea2181c1eb81c480d301a44f0417182e205ce0b9847482fb10a403a40a98152079c0f6416f86ae0e744b84161855a1cba045c3cb13c1002e005808a824b05843598669071e280c39e4075824a19a407180750e7a0abc2e14125824a01d40be816f01c6105c0c982ad085e1ca20c9c9dd0e7505f610880e282df038c20b816f02fa038c411805c82fb038c20b816f02fa038c411860882fb038c157841707e905be2f585fc824b1bd403a80e30dd2105c4ef86f280eb01d40b7838f010a0c54071407581c605bc20b82bd01c60e3c16b86ef0d5a042403a85b502fa048c092809082fb0b5c1aa416f871e05863a689890de905664c48147893e015a071c0e3028e05640da862f13da1ba20acc39302b2262402b8a030d5905661c989890109051e07183f10c7d038e1c886dd07220e3c071414183e607dc46a4105820a040208ec193023904de07b8056820f041c2498382813b02744a440c58216031200fc01f05a104c610d8218825305ac49f411782c2082c2b74111855a09441f940c787c2031a075c585055a0abc2d180f30c95039611f814681b70a6411040d381a6081206bc171034503561bc82a713fa095a042c085085a19ac06d80d701aa0d5206dc4290109035e217808481ab02141c88057119210bc32740c783ba0fda042c0d50ce21724318808508661a24239408580ba172406a8671010a19ac31883d7038a02ec008813102b5021606a82450c6217240e086190212049421580bb0c9e00442c18195026202144478817018e045a06ac0d501761864092863081ab035c3368011087a109c06a40d7884a19ac06b84270722193c3f8864081af1864235805706c6274c4e685830386004405d40d58c6211c430c85c90c9e160c04281950262117c0848093102d02ee312867d01760316501805681770e44048c0bb012210ac1aa40bb884a024636286d30c4a0244062884900ad024605d8090818b1b541c886c508261b5433e80dd0d8902ee33e83910d8a031406d80ba818b0b5c20b81290dad02ee16b867d03920424312889d0366177c051c42f08520d52048c057055e170c3124059821211b40df8136805b26ec0168059076e))) (q (q (ReplayFast.packedGroup 6 0x37c2a3400382be0074001402585d60e3c0008212803704e400d818480470cbc4bb4021807200b200ec2dd0041006e20b802080330ea401d4017875a00ea00ac3bf0075004e1de803a801b04bc01d40098002089a001c047000620cc0f888368007050410e400180060002002c0e50041000e2148003001223b4076805b0496109400380110012114c002827508e20e8c009400380060a040c64005850202b40b981568007008c2148005000606240038011012601540ea823d02de027c00a800d0b7626242cb4015884a001c00880210012003400a85bf0b4e12440214015884a001c008800903ae08d401782d3084a005c4a68021000e0394086801902710036212800700220024006803b03ae03641ca400d872e0032009c135066603a448b400d8042075c006802f002e2534169813504290016003800303120154067816e800710a404a807f0006025c04080070022065c002803108e201c427489b510d621dc4448885083a04b2002c015004e075c21281ba800310a40098009084a0004002801b02ce075c0988031038d006e0b6802f002e093c1f480748027001c00282f1072900161c88001000e004c23a89030009006620980648027258c1c88007000b109c0b74001800e10a401f83910002109c02b800509f2032a002c009084a10a4213803f0722000402b80bf029e001c00e80f10332004c00c800503ae043c02a4005929600140a9814a8033053c00c801b00da03b4127846703ae001402681530291004e4cf8013020600940eb401d802a040c0614001807e0e442138049084a001c082801d002a00a403d800300f213a4163888501560004184887e803b0184213803f020a10a402b8425072203c40048007047a0474031809306a225cc02a815508e6088c0eb81b1002e04cc029801d030e010200ec067093e18d4319801d0591018602b8427009205a202bc427009205c41df83aa80a701044c48067093e15ea020c085027602ea01fc427000e00fc239896302dd00fe004805306d2016c020844101e2140c212803f085201640cc805680b706a40764057819e075a029c007072901060038040809308bc3cb404182c60e52012c01901d900262128429004a009c00a81bb0006029404b808100f601fc03e8009084e001c1ab803709de04a403582eb022e01da012c1ab00d210f4012805504461fe2012c43d13c2048421e8009084e2784003839d019202d40d5802501a608dc19780690892072c0d382830022117c02489e9047601040af81170f4a1eac3d887a904661ed2020c427087a00244f4823b13c2001c1ce80c9016a034c01084490082045c07280ff00a60b740324053918a230446188d104662332020c021006e0b7c16e80410105012600f8394808f235441781f311b10106029805f12ca01044714025846e0262004c047087a026c1c8842507f2001c224807f002a009403d8081000602dc08180c309d221c4442888910ee00040fa819f0011011e0d580b313c1010e156854a80730da401d4035931a00ea019c0f908cd00b61d3803a80270604282400f862600ea006c04903ae036c4a54007801a011c0168007071e223447e8101079611c4198853d08ea0f441c98013050226c4043814501ae119c11383e108610036003838f07260f2c238810106620f2c1e8800d01be021a006c10108ea00b43298160800f001c1e5853d08ea0f44007831b0019003e1e58471000e004c01883d1071e05440488043001e022a006c149006601f40a2400780260f2c23a847100620f441c98021071e00b449b8007001a019401c8047006a016c02b806100de1aac0d085b280df1dcc01d40618d1a280c376405b80ae187431c858b021206b202bc22d009f264c088403580b608b420b85850222039c0da842b125204fa006c013071e05fc00681b1005a00ec1b38034808f0f2c2298470806b095c1bb85c4801b004c1c7817f000e0f2c23a893708e20cc41e883930042003402b8425044e0f8406389fb033a0c5c485804f006a019405c856b01aa15ca006c38f0026001c1e58475126e11c401883d1072600840458065082e011a003c013079611d42388031066214f41c98021071e003410080cf039e074c037803f00320a040f5845303fe089c21583f900c205fc0008007008e105c02bc0570b96280c2ed40478c06173c50185dc800f21c4439800710f1010646e81f7107500d6016817102a204d2009c01303a6004c0dc838f00260f440fd8457072603441e58393071e008401a85850082105c209805b13c20302020c38f02020f2c23a893707a2019201ac38f020200b4009839307960f4423a8035004201043be887f05b6220a020c429079611d4016801307260e3c1e88035085e072c0d7840d07a600840d880890082015c0fc837a808301041f9403588e20cc421981fb004200ec16a82e1053a258408d89e1085e223412080d7085a115c1ac80b5008e000401a8089011a010443d8857073221f2046c057139219d2044c03b082e26b402b4035910e21ac442885b10fe00d404440478b0a03ac02d8589082e24ac0f088e48027004c11c8013011a0ee4023408d872610bc1e580dd06b1011e1c9833f008d004e07181fd011a004c2388331011e038c0fe808d00260e3c29e8475005a03cc14080a880270eec009408d819e0e3c1c9809f01c6) (ReplayFast.packedGroup 4 0x5400f800500220d5404e8177085e045c0f48002802300b400880090852114c4f485ec802b0e3c05780370061004e1c8802d071e00ba008c38f072200440048106802300041c880110336008c02140118026008400880310622005402f8300802b002419583828027000400983910349004e1c8800900b6005c217842b00b200ac0eb4011803600240168019002200340a68029002a004c013401b805a006c1c78391005d006e1c78194801300b41c78391001200bc0ca4009871e00e4019801b006a002401bc023067d00d6232813d005900262308033039e10341c7803912ee0022019c39108ca046a00dc1c100020dfc1c8838f06fa00b40028a1b005e006c032402d805a001c50d402d804a00dc1c88001000e066c0168033007200d406680bd080a0382019c00700020e440268037008e28bc094800500920d7c207803d03ae06c4019801b027226f40964047808e078a026c3910002001c09580a08093118c2118a04806f0e4400080070256027422381c68007000c01b404788860ce4238404388e20cc40044041828e0212018c0af013e02c41978030807f0444003810a807704dc0424031831e0082017c12300b900b605f802d127225da00bc07d002d00b634089768033003400c40178102005a014c1e500e5009e03d8202803b)) (q (ReplayFast.packedGroup 3 0x42408c40038002002c0048007007603bc0018005007e03d44c4857a800b0004002800d0222187c1b18249018900362a883af03bd002e0008009000e00ec4c486108013000407b8111000e262401d4005800e003c006816b1431000e0018007000a19cc042400580020452001c001000e0adc02040018002002401283828003005c00d83910702004c00888a7008a0054002800900a2044c4e1838f0002002c1aa81d7085e069c0018116802f0e441c783e5084e066a00ac0110722004c02f829d05a2259401080af003900461c78391001200b4008824d014617b2008c391002608941c0838f0036253407e80450096) (ReplayFast.packedGroup 1 0x3000a001c000804e800f00040038158800b0004001800513261852002c0010006013c00380850316)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14907 : (runProg 6 (evenMask 217) (s14907,get4 s14907 0) p14907).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h64 h76 h84 h90 h91 h94 h104 h107 h110 h116 h117 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u124 (R u121 Z3045 121) 124) 127)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u108 := (R (R u124 (R (R (R Z3118 u116 116) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3119 u116 116) u122 122) u123 123) 124) u128 128)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u118 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126) u128 128)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u96 := (R u124 (R u92 (R u84 Z1438 84) 92) 124)
  have u44 := (R u108 Z2242 108)
  have good : Claims4 f s14907 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6887,(R u1 Z4 1),(R u1 Z4 1)⟩,(R u7 Z1132 7),Z2632,(R Z5273 u117 117)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z7155,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u127 Z1595 127),Z3351,(R (R Z5432 u91 91) u96 96)⟩,⟨(R (R Z489 u76 76) u90 90),(R Z1920 u117 117),(R Z4272 u90 90),Z5653⟩,⟨(R u12 Z765 12),(R u108 Z2177 108),(R Z4944 u90 90),Z6749⟩⟩,⟨⟨⟨(R u65 Z26 65),Z6924,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1171 71),(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z5328 u90 90)⟩,⟨⟨(R u71 Z324 71),Z7227,(R u71 Z324 71),(R u71 Z324 71)⟩,(R u65 Z1701 65),Z3489,(R Z5457 u91 91)⟩,⟨Z618,(R u7 Z1992 7),(R Z4348 u91 91),Z5693⟩,⟨(R u1 Z823 1),(R (R (R Z2320 u46 46) u61 61) u173 173),Z4999,Z6772⟩⟩,⟨⟨⟨(R u1 Z43 1),Z7039,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1235,(R u127 Z2860 127),(R Z5356 u90 90)⟩,⟨⟨(R u7 Z342 7),Z7404,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1760,Z3642,Z5522⟩,⟨Z657,(R u104 Z2058 104),Z4470,Z5769⟩,⟨(R Z940 u20 20),(R Z2449 u107 107),(R Z5196 u90 90),Z6803⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z7073,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1447,(R u121 Z2961 121),(R Z5390 u90 90)⟩,⟨⟨(R u65 Z421 65),(R Z7641 u116 116),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u104 Z1845 104),(R Z4058 u90 90),(R Z5592 u96 96)⟩,⟨(R u7 Z720 7),Z2083,Z4652,Z6718⟩,⟨Z1044,(R u121 Z2535 121),(R Z5235 u96 96),Z6830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z6892,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u7 Z1141 7),(R (R Z2660 u116 116) u123 123),(R Z5288 u117 117)⟩,⟨⟨Z269,(R Z7172 u116 116),Z269,Z269⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3376,(R (R Z5437 u91 91) u96 96)⟩,⟨(R u43 (R u12 Z503 12) 43),Z1931,(R Z4288 u90 90),(R Z5659 u117 117)⟩,⟨(R u12 Z776 12),(R (R (R u43 Z2212 43) u44 44) u171 171),(R (R Z4948 u90 90) u117 117),Z6753⟩⟩,⟨⟨⟨(R u65 Z30 65),Z6939,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1182,(R u126 (R u118 Z2813 118) 126),(R (R Z5340 u90 90) u96 96)⟩,⟨⟨(R u71 Z328 71),Z7265,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1718,Z3505,(R (R Z5469 u91 91) u117 117)⟩,⟨Z629,(R u7 Z1997 7),Z4376,Z5709⟩,⟨(R u65 Z851 65),(R (R Z2344 u110 110) u125 125),Z5013,Z6781⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7045,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u57 Z1248 57),Z2878,(R Z5360 u90 90)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z7465,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,Z1764,Z3663,(R Z5528 u117 117)⟩,⟨(R Z700 u110 110),(R u104 Z2070 104),Z4489,Z5817⟩,⟨(R Z969 u91 91),(R (R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64) u176 176),(R Z5201 u90 90),Z6810⟩⟩,⟨⟨⟨Z141,Z7079,Z141,Z141⟩,Z1484,(R u57 (R u43 Z3032 43) 57),(R Z5394 u90 90)⟩,⟨(R u65 Z430 65),(R u108 Z1853 108),Z4084,(R Z5609 u96 96)⟩,⟨(R u71 Z736 71),(R u121 Z2115 121),Z4700,Z6724⟩,⟨(R Z1072 u117 117),(R Z2556 u117 117),(R Z5240 u96 96),Z6850⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6898,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u7 Z1148 7),Z2667,(R (R (R Z5314 u90 90) u91 91) u96 96)⟩,⟨⟨Z296,Z7195,Z296,Z296⟩,(R u1 Z1666 1),Z3385,(R Z5444 u91 91)⟩,⟨(R u12 Z547 12),(R u118 (R u104 Z1953 104) 118),(R Z4304 u90 90),Z5666⟩,⟨(R (R Z805 u76 76) u96 96),(R u124 (R u108 Z2282 108) 124),(R Z4981 u96 96),Z6758⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6957 u116 116),(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1203 u20 20),(R u118 (R Z2821 u117 117) 118),(R (R Z5345 u90 90) u96 96)⟩,⟨⟨(R u71 Z332 71),Z7275,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1729,Z3522,(R (R Z5484 u91 91) u117 117)⟩,⟨Z644,(R u104 (R u71 Z2013 71) 104),(R Z4421 u96 96),Z5732⟩,⟨Z864,(R u43 Z2402 43),(R Z5017 u117 117),Z6787⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7051 u116 116),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R Z5369 u90 90) u117 117)⟩,⟨⟨(R u71 Z368 71),Z7473,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1813 u107 107),Z3799,(R Z5562 u117 117)⟩,⟨(R (R Z704 u94 94) u110 110),(R u104 Z2075 104),Z4494,(R Z5828 u117 117)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R u108 (R u104 Z2498 104) 108),(R (R Z5209 u91 91) u96 96),(R Z6816 u116 116)⟩⟩,⟨⟨⟨Z194,(R Z7093 u116 116),Z194,Z194⟩,(R (R Z1496 u94 94) u125 125),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z5400 u90 90)⟩,⟨Z446,(R u108 (R u104 Z1862 104) 108),Z4232,(R Z5626 u96 96)⟩,⟨(R u71 Z745 71),(R Z2131 u107 107),Z4925,Z6733⟩,⟨Z1077,(R (R (R Z2582 u54 54) u58 58) u178 178),Z5250,Z6866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6903,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1163 71),(R (R Z2688 u20 20) u60 60),(R (R Z5320 u90 90) u91 91)⟩,⟨⟨(R u71 Z319 71),Z7203,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u65 Z1694 65),Z3443,(R (R Z5450 u91 91) u117 117)⟩,⟨(R (R (R (R u12 Z569 12) u28 28) u44 44) u140 140),(R u104 Z1963 104),(R Z4321 u91 91),Z5681⟩,⟨(R (R Z809 u76 76) u96 96),Z2310,(R Z4988 u96 96),Z6766⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6990 u116 116),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z1220 84),Z2848,(R (R Z5349 u90 90) u96 96)⟩,⟨⟨(R u7 Z336 7),Z7294,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1754,Z3546,(R Z5491 u91 91)⟩,⟨Z651,(R u71 Z2021 71),(R Z4430 u96 96),Z5763⟩,⟨(R u84 Z903 84),(R u127 Z2435 127),Z5036,Z6795⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z7061,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1358,(R u57 Z2945 57),(R Z5376 u90 90)⟩,⟨⟨(R u1 Z392 1),Z7515,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1821,Z3825,(R Z5587 u96 96)⟩,⟨(R u7 Z713 7),(R u104 Z2079 104),Z4564,Z6714⟩,⟨Z1023,(R u57 Z2515 57),(R Z5215 u91 91),Z6822⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z7126 u116 116),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1554,Z3319,(R Z5419 u91 91)⟩,⟨Z473,Z1893,(R (R Z4262 u90 90) u96 96),(R (R Z5634 u96 96) u117 117)⟩,⟨(R u71 Z751 71),(R (R (R Z2161 u46 46) u58 58) u170 170),Z4932,Z6741⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z2613,Z5255,(R Z6881 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6888,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1135 7),(R Z2634 u179 179),Z5274⟩,⟨⟨Z247,(R Z7156 u116 116),Z247,Z247⟩,(R (R Z1600 u91 91) u96 96),Z3352,(R (R Z5433 u91 91) u96 96)⟩,⟨(R (R Z490 u76 76) u90 90),(R Z1921 u117 117),(R Z4276 u90 90),Z5655⟩,⟨(R u12 Z770 12),(R (R Z2187 u110 110) u122 122),(R Z4945 u90 90),Z6750⟩⟩,⟨⟨⟨(R u65 Z27 65),Z6925,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1172 71),(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z5332 u90 90)⟩,⟨⟨(R u71 Z325 71),Z7241,(R u71 Z325 71),(R u71 Z325 71)⟩,(R u65 Z1703 65),Z3498,(R Z5465 u91 91)⟩,⟨Z620,(R u7 Z1993 7),(R Z4350 u91 91),(R Z5694 u117 117)⟩,⟨(R u65 Z845 65),Z2334,Z5002,Z6773⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7040,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u57 Z1239 57),(R u127 Z2868 127),(R Z5357 u90 90)⟩,⟨⟨(R u71 Z361 71),Z7427,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1761,Z3645,Z5524⟩,⟨Z663,(R u104 Z2059 104),Z4474,(R Z5770 u117 117)⟩,⟨(R Z942 u20 20),(R (R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64) u176 176),(R Z5197 u90 90),Z6806⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z7074,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1461,(R u121 Z2962 121),(R Z5391 u90 90)⟩,⟨⟨(R u65 Z422 65),Z7705,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u108 Z1846 108),(R Z4060 u90 90),(R (R Z5594 u96 96) u117 117)⟩,⟨(R u7 Z722 7),(R u57 (R u43 Z2086 43) 57),Z4654,Z6719⟩,⟨Z1046,(R u121 Z2542 121),(R Z5236 u96 96),Z6832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z6893,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u7 Z1143 7),(R (R Z2661 u116 116) u123 123),Z5289⟩,⟨⟨Z270,Z7173,Z270,Z270⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),Z3378,(R (R (R Z5439 u91 91) u96 96) u117 117)⟩,⟨(R (R Z541 u76 76) u107 107),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z4292 u90 90),Z5660⟩,⟨(R u12 Z777 12),(R (R (R u43 Z2213 43) u44 44) u171 171),(R Z4949 u90 90),Z6755⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6940,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1184,(R u126 (R u118 Z2815 118) 126),(R (R Z5341 u90 90) u96 96)⟩,⟨⟨(R u71 Z329 71),Z7269,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1723,Z3506,(R Z5470 u91 91)⟩,⟨Z631,(R u104 (R u71 Z2007 71) 104),Z4384,Z5710⟩,⟨(R u65 Z853 65),(R (R Z2345 u110 110) u125 125),Z5014,Z6782⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7046,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u121 Z1279 121),Z2885,(R Z5363 u90 90)⟩,⟨⟨(R u71 Z365 71),(R Z7466 u116 116),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1765,Z3670,Z5529⟩,⟨(R (R Z701 u94 94) u110 110),(R u104 Z2071 104),Z4490,Z5818⟩,⟨(R u92 (R u84 Z998 84) 92),(R u108 (R u104 Z2485 104) 108),(R Z5202 u90 90),Z6811⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z7080 u116 116),(R Z164 u20 20),(R Z164 u20 20)⟩,Z1485,(R u57 Z3033 57),(R Z5397 u90 90)⟩,⟨(R u65 Z431 65),(R u108 (R u104 Z1855 104) 108),(R Z4196 u91 91),(R Z5610 u96 96)⟩,⟨(R u71 Z739 71),(R u121 Z2117 121),(R Z4921 u90 90),Z6725⟩,⟨(R Z1074 u117 117),Z2560,(R (R Z5243 u96 96) u117 117),Z6856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6899 u116 116),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u7 Z1149 7),Z2669,(R (R Z5315 u90 90) u91 91)⟩,⟨⟨Z297,Z7196,Z297,Z297⟩,(R u1 Z1672 1),Z3386,(R Z5446 u91 91)⟩,⟨(R u12 Z548 12),(R u104 Z1954 104),(R Z4316 u91 91),(R Z5668 u117 117)⟩,⟨(R Z806 u76 76),(R u124 (R u108 Z2285 108) 124),(R Z4983 u96 96),(R Z6762 u116 116)⟩⟩,⟨⟨⟨Z35,Z6975,Z35,Z35⟩,(R Z1205 u20 20),Z2825,(R (R Z5346 u90 90) u96 96)⟩,⟨⟨(R u71 Z333 71),(R Z7276 u116 116),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1730,Z3524,(R Z5485 u91 91)⟩,⟨Z646,(R u71 Z2016 71),(R Z4422 u96 96),Z5740⟩,⟨Z882,Z2403,Z5018,(R Z6791 u116 116)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7053,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u118 (R u104 Z2907 104) 118),(R Z5370 u90 90)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z7477 u116 116),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,Z1814,Z3800,Z5566⟩,⟨Z705,(R u104 Z2076 104),Z4514,(R Z5839 u117 117)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z2507,(R Z5210 u91 91),Z6817⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z7105 u116 116),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R Z1497 u94 94) u125 125),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R Z5404 u90 90) u117 117)⟩,⟨(R u12 Z452 12),Z1871,Z4236,(R (R Z5628 u96 96) u117 117)⟩,⟨(R u71 Z746 71),Z2136,Z4927,Z6735⟩,⟨Z1079,(R (R (R Z2585 u54 54) u58 58) u178 178),Z5251,(R Z6867 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6905,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1165 71),(R Z2689 u20 20),(R (R (R Z5323 u90 90) u91 91) u117 117)⟩,⟨⟨(R u71 Z320 71),Z7204,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u65 Z1695 65),Z3445,(R Z5451 u91 91)⟩,⟨Z599,(R u118 (R u104 Z1966 104) 118),(R Z4322 u91 91),Z5684⟩,⟨(R (R Z810 u76 76) u96 96),(R (R (R Z2316 u46 46) u61 61) u173 173),Z4992,Z6767⟩⟩,⟨⟨⟨(R u1 Z40 1),Z7009,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u84 Z1221 84),(R Z2850 u63 63),(R Z5352 u90 90)⟩,⟨⟨(R u7 Z337 7),Z7299,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1755,Z3547,(R Z5509 u96 96)⟩,⟨Z652,(R u71 Z2022 71),(R Z4432 u96 96),(R Z5764 u117 117)⟩,⟨(R Z915 u90 90),(R u127 Z2437 127),(R Z5038 u117 117),Z6797⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z7066 u116 116),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1363 u28 28) u155 155),(R u57 Z2946 57),(R Z5377 u90 90)⟩,⟨⟨(R u1 Z398 1),(R Z7520 u116 116),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1822,Z3854,(R Z5588 u96 96)⟩,⟨(R u7 Z714 7),(R u104 Z2080 104),(R Z4574 u117 117),Z6715⟩,⟨Z1032,(R u57 Z2518 57),(R Z5216 u91 91),Z6823⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z7146,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1574,Z3322,(R Z5423 u91 91)⟩,⟨Z484,Z1897,(R (R Z4264 u90 90) u96 96),(R Z5635 u96 96)⟩,⟨Z758,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R Z4939 u90 90) u96 96),Z6745⟩,⟨(R u118 Z1121 118),Z2619,Z5260,Z6884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6889,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1137 7),Z2652,Z5285⟩,⟨⟨Z267,(R Z7161 u116 116),Z267,Z267⟩,Z1614,Z3372,(R (R Z5435 u91 91) u96 96)⟩,⟨(R (R Z492 u76 76) u90 90),(R Z1923 u117 117),(R Z4282 u90 90),Z5656⟩,⟨(R u12 Z771 12),(R u43 Z2200 43),(R Z4946 u90 90),Z6751⟩⟩,⟨⟨⟨(R u65 Z28 65),Z6933,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u71 Z1174 71),(R u126 (R u118 Z2809 118) 126),(R Z5333 u90 90)⟩,⟨⟨(R u71 Z326 71),(R Z7246 u116 116),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u65 Z1704 65),Z3500,(R Z5466 u91 91)⟩,⟨Z625,(R u7 Z1995 7),(R Z4352 u91 91),Z5695⟩,⟨(R u65 Z847 65),Z2336,Z5006,Z6779⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7041,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u57 Z1242 57),(R u127 Z2869 127),(R Z5358 u90 90)⟩,⟨⟨(R u71 Z362 71),Z7437,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1762,Z3649,Z5525⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R u104 Z2062 104),Z4484,Z5771⟩,⟨Z943,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R Z5198 u90 90),Z6807⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z7075,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R (R Z1469 u30 30) u61 61) u157 157),(R u121 Z2963 121),(R Z5392 u90 90)⟩,⟨⟨(R u65 Z427 65),(R Z7815 u116 116),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u108 (R u104 Z1849 104) 108),(R Z4064 u91 91),(R Z5595 u96 96)⟩,⟨(R u7 Z723 7),(R u57 Z2089 57),Z4676,Z6720⟩,⟨Z1051,(R u121 Z2547 121),(R Z5237 u96 96),Z6833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6894,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1145 7),(R (R Z2663 u116 116) u123 123),Z5292⟩,⟨⟨Z287,Z7189,Z287,Z287⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3382,(R (R Z5440 u91 91) u96 96)⟩,⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R Z4298 u90 90) u117 117),Z5664⟩,⟨Z788,(R (R (R u43 Z2214 43) u44 44) u171 171),(R Z4958 u91 91),Z6756⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6944 u116 116),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1197,(R u126 (R u118 Z2816 118) 126),(R (R Z5342 u90 90) u96 96)⟩,⟨⟨(R u71 Z330 71),(R Z7270 u116 116),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1724,Z3517,(R Z5481 u91 91)⟩,⟨Z632,(R u104 (R u71 Z2010 71) 104),Z4400,Z5714⟩,⟨(R u65 Z854 65),(R (R Z2346 u110 110) u125 125),Z5015,Z6785⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7047,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 Z1280 121),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z5365 u90 90)⟩,⟨⟨(R u71 Z366 71),Z7468,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u43 Z1773 43),Z3756,Z5544⟩,⟨(R (R Z702 u94 94) u110 110),(R u104 Z2072 104),Z4491,Z5820⟩,⟨(R u92 (R u84 Z1001 84) 92),(R u108 Z2487 108),(R (R Z5204 u90 90) u117 117),Z6812⟩⟩,⟨⟨⟨(R u84 Z183 84),Z7083,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1487,(R u57 (R u43 Z3034 43) 57),(R Z5398 u90 90)⟩,⟨Z436,(R u104 Z1857 104),(R Z4204 u96 96),(R Z5614 u96 96)⟩,⟨(R u71 Z740 71),(R u121 Z2126 121),(R Z4922 u91 91),Z6731⟩,⟨(R Z1075 u117 117),Z2576,(R Z5244 u96 96),Z6860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6900,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u71 Z1158 71),Z2672,(R (R Z5317 u90 90) u91 91)⟩,⟨⟨(R u7 Z317 7),Z7199,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u65 Z1689 65),Z3388,(R Z5447 u91 91)⟩,⟨(R u12 Z551 12),(R u118 Z1960 118),(R (R Z4318 u91 91) u96 96),Z5669⟩,⟨(R (R Z807 u76 76) u96 96),(R u108 (R (R Z2290 u76 76) u107 107) 108),(R Z4985 u96 96),Z6763⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6980 u116 116),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1207 u20 20),Z2826,(R (R Z5347 u90 90) u96 96)⟩,⟨⟨Z334,Z7277,Z334,Z334⟩,Z1732,Z3525,(R Z5488 u91 91)⟩,⟨Z647,(R u71 Z2018 71),(R Z4423 u96 96),Z5761⟩,⟨(R Z885 u20 20),(R u43 Z2406 43),Z5029,Z6792⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7055,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u104 Z2914 104),(R Z5374 u90 90)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z7505,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,(R Z1816 u107 107),Z3823,Z5567⟩,⟨(R u7 Z707 7),(R u104 Z2077 104),Z4530,Z5840⟩,⟨(R u92 (R u84 Z1013 84) 92),(R u57 Z2509 57),(R Z5212 u91 91),Z6818⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z7107,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R Z1498 u94 94) u125 125),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R Z5405 u90 90)⟩,⟨(R u12 Z453 12),Z1879,(R Z4240 u117 117),(R Z5629 u96 96)⟩,⟨(R u71 Z748 71),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z4929,Z6737⟩,⟨Z1082,(R (R (R Z2586 u54 54) u58 58) u178 178),Z5252,Z6868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6906,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u71 Z1167 71),Z2735,(R (R Z5324 u90 90) u91 91)⟩,⟨⟨(R u71 Z321 71),(R Z7213 u116 116),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u65 Z1698 65),Z3446,(R Z5454 u91 91)⟩,⟨Z609,Z1977,(R Z4328 u91 91),Z5687⟩,⟨(R u1 Z814 1),(R (R (R Z2318 u46 46) u61 61) u173 173),Z4995,Z6768⟩⟩,⟨⟨⟨(R u1 Z41 1),Z7037,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z1227 84),(R u127 Z2856 127),(R Z5353 u90 90)⟩,⟨⟨(R u7 Z339 7),Z7300,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1756,Z3611,(R Z5511 u96 96)⟩,⟨Z653,(R u71 Z2023 71),(R Z4446 u96 96),Z5765⟩,⟨Z917,(R u127 Z2441 127),Z5039,Z6799⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z7069,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1364 u28 28) u155 155),(R u57 Z2947 57),(R (R Z5378 u90 90) u117 117)⟩,⟨⟨(R u65 Z415 65),Z7539,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1828,Z3866,(R Z5590 u96 96)⟩,⟨(R u7 Z716 7),(R u104 Z2081 104),Z4649,Z6716⟩,⟨Z1038,(R u57 Z2524 57),(R Z5219 u91 91),Z6826⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z7149,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R Z1578 u63 63),Z3323,(R Z5424 u91 91)⟩,⟨(R (R Z487 u76 76) u90 90),Z1899,(R Z4266 u90 90),(R (R Z5639 u96 96) u117 117)⟩,⟨(R u12 Z759 12),(R u108 Z2164 108),(R Z4940 u90 90),(R Z6746 u116 116)⟩,⟨(R Z1123 u94 94),Z2620,Z5269,Z6885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6890,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u7 Z1139 7),Z2658,Z5287⟩,⟨⟨Z268,(R Z7170 u116 116),Z268,Z268⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3373,(R (R Z5436 u91 91) u96 96)⟩,⟨(R u12 Z499 12),Z1924,(R Z4286 u90 90),Z5658⟩,⟨Z774,(R u43 Z2207 43),(R Z4947 u90 90),Z6752⟩⟩,⟨⟨⟨(R u65 Z29 65),Z6938,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u71 Z1175 71),(R u126 (R u118 Z2812 118) 126),(R (R Z5336 u90 90) u117 117)⟩,⟨⟨(R u71 Z327 71),Z7258,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1712,Z3501,(R Z5467 u91 91)⟩,⟨Z628,(R u7 Z1996 7),(R Z4360 u91 91),(R Z5702 u117 117)⟩,⟨(R u65 Z849 65),(R (R Z2342 u110 110) u125 125),Z5007,Z6780⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7042,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u57 Z1245 57),(R Z2874 u117 117),(R (R Z5359 u90 90) u117 117)⟩,⟨⟨(R u71 Z363 71),Z7461,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1763,Z3661,Z5526⟩,⟨Z683,(R u104 Z2069 104),Z4486,Z5776⟩,⟨(R u84 Z944 84),(R (R (R (R Z2479 u40 40) u44 44) u64 64) u176 176),(R Z5200 u90 90),Z6809⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z7076,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R Z5393 u90 90) u117 117)⟩,⟨⟨(R u65 Z428 65),(R Z7830 u116 116),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u104 Z1851 104),Z4080,(R Z5602 u96 96)⟩,⟨(R u71 Z733 71),(R u57 (R u43 Z2095 43) 57),(R Z4696 u117 117),Z6722⟩,⟨Z1070,(R u121 Z2548 121),(R Z5239 u96 96),Z6849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6895,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1146 7),(R (R Z2664 u116 116) u123 123),(R Z5294 u117 117)⟩,⟨⟨Z288,Z7191,Z288,Z288⟩,(R u1 Z1663 1),Z3384,(R Z5443 u91 91)⟩,⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R u104 Z1951 104),(R (R Z4300 u90 90) u117 117),Z5665⟩,⟨Z799,(R u124 (R u108 Z2280 108) 124),(R Z4979 u96 96),Z6757⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6952,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1198,(R u126 (R u118 Z2818 118) 126),(R (R Z5344 u90 90) u96 96)⟩,⟨⟨(R u71 Z331 71),Z7272,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1726,Z3519,(R Z5483 u91 91)⟩,⟨Z635,(R u104 (R u71 Z2012 71) 104),Z4412,Z5727⟩,⟨(R u65 Z856 65),Z2401,Z5016,Z6786⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7050,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1282 u90 90) u91 91),(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z5366 u90 90)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z7472 u116 116),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,Z1788,Z3795,Z5561⟩,⟨(R (R Z703 u94 94) u110 110),(R u104 Z2073 104),Z4492,(R Z5824 u117 117)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R u104 Z2489 104),(R Z5205 u90 90),Z6815⟩⟩,⟨⟨⟨(R Z189 u76 76),Z7084,(R Z189 u76 76),(R Z189 u76 76)⟩,(R (R Z1495 u94 94) u125 125),(R u127 Z3257 127),(R (R Z5399 u90 90) u117 117)⟩,⟨Z440,(R u108 Z1859 108),Z4212,(R Z5625 u96 96)⟩,⟨(R u71 Z742 71),(R u121 Z2128 121),(R Z4924 u96 96),Z6732⟩,⟨Z1076,(R (R (R Z2581 u54 54) u58 58) u178 178),Z5248,Z6863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6902,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1161 71),Z2678,(R (R Z5319 u90 90) u91 91)⟩,⟨⟨(R u71 Z318 71),(R Z7200 u116 116),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u65 Z1692 65),Z3390,(R Z5448 u91 91)⟩,⟨(R u12 Z557 12),(R u118 (R u104 Z1962 104) 118),(R (R Z4320 u91 91) u96 96),Z5680⟩,⟨(R Z808 u96 96),Z2295,(R (R Z4987 u96 96) u117 117),Z6764⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6985,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z1215 84),Z2829,(R (R (R Z5348 u90 90) u96 96) u117 117)⟩,⟨⟨(R u7 Z335 7),Z7280,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1741,Z3545,(R (R Z5490 u91 91) u117 117)⟩,⟨Z649,(R u71 Z2019 71),(R Z4424 u96 96),Z5762⟩,⟨(R Z887 u20 20),(R u127 Z2430 127),Z5031,Z6794⟩⟩,⟨⟨⟨Z88,Z7060,Z88,Z88⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u118 (R u104 Z2920 104) 118),(R Z5375 u90 90)⟩,⟨⟨Z387,(R Z7510 u116 116),Z387,Z387⟩,Z1818,Z3824,Z5569⟩,⟨(R u7 Z710 7),(R u104 Z2078 104),Z4562,Z6713⟩,⟨(R (R u84 Z1019 84) u116 116),(R u57 Z2512 57),(R Z5214 u91 91),Z6820⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z7116 u116 116),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1553,Z3318,(R (R Z5412 u90 90) u117 117)⟩,⟨(R u12 Z456 12),Z1885,(R (R Z4256 u90 90) u91 91),(R Z5632 u96 96)⟩,⟨(R u71 Z749 71),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z4930,Z6739⟩,⟨Z1088,(R (R Z2610 u116 116) u122 122),(R Z5254 u117 117),Z6871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6919,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1169 71),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z5327 u90 90) u96 96)⟩,⟨⟨(R u71 Z322 71),Z7220,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u65 Z1700 65),Z3447,(R Z5456 u91 91)⟩,⟨Z615,(R u7 Z1990 7),(R Z4342 u91 91),Z5690⟩,⟨(R u1 Z817 1),(R (R (R Z2319 u46 46) u61 61) u173 173),Z4996,Z6770⟩⟩,⟨⟨⟨(R u1 Z42 1),Z7038,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1232 u96 96),(R u127 Z2859 127),(R Z5355 u90 90)⟩,⟨⟨(R u7 Z340 7),(R Z7375 u116 116),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1759,Z3613,Z5521⟩,⟨Z654,(R u104 Z2057 104),(R Z4450 u96 96),Z5768⟩,⟨(R Z938 u20 20),(R u127 Z2443 127),Z5042,Z6800⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z7071,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1365 u28 28) u155 155),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z5379 u90 90)⟩,⟨⟨(R u65 Z418 65),Z7636,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1834,Z3868,(R Z5591 u96 96)⟩,⟨(R u7 Z719 7),(R u104 Z2082 104),Z4651,Z6717⟩,⟨Z1041,(R u57 Z2525 57),Z5228,Z6828⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z7150 u116 116),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u127 Z1594 127),Z3326,(R (R Z5431 u91 91) u96 96)⟩,⟨(R Z488 u76 76),Z1902,(R Z4268 u90 90),(R Z5640 u96 96)⟩,⟨(R u12 Z764 12),(R u108 Z2166 108),(R Z4941 u90 90),Z6748⟩,⟨Z1129,Z2623,Z5270,Z6886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14907 ok14907)
