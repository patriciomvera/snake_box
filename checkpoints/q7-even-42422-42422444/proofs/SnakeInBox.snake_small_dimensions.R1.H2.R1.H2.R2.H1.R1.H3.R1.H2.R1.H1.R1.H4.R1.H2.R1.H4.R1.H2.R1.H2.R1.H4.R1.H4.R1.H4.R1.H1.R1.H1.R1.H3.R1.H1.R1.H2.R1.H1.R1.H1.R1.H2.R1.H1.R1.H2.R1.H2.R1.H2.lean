import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s19131 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16844619784) (lf 90117) (lf 90117)) (node (lf 7449485359) (lf 972886377069330440) (lf 7449485359) (lf 7449485359)) (lf 123710025195679) (lf 119853881704455)) (node (node (lf 95118293049477) (lf 134700241125398) (lf 95118293049477) (lf 95118293049477)) (node (lf 32438948806682) (lf 82466593570838) (lf 32438948806682) (lf 32438948806682)) (lf 62129856897103) (lf 981870486714122268)) (node (node (lf 7822122132367603810436) (lf 138001997414438) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1035941177349128326) (lf 999917870841004068) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3260675) (lf 100060390441014)) (node (node (lf 2080595991) (lf 76967961526280) (lf 2080595991) (lf 2080595991)) (lf 14698569923) (lf 16644104203) (lf 8486457142587358347328))) (node (node (node (lf 1597575) (lf 138003205521416) (lf 1597575) (lf 1597575)) (node (lf 91882494649641645491191824) (lf 7010456379322219577356) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1859683) (lf 16644137072)) (node (node (lf 1695889) (lf 137999044444186) (lf 1695889) (lf 1695889)) (node (lf 1581121) (lf 972859988790083606) (lf 1581121) (lf 1581121)) (lf 679987) (lf 94565114003500)) (node (node (lf 18143619768329) (lf 1130534359763107882) (lf 18143619768329) (lf 18143619768329)) (node (lf 8043708269824413548682) (lf 7969876238833885413418) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3260687) (lf 1117004869988352054)) (node (node (lf 53330676293661) (lf 82465788182536) (lf 53330676293661) (lf 53330676293661)) (lf 6376071191) (lf 918820090991050763) (lf 123152819290184))) (node (node (node (lf 10000375941) (lf 1130514566540247052) (lf 10000375941) (lf 10000375941)) (node (lf 12148170901) (lf 7969849200743446724620) (lf 12148170901) (lf 12148170901)) (lf 1099008066820260036) (lf 864774695634288664)) (node (node (lf 3288604689) (lf 138001863180320) (lf 3288604689) (lf 3288604689)) (node (lf 13624729795) (lf 7305793443383040573466) (lf 13624729795) (lf 13624729795)) (lf 2007269) (lf 136350985437228)) (node (node (lf 85231410240267290920763402) (lf 1130514569895690302) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1062962225558880396) (lf 7969903271426765963326) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3227941) (lf 105557948629050)) (node (node (lf 10773348923200854310916) (lf 118753161641992) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 53332287332377) (lf 864790088797028363) (lf 1035944469642133588))) (node (node (node (lf 9740205143287027277830) (lf 1130507970007253012) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 2039991) (lf 7969669061156398088212) (lf 2039991) (lf 2039991)) (lf 61030076604459) (lf 1026904285441196056)) (node (node (lf 29139004497941) (lf 134703462531108) (lf 29139004497941) (lf 29139004497941)) (node (lf 1026937276964839618) (lf 118753161773088) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 2007277) (lf 8486457135990288580660)) (node (node (lf 144131132739452940) (lf 1103503967784779846) (lf 144131132739452940) (lf 144131132739452940)) (lf 16040714439) (lf 3277119) (lf 1026943867054456890)) (node (node (lf 1417261) (lf 93461709930504) (lf 1417261) (lf 1417261)) (lf 51683154018330) (lf 16643473415) (lf 136354743533668)))) (node (node (node (node (lf 286731) (lf 138000118136840) (lf 286731) (lf 286731)) (node (lf 4228243495) (lf 999917870841004040) (lf 4228243495) (lf 4228243495)) (lf 1008928926708908190) (lf 123152819290123)) (node (node (lf 7526974222789667537028) (lf 1130511268676403222) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4362592311) (lf 972859988789952534) (lf 4362592311) (lf 4362592311)) (lf 7449960527) (lf 1117015863359963164)) (node (node (lf 30238650343447) (lf 134705073340454) (lf 30238650343447) (lf 30238650343447)) (node (lf 48933166948361) (lf 891820483057057830) (lf 48933166948361) (lf 48933166948361)) (lf 3211529) (lf 100062672142390)) (node (node (lf 6375596055) (lf 76969035268104) (lf 6375596055) (lf 6375596055)) (lf 48384216547348) (lf 810731504870522904) (lf 8486484164185122619456))) (node (node (node (lf 1597603) (lf 138004682096648) (lf 1597603) (lf 1597603)) (node (lf 3959857203) (lf 855760899175350284) (lf 3959857203) (lf 3959857203)) (lf 7181492323) (lf 1116987275788779544)) (node (node (lf 1302663) (lf 1130512368456482842) (lf 1302663) (lf 1302663)) (node (lf 35738289045536) (lf 8191210135125922136086) (lf 35738289045536) (lf 35738289045536)) (lf 2007219) (lf 864785693971841068)) (node (node (lf 48930482233365) (lf 138001863180336) (lf 48930482233365) (lf 48930482233365)) (node (lf 981897982089117834) (lf 891820483057057840) (lf 981897982089117834) (lf 981897982089117834)) (lf 3162391) (lf 8412697182392592056374)) (node (node (lf 87046201075363972919787536) (lf 882787994900283400) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 6375923735) (lf 810742499986800684) (lf 16643915848))) (node (node (node (lf 1105927) (lf 1103512759985618956) (lf 1105927) (lf 1105927)) (node (lf 34638307680279) (lf 7453376395475658784780) (lf 34638307680279) (lf 34638307680279)) (lf 60480052543558) (lf 8412580072309605793816)) (node (node (lf 1812111379) (lf 134705073340448) (lf 1812111379) (lf 1812111379)) (node (lf 46734143692867) (lf 2550431776) (lf 46734143692867) (lf 46734143692867)) (lf 16712130743) (lf 8043600170231632674868)) (node (node (lf 120407194837147) (lf 1130534361105285182) (lf 120407194837147) (lf 120407194837147)) (node (lf 7449731147) (lf 7969885260326791331908) (lf 7449731147) (lf 7449731147)) (lf 3260711) (lf 105560230330426)) (node (node (lf 10847144912193109417990) (lf 3221520392) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 136904298930329) (lf 981883680853491723) (lf 136353669840980))) (node (node (node (lf 614411) (lf 1130514567077117972) (lf 614411) (lf 614411)) (node (lf 2039989) (lf 882786895388737556) (lf 2039989) (lf 2039989)) (lf 60480320782378) (lf 136349643309080)) (node (node (lf 83418980732527781374738436) (lf 134705073340452) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1026937276964839556) (lf 972885277557686304) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 901182) (lf 1117012566435643444)) (node (node (lf 17594132365324) (lf 1130522267282505802) (lf 17594132365324) (lf 17594132365324)) (lf 15034073292) (lf 3162443) (lf 136354743484474)) (node (node (lf 26941055082509) (lf 108856349163528) (lf 26941055082509) (lf 26941055082509)) (lf 1126021967331868874) (lf 1026926274868150283) (lf 136354877800550)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138001460477960) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040452267) (lf 675616912335618060) (lf 16040452267) (lf 16040452267)) (lf 6510329944) (lf 136354743484427)) (node (node (lf 647185) (lf 1130522263792844822) (lf 647185) (lf 647185)) (node (lf 4228341815) (lf 891795194289356822) (lf 4228341815) (lf 4228341815)) (lf 16040902862) (lf 136349911744540)) (node (node (lf 711652314142883974) (lf 138000118186026) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 58829979623499) (lf 999907975236206630) (lf 58829979623499) (lf 58829979623499)) (lf 3178765) (lf 8043645207327418089526)) (node (node (lf 14966579355) (lf 972854491231649800) (lf 14966579355) (lf 14966579355)) (lf 119311307530389) (lf 1008889888475185176) (lf 1026926275673751616))) (node (node (node (lf 1409359877) (lf 1130496974353940492) (lf 1409359877) (lf 1409359877)) (node (lf 3959840787) (lf 999876089398689804) (lf 3959840787) (lf 3959840787)) (lf 15504007331) (lf 810731503327019032)) (node (node (lf 1695903) (lf 16441966624) (lf 1695903) (lf 1695903)) (node (lf 4765294659) (lf 7453376400973216923670) (lf 4765294659) (lf 4765294659)) (lf 2056419) (lf 8412670155297269645356)) (node (node (lf 119307280507029) (lf 134704670638128) (lf 119307280507029) (lf 119307280507029)) (node (lf 13758980293) (lf 972886377069330480) (lf 13758980293) (lf 13758980293)) (lf 3195163) (lf 1117015865104793654)) (node (node (lf 2886000675) (lf 84664543035400) (lf 2886000675) (lf 2886000675)) (lf 1777753) (lf 94561892663307) (lf 1117018065604477004))) (node (node (node (lf 581639) (lf 1130488178797658132) (lf 581639) (lf 581639)) (node (lf 12819292311) (lf 8191327223218675843084) (lf 12819292311) (lf 12819292311)) (lf 16040911047) (lf 83570400493592)) (node (node (lf 10134659219) (lf 16844636196) (lf 10134659219) (lf 10134659219)) (node (lf 55531042054213) (lf 108856349065248) (lf 55531042054213) (lf 55531042054213)) (lf 2105593) (lf 136351521914932)) (node (node (lf 981871590655615114) (lf 1130522266879852612) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1695947) (lf 8191327254005001420868) (lf 1695947) (lf 1695947)) (lf 3244331) (lf 16643588154)) (node (node (lf 32438747488291) (lf 118753161674760) (lf 32438747488291) (lf 32438747488291)) (lf 136354476007576) (lf 100059450884107) (lf 1035947768177016922))) (node (node (node (lf 1663115) (lf 1130488178931875862) (lf 1663115) (lf 1663115)) (node (lf 1116998272919437464) (lf 7969849205141493235732) (lf 1116998272919437464) (lf 1116998272919437464)) (lf 15906480301) (lf 7084369465202851627036)) (node (node (lf 117110136283283) (lf 138000118136870) (lf 117110136283283) (lf 117110136283283)) (node (lf 56630151028807) (lf 999907975236206624) (lf 56630151028807) (lf 56630151028807)) (lf 17248821441) (lf 1117015864970575924)) (node (node (lf 10537353356) (lf 1130534361910591562) (lf 10537353356) (lf 10537353356)) (lf 15034056848) (lf 3285391) (lf 16643866682)) (node (node (lf 11611226252) (lf 882809985133166600) (lf 11611226252) (lf 11611226252)) (lf 6510338139) (lf 136352327884864) (lf 134700106678280)))) (node (node (node (node (lf 1335429) (lf 138001997414408) (lf 1335429) (lf 1335429)) (node (lf 62125695672337) (lf 7305586270103599759372) (lf 62125695672337) (lf 62125695672337)) (lf 141302345490649) (lf 7517061131)) (node (node (lf 81605370723245044590002182) (lf 137999044313114) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105565935550622) (lf 972859988790001686) (lf 105565935550622) (lf 105565935550622)) (lf 925806) (lf 1116992774689177644)) (node (node (lf 1253401) (lf 1130514568553513002) (lf 1253401) (lf 1253401)) (node (lf 99740291233317385788735498) (lf 7969849217236121141290) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3293453) (lf 1116998272918487094)) (node (node (lf 999903581552459926) (lf 891794094777597960) (lf 999903581552459926) (lf 999903581552459926)) (lf 1098997070630109332) (lf 774704900767711243) (lf 105560633327680))) (node (node (node (lf 2483134469) (lf 1103489670241091596) (lf 2483134469) (lf 2483134469)) (node (lf 1482805) (lf 891789696731234316) (lf 1482805) (lf 1482805)) (lf 55531914428452) (lf 8043600154838469885976)) (node (node (lf 2214731789) (lf 138000118136864) (lf 2214731789) (lf 2214731789)) (node (lf 6644392003) (lf 84664811520026) (lf 6644392003) (lf 6644392003)) (lf 1859763) (lf 1117015864433705004)) (node (node (lf 1269787) (lf 134706147213360) (lf 1269787) (lf 1269787)) (node (lf 130305886871693) (lf 7305793463174249873470) (lf 130305886871693) (lf 130305886871693)) (lf 3244321) (lf 1035927976967716918)) (node (node (lf 55528894275619) (lf 104457765650440) (lf 55528894275619) (lf 55528894275619)) (lf 6510288969) (lf 94565113888779) (lf 1117015867118059604))) (node (node (node (lf 40133852274697) (lf 1130496974890811412) (lf 40133852274697) (lf 40133852274697)) (node (lf 1581239) (lf 675621310516346900) (lf 1581239) (lf 1581239)) (lf 2040039) (lf 981868289167409176)) (node (node (lf 12013756563) (lf 134702925594660) (lf 12013756563) (lf 12013756563)) (node (lf 125908377182403) (lf 108856349081632) (lf 125908377182403) (lf 125908377182403)) (lf 2105595) (lf 864790092018352180)) (node (node (lf 18143888236565) (lf 1130534361507938372) (lf 18143888236565) (lf 18143888236565)) (lf 13893198023) (lf 3244337) (lf 1026940568519524410)) (node (node (lf 783720904639398026) (lf 108856349081608) (lf 783720904639398026) (lf 783720904639398026)) (lf 52232909840411) (lf 119852807700491) (lf 136354072494170))) (node (node (node (lf 81000833945388945089052676) (lf 137998775910422) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 32439015923739) (lf 7969885233938512265236) (lf 32439015923739) (lf 32439015923739)) (lf 7584211051) (lf 85766739279900)) (node (node (lf 117108525670533) (lf 138001460477990) (lf 117108525670533) (lf 117108525670533)) (node (lf 98531217785703672605851654) (lf 882809985133166628) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3195139) (lf 98963563561012)) (node (node (lf 2214846491) (lf 1103512765488545886) (lf 2214846491) (lf 2214846491)) (lf 745555) (lf 83571943604235) (lf 136352327336000)) (node (node (lf 1433647) (lf 909834881834975240) (lf 1433647) (lf 1433647)) (lf 6376087631) (lf 112157300195339) (lf 137999044263944))))) (node (node (node (node (node (lf 155653) (lf 16441982984) (lf 155653) (lf 155653)) (node (lf 3154468903) (lf 999907975236206600) (lf 3154468903) (lf 3154468903)) (lf 123160269373646) (lf 136354072682586)) (node (node (lf 112710479093893) (lf 137998776008726) (lf 112710479093893) (lf 112710479093893)) (node (lf 1564735) (lf 855766396733489174) (lf 1564735) (lf 1564735)) (lf 7584211023) (lf 1117009266290098204)) (node (node (lf 7822230218758660702340) (lf 138002265882662) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 48933166964805) (lf 108856349163558) (lf 48933166964805) (lf 48933166964805)) (lf 3293443) (lf 981884780365168694)) (node (node (lf 4228112411) (lf 76968229961736) (lf 4228112411) (lf 4228112411)) (lf 14698569875) (lf 702645113813434392) (lf 954868681635692608))) (node (node (node (lf 1597579) (lf 134705073340424) (lf 1597579) (lf 1597579)) (node (lf 11216124835161333678096) (lf 7305604284502109274124) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 6913040483) (lf 8412417942723020161048)) (node (node (lf 1302667) (lf 1130507970409906202) (lf 1302667) (lf 1302667)) (node (lf 35738356162593) (lf 7231979443291280621590) (lf 35738356162593) (lf 35738356162593)) (lf 6577340466) (lf 136350985044012)) (node (node (lf 48930482233367) (lf 134702925594672) (lf 48930482233367) (lf 48930482233367)) (node (lf 927853687049044106) (lf 882809985133166640) (lf 927853687049044106) (lf 927853687049044106)) (lf 3293455) (lf 8486457137089800208438)) (node (node (lf 53330676293657) (lf 82465922400264) (lf 53330676293657) (lf 53330676293657)) (lf 5973270551) (lf 954848891969896476) (lf 136354475016264))) (node (node (node (lf 13221601413) (lf 1103500665357533196) (lf 13221601413) (lf 13221601413)) (node (lf 134152566751380) (lf 7305793435686459179020) (lf 134152566751380) (lf 134152566751380)) (lf 1892455) (lf 83569997725720)) (node (node (lf 1187981) (lf 138001997414432) (lf 1187981) (lf 1187981)) (node (lf 14161600707) (lf 7969885237237047148570) (lf 14161600707) (lf 14161600707)) (lf 2007253) (lf 136350985486380)) (node (node (lf 85232590831888008332066826) (lf 1103500668712976446) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1695823) (lf 8191327250706466537534) (lf 1695823) (lf 1695823)) (lf 3162407) (lf 981890277923356730)) (node (node (lf 30239724199971) (lf 122052099178504) (lf 30239724199971) (lf 30239724199971)) (lf 48933972287513) (lf 98965106786356) (lf 1035944470044786772))) (node (node (node (lf 106507) (lf 1103489670777962516) (lf 106507) (lf 106507)) (node (lf 16711606425) (lf 7010456383720266088468) (lf 16711606425) (lf 16711606425)) (lf 58830516477995) (lf 1117018062114816024)) (node (node (lf 46731190542357) (lf 138001997414436) (lf 46731190542357) (lf 46731190542357)) (node (lf 954875284410613892) (lf 122052099309600) (lf 954875284410613892) (lf 954875284410613892)) (lf 140754267570412) (lf 1117009267900710964)) (node (node (lf 17594132414484) (lf 1130525565549002822) (lf 17594132414484) (lf 17594132414484)) (lf 16040845519) (lf 3162439) (lf 1035951066443415610)) (node (node (lf 26941055131685) (lf 891806189405683720) (lf 26941055131685) (lf 26941055131685)) (lf 50033282596890) (lf 16644137018) (lf 136354743582820)))) (node (node (node (node (lf 286739) (lf 16442064904) (lf 286739) (lf 286739)) (node (lf 7449468967) (lf 5534689831825006821388) (lf 7449468967) (lf 7449468967)) (lf 123160269275294) (lf 125351439925259)) (node (node (lf 7527046280383705464964) (lf 1103490770423824406) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362592303) (lf 765694402843934742) (lf 4362592303) (lf 4362592303)) (lf 7449927759) (lf 1117018062383251484)) (node (node (lf 3691192343) (lf 138003608223782) (lf 3691192343) (lf 3691192343)) (node (lf 48383411142724) (lf 972885277557686310) (lf 48383411142724) (lf 48383411142724)) (lf 3227913) (lf 100063074795574)) (node (node (lf 6375858207) (lf 882782497342062600) (lf 6375858207) (lf 6375858207)) (lf 46734747664404) (lf 83566776221707) (lf 981890279399964736))) (node (node (node (lf 7158066364012550996100) (lf 137998104789004) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3557187619) (lf 882782497342226444) (lf 3557187619) (lf 3557187619)) (lf 15369789635) (lf 6715425574329711493144)) (node (node (lf 1433735) (lf 1130514567479771162) (lf 1433735) (lf 1433735)) (node (lf 4362469408) (lf 7305793441184017317910) (lf 4362469408) (lf 4362469408)) (lf 2056439) (lf 1116998272247398444)) (node (node (lf 48929945329673) (lf 134703462531120) (lf 48929945329673) (lf 48929945329673)) (node (lf 1679437) (lf 972885277557686320) (lf 1679437) (lf 1679437)) (lf 3227927) (lf 8486484158687564480566)) (node (node (lf 1335331) (lf 891795194289242120) (lf 1335331) (lf 1335331)) (lf 51682952757318) (lf 810742494416699403) (lf 1117009269511323724))) (node (node (node (lf 73735) (lf 1130534357749841932) (lf 73735) (lf 73735)) (node (lf 34638307581975) (lf 7969885229540465754124) (lf 34638307581975) (lf 34638307581975)) (lf 16040911075) (lf 8486367048604578218008)) (node (node (lf 1812127763) (lf 138003608223776) (lf 1812127763) (lf 1812127763)) (node (lf 55530505150531) (lf 3221520416) (lf 55530505150531) (lf 55530505150531)) (lf 16577781943) (lf 819754095341912116)) (node (node (lf 120407060603027) (lf 1103490773510832196) (lf 120407060603027) (lf 120407060603027)) (node (lf 6375989319) (lf 8191246189211708604484) (lf 6375989319) (lf 6375989319)) (lf 3309863) (lf 136352327270458)) (node (node (lf 1400875) (lf 107756703219720) (lf 1400875) (lf 1400875)) (lf 136354476007636) (lf 1026919677798285323) (lf 1117015867520712794))) (node (node (node (lf 1155211) (lf 1103503964429336596) (lf 1155211) (lf 1155211)) (node (lf 1581209) (lf 891794094777696276) (lf 1581209) (lf 1581209)) (lf 58830449360938) (lf 1116987276057215004)) (node (node (lf 117108257235091) (lf 138003608223780) (lf 117108257235091) (lf 117108257235091)) (node (lf 1630279) (lf 999906875724562464) (lf 1630279) (lf 1630279)) (lf 770110) (lf 8412724202890844700724)) (node (node (lf 86322065875085) (lf 1103503968053215306) (lf 86322065875085) (lf 86322065875085)) (lf 123159128408208) (lf 3195211) (lf 126450951569466)) (node (node (lf 26391299309580) (lf 111055640854536) (lf 26391299309580) (lf 26391299309580)) (lf 1126021967331868826) (lf 105560230330379) (lf 16643915882)))) (node (node (node (node (lf 1106053) (lf 134703328296968) (lf 1106053) (lf 1106053)) (node (lf 16040583343) (lf 6272568601973985820684) (lf 16040583343) (lf 16040583343)) (lf 6510329888) (lf 126450951569419)) (node (node (lf 385055) (lf 1103503964563554326) (lf 385055) (lf 385055)) (node (lf 96111964126363120197550110) (lf 972859988789985302) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 16040902830) (lf 8486313016404165951532)) (node (node (lf 819738705199775878) (lf 1130507971483648042) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 58829979639883) (lf 999917870841004070) (lf 58829979639883) (lf 58829979639883)) (lf 3195149) (lf 8265006136212335362102)) (node (node (lf 12819095703) (lf 999876089398525960) (lf 12819095703) (lf 12819095703)) (lf 117112149942421) (lf 1026904286984699928) (lf 1117018064799170624))) (node (node (node (lf 2483101701) (lf 134699570036748) (lf 2483101701) (lf 2483101701)) (node (lf 12148170915) (lf 891789696731217932) (lf 12148170915) (lf 12148170915)) (lf 1876069) (lf 1116991673835356184)) (node (node (lf 1695919) (lf 16844619808) (lf 1695919) (lf 1695919)) (node (lf 5033730115) (lf 7969885235038023893014) (lf 5033730115) (lf 5033730115)) (lf 2056403) (lf 1117009267363840044)) (node (node (lf 14563877015) (lf 138003205521456) (lf 14563877015) (lf 14563877015)) (node (lf 15906480331) (lf 999907975236206640) (lf 15906480331) (lf 15906480331)) (lf 3277083) (lf 8486529194683838267446)) (node (node (lf 12013887651) (lf 2416181256) (lf 12013887651) (lf 12013887651)) (lf 6510288981) (lf 864785690750451723) (lf 136353132920908))) (node (node (node (lf 1237127) (lf 137998641659924) (lf 1237127) (lf 1237127)) (node (lf 1107989974220161174) (lf 8781650055176219508748) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 16577781959) (lf 136349642981400)) (node (node (lf 10403094675) (lf 138000118136868) (lf 10403094675) (lf 10403094675)) (node (lf 55531042086981) (lf 118753161674784) (lf 55531042086981) (lf 55531042086981)) (lf 17249018073) (lf 8043645206227906461748)) (node (node (lf 981870491076804746) (lf 1103503967650562116) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1695943) (lf 8191327255104513048646) (lf 1695943) (lf 1695943)) (lf 3309867) (lf 136353132675130)) (node (node (lf 90067113590792198824411146) (lf 93461307244552) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1117015867454554264) (lf 864791188308672523) (lf 1035947768579670106))) (node (node (node (lf 1155085) (lf 134700240994326) (lf 1155085) (lf 1155085)) (node (lf 34638576115755) (lf 7305793440084505690132) (lf 34638576115755) (lf 34638576115755)) (lf 130307430383788) (lf 8043600157037493141532)) (node (node (lf 117108525703317) (lf 16442064934) (lf 117108525703317) (lf 117108525703317)) (node (lf 6912811079) (lf 999917870841004064) (lf 6912811079) (lf 6912811079)) (lf 141303889002688) (lf 1117018063993864244)) (node (node (lf 86321998758028) (lf 1103503968992739416) (lf 86321998758028) (lf 86321998758028)) (lf 1728595) (lf 3252619) (lf 16643915834)) (node (node (lf 15839109290) (lf 891817184522125320) (lf 15839109290) (lf 15839109290)) (lf 6510338139) (lf 125353386082376) (lf 137998641561608)))) (node (node (node (node (lf 1597573) (lf 134703730999304) (lf 1597573) (lf 1597573)) (node (lf 62126769446929) (lf 7969669056758351577100) (lf 62126769446929) (lf 62126769446929)) (lf 17248821471) (lf 16643866635)) (node (node (lf 1187975) (lf 137999044345882) (lf 1187975) (lf 1187975)) (node (lf 105565935485086) (lf 765694403246637078) (lf 105565935485086) (lf 105565935485086)) (lf 7584202800) (lf 864785690750566444)) (node (node (lf 18143619768341) (lf 1103500667370799146) (lf 18143619768341) (lf 18143619768341)) (node (lf 120410416455883) (lf 8191210146121038413866) (lf 120410416455883) (lf 120410416455883)) (lf 3162383) (lf 100063074910262)) (node (node (lf 35736342732825) (lf 972858889278226440) (lf 35736342732825) (lf 35736342732825)) (lf 1098995421161226388) (lf 810733703893778460) (lf 136352327614528))) (node (node (node (lf 4630618117) (lf 1130511268005314572) (lf 4630618117) (lf 4630618117)) (node (lf 3557179428) (lf 999876089398738956) (lf 3557179428) (lf 3557179428)) (lf 6778552356) (lf 8412535036313332006936)) (node (node (lf 3288473613) (lf 16442064928) (lf 3288473613) (lf 3288473613)) (node (lf 13356277955) (lf 855768595756744730) (lf 13356277955) (lf 13356277955)) (lf 1728691) (lf 1035922479409578028)) (node (node (lf 50031738724379) (lf 138004682096688) (lf 50031738724379) (lf 50031738724379)) (node (lf 15906480325) (lf 7969876249829001691198) (lf 15906480325) (lf 15906480325)) (lf 3277089) (lf 100063075188790)) (node (node (lf 55528894341157) (lf 107756703186952) (lf 55528894341157) (lf 55528894341157)) (lf 6510288921) (lf 94567328989228) (lf 8486529211176512684116))) (node (node (node (lf 9739988966106397196292) (lf 134700106907668) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12953510041) (lf 675621311187435540) (lf 12953510041) (lf 12953510041)) (lf 2040037) (lf 1117012564556595224)) (node (node (lf 14161240211) (lf 138001460477988) (lf 14161240211) (lf 14161240211)) (node (lf 125908377247941) (lf 122052099227680) (lf 125908377247941) (lf 125908377247941)) (lf 2056429) (lf 1116998272784269364)) (node (node (lf 18143888236557) (lf 1130514570432561222) (lf 18143888236557) (lf 18143888236557)) (lf 14966972619) (lf 3260721) (lf 1035947767908483130)) (node (node (lf 95669055742090) (lf 111055640772616) (lf 95669055742090) (lf 95669055742090)) (lf 50033349713947) (lf 119856096297018) (lf 1117018066946654304))) (node (node (node (lf 81000834017446539126980612) (lf 134700241043478) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34088820293674) (lf 8191246162823429537812) (lf 34088820293674) (lf 34088820293674)) (lf 62129856929871) (lf 136349911302172)) (node (node (lf 117110136348821) (lf 134703328296998) (lf 117110136348821) (lf 117110136348821)) (node (lf 113263053914246) (lf 972881979022753828) (lf 113263053914246) (lf 113263053914246)) (lf 3219847) (lf 136351522308148)) (node (node (lf 2214846487) (lf 1130534363252768862) (lf 2214846487) (lf 2214846487)) (lf 14698586323) (lf 94567060045835) (lf 918839884616663104)) (node (node (lf 3288719403) (lf 972885277557686280) (lf 3288719403) (lf 3288719403)) (lf 778319) (lf 112157702848523) (lf 16441933832))))) (node (node (node (node (node (lf 286725) (lf 16844636168) (lf 286725) (lf 286725)) (node (lf 4228243499) (lf 972888576092618760) (lf 4228243499) (lf 4228243499)) (lf 1008928926708908190) (lf 136354072313867)) (node (node (lf 112711552966797) (lf 1130507970141470742) (lf 112711552966797) (lf 112711552966797)) (node (lf 35738356244535) (lf 882787994900365334) (lf 35738356244535) (lf 35738356244535)) (lf 7449960551) (lf 8486484144393913319452)) (node (node (lf 7822230220957683957892) (lf 134704670638118) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 40136939708425) (lf 882809985133166630) (lf 40136939708425) (lf 40136939708425)) (lf 3318163) (lf 1008906378532044854)) (node (node (lf 6375596059) (lf 76968364179464) (lf 6375596059) (lf 6375596059)) (lf 1744981) (lf 774702707851493400) (lf 1117009268706017344))) (node (node (node (lf 1335443) (lf 138003608223752) (lf 1335443) (lf 1335443)) (node (lf 1466419) (lf 76968364343308) (lf 1466419) (lf 1466419)) (lf 7181475939) (lf 8486204919017992585240)) (node (node (lf 1433739) (lf 1130511268944838682) (lf 1433739) (lf 1433739)) (node (lf 4362584112) (lf 7305766419586253045782) (lf 4362584112) (lf 4362584112)) (lf 2023669) (lf 8043645201829859950636)) (node (node (lf 48929945346057) (lf 138001460478000) (lf 48929945346057) (lf 48929945346057)) (node (lf 981897982156300426) (lf 909831583300042800) (lf 981897982156300426) (lf 981897982156300426)) (lf 3195157) (lf 954863184077553718)) (node (node (lf 87045020344130017658339344) (lf 82466593488904) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 6376022087) (lf 85769020735499) (lf 126450951569480))) (node (node (node (lf 13221666949) (lf 1103503963892465676) (lf 13221666949) (lf 13221666949)) (node (lf 1499191) (lf 7969876222341210996748) (lf 1499191) (lf 1499191)) (lf 61029808365607) (lf 83570400378904)) (node (node (lf 1204243) (lf 138002265882656) (lf 1204243) (lf 1204243)) (node (lf 15235342531) (lf 8191246166121964421146) (lf 15235342531) (lf 15235342531)) (lf 2007221) (lf 819754092120686644)) (node (node (lf 85232590957989897477251082) (lf 1130522266477199422) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5302214727) (lf 8781623061066245931070) (lf 5302214727) (lf 5302214727)) (lf 3211559) (lf 1008911876090232890)) (node (node (lf 10846928735012479320070) (lf 2550431752) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 136904298930389) (lf 918833285130780683) (lf 116555749605460))) (node (node (node (lf 221195) (lf 1103490770289606676) (lf 221195) (lf 221195)) (node (lf 1581237) (lf 7305604288900155785236) (lf 1581237) (lf 1581237)) (lf 60480320979018) (lf 1035911484293300248)) (node (node (lf 46732801155093) (lf 138002265882660) (lf 46732801155093) (lf 46732801155093)) (node (lf 1026932878448541828) (lf 972881979022753824) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 7449862207) (lf 8486484157588052852788)) (node (node (lf 17594132414476) (lf 1130534361642156102) (lf 17594132414476) (lf 17594132414476)) (lf 15101190349) (lf 3227975) (lf 123152819290170)) (node (node (lf 26941055131661) (lf 999892582073188360) (lf 26941055131661) (lf 26941055131661)) (lf 122610245066907) (lf 105562176553024) (lf 126451354255462)))) (node (node (node (node (lf 548883) (lf 16844718088) (lf 548883) (lf 548883)) (node (lf 7449600047) (lf 7010429357724455305228) (lf 7449600047) (lf 7449600047)) (lf 122610177917086) (lf 125351842578443)) (node (node (lf 7527046286980976582794) (lf 1130512368188047382) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4362592287) (lf 82466593603606) (lf 4362592287) (lf 4362592287)) (lf 7449927727) (lf 1035913683316555804)) (node (node (lf 84022336846697872777953286) (lf 134706147213350) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 48383411126280) (lf 999906875724562470) (lf 48383411126280) (lf 48383411126280)) (lf 3260681) (lf 136351656132662)) (node (node (lf 10671579287) (lf 891789696731021320) (lf 10671579287) (lf 10671579287)) (lf 48384216432660) (lf 83571943997464) (lf 1117012567240949824))) (node (node (node (lf 1089541) (lf 137998104821772) (lf 1089541) (lf 1089541)) (node (lf 3557187603) (lf 891789696731185164) (lf 3557187603) (lf 3557187603)) (lf 15369789603) (lf 7084360455804573614104)) (node (node (lf 1695879) (lf 1130525562596212762) (lf 1695879) (lf 1695879)) (node (lf 17181450430) (lf 7969876227838769135638) (lf 17181450430) (lf 17181450430)) (lf 2023635) (lf 136350985158700)) (node (node (lf 48930482233353) (lf 138001997414448) (lf 48930482233353) (lf 48930482233353)) (node (lf 5167988748) (lf 999906875724562480) (lf 5167988748) (lf 5167988748)) (lf 3277079) (lf 981884781439172662)) (node (node (lf 2617548835) (lf 972859988789870600) (lf 2617548835) (lf 2617548835)) (lf 51682952757270) (lf 819749699241558060) (lf 1117012568046256204))) (node (node (node (lf 188423) (lf 1103464382010146836) (lf 188423) (lf 188423)) (node (lf 34088551858214) (lf 8191246158425383026700) (lf 34088551858214) (lf 34088551858214)) (lf 15504007367) (lf 864774698855563288)) (node (node (lf 3422773267) (lf 138004682096672) (lf 3422773267) (lf 3422773267)) (node (lf 46734412161093) (lf 104457765683232) (lf 46734412161093) (lf 46734412161093)) (lf 136356019617974) (lf 864790088797077556)) (node (node (lf 711654513434574986) (lf 1130512371275055172) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 7449731143) (lf 8781541999571487998020) (lf 7449731143) (lf 7449731143)) (lf 3162411) (lf 123151745351738)) (node (node (lf 32438747504683) (lf 108856349065224) (lf 32438747504683) (lf 32438747504683)) (lf 123159866671256) (lf 98963160465419) (lf 8486529214475047567450))) (node (node (node (lf 1269899) (lf 1130525562193559572) (lf 1269899) (lf 1269899)) (node (lf 2040001) (lf 972858889278324756) (lf 2040001) (lf 2040001)) (lf 15906676941) (lf 1116991674103791644)) (node (node (lf 99516339626131) (lf 134706147213348) (lf 99516339626131) (lf 99516339626131)) (node (lf 4899528771) (lf 909835981346619424) (lf 4899528771) (lf 4899528771)) (lf 17249018081) (lf 8486511179185817124916)) (node (node (lf 86321998758028) (lf 1130525565817438282) (lf 86321998758028) (lf 86321998758028)) (lf 13826097296) (lf 3318163) (lf 126451354222650)) (node (node (lf 24741830492172) (lf 118753161773064) (lf 24741830492172) (lf 24741830492172)) (lf 1126020317460381850) (lf 105560632983563) (lf 134699569741832)))) (node (node (node (node (lf 1138821) (lf 138001863180296) (lf 1138821) (lf 1138821)) (node (lf 130854635823274) (lf 675616913140924428) (lf 130854635823274) (lf 130854635823274)) (lf 6510280736) (lf 126451354222603)) (node (node (lf 647199) (lf 1130525562327777302) (lf 647199) (lf 647199)) (node (lf 864796144030826654) (lf 882787994900414486) (lf 864796144030826654) (lf 864796144030826654)) (lf 16040706222) (lf 1116991675177533484)) (node (node (lf 819742003801809030) (lf 1130511270018580522) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 99739700883462732043010058) (lf 891806189405732906) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3244301) (lf 8486367065097252634678)) (node (node (lf 14966579351) (lf 675621309442588680) (lf 14966579351) (lf 14966579351)) (lf 119311307415701) (lf 1035911486239457304) (lf 1035933474525855808))) (node (node (node (lf 4630585349) (lf 137998104920076) (lf 4630585349) (lf 4630585349)) (node (lf 12148170899) (lf 765688905285812236) (lf 12148170899) (lf 12148170899)) (lf 6778798148) (lf 819738698957897752)) (node (node (lf 7600842271574581133446) (lf 16441983008) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 5033746499) (lf 8191246163922941165590) (lf 5033746499) (lf 5033746499)) (lf 2056371) (lf 981879283881033772)) (node (node (lf 14563877013) (lf 134705073340464) (lf 14563877013) (lf 14563877013)) (node (lf 13758980237) (lf 999917870841004080) (lf 13758980237) (lf 13758980237)) (lf 3178785) (lf 1026920778115612726)) (node (node (lf 15235113123) (lf 2550398984) (lf 15235113123) (lf 15235113123)) (lf 5973385289) (lf 94567060275244) (lf 136353132970060))) (node (node (node (lf 1630343) (lf 134700106825748) (lf 1630343) (lf 1630343)) (node (lf 1499317) (lf 675621310113693716) (lf 1499317) (lf 1499317)) (lf 1108016365720846534) (lf 1117009266021662744)) (node (node (lf 10403111059) (lf 16442064932) (lf 10403111059) (lf 10403111059)) (node (lf 117111747289283) (lf 3221536800) (lf 117111747289283) (lf 117111747289283)) (lf 2040025) (lf 8486367063997741006900)) (node (node (lf 981871590588432522) (lf 1130525565414785092) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1827023) (lf 8781623065464292442182) (lf 1827023) (lf 1827023)) (lf 3178801) (lf 1026937269984591930)) (node (node (lf 90068884478223274941366282) (lf 3221536776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1794139) (lf 105557411708939) (lf 119854284488794))) (node (node (node (lf 42334217805837) (lf 137998775877654) (lf 42334217805837) (lf 42334217805837)) (node (lf 34638576115739) (lf 7969876226739257507860) (lf 34638576115739) (lf 34638576115739)) (lf 1957999) (lf 1116992773615435804)) (node (node (lf 117108257235077) (lf 16844718118) (lf 117108257235077) (lf 117108257235077)) (node (lf 6912794691) (lf 108856349081636) (lf 6912794691) (lf 6912794691)) (lf 3162371) (lf 1035926877456089140)) (node (node (lf 10537304204) (lf 1103512765085892696) (lf 10537304204) (lf 10537304204)) (lf 696403) (lf 3187075) (lf 954868679756546112)) (node (node (lf 129753983303820) (lf 972881979022753800) (lf 129753983303820) (lf 129753983303820)) (lf 794719) (lf 126452897726536) (lf 134700240912392)))) (node (node (node (node (lf 1204359) (lf 138002265882632) (lf 1204359) (lf 1204359)) (node (lf 11215908654132681342992) (lf 8781325796003048243212) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 17248821465) (lf 16644137066)) (node (node (lf 1302673) (lf 137999044362266) (lf 1302673) (lf 1302673)) (node (lf 864796144030826654) (lf 882787994900496406) (lf 864796144030826654) (lf 864796144030826654)) (lf 925744) (lf 94562832302124)) (node (node (lf 13745439023113) (lf 1103503965905731626) (lf 13745439023113) (lf 13745439023113)) (node (lf 120410282221763) (lf 8781505956480817807402) (lf 120410282221763) (lf 120410282221763)) (lf 3211535) (lf 136351656247350)) (node (node (lf 53328528777241) (lf 999880487445102600) (lf 53328528777241) (lf 53328528777241)) (lf 1098997070629994644) (lf 864776894657298443) (lf 136352327663680))) (node (node (node (lf 4630683653) (lf 1103490769752735756) (lf 4630683653) (lf 4630683653)) (node (lf 3557179412) (lf 999876089398820876) (lf 3557179412) (lf 3557179412)) (lf 15369789637) (lf 8486322012608304431128)) (node (node (lf 2214731785) (lf 16844718112) (lf 2214731785) (lf 2214731785)) (node (lf 13624713411) (lf 891797393312579610) (lf 13624713411) (lf 13624713411)) (lf 9224480056518695862450) (lf 1035922479812231212)) (node (node (lf 50031738740763) (lf 1130511271360757822) (lf 50031738740763) (lf 50031738740763)) (node (lf 13758931085) (lf 7969885257028256448574) (lf 13758931085) (lf 13758931085)) (lf 3178789) (lf 136351656525878)) (node (node (lf 55528894275589) (lf 108856349032456) (lf 55528894275589) (lf 55528894275589)) (lf 5973286937) (lf 94565516541963) (lf 1026937270790029396))) (node (node (node (lf 79791760533807327459983364) (lf 137998641790996) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16711688375) (lf 7231799298206673846292) (lf 16711688375) (lf 16711688375)) (lf 16644882660) (lf 1117015863091527704)) (node (node (lf 1220629) (lf 134703328296996) (lf 1220629) (lf 1220629)) (node (lf 117111747289221) (lf 999892582073188384) (lf 117111747289221) (lf 117111747289221)) (lf 2105589) (lf 1008905279020531764)) (node (node (lf 15944730714125) (lf 1103500669249847366) (lf 15944730714125) (lf 15944730714125)) (lf 16040714443) (lf 3309873) (lf 119853881704506)) (node (node (lf 94569476931722) (lf 118753161691144) (lf 94569476931722) (lf 94569476931722)) (lf 51683154083914) (lf 7114014731) (lf 136354475098208))) (node (node (node (lf 95118293082253) (lf 137998775926806) (lf 95118293082253) (lf 95118293082253)) (node (lf 34088820293658) (lf 8781541973183208931348) (lf 34088820293658) (lf 34088820293658)) (lf 62129856929839) (lf 864776895194464284)) (node (node (lf 117110136283269) (lf 138001863180326) (lf 117110136283269) (lf 117110136283269)) (node (lf 1035941177349128326) (lf 999906875724562468) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3227907) (lf 136351522357300)) (node (node (lf 4228128799) (lf 675616911396012040) (lf 4228128799) (lf 4228128799)) (lf 14295916739) (lf 112159246352395) (lf 1117004870659440704)) (node (node (lf 3288719399) (lf 999906875724562440) (lf 3288719399) (lf 3288719399)) (lf 778271) (lf 1008926172358901850) (lf 16844587016))))) (node (node (node (node (node (lf 548869) (lf 134701583253512) (lf 548869) (lf 548869)) (node (lf 7449468971) (lf 999910174259494920) (lf 7449468971) (lf 7449468971)) (lf 123160269373598) (lf 123152416636939)) (node (node (lf 6346382602072256233604) (lf 1103489670912180246) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362592315) (lf 891795194289324054) (lf 4362592315) (lf 4362592315)) (lf 61030076833871) (lf 1117012564825030684)) (node (node (lf 1237015) (lf 138003205521446) (lf 1237015) (lf 1237015)) (node (lf 48933166964745) (lf 972881979022753830) (lf 48933166964745) (lf 48933166964745)) (lf 3178761) (lf 1035927976698921014)) (node (node (lf 4228112407) (lf 765688905285599240) (lf 4228112407) (lf 4228112407)) (lf 48384216547396) (lf 774702701744422923) (lf 8412697187890150195264))) (node (node (node (lf 1597587) (lf 134706147213320) (lf 1597587) (lf 1597587)) (node (lf 3691421747) (lf 76969035431948) (lf 3691421747) (lf 3691421747)) (lf 6778806339) (lf 1116978479695626264)) (node (node (lf 1695883) (lf 1103490770692259866) (lf 1695883) (lf 1695883)) (node (lf 4362584096) (lf 7969849206241004863510) (lf 4362584096) (lf 4362584096)) (lf 2007251) (lf 864785693569187884)) (node (node (lf 18143619751945) (lf 134703328297008) (lf 18143619751945) (lf 18143619751945)) (node (lf 981896882577490058) (lf 972881979022753840) (lf 981896882577490058) (lf 981896882577490058)) (lf 3227925) (lf 8265123229802647207990)) (node (node (lf 87046200935750735069642768) (lf 855766396733407240) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 6376022039) (lf 85769423388683) (lf 16643866696))) (node (node (node (lf 107762072780933) (lf 1130525561656688652) (lf 107762072780933) (lf 107762072780933)) (node (lf 34638307680295) (lf 8191237151226128269324) (lf 34638307680295) (lf 34638307680295)) (lf 61029808136231) (lf 8043645190834743672856)) (node (node (lf 1543675923) (lf 138003205521440) (lf 1543675923) (lf 1543675923)) (node (lf 1613893) (lf 8781650062872800903194) (lf 1613893) (lf 1613893)) (lf 16712130791) (lf 7084369478396991160372)) (node (node (lf 85232590957989897410068490) (lf 1130525565012131902) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 6375989323) (lf 7453376426261984362564) (lf 6375989323) (lf 6375989323)) (lf 3227943) (lf 1035933474257109050)) (node (node (lf 10847144907794593103878) (lf 93461307228168) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 123709622493337) (lf 954862086109429812) (lf 136353669791828))) (node (node (node (lf 352267) (lf 1130512368053829652) (lf 352267) (lf 352267)) (node (lf 1482905) (lf 855765297221861396) (lf 1482905) (lf 1482905)) (lf 60480320978986) (lf 136349643259928)) (node (node (lf 46732801187861) (lf 134704670638116) (lf 46732801187861) (lf 46732801187861)) (node (lf 1026937276495052932) (lf 891820483057057824) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 901214) (lf 981883682330198068)) (node (node (lf 15944663597068) (lf 1103500669518282826) (lf 15944663597068) (lf 15944663597068)) (lf 15101173905) (lf 3293511) (lf 136354475016250)) (node (node (lf 24741897609229) (lf 107756703318024) (lf 24741897609229) (lf 24741897609229)) (lf 120410684874907) (lf 1008911876090232843) (lf 136354877751398)))) (node (node (node (node (lf 548899) (lf 134702925594632) (lf 548899) (lf 548899)) (node (lf 12819226795) (lf 7305577262904345001996) (lf 12819226795) (lf 12819226795)) (lf 1843297) (lf 136354743484423)) (node (node (lf 253969) (lf 1130514567211335702) (lf 253969) (lf 253969)) (node (lf 34638576148527) (lf 882787994900398102) (lf 34638576148527) (lf 34638576148527)) (lf 110620845065368920025317422) (lf 136349911695388)) (node (node (lf 6715326495144419672198) (lf 138004682096678) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1663051) (lf 972886377069330470) (lf 1663051) (lf 1663051)) (lf 3293449) (lf 864791188845625398)) (node (node (lf 12819095707) (lf 909804095508938760) (lf 12819095707) (lf 12819095707)) (lf 119311307530437) (lf 954846692946640920) (lf 1117015865775882304))) (node (node (node (lf 872488965) (lf 137998104838156) (lf 872488965) (lf 872488965)) (node (lf 3959873587) (lf 972854491231813644) (lf 3959873587) (lf 3959873587)) (lf 15504007363) (lf 8486313005409049673752)) (node (node (lf 1433759) (lf 1130534358689366042) (lf 1433759) (lf 1433759)) (node (lf 1597507) (lf 8191237156723686408214) (lf 1597507) (lf 1597507)) (lf 2023603) (lf 1117004869317263404)) (node (node (lf 10268893333) (lf 138002265882672) (lf 10268893333) (lf 10268893333)) (node (lf 5167939596) (lf 909835981346619440) (lf 5167939596) (lf 5167939596)) (lf 3293463) (lf 981884781841825846)) (node (node (lf 2885984291) (lf 999881586956746760) (lf 2885984291) (lf 2885984291)) (lf 48384015122454) (lf 819749693805658123) (lf 1117015866581188684))) (node (node (node (lf 319495) (lf 1130485979774369812) (lf 319495) (lf 319495)) (node (lf 34088551858198) (lf 8781541968785162420236) (lf 34088551858198) (lf 34088551858198)) (lf 16577847527) (lf 1116998270905221144)) (node (node (lf 5570256915) (lf 16441983012) (lf 5570256915) (lf 5570256915)) (node (lf 55530505183301) (lf 107756703219744) (lf 55530505183301) (lf 55530505183301)) (lf 2040055) (lf 981883680853540916)) (node (node (lf 8043492070650799079562) (lf 1103500669115629636) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7449862223) (lf 7969903274725300846660) (lf 7449862223) (lf 7449862223)) (lf 3195179) (lf 7516782650)) (node (node (lf 58827831877675) (lf 111055640756232) (lf 58827831877675) (lf 58827831877675)) (lf 136354006204568) (lf 98963563118603) (lf 1117018066544001114))) (node (node (node (lf 1400971) (lf 1130534358286712852) (lf 1400971) (lf 1400971)) (node (lf 2039961) (lf 891794094777745428) (lf 2039961) (lf 2039961)) (lf 15906676909) (lf 819740897981153308)) (node (node (lf 117108525670547) (lf 138004682096676) (lf 117108525670547) (lf 117108525670547)) (node (lf 5302198343) (lf 972886377069330464) (lf 5302198343) (lf 5302198343)) (lf 17249018049) (lf 1008905280094470196)) (node (node (lf 10537353364) (lf 1103512764146368586) (lf 10537353364) (lf 10537353364)) (lf 15034073232) (lf 3244399) (lf 7517061178)) (node (node (lf 130303739125901) (lf 122052099309576) (lf 130303739125901) (lf 130303739125901)) (lf 1826911) (lf 136352327852096) (lf 137998104625160)))) (node (node (node (node (lf 1204357) (lf 134703462531080) (lf 1204357) (lf 1204357)) (node (lf 62126769446957) (lf 7231799293808627335180) (lf 62126769446957) (lf 62126769446957)) (lf 15101321433) (lf 7517061127)) (node (node (lf 647215) (lf 1130534358420930582) (lf 647215) (lf 647215)) (node (lf 105565935550638) (lf 891795194289373206) (lf 105565935550638) (lf 105565935550638)) (lf 131407076245678) (lf 819749697698054188)) (node (node (lf 819742003734659206) (lf 1130512369530224682) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 99740291179273090748661770) (lf 999892582073237546) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3260685) (lf 864791191127326774)) (node (node (lf 14966841503) (lf 81366008102920) (lf 14966841503) (lf 14966841503)) (lf 1098997070630109380) (lf 136349643497496) (lf 1035933474928508992))) (node (node (node (lf 1409392645) (lf 1130507969470382092) (lf 1409392645) (lf 1409392645)) (node (lf 12282388643) (lf 855760899175399436) (lf 12282388643) (lf 12282388643)) (lf 6778798116) (lf 7084369463003828371480)) (node (node (lf 1140957193) (lf 16844636192) (lf 1140957193) (lf 1140957193)) (node (lf 5570650179) (lf 8191327228716233981974) (lf 5570650179) (lf 5570650179)) (lf 1859795) (lf 1117012565898772524)) (node (node (lf 118757524684948) (lf 138003608223792) (lf 118757524684948) (lf 118757524684948)) (node (lf 112713566560397) (lf 1071975465952673840) (lf 112713566560397) (lf 112713566560397)) (lf 3211553) (lf 1117018064128081974)) (node (node (lf 124256760709283) (lf 3221487624) (lf 124256760709283) (lf 124256760709283)) (lf 5973385241) (lf 1026915279751708683) (lf 1117012568583127124))) (node (node (node (lf 40133852209157) (lf 137998641709076) (lf 40133852209157) (lf 40133852209157)) (node (lf 12282405017) (lf 675621310382129172) (lf 12282405017) (lf 12282405017)) (lf 1892581) (lf 981868288764755992)) (node (node (lf 14161207443) (lf 16844718116) (lf 14161207443) (lf 14161207443)) (node (lf 125907840311491) (lf 107756703236128) (lf 125907840311491) (lf 125907840311491)) (lf 2056411) (lf 864790091615698996)) (node (node (lf 1286173) (lf 1103512763743715396) (lf 1286173) (lf 1286173)) (node (lf 1958095) (lf 8191327257303536304202) (lf 1958095) (lf 1958095)) (lf 3211569) (lf 136353669611578)) (node (node (lf 90068884532267569981440010) (lf 107756703236104) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 52232909905995) (lf 119855827861562) (lf 136354072445018))) (node (node (node (lf 80999653353768227677749252) (lf 134700241027094) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638576050203) (lf 8191237155624174780436) (lf 34638576050203) (lf 34638576050203)) (lf 62129856929895) (lf 864776894657544220)) (node (node (lf 99516339626117) (lf 134702925594662) (lf 99516339626117) (lf 99516339626117)) (node (lf 6912860231) (lf 891806189405683748) (lf 6912860231) (lf 6912860231)) (lf 3187075) (lf 1035926877858742324)) (node (node (lf 1302559) (lf 1130534362850115672) (lf 1302559) (lf 1302559)) (lf 6107603027) (lf 3219847) (lf 105560633049152)) (node (node (lf 15839109260) (lf 891820483057057800) (lf 15839109260) (lf 15839109260)) (lf 778331) (lf 16644104264) (lf 137998775795720)))) (node (node (node (node (lf 1335431) (lf 134704670638088) (lf 1335431) (lf 1335431)) (node (lf 11216124826914795126800) (lf 6272586616372495335436) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 140752589668568) (lf 16643915787)) (node (node (lf 1433745) (lf 1130496975293464602) (lf 1433745) (lf 1433745)) (node (lf 105015575691422) (lf 891795194289455126) (lf 105015575691422) (lf 105015575691422)) (lf 811059) (lf 981879282807029804)) (node (node (lf 48929945346069) (lf 1130525563669954602) (lf 48929945346069) (lf 48929945346069)) (node (lf 120410416439491) (lf 7305793452179133595690) (lf 120410416439491) (lf 120410416439491)) (lf 3244303) (lf 918834387058524214)) (node (node (lf 35736342732817) (lf 82465519747080) (lf 35736342732817) (lf 35736342732817)) (lf 6376071239) (lf 85770967253020) (lf 136353669611592))) (node (node (node (lf 4630814725) (lf 1130512367516958732) (lf 4630814725) (lf 4630814725)) (node (lf 3557064724) (lf 7305766414088694906892) (lf 3557064724) (lf 3557064724)) (lf 15906676933) (lf 819738702581776408)) (node (node (lf 3288473609) (lf 138001460477984) (lf 3288473609) (lf 3288473609)) (node (lf 14161584323) (lf 999883785980133402) (lf 14161584323) (lf 14161584323)) (lf 2040053) (lf 94565517049900)) (node (node (lf 50031738707987) (lf 1130512370872401982) (lf 50031738707987) (lf 50031738707987)) (node (lf 15906480269) (lf 8191246185913173721150) (lf 15906480269) (lf 15906480269)) (lf 3195173) (lf 136351656575030)) (node (node (lf 10773132750418740527108) (lf 111055640723464) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 53332287332425) (lf 136350985707564) (lf 1117018066141347924))) (node (node (node (lf 9740205138888510980100) (lf 1103486372243030036) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1499289) (lf 7305586274501646270484) (lf 1499289) (lf 1499289)) (lf 61030076801099) (lf 8486529178191163850776)) (node (node (lf 29139004465171) (lf 138001863180324) (lf 29139004465171) (lf 29139004465171)) (node (lf 125908377182341) (lf 108856349163552) (lf 125908377182341) (lf 125908377182341)) (lf 2105581) (lf 136351522029620)) (node (node (lf 18143888187405) (lf 1130522267014070342) (lf 18143888187405) (lf 18143888187405)) (lf 14966972615) (lf 3244351) (lf 136354072313914)) (node (node (lf 95668988559498) (lf 122052099227656) (lf 95668988559498) (lf 95668988559498)) (lf 51683154083866) (lf 7516667915) (lf 136354475147360))) (node (node (node (lf 112711552868493) (lf 1130496975025029142) (lf 112711552868493) (lf 112711552868493)) (node (lf 34088820228122) (lf 8191327227616722354196) (lf 34088820228122) (lf 34088820228122)) (lf 7584211047) (lf 1116998271173656604)) (node (node (lf 6641530511650192507012) (lf 134703462531110) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 126457663250566) (lf 972886377069330468) (lf 126457663250566) (lf 126457663250566)) (lf 3252619) (lf 864791188308705334)) (node (node (lf 6375612447) (lf 693631310173929480) (lf 6375612447) (lf 6375612447)) (lf 14295916691) (lf 116557292929035) (lf 8412670166292385923136)) (node (node (lf 4228259887) (lf 909835981346619400) (lf 4228259887) (lf 4228259887)) (lf 123710025195727) (lf 1008926169741606923) (lf 16441966600))))))
set_option maxRecDepth 524288 in
private def p19131 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x247c0c2807501322e3c28f82a109fe0a5c2a38245039101d60c9868d123e0f640c28069009e01d404c808d817e202203ac1e100d2013c28e851f09f613fc298856b0a8e07240e382450016003c5c1829f02860c540528157065601d404688308433064c188868d17c62e9435f82010432120c23086bb113a180448546bb80ce013c0d88ba10d6b07542a285770a9d18065d286bf0622064c10c848308c2072c26d84d707b207cc35a448380ce064c34684d716ea2f8c455890312da06140d8834f0d790866033868d09ae2dd45f1820103c6120c10c86011156240c4b68185009e2e841a78b988c2f2f442a3460189ae11844758617009e1aec3004617869223ac03387e50a3e02640c2817f1131120e3468be30402120c1a48461091e15bc27f85470c2e242c0278ba08c2f135c30b87d517421aee1ec889c8907019c26b8b750402240c0278ba10a8e13fc28f84828d1b0d7c5f0448389ae2dd45f188ab04020d4c5f0896d069e061435d80988623064c5f18ba50d7e12c4255845506221a343b681e300ce2fb410084d70ed608640e787d109062fe404c813d11352fe65f6851f0fcb13fc2a38ba111a11db63b687e48d1b136c18881cb03e612ac25884550d1a2e9235ecbc30d770304462468d8d7611e435e431197da12ac258845503262f8c5d286bf0402135c5f988f1122e20241a680bf17f220c40178563060a24545b089191062227c5e684d702e222e40ad8bfd0d1a0c443424bfd82f2056c04c807917f7146c2ba851097f32fec5f98809122e01ac5fc8305122a030c19e804301152fee5f984db03e51dae23c876a8ac700bc282805f038e141c00784f70ac60be25c8c35117212f3e06080bf0ff9159e1a4834d12b514162a1854b09ee14142838567179d2fe65f9806b17da2e9435f820111e2245c404834d017e030c5fc80b31722246415a82f90ac6159c27b85050a0e152c02f8005038d2fe60c98be3113e2f34029829f016a09141aa81c9123e151c0c28bf789fe2fd628f809897e7064c1078bf184a20a7a5f7c0990a36147c27b84ff0a0e15945e7cbcf00bd2fb6027805112012fa60e38bdf8356077a5d0c1b1038d2e4603584d717411afe35f880d017a22f23b6c1cf0ed91afe5d28be711ea082c35f81770326063c450806517bd1afe35f806b11ea2e945f68bf112222ef405580b317de2e445f44bef83622f9c105804f09ae2f8c4508bf3038e110c223892d16ea2fbc497809908c2147427d856b17c224dc1ec8319055e0bf25f9cbe311422f9c105804f0a8e13fc28f8099030a2f8449b4bf1841e2ef25f6c06500ce22844888b7f041e2fae01281de97d32f9c1058bde972301ac5c846bf974a2f9c47a820b009e2eec41a8b9700c6244435f8be917da2fac04c829f014a2e4645e817902f622845c8888297df135c5f188a1030a103449b4bed8362018c105804f09ae147428f84fb09fe153c2a381c7088e24b45ba892f08c207540f388d697d32fa441a46bf91ea2eec5cb8911036220d45d28be70416013c12281c50a8e13fc28f86bf17d7018c0bb8bea8d7f23d45dd8b97122206c4105804f048a07142a384ff0a3e20d40318be70d7e2fae04c8be9817222f25f3c4d706920d345f2c92f16ea24b235fc6bf17c622840bc88bc97c701b45c84be189ae103235fc88302f622f235ec6bd090a1afa5efc8bd11ae20345e3888297bb2dd44b14bdb91522dd44554bd980b6000c0864221844202625ebc07717ab087428985578aee155a5b7cb6f01311e662b9852a8f2f1e64242879697a714ac5e8c5730a3d2dbe2908b6f0219088629182210abb14142ae4bcf800e0be25e6c06500ce227a5e5c89f030221fa5e4c5750a512f1e0268033017a04845e2c05b171702645c585068a6715c429948df91be200418288e296e709141508b72978707f40278099171e147c15084ff052e151c12281c497832e4c1508245052d2e9e5d3854296e708745b981c4977f15d42a14bbd853e096414d4bbb89b607da5dcc35b08192ede2bb851c976b14d40d34bb381322e2c29a4bb189ae2ebe036815097132e240ad806b10952eb60c78b7e972b03045ca804f034a14d429c84f709fe146c2a1850b0132071c030805b08860bc401a8965080e25625d5c52d0ae215225d4c10d00b614a45d3c5750a0d14962bb8524974b0a0c2744ba386560c525cbc06f172d2e8619a8324973f14bc0d881c5173b14142a54b9b884a11925ccc54b013214142914b9189ae2e425cbc20f03b52e560bb84d702f205ec457889700da2e425c9c1b103892e4606a8154971f08745c6c0990aaa2e2e2ba851a9713055c0ac815b10de212c5c3c041010d2e1626b834b068e25945ba89709707027404f829e97030e540814b7f89ae2df6036815485330d7c2064297853202bc14b4b7b81620a6a5bcc37507110eb6085824e86e3042c1d6436986d202841b8424d851209325bbc375070d2dd6038835905820ca25b9c5430aea15525b8c05505f52dbe2b8852c96db029c056802a96d701541ac82fa96d30d541b74b678836138a5b2c81d07b220925b1c4f109c52d8603882bd16c1101e1a9805505760bf2201c4070162100a5b0c33106a20c825afc35305f52d7618883dc96b708440ed4b5988e2138a23ec37d06fe00aa23dc47b08fa026224ec21709391de63c783b90ef1) (ReplayFast.packedGroup 6 0x1dbc10b8c01855a1d225ffc1d70aa215cc2a38bf997422f46221849091a72fb45e888d311c6190c44c887102421fe23cac3f509d51b2e03686ca8daf063c14f46cb83ba076c01280af16fd07360e68795050208bc11482870d961b5c12a87168f2b1e5444d81e311411e561488283050e2f8c26c8231055a1c5a118c4b50956094a0e6c27d04fe08c41178229039a1e544088bd10ff11e563ca88a3117e2f8c44280bd02422fe25f1c18d17c52fe65f9804b00b6141c2ba8543172623e25f8c06d09ae2fc25f9c06d09ae00bc018883710c22fc6069816b02a51e56025806717da2f44365829b016205dc0c9819710e222b444c80bd02420434294852d0aea15c4283852101320d2c1a3879511551b2e12c82650d952fb6109807497a3063c03a821317792f2e117829104f92f0e090811d10a52f061ab8494977708a413e4b8d913e11844554b6596ca1fe25c3c451092d23960fd81fd11e106061a583470301238e0c98bf091bf034c5d648b3813a028c5c3483b902a01d2416c29f04b60a6a40ac213177a02c424a480180a6064c128810e8f2f08a411d479589ae2dd4188888d005e048402d46bf89ae24645ba89168ccb01bc10781db03be07840d58bc28adf135c1928311065600bc03c4563809e2e4c0e48447122d155e2b9854689ff21fc42c880909f7047408644f78a72123e2b9850a8907013c241421988c2240a0c0c90316ea24020a1c4d7075210344854075843206044818ba50d7e01d424788f100ce135c5ba8901069a21f41008143116d123e03884d7041e077c014832901622ef210cc04f0432060403a8ba50d7e080426b848f16ea223c472881d035a02fc01984fb09fe087c23b84f689ff013c2ac84ff0a1615ba27dc1e103c62e5c48c448f83022e9435f8201091e23944718557069a111c40088e3009e135c5c88b61105a237c2b1448f974a1afc03a8181091e013c10081ad09f6207404680bf006613de0e3854309ee141c2b7c05b0242231227dcba50d7e01d40c0848f0432121435f8557035a013c5d28201038e150c27b850709f62064019805b0242230a2abc0bf01762e443f744fb974a0d342a184f70a2201c435f84d70aae2e441a88b610fde0c9440a806303d200ec27d45578a8613dc28880330a0a0c1403884d717220d445b0883b064a018c0f484fb865601ea247c04f0402135c44788790fee22340d680bf069a111c0e38505060a2d8444442198d7e060427d807504322e94332848f1232240c037820f03b6077c14d81e1035623140bb8197031e03044b688ab069e01945e1448f809a0a5c1228ba50402135c25884ab00e22dd422a85570166083c19488f1122e009c1a68447175a1e5430981c91796151c27f851f0ade026410d848e8aaf135c5ba80710aae0a6a332c4d7111e21fc038820f03be0a6c01480b1065113ee0c0807509ae086427d888f10fe01c43cb44fb8432060435f8ba509ae12c425584fb00e22dd422a866511e21e5e10781df00520ca412c80b1053d199626b8b7511a609643cb820f122e111c39c810b0cc91e5e26b8b7500e20a7c2abc0b1032e0ca401481df122e0ea448f44fb9232240c037820f03b6077c0f08025035623145d68259018205ec455829f00ca065c5e1834f12d90c4626b807116ea0c9419a883e8433019c0c08075174a1afc10084d70432240c43e88b716ea050c1a6890084331afc5e78067030201d45d2820109ae13ec0f1887911ca22cc5ba817b11c60d3410c41818d7e2f3c5d2818108c2155c188834900d21afc100821902f613ec0f188b28a9b1e5423f879689f706c402781d50a9a153c27b84fb0aaa15145e0821c91a709ac12f82968433013c10080990a36147c27b84ff0aaa151c5d08219172506062ab8ba5069201a435f820103022e5c45c880902f62f1c469418189b607cc5dd806b03c2155c1888ba5069201a435f820f03be00940d58bad03022f3c5e1418182f6060444c455786222e941a4806900ea1afc2ab887f00de083c0ed81df03c200940d58875175a030443881791785155e034820108c206c43fb8879017e078c35d81d508fe153c2ab821e890700c402d4311916e2e9435f807510fa0d240348201028705ec4028bc711a101d65f98074811b240c223895a80eb01d40c98be3174a2f3404681430906240c2428310970715dc28947e5971a087a188c6bf0fca2e9423f83108fcb02ec5c8882e86232e9435f82010eda087c2aa84f706211db60f188d089072e940c98be300ea050c0468bcd0d7e135c3b68b750906078c472476d974a111c0d8804f0d7e08044ad87e5170607542a6854f09ee13ec2aa85451726091414b82a1043a02ec3b64b83890a2e923f2cba5088e1afc0f2876d972220fa35ec2451725180626b889d1156111c5ba88a8828702340c98be300ea2e9426b84610286227422388a90d1a22b423f83f70fa90c462a681d5035e23420a1c28309d601d45d2808d08c2135c1ec847f0fa902360c98be3179a01d45d286bf0402135c478889f009e111c48b8b750d1a023448c891f069206141ec80990a36147428f84f709f613fc2aa856b0a8e050c0e28219848a0a5c150847f0445050e26b8447122e2dd448c8349001e121418c407583262f8c5d286bf0402135c1888b750d1a08645f988f1123e227c48c834f00d2023402781930d1a)) (q (ReplayFast.packedGroup 6 0x156447585390a7615cc2b8850b0a8e14842ad805b0242235c0178005000200b405e8177016202bc02581fd128a088c04c81c702ae120424a8b94928b05dc058809d015e028c0fe821d044602640e381e10902021c24a884a91d705dc05e8121035215640cb83f511d5156609080bd06c205dc05780a30a2e142c2b985390ab206a40d28945114207f410e81e103c6076c44f494582ae065c0ac815b07ea24dc423886d03fa08740f088b28a2f012c60c428f82ee0a3c28b8c0d124a05dc1478517024202f41048ba88a2f0a3c0838361033214a409080bd113a23e406585171122251441742fb84ee0a4a147c10706c206642948121017a0bec44e88f90a2e20bc147894582ae056442b88b303c2012c47a88d103fe00cc10e805b091e1562147c361113a14a409080bd02ee02bc05181a5128a14ec14782770ae223c42ad81db03c2087447a451786c222740328529024202f40bb80af0146056c0d289450a7609dc2b888f10a2e076c0f0802f00ed25160658065183a050217dc4d905f60ab460d42fb84960bea294c2a10a52091414b8bf30496306c17dc6b505f60d8445180cb00ca041c0cc8121017a02c4051804b09ae307c02e85070aea13d400882af0652100c4a0840f1289307e04e80a3005a00bc01a8837183e24f24a2c3611146019405e817700960174283850b0aea15cc27a85390022069c1598c2112791ad605780a3035606c435a42fb820e0d840cc84d705f624f418489451847105c20142fb86c2041c17d819898430274051815902b6218441b8041183f0cf404442fb816202a426b8403082e25141d182fb127d306e1b08245052e092c0838199024202f40bb80b10152135c0ab8c1b034e14e42b9850b183e100c20b894507460c2449f893d05f70aec17d4c1b86c2091414b81070332135c60d4c1f824202f40258060983b135c29885770a6e069c60dc40f08052fce1508529048a0a5c14488f88a53048405e836102ee012c5f9889d11b614a42ba850711a23066019805a981b048405e81fd17512fce025812102ee2fcc46d85290aea141c09080bd02ee012c5d4805b03fa00cc46b4bf3824202f41b0817717522f360fe88a09057019c03483a90d7d081610281fb12490d861b0819112160d840c78177016202bc051804b09ae2f3447c88b7030220ac47886cb03be07840148329120601a447a82a303fe2e3a415c36117be060441588b70242063c47c8bcd02ee012c033820517892f7e0178031105e2fc442b418189ae0602429c30505f120ae5f1836110f916ee05780a3172607145ef887e86c316ec1b08519817a2f3c45e4361981a06445f181770162028c02584d717e608245d483610242214c4658bf101a620ac0a9806302ae2f642a5856d0a312f6605780a3172607145ef88b89753012c297856d0a9607140058005175114be025850f0a5e2f6260bc34f1709185e30b81c8982712544664bf3981a063c0c881770146012c26b8bf3117e251c05e812100b6141c28585750ae614a429c810d018a0fd46094c1589ae0a1c3814c1382a6055c0d34c0d981a16ee5f1818f110a02bc2dd4c11892a225a607c4d7068e0d2c4478b75111930360c7804b04962fcc45f80bd0242016c28385750a3630340fe8924981b063c45f80bd0322251c0bb804b09ae0ea449f8b75128201a41a380989817249412588828e931c5c3a44bb7802202645db84f88aa715b42a94c0981a2301e029819502212006068880097f72fec04c4c058a3a02625e6c0bd116d1a9e488827712490d8608e86a684630d841184bc3891e145246dc0cb0219234e03381d2918f0a1c15245198a46146404c8347069615bc4624891809602f40bd81a5021a1e6429c476f96fe034c5f18bc3109e1a9e09388748b772f8c0588191092a2254272889686c30d8443a812d0fed0d8609281230ff908c644888c70242208210ac523013107564518be311090736114823c82a3135c0e6883b0b761a9c5f18231124a221402688bf02f6054405780b10322251c0ea891303be00a447c832911b607f44a08069068e1dba0eac1d5092a25220eac34f03a905465f18231110a22fc0bd804d124a16ec26b815502a2009401380d302ea234c489821506c225240ea834306920ca44a041d583f6019c06080990a3a15dc2a781d5036223e21b0c885092a0d8c1b08947075224fa10ac925122607ec059821511f22f4435d48d397c622140bd84d70d96077c04280b303f2084446d83251292250403483490edf2f1c40846b583be244a118cbe309b21dbc11886b48edf12d425582530e2d1a9e41d88a30d4e234c38bc2a10e2e1dba469c4d91076228c35386b5855a300a353c8d3015e228441d88a303fe0734122889d009e096435a8211115e22640be82a3018217ac5c784e5069a22b434688a8850308a414046a18d420a1c35346b5809e227c5e681b10d6a2e4a601c7170e91234e41d84d9055a234a2ddc4db00de01ac0fa85ba980322bc27288ac91a7226441d889d009e228445181ff039a05f415180c10e9217ac10e8b8f052215641a185730a8e072424a848b115d1c5e14882870e2d1dbe1448708839b073425a84ab11a61dbc5f18c01124a300c6028748980713641564c0189b230045f184b50956300c602c28904a61c22601c1e10d96244c0f188da8edf22840e688d309b2) (q (ReplayFast.packedGroup 6 0x1114118455f83ca157c1fc4551974a2522294c04b12ca14a44ac43f9805e01ea123c4e512e104f6032804b09ae04f412383f900e22dd41ae88eb0652258c48f82bd12aa00d41828b91108e02dc28981f9126e242c0f281b103a6017c247855087f3091c09e8065009625b41ab8bc103f2084c10889371216251c48f80bf0362060c1fc831317fd0fe61ab82f980960abe5e882b8848f2f0410881f9016602941ec818500ca135c2b38b75064a2e441988329055e091c2b2804b0922110c17c83f912010be6025834b17ee0be22b2c0bf016e20d217cc04b0aca151c17c8305174223f2123c3d9030a019402588530d7e245405b802f0696091a2b3c21103f202cc0258919125e240c05f83f98362124422183f90571091e182856683a301bc0ef801f09b601bc0ed88ef016904fe08c8110827b04ec09f81d1027a091c10985bb128d091e44a80010b76251c14f829b048a0a8423d88ca827b04ec09e8065009615bc33c81f9042608441238913005a249405b802f03ca2fec03b46798a2615bc1ec81d1027e04ec00086791282084c14f829b048a0a8423d88c483a307442dd88e3128d16ee13b8891123d07462b781d10b76084c1ec895b0a270d7424a41d18ade0f6409f813b027a019402584d7069625141ab8815048e250405b802f00e20c94194832b055e01e428a85130ae615dc27e851d0022074404c495b9282238e10988e2928b0d5c448891311af084c24a456f87b209dc46b856f042223ac4ad8353092923be06181f691d701bc10881df0052135c1ae832891b7110c15c48d784ee0d2c1ec80650096135c1ab8891123222e44298071064a02f4017832b17fa23060fc849491230d5c1088494911325ec1d488968ab7156c48f48859722211a123c947106e0f641234853923e20c41ec883f97222462417c8971292032c13b81468d6b230c1b0815b062119e644a83d9111d16ee26b893f128e2dd41ec89408adf1afc1ec891e8acf026428d85750a0e017a2afc32b064915660a88b8d115d0c66230831884eb09d42514529806a0c1402f450b82b619e2243c04b17dd092612484a288f7048444843618ace25941a28970856f146c04c424797222502000c0b1015e1254000419383620ae20a0c4d7068e0d2c5ed402d89ae0d1c1a5894116ea24fa000c001032600b4083c1070416083447c4107921e08244a4402d8a3200040c9810706c205dc05780a3009600b448788af119a25244bd8b8500ca026428d85750a0e14f40a0892103be076c0d581e111de00cc28b82b9038204b4221843312ee135422e414186c222bc032817700962e1404c851d0aee153c29880b1013a028c26b82770362074c0f08b890282051400183d912e20c941958bfd1722212a016c5190002064c083836109ae00b44858947115a091c48f8277056e0d241a682fd97ba25b215bc247123e06c41b088ad00ca05dc05880a30096135c04c851d0a3e15dc2b9854f0aca075c230896d16ea0ca44b182af057a111c4298954848f0d84456806502ee02c405780a90146012c26b81df005206ac194896d06920ae4221844705fa258a016c5190002064c12382b7005a11ec0c984e50d6911ee1a78177009601940c982b9088e139422180b1015e02a4051893f1226077c0148300856f00040c9836109ca228a123c4d90002064c156834f06c205dc0338247113a228c44c88a103620a8c2ac427989ca244a123c34f0a3205dc02580650132147c2b985470aca14742bb856b0a3615d42888001032602c405184d7048e2dd4192832906560abc15e8b9104f211ec15b883f02b615ba23dc06511fa20bc01a815b00f10ade0258293888e2e8213cc04b116e230c460844710a5091e032834f09ae13944a083d908c21d7418c8279056d08c612384a2833311843ae4001820e00041b08177015e028c025887110fa22540328199181e0a4c43f81df0052152444b820b08f608c415c447b816202a422184470602223215ccb99038d0a4e00080b1015e3044000887d0406041c44a8c0f06c221c403281770096135c149888f07b211843ae827910ea02f404c851d0aee15ac18c82b7856e0ae4251429386c221c403281770162028c02584d716ea0ca444682af057a111c444830505f215942b9851f013208c605e8874820f00040ca8197110a21d408382a31105041e000819510fa06640cb8885041212d425582530096041c0e3888303320d844388065110a05dc26c82ad1806152444b84870ab1066605780a3035606c40ef887e820f012c0008195032e22141b0887110fa21d405e810700ca082425a84ab04a605dc05880af09b2152c2a1856d0aea148c2aa8c0b055a088c601847b1821041e032820902ee02c405780a309ae16ec2a585470ada15cc291855f01320a4c13b887f03be00a4194888f06923042000c0010a1614a41188283020e0d840cc455b89ca2482118c2310ab51c460f081da8ab70d8444c45298a52000445f45598416012c05f80990a36147c2ba85730aaa151c11181c708ee110c2a64549816202bc24a4529800202c40578c1308ea01d2118c24b0412041c0bb804b0a5208c446d852d0ae215245ec452989ae308a285c001116d12061448c14851f135c38882910e8500b627288f880030a3c0cb8529000202c40578075092e242c22883a91201000609080bd0096) (ReplayFast.packedGroup 6 0xc440018219121d000e0bc8065027a09dc0a38003018a135c2eb800100962e4c5d0805b048a088c08c810f105d032e064817900ca012c0068107027a000426b80cb127e245c47c891300aa2dd40e88941013e0bfc04c851d0aee15ac22182070571032e064800d0196243c33c895a819703240bc80650096003408380990a3615d42aa805d027a05140658131015602cc22181990447135c242847f04461d720ccc2ff12c90516064800d027a24842b78198826301bc04c851b0aea155430b82b9048a06ac24081dd03c20872065c06f01960172064c17900ca012c00681070132147c2b985470a3a15dc2a785310a3615d4283805d05d604c4064827711f20a4c2a840c9895612c422a813d00ca135c3ae85db028e05143ad800b0192055c24281d310de14a40f081e5008a212c0618086826312ac00684b105d61154083817900ba04f4032804b09ae04c447c89130aa201bc22387d1057206ac23c820583ba07843f24131801a05e4032804b020e0264098890f11e20814429895a840b02cc1a885bb056a240a098c13d001a12ac25882eb08aa05e4032804b020e026428f85730a8e0004102823103a2027c25584b105d6115409e84d70262111c4a887d2826304f417580650096026428e85770ad6146c2ba850709ae14a45b08971056a04c2118c2eb09ae24842b1844705221d6a102c00d02f201940258107013214742bb856b00ba029c0598355040a032e0ef80cb03b508164908279088900360bc806506ae0034102823112aa23e2118c0650096026428e85770a9e14c41ab805d027a09dc0a3800b03a6078c17c88d0801b05e40068357046224fc1b18912846305e4006835700ba019402581ff0132147c2b9854704621afc47880650096026428e85770ad60d5c09e84950922027c442820786da003c5d14179830605e445f400d801a081402e813d00ca012c04c851d0aee14c42a7820711f209dc0a3800b0eda074a103c51f0ae6151c1ab804b17f1003609e80650096135c1ab88911182244c0c18099129214741828577122a14c42b58b61001a1254103809f02630c54066c32b06d9032e0d581e112b1017602e8075102a017602e856f129901761ab8925030604f4032804b09ae121c04c851d0aee14c402e892d12be0d8c48886a7019901764928183027a019444889110d4e01740a38145060e0c1406280c90196055c499892910ba220c0988045072a04024afc4d717c9088e143822292b71394485495980ca012c04c851f0ae6151c09e8b8f038a0914240495583620be2118c21106c6125c221823092a311e43e8494d924a24ec272893680bb01940258205013214742bb85310a3615d428381cb027a000426b86a70bae051c06280030196017409f8882929301944788bd111dd1f5649b83a911051f4e26b87d5090a1f4a384c1070e122e92472c8e5040623d24a2c42908cd033e34680ce920f0d541ab8907122e06662728198922f0d4c49f490786ae0d4c4b2419989ae258c48f897b16ea09dc0cc896c888b04f4032897b123e11144b682b506311ad623c8ba48c2f185c04c40cf89ae0d0c0008409027a04e41b08b9116c2105c0b8894d0d6a257c1848680819b1d740a38463019e033425148fd8aee15aa192c071064923be02580990a3615d4283805f000a0ae2006c183027a019400682b5028e09dc10348e38aa2236e10980011779230e26b88bd80e20ca241ac3ef09d51c26100820b11e91a7634688c28a171184384419380e2135c1ad8329057a0004204827703960a0c26c84db1722105c0fa82ad032613dc3a7869d042e1d0227bc307060a25420c9c13902e224a441a88bd060a142a030c4d700020d0c204840f0306012c1a28193082e23144b4812d125e0a8c03084f70351221602588da83270c1c20b8968811b02340c9467d80e2135c1ad8329057a0c3c141813909b21afc48a8305172220c40b888b9055a056c48882a30cf9214e0008be0827b15bc09e46798002135c14c89008b7701bc28e857709f2146c2ba853d0a0e019402581db03be078400c802503562344019801100b606fc02f80c9023208e4183830510ae241c5c088fc8adf000426b856786aa10322b2c24b1751157e2918891122d148e1a28206890f07fc10488f486c708445c342318096240448b806f04222fa2106c4d70002075a103c8911231075e1b1840c827b135c09e83f703ae2dd44b18231090e08344bd890b040e0d34032804b0362111c15c4445890e01940c18444890f02dc442444592f6081c26b8b7512c60d34038804b0132146c2ba8511126e2e441a8855f108d08c609e83f712f6135c0eb8b7512c60d34032891f1216082c22384450462251c0c18486888b0fdc22244878a46135c5ba848712c5148e26b8b7512c60c145b0895483af0fdc0eb8445817e24da0ebc3f712da075c4a3813d00e908c60328001009601bc107890b03be0a7c10581ab048a07142a5856d0a460264106c1791195075e09e83f712f60d2403281830096083404c851d0aee153c4858231123e118413b81b103ad08c61fb890b027a25ec1a480650306012c10683db126e08c4222809f01660db41958349013214742bb856b08f211fc18b800f0571111603780010096077c0e881ab06a60ae42238962846301bc10680990a3e15cc2a387e503c207740d582b9038a)))) (q (q (ReplayFast.packedGroup 6 0x15d42b985350a560694086887480bb00341418003114222ac44e805d0692238a02ec003115601a4006800100960264332851f03a6227c2b982130a8e1af414f400d8006000426b800d114601b40aa802704f2003447c8003001a075402e817b117d017600689250006075445184d700da00040aa80d310c2047428c84830a0e15d428d81fd00d2012c04c8343068e0182006c4d700ba000c000808d17720032046c48709ae01745ba8071061e000c000808d12be22a448080bf17c6055406982fc811b017426b8071000202340aa802704610236243805f061e000c02588af11422274300834d017e023446182bd114a0c1447785050012071a046c35b0289017e26b8b7500060004025835d11d6230c01382bd16fe229445088a9113a227c01a8305017e017c28385750a862fe202ec08d0282000c00084d7020e04fc5f1805d030e003414c888c80bb05040468107027e135c036800102aa034c28c8be306320504083808d027e01b45f1851909ae00040aa8025018a034c065800302a2064c09e805d068e0d2418980c8827b1b2c03484d700da00040aa80d3018a14645f1804b0132146c28f85750ae6141c295819902f208145ef887d027a215a102c0690096026428f85730a8e146c2ba855503c2000c0a8821f08ee0ae40e481ad049621e20bcc04b110621740bc88f48327135c036800102aa034c0628be30432088a09fc003000222bc0e988a1115622a444e8069069204fc346800c827f02fc037800302a2012c04c851b0a3e15d42b985070a8e04fc438824b0c2e071423b81ab040904fe05f8003027e03444288483024e226209fc003027e145c44d413f8002015409f41818326225a0a1c92f1222118449d408d800602340068355055d02360a081070302135c036800102aa034c062802517c61464065840d0282041c0c0806d17c6146426b800102aa009406280d30196050c0a0810703022f8c106851905d60d8404687d50d960784103420d80d2223c1d4896c840f0bac25584b108aa012c1068b8f0fca111c3b582850c2d02360c0806d17c6146426b800102aa009406280d301960bac1b0804b051e156c10380670119032e05981df019506061758361000622bc455889d030205f444c4181888e01a400188a1017e012c15c81ad113505061ab82af06ae000426b840d06ae0a4c0a0806d17c6000428c84d702aa034c1b18211090e012c17c88f117be21f442b890b00ce04740c08bc485f30d5c149814100da2f8c000851909ae055400e80d306c60844013848705f20bf418083110362019c0258443110a2e841a3854b112a21b42b6824b023a14ba1b1c487092e114448082af05fb223417e886685f3216417e887e8283121c001800109ae22ac44e840d000622a41b1889f036201a445080bf001a22b40a082f887af0f5c251429386ae0a4c5f182af0a32135c036800102aa034c243849504220a3c18cc9030623223c43482fd849604745d442af8006000426b840d00190a3e15a834500d2121c0008be30096026428d851d0a3e15d42bb85730a0e13e42a3828f055e050e0a1887c855f135c036800102aa034c0628be3009606c40088031109e092c5c9428f89ae01b4000815501a62f8c42c887f051e23c2149c357000622ac00188a10002135c2068003113a1254108889f03620d1403481ff017e012c00682ae851f04742414279928208c61a883288447012c44b8921121e061c1258b9f0331086626b806d0002055406980c517c6000c0a8804b00d20d2423088f110b221fc08e824b021a14b42b88521013202f445c42078006003426b806d0002055406980c517c6012c490897b0332019c60b852d0ae214841038098841b2f8c4444207817a23320e9c0030ab1074643f847b1171032e1a1800302a2012c06580670132147c2b9852b03321184481888f02f221a20ccc04b112e21bc0bc890e81970d0c05980a70096032c478887f00d2092c04c8bd309fd064e230887e82f3092c27d41458006300209ec11d00b5032e001800109ae22ac48c8beb02a900360c3818b112a2f8c45640038a32003403a8003001a0d0c46b402d85461d0a006c0030686000426b800d005a01862068946801b0184065800d027a000426b84d904ee0514156874305461a720a2c14509ae04f400682770bae032c000890b02f21c0c067824b112a09ac08a417984ee04f426b82590e860a8c465414587f6000a030c0cb001a000c1a1813d0272000426b8345069601844a38941081222fc5c88b61082e05c441b84f702b61a02030c00306960d1409e8277028a064c03041458396135c26d896d172207d442381e50d3d032e492800d00060004065892d12be0d1c3468936819f120414740cb80060d141a5892f032624da006c003068604f4000800d182e0174064834d0692033c065413185460a3a065c4d705f9032600084d709b215444bd8409082e0ab44668977054604b4147825f0c8d01765f3893a801b000c0058913001a1afc1a3820d123d00361a585230cfa247a005c34311d60d8c2af4003800601d446d800382f2017409e80650096135c00681070132146c28e851f0aea15dc2b985070aaa14c42a7856b0a8e03240658003127e23e42a88b7512822e8418c84430566101c49e4003827a072c483810702f2019426b82770eba051c00581d303ca) (ReplayFast.packedGroup 6 0x14ae034834704e914a6104818b17e9149e05d80c11301148e0d681be8a43063c0a6451f86a60db228ec2170549146e0fd81fd14691466230828e8a270c4c28a450b80de083c05a4505844614221acc1af03ce234a064c3590191140e0e784791639140614884ea89ff0dd41d9838889fb108c21b44fb8792107a277c4ef09c513e6069814c89ef11e427443e180ca01a41f044f586f6071a26dc3c5090d136603480670c26117c30a40c98582032224bc4d709c50ba6031806703db06ec0f642e185c2006c1744489866a0da2243c37b03f1120e1bd81aa84ff0a1c13f448180c6019c0f5447b810a05d223bc2db035511a61138289049d118e16d81d288bf11e423443e187e60f82215c42d085600aa222c0fb0419110607981f883d7085c0f5416781ce059a204c4c309c50cb6034806306591016034806707f105960328063034205921fcc42508d50fb610786d680132fd4004802c87d7010c04443e987b62cc41848b2887b70c141838b2a87af11c41a0439d8142027c24a40d981b205321cdc187049604321ccc0b306d90e5e1ea840486c70de41d542c587aa1032161c2c5058612f21b0c1ad0a2e2e9c0e2435f884610e21aec0b706af00bc02d434d834e01e45c1853684ef09dc28a432986be2dc2193c35306410c8e114827a86430aec5b8431980520b9213ec22f04f90c5e13a8bb4862b131425f827081a30344087429585420a52002c0050627123c02d431181860cf4045430185760b9a17fc21305390bf6113823a85f302ec01c81e905f10bee2ab81c485f3018c5eb405d80c6017215cc04f05710bae0bd8bc6812705ec04942b782f63032157c06307f10a6610186ba852700045b2405b8096016a0e2c04f038901ee031807a828f01940a3407780c601da147c069062d072602781c8821b0134086428580d20c5203cc06300f108c62b9823084f315cc2a042778ae6149a13ac575056d08862ba822084e715d42b442498ae214ea111c5770445091e2bb853e8023140c00842438a020042118c4fd0021088e27c8010844313d4008421f80aa2d7a10cc0710641022e035808a841b1314121420780e20c8a102c071064d077e03781de83b301bc0ec41db80de076a0eec06f03b907e6261839883eb135c1f541d789ae0fb20eac4d707d1043e029810e822f014c08b408980d60222043c06b010d0446029811083a7130422041d189860e720e3c4c3072d06ae261839a829f01b40a7414d80da05320a9c06d02a5069602a82fe825f04bc400419985822daa0c9c0011049060e00088208303000440c4179800220120aac0010ff9054600087f6828b00043f9414380021fba0a0c46d09c504fe097813d81a2044e029811282630cf41b64115817e120a083c0530229033e23881f2819713c45ac40c980aa0c02062c4d507a1002e03180bb03d200e403b40038016000c04cc0011039000e034813902a22f8c00084b509561364408880d0fee07fc0268187055a2f3c3fe800305461b2c0f08253171e0c4c098400380d22f8c000880d179e1fdc3fe804d030e0a8c00187f3018e046c0628191104a0d1c04c851b0a3e15d42b985350a5606a4086824507e2033a062c00117c61fdc026806909ae2ec40ab81a50a7615c4290809906860d1c206882480070004404880d09ae136c5f880d30fde07d45bf81e50d421a940c8869b08c6000c4124093818e046c086407580de2d6a005c00b00021fe2005c00b00bf0004408400b8016121c0c18065096a12ac26c82ad0192028c057805f120624bc4b888c5009e0a8c060824712da0654129888f1806092c37f8277091211e448c87110441017e06480af01461364156800b0002017c0ca807503b61ff40f084b50956094c06783db090e060c03280c5054603046018313020e117c065887d0492024a083c90f0197013c5c740c5896a12ac12988f51276302c0498717050e11e43854093819e0f6c0628c0280eb12d4255825309b20ab424380cb012622dc45c88cd10ea092c03a4093819e0f6c0c180650546030460183130302013404c85210ae21584083846108be23c41258092820f060c487892104960bea065c1430d4e1d22064c4d70ace017a062c45f012709d437f405f8016017a016c04f038d002e016806f0422076c0f081cb0016121c0c18065011e000440287fd179e013c1518b8e811f0004406402d8a920d5c26b840d005902362908098805b1364156800109ae202440687fd16ca09dc016407584ee142a030c37916b9017e000882909ca209202ecbfb00f5003633782890ced000e13983d6800300040068075001a084c28940018006003403a800d0002135c109829b053e0a8412281d709ae01b40008155018a2ec40ab8be300ba017c23d81891195017e43a817f1129000e02e808f01260034001800100962274450805f00de2e5c10781df03c20a6c14f81ab16e5017e006881503a5017628c805d00e2000426b805f02aa009c19480b306860d74384806080bf01740068003113a22840fe805f00e9017628c800d0002135c02e81f905360a7c1508245011a01b45f18bb102aa055c01280c503be23940e8408d80062f3444e405d801a01d402e834311ae003202ec00d00ba2fb4030c4d700da00040aa80c5004a2ec40ab8be3001a012c14d829f03be0a84122876f03a2019c04c851b0a3e)) (q (ReplayFast.packedGroup 6 0x256047805500a6025450083a913590256047805500a60e7c1d089aa811f023c17f857302820c1418383e9012a0d5a1f4c5c7129d0d5e1838305000202b4055809b00a6012400f84e3028a2ab458583db0b2602fc0fe8ae906da2d3c0bd832b08e20cfc1a281d9148a15ec59042ff811e0504029805505fe2acc5778121017a19941ab8b49006a016c029805515662bbc0bd8121017a2c3c05580a90a1a09240d482a116620adc1518245053a2cf21abc2ff058e0c2a0a2c0ad0136051217fc08f061215cc0a080950cca01542898ae707d201540298aab02f6048405e894b1612026c056836d00020adc122824b16720bfc15081a909c614e419f848f06ae290a17fc055161207f44a5809b015a0db41958001015602a4024801f05fe2d34271859308e20cfc5a381d914860d2458f857b805e19da289c09b015a0db42b98141011e025400085c70d39106e05f805515ea28e4019836183d2144c157409580aa02541b0841b16650d86183841b16690256056809b00a6012405f8095060a0c1c1b0841b16a22adc1b68b0115e60cac19e803302f60bc4528436188362c4a04ac055012a106c5884095812a07f42bd80bf00aa2bfc09283610a37061c2b2436189da13c405580a900aa146c14e825f0b2d02560fe857b017e13b427880ab0152015404a858515de04941b0824504960a7428d458583fa1604175457b80aa014c20d8ab4812b07f405f84ed09e202542c2857b0bdd161627880ab015201542c28aef024a15941b0851b048a0a722c2c05500a62a1a2bdc1fd017e13c405580a900aa014c151851b053a091415b8361025a2aca28dc41b167d023e34d85730282162428d8053011e16b42c289ad138227444fd817b007e27b4060857b16cd0bc60fe81ad03d2017403d82f10a2a155c016457b93ba07f402a8a01065602ac024801f0b2611c419f8a0503b226441a2857a8b0b15cc0a08589011e16b420d851b01560154029801f0d4226ac4de812313d2138c238833f03b22634352858504ce16a2350c053060626a44dd817b13ce03045b389d703fa272c19580ab0092007c2c98471067e27e40ec898b068a1a9401c805c8b5b015440f88170606204a2bdc6a500b9146e05680a917c1023e2e3833b067a0cc419585730282162433285ad0a36023c5b3451b854207dc3508527015601540298049003e07642bd851b0d4e1af44e689a113a226cc4e7817b0d760d145d946bd80722f5403d46bb824605ec0d446a783fa07ec4e9451b8a4e01540298049131a26044c7897d0a3605ec1a28b8e8d4302ac00f81e103b21a944c181e3130d16b62e3833b066215cc0a085890d422d9a2d4c5a904be150c2d646a583ca07a44e346a1815602a414d80028b8f008400984c309820b9a0a2c33b06d905062b981450282105c20e89c313de014c4d7817b018202b404d836d026a064c41185c713fa138c19589df03fa015450180ab0092007c2c98471067e281c0ec8993068a279401d867783ca01722e3c3950cee0e542e3468d8a7e00740098409020515d626a8135079d05062b9814502820c142ba83c7078a01540298417156a2bc4340c1210b2d164e056809b06660db22bac305000202b404d805500a6105c20e8ab515e2258409a81210b1e138c168836d08da164a0a0c573028a105c2ba841d02820f1c1e285968283000405680ab0136007c0a08953026a138c1b6833f08e22bf4523858503b207a40f38b1682830004010801305ce0b8c26081408aeb000401080130aea0e5417382e3098211b430bc41d09c515d60298417155e048457544db89aa165a0a2c055028a266453d805314be02b404d8573082e29e409b8125061229cc1da85970b1e136c350813100aa2994535816d0d1a283a0a2c5730d020c141838145015a02a4029841714ea29845368137024215d430b848708191a8605680a9013600740a7813102e9185e010801308ae0b9a0a2c617028a29fc53b869f883a1a6c34ec33b09c51a6e056809b06d91a360ad85828d0326742b98053132a0e8c20b899a8cfb105c2b9467983d2017233bc01d002614fc081466f84121592332c3b90821185e010801309861304173886284ef057c13b46158c2a2af40ae8a2c8c2b057c0ac8a228c2701540298a87023a29aa300c1ad0add176e09a839507a50dde1bb83868baf175c4c0815d1361175e0af815912fd10ee0dd843a84ef01e413b80e88b8f0084009843f05cd16ee23784e28b4703941c6459b82422bba2caca9313a20484569458980aa014c50489af0746280a2bbc47f09cd15b614484ea8ad715ac2b645758b2a0bcc2c64573815a15c604d836e8adf07f415c43e5835a082c01643d987ca2df20a3c3d9028d08560268189042915b62c1858f01ce16222b5c56b0b3603942d1456b81c603842e343df82760f7a2b4c1d106fa0b922b1c2d10ac3109421a455f884610d22adc23501e208322acc289054d155615a8bb68aa30b4c21a454f88ea13a22a5c0e50479151e11383888a87089c11e417380d601b40b9438981c208f21bac375076e0e222a0c0e70479112e22584bc8a6f109421b45358a6e14d4533815d145114de29b8aba8a7f1314271453b80d601b40b8453794c6057c510453582b2056c50645318086022a297c1cf04f506ce0d981b5097914b603381fb0429088602781ad0441) (q (ReplayFast.packedGroup 6 0x26c024814f00120dbc0bd80bd006204640108013081e105c1e3818702f20b8c195808f075228f20c3c13102f30ea4596414f817a007c1828035006204640008573082e0f1c0a783a902622c320a7c001082e007c0a783a91619053e0008417081e05ec01a801f0042004c171832b011e0ea451d400982f602f408a81fd0a0e123c5df82f305de0022046c063035a145c1768504800300d4046811d003e037402981370af20c14183804905de00045858ae907b602f40bd81788003007c2b98035018e023408e83a9029e0c1c18283e9000205145b3414f803e0c1c182803501ba2d440a78131003e00d40188307162629445ab8b3500c60ad408a850704422c02046c08d0746007a046c01f05de070c01a80dd00a604dc2bc89c113ba007c0e28245049627d40bd89dd015a02a402489ed03fa030404682490752162420580ab0152103c0c341c58af205ec0638049038a2dbc06089ec838b27740fe89ec838700d408d89c0830f0a540d4410d806e018c063817b028202e428a85110f3208c413a81c3021904c6056809b0261053e010801306622d8424382e280ef07a40d681fd05f201dc150851504f2155c29181c504720914138407783d201da074c1fd017e146a00fc055029e007c56f4087830e19ba00fc03500aa053c00f80a9003a03a40ab8087029a1852043c035003e053c02a80e902ae014c54380c701ba184c56c81150a0e2f241cd850f0aba07f405f809b0026021c0f082a7043903a602a8053150e031c06e861315b2045428385090a4a2e0c05f803101d20e1410a8ae7059a0b2403c8a2d15a20884034857d066a2bb210ac0550042004c171832b067a01e45164179822a07f45c5414f82f205ec029805502fe2ad4445801f006a049c0c080dd0ae62d9c20b814f026e11240d3c1750b0505e6056809b06de007c01a8127017a00c40bc83130a7105e6207801f006a049c05e81a7029f015401a801f029e057c0298a19018e28e409380bd006205e40a28a430612292c26a85931492016c519858105660884283417980a6015450c883d03022d9c2718a4d083a0e84525414f82b2055c02a81810152026c029801d0026022419e833f02f2053c10a894b15562d9c1018b4b07422d2210ac09b0026022419a805503020c2410a84a712ba105c0ea42158136004c044833f066a0cf406e805316ce080c0ea813703a212ec106856a82f301540c088a71582080c1848ac28283057c05c8078811f057c1a6401f806a015402989ab0ae626f408d80c701ba02b404d836d0656007c5008137076a163c0e8833d131a00dc05c8276803f00d402a84171406107402989ab02f6276440b818113d2030410184e3131a00dc00f403b896e06aa01ac0ad0ae200d40478055007626f404ac0530752267a01dc179006a050404a808f0572085402a89f709a6263401d80b9030205fc20e801f09c5134e02a81810407107422484e2803f02b4055809b00aa012400f836d065611c419981d913fe278c1a3820300ba07944f44449815a026c19f836c842b023c0a08035089205e40bf80ad01360db419f82148893023c20d8095006a0ae430b441b80a60ea40a842b9803a004c26284c30fe204d40814215875206c6056809b00a601244d4897d007602e41b6832b13420bc44d24179806a050404a808f00aa014c4ec89a313ae0d2c0c4841d136a015e4018179015a02ac04d8049003e138c1b6832b08e20cfc4e289d503b2261401f80c10d4e19e201ac095015a026c02a80530002015c01a8a6f152e23fc09a80c5083a2b6409084e306da0cac19f841b160500d602b8095006a15cc20e800100aa06c443284e28363000409a868c80b3092c15b403580ae00d40d881ad015a02ac04d8055003e0db423881d915ed00d604a84d500b200d402b808f015a02ac04d805500a6007c2c9836d065611c4236833f03b211742c08443042a2a7c56f8b15165e062405e8203068e0ae210ac05500a602fc0fe802d0a8a2efc5ce8b830a0e016c10a8a9100f6286210ac21502420d1c576407b83d201ea02cc0570282025402a8ae700aa1354539813500a61a04555405789a60c140a0805300ae29740908a6880af02542b9841d0d36134c02c805702320c140008141011e1124195805300922a54542817f0d1a0cfc50b8a8f05e22a72269c08f012a050418283a900a6297426a81350b2d11261d4808e82831a6c04a8141072a15d21f9c05302fe06244cf4141811e05041d4832b00a60cf45058a5502fe296c0298995016e00bc52c804905e2295a1e6c47f08910d5e23f82ff851213a20a0c095028201540c085c70d3d050604a808f07de02b404d836b066205041c781d505fe0fdc2fe42ff812a023c1f780ad01360dac19881410b8e05141c781d505fe0fcc30142ff80aa060426984e282830f2c13783cc812b023c056809b00a6012404a8141060a0c1c17f835715422ab405f8a9306da2a24019832b067a05fc1788a1a86af023c1d4814085ff014c1d48a988283023c02a805302822c3c1d08a968283023c04a80ad01360154029804902822acc54f8309017e07f4555836d15222a1c1988033025a05fc558805b0a56141a0a0c08f00aa05041d08b308283025402a8141024a166a0a0c1fd012a02fc04781890ae60fbc5d48565048a0e8402a8b3d083e02ac05484f10539) (ReplayFast.packedGroup 6 0xa1c3864383870607d21eec6c705221b321dbc3e9076e0f721f4c655077a1e7a1eec3b50ca50f6e061853086e30fdc1bc837087b311e43e443cd85e6108c1e6436788b21caa1b2c36706ca02d2024c42f009108ee16a81aa83f706ec11f823b01ba127c1ec81aa829f07ec0a742e982720ba21ecc2c708710e6e0dd83978476127c21b438b884a119a1c2c0e50a85040e0b781710082040a06bc0d702250dde1ad820686eb068c155436b8dbe1bc41df86e286c300042c6402186c20ecc010865486c31ee41da87a286bf0af4103434d87ea19921a5c47909cd0ce60798174862711e4178430d88f2126217dc47f09310be60f1849a852b11e414a42f187ee139a174c0dd02dd0b8e10b849a840b0af410242c988fe0a5210ec37904390ae6265843109790ad61bd81c7090e0af402282e4856303742a142af8182180214dc28905490a561fa84e684f70fd420842798e6209d435c427783760d7a13ac1bb05f909ce07381148113030c044427186a2081a08ac115071508c61d987da84430cc41a881c706fa0dec45e421d87ee0f7210ac3f709d506760ce8414840700042fb41ef800217920ecc025004e077c05988bc834f02bc05881a6831f083c0c7829a838b03740e641c3850e09ea01ec4bf007906c61fb8500834f077c01488bc8327108c00f41878f8a11fc3e0418588f212143e14181897e13ba0bcc2870ed1057e143879482bb2dc422a4155893e08f20a8c69101ce1f220a3c47f09d1051600085c282831e5c3b841378002167a098c28717750456250823c821b013c294407b807201ea084c185028d024e0198522809b013404940cd816e0aba04bc06509ae01a44558b751152019c44f889d11d622bc25884ab012d031626b8153004e2ebc05888bd031e000a054c0a900aa060426b80ad083610340c9408d83220232045c33903de0314066808a81b70c94103837b057a06aa066c019003607640598206818f01940338280818b027c05081d90052081a04bc44708aa136204ac095065a01a4033809708da02e62fc845f0bf5025e04b860d0c160266034806708bd025e174809908e2025a055c0e506e9026620285b8812f10142fc4095865a171423685cd080a172a048c3f700c1023e23f84790f49023606d83d880f30dec0fa4057832213e2024c431005500de24880b3092500d6123854480430edc1dd87b8803f089c25140018042000400f803500a600dc1838305155a04c450d80dd026e2a240af8127034d00de02989ad060626a40a28573006e0e7c4d7403d89da138a01bc0530fea05445b340218ae6000400f803500420c1401b8031082e1074207805302a202b404d84e3040605145428aaf142e02f4093817f019a023a01bc0530b8e221a010c0530002054400f87f50c2e105c02989af07e6267c4d18145089206c2004c51504f20702000c573006a008408e801f060a00dc0008049082e00f402b8b0d001205e202bc3a9003d00f61d48aea804300840008035003e015c08d80c5082e025201bc03700f200d201bc001058e0ec41868001006a007c01b8131007a105c34d83a906562b6c5718a31017e045201ec035003e00040108037076210542c840378b8e02b404d8049023a26d40a28131130226dc01b8527011a0dac195803c811b055430b40798236015e01084db000100f64d981ad03fa01ec178851502120bea010c01f006a00040468021007a0244163811902ba0cac01b83b1018e015c4da89db017205041a282b504ee144413983770509015e039804900ae26dc4df852703fa0d1403c81890cfa270a03cc04900ae00dc0398063018e00745b7818704962e0c4dc807902ae14842eb4057806e018c0bd80b900ae0502048c0ad01520124098815d131e26044c2832b00d20d1415a817b131203040fe8187075223f44c98285082e0e5a01ec021007a000202bcb83030e025c176810c807b0cc40ae4021811a000401a801f00ae15cc08c8021081e105c04c82b1007a1a6c0bd832b066a02ac048834b011e264a055c049015627540868988815705ec060808f043902661d489fc80431fec2c98021015a230c04d81c280af007c000808d013200d4063804900ae26fc4ed89f913d605ec158803d018207f40c38223035a273a02bc01f015600040468035038a15cc08c8417083a015c0bd81891385015e15a83450d360cac10a8057012b02544e14057868a015c15a83450092043410ec3a91325085602489d7137604344c541c58ae6105c10183a91045050e26184bf079502ae05580a9105a000a04cc0ad004201a40a188c30131050e0a18069015a026c0e283351036080c1b741c5815a026c1b5857d078e080c2bf82cd1025050e0348063015a026c3f68143131e164c0e1c61706dd061e1778c04829f234c2a9852c811b000400f8305029e023409880ad01360ea40e18aea811b053c00f8305006a00c40008119011a2b5c512815d016e2b24195836115a902360a78001003e00d40c3808d016e02fc513408d82ba0cac08c80ad013602341d481151462070e20b836e82bb02b404d802100260dac1e382e2811b00c40638049144e02345654115818e04542838bc9073614245c1803100920074046807902ae057456685211571061e0a7801f060a00d40188119018e012451580b7011a2b3a0a7c01f060a00d408c8001015a))))) (q (q (q (ReplayFast.packedGroup 6 0xf1c2b441f586f607d403c44f98c1203e60b285a681df03e4077842a847712ec295407786fa08ea017c02f00ed02260288088848701a4121407f88e201fc0fb431f897609042ac420780ae081c05884f9063d00d601a802c821f02c4087455d8106011a2acc23b0a5708cc015852b0819144610b88c686ff044c09e837f03f10fce31d82890c910f7e02b8486815304e405442d985b20fca16fc2df08550c461888174863f01e41ad8056821f120c087807880af0dec02b402b81fa00aa078c197016900ae078802a86370de41fb83de84e30ffc0ea831b063e09c2285c26b07a513f60cd855888fb03ec23e44a7906a107a23ec55d03f111263d4871d0ea20a4427b87a6888b1124387844905221d0221acaa713ea048457241b3836607720f2c1e5024a14421ccc09f073101261728ae080030004024442b800210aa217c001094d0fce00083f2881b0004217436580020d921d1c00108190d86000850a816b000405a402b800200aa174c00108f90b560e7846684070ba45dd41ef898a2d620a2c0c306d904de25f845c81ff0b540e34001840609b4000401380260832029c0fb00a502b61d1820c813726dc540812515c1014e2228013897606aa000c00109aa080a000c001002617d422c85f6802704dc00080ad0136080c2f98269028a13f40dd85b500260076293836c802705142b5836103de014c00e801301fd04de22d820281ff04dc07f80e1086a128a2b5c00104de17da1d0c3a11551149e042852688370e8455343a3897607e21d0c3a307520e8459e43a3967e0e8c5a1415b8cd21dcc20d879c817b1f7c1d987c880b70bcc0ad4031806202f4093805a8acb1e8c1dd86528abb12ec222439f873e0e84552419183220d6c5bf80271185155611584b708c5008e1308672802b0054011413b82762f2a2a5c123132910d60cd81e7132d0416013801b020900360068287052219c2071c54b086a038c07086e28a97195431380e70c65150e14482870d8913ee114854a8837066c20d444f82b2106a1d5c4af095212d425d844e87030de41fb83aa863b0c741c0449380c613ea20ec0c308390ae649f84d716ea000a0aec4c702b9047e08f8492846f08dc15c440b96d20d5404e840a8a730a443ca4441878e1102298c2870429144e37d84590dea0bec37c4439898216ea111c4710811002e00587e9090a1faa005c47908fe1f9a003c1ad009e07a401c80630a8a001c5c182470446002c06f81be83cb144c0f28a1282a70484091899080ab015421c414d829a054c0c881d48a330d2428c451380e6079454581e9153510061618b70809303dc0768048811301a42894041808202220a4c401029114b601481dc8a570b740d5452983360a9a293c47103ed1496013801b01fd12c6210846287af0b1c18783d68497030429241c989620a241488640809b092c0268bab039114661598518866f0cdc29840cb86da032c1b7452584022fd20d4c2a30351113e0d981de85330b0c10f41e383c60a62225c44f089505e60bc8792875f0ebc14482870e0d148e38982910e89079e092812b025a29520f2c1e503ce078c50a41e59422079454645218f0a19fc07386da8603010c18044b1896218da28dc28705121c12224c2890891134e23682db09a5145e0e7838a8a270d142aa415b8c2a056a288c5110a26260c0f189888a2707940f389c88147029c0514511930e271c0f489e080770b6c01d84628703009c1c0850183ae14040ea442d81e611ea18dc31b07fe07521a8c46f05be074a116c42d08c5037e11680df047903365e180cc863311e418c4335866a030c1a8836c8417082c0fe8938899706b4250c1fd0059107619e83ea86d71a2407387b88463131425f84c306d6130420e81bb04621efa180c4c109860c0221ac68301ca19b2213c4cb04a50c6614884e880af075c02b81d48033006418c42cb817e145a115c2db038d0826115823c83830f1c0e8400f88f2119a003c1e9001e001c2a28b83048e01ec0e08427059610d20e4c20903910ebe3a382910e29084610881de834b0d4c0d2424f849e12841d7415b941e29ac0ad8a64801300e40f4800900f50b96172812d02422a82172c9a5024627b2011c02305c9065620b819503f20dfc088450586621412287c4f10559142604e80b106d914161a8835e821f053400bc017021d14060c8814c89f7019c0328a1e821f009c17240d581aa043a1bbc2bd06ed137e26f81f28647072c1914243856600fc1214391898612f41c8820c87af02141eb446388da118a03dc0bb00f502de27684fa80ef02dc03b44ef878e07e2154c21705510e26114838889b70a1c27444d380d601c41a040a38146102a258c2870c6912ae0f182a4894f01c425343839076000a0c6c14b0705043e0c6811081a7063406a810e8153073c140406d815205c40ba806d004a034c46f80450006129e15e802a8947128c536899b02422982251c493135a049c5444493823604744e04491841e077a218c4310d290096014802509ae2df45d680b1091f230c001441b850e0a9a0fac37703ad05260a481f487d30fa420d4449850e1c0221cc2bb085d10de5938afb03c62c62218c6d1039e1bea217c233046a00aa188c0430621107635686b9077e1aca20dc74b05221c6220ac28709d510362ad820d046600aa1f9c47d005603bc0fc43e98512) (ReplayFast.packedGroup 6 0x15d2096c22705fe15b417e824d069e05fc300412b8de2116c36e812b0dda1bac1e686ee8257116437841298ece116c3b384590ec21d343b283cd0ec50496143879c820b14941e3810482470c3c232411f8c661164130862b0c5e18c413683570c59044e2bb83ef083d01be23c806e82230ecc13d410f87aa2d82037c42500dd009e0ed80b3091d005e013801709060862080c28709ed03fe0d38b7e81fb071423d40fb8fd203de005849881e3055423340a7814e106a077c35501e103b6122810b09aa0694076813f14022bbc0938a7881db135455940db87aa100a068c0d10f5103660cf814e81a3034406c87950f41036627680d1094e1d3c130871b045e03441e483ad0ca10346130871b051209b43bb40cf852e000a066c0f3038102d6095835c815b128c0f380ad023e04a44cf40ad83ce152c4cb4013802610d2053c39f074102960bc8214810712dc1a882e880870b7c02140818d1e039c3e3406f8ac20f5c232406d8cd60384314405f83320c9c1a0405b97da0a7a02bc33b067a01b45b1405584060732003c37b000d01061e3804080a70df407f40078a7609c4003404987da05c2023c0b316f5010e25b80ef035501061ef848709ea0af4103403586a20b62017c0cd06b900ae22282f3075d0086278849680370eec0ce4019876a2de2000c2550001005628d852280030004134844e8003115c0004013802604b409189a6802726e40928a82800f052405a400184d2117400080070026005410684af04ca09a41f484b902e605d404080550a9e115200ac0070002004c07d852705c1001e000801304ce09a41328311098a090407d8045057e0af41c1844b079e0edc14b852d07d215e421b86c08003004c132800103c2014c22182690472149c14b844907d216044f88af9160a2c8c04981ad03fa00d2000c013000e00040b9826500a6099c13484c5041a0a5c22483e9097612d425781b302a6005400c840d0036185c0ba833f08e5006e22180a715f62c9c5838b1908a20b042bc81e2803305cc00c855d016602c41b281008003004c132826900a6099c2008297014a0fa400083cf00be029c22980ec8033011c0418144802b06dc1e187c9093a1e12009c26704d20994262801900360a5c01083e900be004c1c7801508ea112c2a4839d04660364108802b07d607d40f885350ae219ec34585170cd500ae03b806f04750056009802b071e005c00a80db0a02053402483e9052e0ec410684af0972115402a80430a6a1a1c1b88674805701dc03782dd074500861348267079e006200dc01904ca09a41338241079e0e5409e829708920fa402f802b056a006c010830d0f3614a4347402b889a114c1c840218afe19a200dcaa3134e0c14552401984ca09a41338019015a006c1f4810e803711241f482970886083425d8225046a006c067847103ee0eac057841d02220edc02d84a30041006e22483e9052e006c05383770332140200dc2c702760c741738043076e2c1c5938afb08c6290200cc26704d2099400d8297089200ac1f4802f0052006410f80a6805f099414b826904ce090400d802b07d2017c02b85710ab6044c22480fd098a15ac0538393085e01242258041005e07c41cc81de805f07742bc81e50ad100ae22482970ab60fa4037802b022600a4110821f07be029c19d833d009207dc017406f80de033c052402f877a00ba024c6670cd215941a540338cce11e4334402b8ae603fc015401b852e11241f48187014e006c10f402f8b2a03dc02481e90d3219ac27e86aa8043198c1688654800f09a422e844304d20994133836903de00841e9818309e608e414b800702ae14fc1f48b07164e2bec4fa802f067e2902003c29707d22c1c5938ae515f627d40fe81ad006600b42a28bbf000e091c2838a41037e00c416581e114e2048445980d1154d07be0f7805308fa149c10241ef89e60a5c15481ef07d2017a154c3d1052e0aa405283e9063e0834269813d0869081605282c2830f006c02240a7814e08142be40a7967227c41838b3a814b02940538186827715c42b0813a86ef15c409d85630a5d0816184830313e5043e1708449052e160402dc3cf076e2cea006c00d088a016c1d740db840a0ddc08780da830f125403782970c3a16fc2f1862107d2140a0c2c185030d16062c085830f7d113e132844e8b13115c00584e88b0b13b420f444f80160fa4274410196762c640808581089e160e16682d10f61160616782d10f5514be29786b28aff042c39f457996822c642308b448a5f1f1c2978756856b15e43334057856a015a154c1c90c52189c334865d0c9e0684154457d93ea0c1459e457b87ea1f722bcc30d0cd104ee34587cf0ed204ec39b45718ae21cf2200c7a7061a1ea2161c5db07a60c7c10641b78d660f0c31441538cce198c2b1865481ef286c0a98a2e81db131407680f70482100416180b303b606da2bac3e5005a07f459b457389760df4015820c8ae31a3c3b8813b0fad15961fb865a89a7134c2b24045808a0b9a080c7c7059a1eca00dc027003604021b2c61706ca11ca2b5c45305870b0c5b684008ad30ef4314455986aa107a269c3b9077a1972231c1ad000e1282227c755039e1ac2220c0f3088107d61bd81f5057a075a215c131089e073207ac4d30076118c07580f5085514ae163832e888305d4040847b0882)) (q (ReplayFast.packedGroup 6 0x2114230833512d5021e25f84c3048a097c12883d3082e24d44648909056e224a018c4c1097e021c474893511921174221890909962efc28382cb00620484435812f1125021e25f84c3032e105c285829c809b1fec0a18417104605fc26084bf08ba110c3ff880b1006118c05787ed068e0cd440d4039807201343ff880f1016043422187fb02fa200c23180af0fda0d0c061833506de206c20b8347104501360438039021a110c05d8143081e105c26e82ad094a12a41298315023203a402680bf0596141c2868bbf0492132c48488b511ee062c0d4404d924622ec479804d110102ee25f803909860f3c0998038810f00e446c88d5017e233c0228877010e04844584045897e130c09983ce8073011408684430982130c04780b50072207c02ec93112ba0c144a782e1067a045a01cc08f0982130c017880b101e205c0ff80510606204c1708331067a0cac40d87ed068a00e405d81e900ba05f43fd402f811e130425f84c309c20c24183894b12560b8419e832b03ee20f40f4802f023206da05ac7ff11c20c1c473404586a6023c02287ff0117239c184832111b9011608684c1011e11441a984430986022c022836d05c2030c09b805f90160c244934045811e043422184c10986017c405893911e60c241f28927177e0cf415d80450a0e20cc05a885a80bf0cac08684e1026a017a09bc1370612200c23187ec826f23ec2318838826b023c19a8301026a23ec1848802826b110c0d684a10a8a2efc47e8507025a204c413881b05660d2414784bf09860ed41ec412d897e130c18482cb12ae0f0c1ec87c6811704342288443103e24c44a18975120a012c05f81ff07ca118c2a28557108623f406183350602147c4b3894f06560acc1a48285011601d41ea897302ee159a03fc36f06d201fc06182311262045e482846310850436260813681d3046409a81330fe2216c42a885f01d2213207fc305011d03463b984790ee1007e211801f08d20e9c2b6408f8802034422c808f093100861ab802081f3280c55a812115e103d61e580f507a103261df87b6818f0bfc2b6834f0512089c15282a705fa0934060817f012d03163c280c508b21e02062c785018a1dd41e68782818b116c3bf4021804204b205cc021062d02be01082ae81370084125409980422eda04bc0210c010256010856e81170084086407580422fd2008c021002101a601087e480cf0084175406585ca026a031c4590dc900f60e28174805307343b940258d2211e43474021804200f40148067004a00042d5402580ce00a42de8067004a00a4032806300ea161c0cd806880eb019c014819d04c616bc22c835709b101a6070816080cf01a40ce806300ce12040f6818080d3000424085ce804b0084012859d0052166424085a68053067401280c5005201d4034808b01320254303408b865a05942d0406980ea1864045819d012e0094062806900ce0fe421c860c812f13b4304408b804a03e203ac021007b17ac04c85ec805300840348067005217ac22f85ec8053067401280c508e200f401480990b4a0594303402989f20096012861b03320096010802504c200a405c8069052e01d404585b10ba20a242ef82171649022e0c8807580ca022a014c06500ea00a4045c5d51796174a014c02907de01d40c8856d0ba101d601483ef0172000404b808b00e9025e2ea80c70b81022e07f81910bbe085c1ba82630b1502161f78414805303fc033802903be2b7404285d50346162c13182970ba20a2458d408583be00a420a826100ce0a5c2e98291163501d62d984150b6100a601480b9097e018c3658075031e076c04280af02960f9c0d984c9098e045c06484d90116025c0e084e5146e111c51f408b8172076c0ee81b5013e01a4033808b02d60cdc0df81d3034a0fe40d340298172076403a80b903b201940ed81dd016600a40da815d09b203240ef8ac7157e111c56241df87ea03fa0ecc4890925070652783a9143902e629380b8834f019403385dd0502144a07fc5e700ca019c07f419180ca019c13f40ff84fe04a205cc32d00d2019c05c40258382009404a40979476294c2238a4c810b069c0ec8b7c804b01a4031806709ae025c012883101fe2102012c097004a135c04281910922077c00180b30649064604b8be300d2019c43f89191056064448f41c180d2018c0338095012e1b2c41f8830812b000404a41bf83ba08cc10641a580c6019c2db85e903d618320c0c45b0c1903fe0ec80fe818b031404b402184da008204ac095007900860df8611098206940c0806500d20084302837907c506fe202861a830306fc0c0800107c2172406385d8837f06042ff837900ca01a41f14181830206720d2c0010129067630d81998132187a0c0c001012a135c0c0415b82b604aa036c06d0d29053e08f81cd029d012602481f0827b046408582f3077a0694559813d14f1061e19d836882f303740fc41738dd20e2432d417180021bf20afc0cd067a0ce20adc1cd0251056620883b102ea0744039852a823b2a144dd811d14d104560728114806705641fa84eb09ce14e4143847900361164019873d04b61e6a0acc15f059203ec1fa84e70a7211e439c825d0a9905565dd81590399054e00086e0829f190c186864482930c8c0f9412d85120a6c153821b025903fe26b80fe828b056c348413b835a) (q (ReplayFast.packedGroup 6 0x8f2013c26d0002009c018826b01c500c612c80dd04d605bc13682b501a602b41e78027800209b406e826b056a043412c805b01aa035c083804903560274058850901e601fc23b805700da0254013803080b7043413680dd04d60ad402d81ab095a12cc25d8097000a0fdc07c405b84b209ac27880dd04da0ad4081838f0002016c19d847700ae0cf40fb809500da07ec05a405b84da0b1c02d84cd08ae045a02fc4790f69016e278850900b609b415a80dd064e040c02f8119087e01a208cc4b9073211745e0845480bf09b41c782c700be10f408bc03d0ac2025207cc0f9022e26bc08d89c2822f037407f81270239043627880dd04d609b415a84170207107c0ca80ac81e71414149405b8a0a016c00140ef812e05e2076c1390041027e04b81f881030fd404040318062027a03cc09700f103a634a86fd00620b8a047c30b011d0336176808e81970bbc04740c9860e023a063c309011d030e1e1808e81830c0c04740bf85e6023a05dc3b9011d00860eb802081730ffc01040b789ae008205ac6fd01670c3401e40af805e04aa04fc431007a02bc01e843108ae027a057c031128a03ea01ac035038d028627782b4813f0e2c04a409b8452089c386408b8ac200f202ac14b004100f60008513007a0154347403d807a1e6c215877081030684209407388ae025202ac03d0f361dc4143805480830e6c04a403d8ee200f4010804106361a3a020c08f0142001c1a687dc807b010401e80010102144a01ec771007a099405080fd0a2500f602087c70ee21ecc0008513007a01cc011832e8083028402080070fba15ec04587b3082205641dd809e81170284003857b0fba10b4269841080831fac3b8868f015e1a3c050877109ae022c02082650135028600085130d82028404a81bb0281020604081cd0ee102be01987dc8137026c28940a5877a023a050c04d0fd5027e07982b480ab01543b8403180621bf204bc37b004101f6241802080f30754010404980f2008200ec0cd0672057c1ed4007812e143c141801d0166028400382150041007612c850f003a01f4024409784d6143c12c8527009201f41b6826d09e20f3c2ac4095812e025401082a10149026e1c482b48033006404740958ed20254345800108561bca04ac0950ed2026c3c9828709d60ff41fd809b0f260a1c20780010de6055c30782a7054a13a40608201017204645dd83ef031a000409c80790205026e04d8095812a1f6a04bc0970e6e1f843f183190ed1026e3f087e30d6a143a04bc2590f2502563f182950fc1022e2388068810f188c2af8624800b001414c4057800a015a03fc005019501ee0028b5880eb001411b406b800a185a034c00516c5019e0028b6680c70014271405f800a12f2013c0e104ea19d2010c02708b6017c010878b00be00843c3802700c611643c44063879a023a02fc26d004d00860008021004e018c01086e7028e008414386ce806311e428940218062007c01040318062017c131802680bf00c4397802706ce017c164872680bf009c05b845907de1cbc2bb872a806300c41308026806300c4144805e806300c402fc72f061a1cb2018c031044e0eb2018c657061a1962010c03100421d6401cc28700a900c622d8027811e00e43e7802700610116167808e807301343ec40278fb2008401c87cf0a4e017c16b846d05b60b1c3eb84790d6e1d7c0e7804508ae00dc5d2802712410116047800508f201145b184db0f19017e3eb84790042149c35b805f08420b543af405f80721f3c23681d2809b115c07b40458f6e1f2c064838708220e941854039804200e403787d680470b3404740218042008c343804508561d7a010c26f0041011600080210dd2098c0264023808a017c3c640218046196400080450046047c3238067004218e2033c02304c20ad202ec2d1011d008e011808e80631eb416785610fad008e011805d0062000401186e880bb1a1c011c05d077a116434282f301da008a02ec4d500ba116413080e108b6019c2a3872b079a1cba033c729027a1f3202fc459008a1e2417d878a801300240b4405d84c20004026c6c9008a1b4c373845906ae1b92025c0c100d1007e00f80c6808b09b4135875f0d0e00040b9403980021ba41cd86b680630e243af402f869a023a002c0390982137425f808f000a1174221802f1016207c3ff803110260c0c40b835308a2209c40184cb00fe118c2a287ed11fa01ac061833506da206c1958519100e083c077841e80631ffc40584c109860b8419e832b0fda01ec28a85570996200a017c4c1097e001422e8443011e00bc1a9808b098212fc002845d088600bc1a98321011e00e400284c1097e1174221802f08a200c4184805f11f6132c5df8507025900c61a9804b126225d448280bf040204ec23185450aae210c47e80c3066a0c041b68967129e0cac28c8349123601d40bb8360805f023c26084c3016a00bc02e4005898212fc22e8087006201342218045000a235445d893911e622041a7820b00cd001602580bf012e22c447688cf10ee05fc1a7809b012a04840024097812e0d3c1a3890d12de118c19a8848812f02fc04f88b510e6062404b409f817e05fc04b890d10f608040334087902a00e2018c039009a021c0188039098212fc04f80b30426083c1b7841708ba23a449a890912f22474221846303c6) (ReplayFast.packedGroup 6 0x36006800f13e6031c59e400f818203fc4fa400d967627c40648b38801711640014009800609840068535010d001e00184ed0a1201fa001c001001e02d400580030866001c01e80110656149c01d80d301ba11e411f80f1039a126c0d7874b0cf613dc1518008802300f405a80110016001c00d877d0e96024404b801700e619fa00bc00700060044005801b007a1df40488097016e003c00c874b003a04e402a8bcb0086005c38c8035038e03bc03a80b0803b001c0088003001e11bc05b806d00921064204401b80361dcc06884988037000c14385888033002c2f885e301ae1882008c00b000e004403885f10146178c298807880230da400780030022001a00bc003001e02dc237806a802308b404180f50455003e000800b0022005c3be879d0d56000c00382db0db6009403e84b1007a0374007847905f208fa00bc03d0022002c355879d000e1b6c1a5809107de0124054874a8023005c00880e8802f009c3514011802204c40038139010a0122008c01107ee0bc401e806100bd00460018457000e000c07d80bf0aaa0ec41c04003802e000c04a804d0021005e000801b0032025400e8021050e005c02d80310cd500760748018802f006c00c80030042005c35785110f69005e04a8045000e007415a80170051008600180950d461d4c022843a8037000c00b8095000e02d400d8441056a00840198752804302d401c80188037006404580190006025421580208033002c3a580010db6006c00c867e8037002c00380230036110415a809500061df400b8033808a00a6052808e8037002c00d4023812a002c02886aa8007008c019802900060a1c33d4003805200cc0018287010204a2014c00300520fdc00b800b0ef20d8a019c0230052000c01982a70a62038a014c00b0046001c04b80b700060254279803d08121584163807d038e0f4407583330179000e0348003004600a4012c3130079000e0038001016a000c0118095012e01e401e830f1736034403980248067002c33f831b0e95000e019800308e2019a014c00b000e035406e80288007008c0038017016e010400182b900a601dc01f8239020901060058047032e0b12001c00306b6123a019c001016a010434a800b0d56008c335842b0d45009e3b980d105c5006e3c7877904f5005e013800b012a005c026877c802f006c00b803900d1009e00b80238a4e009a00dc0950036008602687528037005c04a80270ee601bc01e40198452002c003823d0636037404b81f900e60ec413d878e802f006404a8033000202d4045842b0ee6007c3868057012a040406f800705060a2c146802304be0ad40cd80e1003608f411f820902b6058c11281bd011204e4213821d0092025c05c8c071812005c010408b81f21a42019c00b000e19fc3ce874b063600cc04b878f00d201ce0038229047a037407080a080a300041cd86da8047014407d82f705ea008a02dc00700e6085402d40738016001c28e8215012e07ec04d405b812e027201fc00b00021b6c14386d080330064013c09501661b0c1cd817080330144013803f0cf6032c0008019016900fe01384710002052405a403182aa0a9a013c027000e002c00080b5050e19fc09280330f1e073418d80dd01c2025c05040278016000405a8051012a1d2c33d828b01960334146877300470e5c0dc81bd0202037c04c401983c20854003800b0e96025441a8079007a0c3c29b83f909d60a9415381b907fa0362005c03104b20064005802303621cc2011c3f7004d006600583f7004e04a2005c023001601cc12c803f00320136022808a807f02dc0038223000202d40038097007a109426f81cb071611ac068830f01da0a02011c02304b200bc000809504f204aa013c0bb0821008e22b800a80331ebc39085390ea5004601787ae8017002c01e80fb002210a400383f707de048c03c40118016139a003c0110002001c371803f015e001e0038019004604a405684ff0ead00660088027004600643ab403f804e0062011c229004608f40038011004e0daa011c0070222008c0198682800f008c0268011000e09ac15a4007812a00fc02d875701ce1d4c1698011000e04a41e085a281cf149c01f405b807e03f401f8011000e0da201fc03f08ae03dc011403f807e0044018809503761acc08886b880471f2401181110fbd008e00080110ee6016c37e4011804600443e4817102a2006201fc3970129004607980110002008c29080188023008c0798069007a03e423c80e7047e13a4143828b0bc2150413980df041203c424f803f08ca0acc12180110a66154c1ac81670212139a080c21b033e0aaa07cc03d020219ea079c75700020314011868308561b8a06bc1010079008e05981710f3a1f243b9812501e61ed427d81cd056a035c01140f38ee608a407e81c30f2e12ac36140e381c604a205ec14d0041008e3e480bd00462dda071c1a10cf50276000809c81af009c3ce80dd02de04e43b9812504fa1cfc09882570df903563b98145024a13bc10a809681a71a443ce842b0ee502c620380fb017e002c01b8a7d04be0e5415a80a516a902b633d80e70ead02760fd86fc80ff01fc20f409b80021b6a03fc559058901b604b80490042071c05c835e80d3000405a4035810600d202dc027039900c612c803080af0344274403184da000405a80270136)))) (q (q (ReplayFast.packedGroup 4 0x9400d8017000e04fc011800b008a011c01580a500ca013c5778ab300b22c3a003c025003a001c0e84009803a00a40208009038e12cc25d8005001900260148009003a0c9c011837f0816029a004c01d00a2004c003c025003607e4046809f058e005c00180230016003c0818007067a05b400440138002009400e80dd027e004c011814e80a3009400e801b001a005e0128327002e0ca2025c0190096121423f873a809f02fc0528a0080970004027804b08fe00ca027c04b0002008c08f82890216029405f824e8097122c23f848d00b601441448055009e012c234405180ae064c014837300a2015c23f805d00c2030c02f4061871a039402fc0230071016e13a805788fe015c007803a80970a9c02582a480af089c23f800f00460a241d68660809705ec0254055844e0932029c18700c5014601f82b103f1005e1be81c68013005c004402b802e00aa026c017019d012600b83f2802b005c00a4047802e0eba022c0170391000e2688002808713b40014041899e000a01fc017018900f600b877a8077005c3c84039802e193201ac0170da900ce00b86d88063005c325402989aa000a013c0170d5100961e28002804709bc0014021802e150c1ee401d802e0a5a00dc585000500661308002802f09b4001401180ba157a007c45b0005) (ReplayFast.packedGroup 3 0x22006c00d0186002400680c3001e006401180110092051a004c00f0032008c00380090c7d00360028019088600fc17d8725030a0bfa003c00b000e001400681530046030c08f400d8052003400c800b004200745938013000e1a4c10b86f6800f00640108006802700640108029003a2c1c57d81ad164e07f44fa800b03c2024c29e8bbf005a012c01b8b44801b00bc0958043006600a4005811300690026330801f0071001e02584e8800b00640148005000e103c00481870006043c02680628013001c2078003016e014a002c041000e103c0e384b30976025c06d80bb07e228245a880ff000a2d4a003c009002a)) (q (ReplayFast.packedGroup 2 0x1401f8003000e002c01180ab0061000e002800f0032001c0148003001a060c17d80090e6a1c94211805d0aa209dc38f807b0d2d002617d8029001a060c001800f000e0024008803b04ea01ec0134009800a001c00482fb001e004c05587bc8027001417d8423002200fc2a8803c8023012c17f400985f6) (q (ReplayFast.packedGroup 1 0x1c00c801f0009004600c8023000e000c008865f070a1cca008c023000e000c02e8011022a18f2008c009003e001a002c0050e45003600287ba8013) (ReplayFast.packedGroup 0 0x800f00160044001800d0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19131 : (runProg 6 (evenMask 217) (s19131,get4 s19131 0) p19131).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h80 h84 h92 h93 h94 h100 h104 h107 h110 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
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
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s19131 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5976 u68 68) u82 82),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1139 7),(R Z6865 u68 68),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2431,(R Z4633 u117 117)⟩,⟨⟨Z290,(R Z6190 u88 88),Z290,Z290⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z7191 u80 80) u88 88),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2831,(R Z4994 u100 100)⟩,⟨⟨Z488,(R Z6424 u83 83),Z488,Z488⟩,⟨(R Z1817 u107 107),(R Z7561 u82 82),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3323,(R (R Z5419 u93 93) u100 100)⟩,⟨⟨(R u7 Z716 7),(R (R Z6716 u68 68) u80 80),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u121 Z2126 121),(R Z3967 u60 60),Z5612⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z6016 u68 68),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1206,Z6923,Z1206,Z1206⟩,Z2507,(R (R Z4724 u60 60) u120 120)⟩,⟨⟨(R u71 Z322 71),(R Z6252 u88 88),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1606,(R Z7244 u88 88),Z1606,Z1606⟩,(R u57 Z2947 57),(R (R Z5231 u93 93) u117 117)⟩,⟨⟨Z551,Z6492,Z551,Z551⟩,⟨Z1919,Z7663,Z1919,Z1919⟩,Z3386,(R Z5462 u60 60)⟩,⟨⟨Z774,(R (R Z6750 u68 68) u82 82),Z774,Z774⟩,(R u43 Z2196 43),Z4079,(R (R Z5690 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6080,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u92 Z1317 92),Z7005,(R u92 Z1317 92),(R u92 Z1317 92)⟩,(R Z2611 u82 82),(R Z4813 u93 93)⟩,⟨⟨(R u7 Z342 7),(R Z6320 u80 80),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u65 Z1698 65),Z7370,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z5308 u60 60) u117 117)⟩,⟨⟨Z620,Z6580,Z620,Z620⟩,⟨(R Z1975 u110 110),Z7783,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3491,(R (R Z5509 u93 93) u100 100)⟩,⟨⟨(R Z887 u20 20),(R (R Z6789 u68 68) u80 80),(R Z887 u20 20),(R Z887 u20 20)⟩,Z2255,Z4263,(R Z5779 u117 117)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z6136,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z7049,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,Z2735,(R Z4891 u120 120)⟩,⟨⟨Z452,(R Z6374 u82 82),Z452,Z452⟩,⟨(R Z1759 u100 100),(R (R Z7440 u80 80) u88 88),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u126 Z3204 126),Z5377⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z6642,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,(R u71 Z2022 71),Z3610,(R Z5566 u93 93)⟩,⟨⟨Z1076,(R (R Z6818 u68 68) u88 88),Z1076,Z1076⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z4413 u60 60) u93 93),(R (R Z5858 u60 60) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5984 u68 68),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1146 7),(R Z6878 u68 68),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2451 u127 127),(R Z4663 u120 120)⟩,⟨⟨Z295,Z6204,Z295,Z295⟩,⟨(R u63 Z1560 63),(R Z7198 u80 80),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u63 Z2839 63),(R Z5040 u60 60)⟩,⟨⟨Z499,(R Z6438 u83 83),Z499,Z499⟩,⟨Z1833,(R Z7605 u83 83),Z1833,Z1833⟩,Z3352,(R (R Z5427 u93 93) u117 117)⟩,⟨⟨(R u7 Z723 7),(R (R Z6720 u68 68) u88 88),(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3986,Z5627⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6028 u68 68),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1242 57),(R Z6937 u80 80),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u57 Z2518 57),(R Z4782 u60 60)⟩,⟨⟨(R u71 Z327 71),Z6268,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z7262,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R u121 Z2953 121),(R Z5244 u120 120)⟩,⟨⟨Z559,(R Z6504 u88 88),Z559,Z559⟩,⟨(R Z1923 u117 117),(R Z7705 u88 88),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3422,Z5482⟩,⟨⟨Z783,(R Z6756 u68 68),Z783,Z783⟩,(R u43 Z2207 43),Z4190,(R (R (R Z5705 u60 60) u100 100) u120 120)⟩⟩,⟨⟨⟨Z88,Z6098,Z88,Z88⟩,⟨Z1353,Z7016,Z1353,Z1353⟩,(R (R (R Z2634 u52 52) u59 59) u179 179),Z4832⟩,⟨⟨(R u1 Z392 1),(R Z6338 u80 80),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1714,(R (R (R Z7398 u80 80) u82 82) u83 83),Z1714,Z1714⟩,(R u121 Z3048 121),Z5319⟩,⟨⟨Z629,Z6600,Z629,Z629⟩,⟨(R u7 Z1993 7),Z7799,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3503,(R (R Z5517 u93 93) u117 117)⟩,⟨⟨(R Z942 u20 20),(R (R (R Z6795 u68 68) u82 82) u88 88),(R Z942 u20 20),(R Z942 u20 20)⟩,Z2287,Z4283,(R (R Z5786 u60 60) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6148,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z7074 u80 80),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z4901 u60 60) u120 120)⟩,⟨⟨Z462,(R Z6390 u82 82),Z462,Z462⟩,⟨(R Z1764 u100 100),(R Z7464 u80 80),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R Z5395 u60 60)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z6660,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,(R (R u104 (R Z2077 u100 100) 104) u120 120),Z3661,(R (R Z5575 u60 60) u93 93)⟩,⟨⟨Z1088,(R (R Z6832 u68 68) u88 88),Z1088,Z1088⟩,(R Z2342 u110 110),Z4447,(R (R Z5866 u60 60) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5996 u68 68),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1171 71),(R Z6903 u82 82),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z4687 u60 60)⟩,⟨⟨(R u7 Z306 7),Z6220,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u63 Z1566 63),(R Z7208 u82 82),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z5054 u60 60) u120 120)⟩,⟨⟨(R Z541 u107 107),(R Z6452 u88 88),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1879,(R Z7615 u83 83),Z1879,Z1879⟩,Z3372,Z5435⟩,⟨⟨(R u71 Z746 71),(R Z6727 u68 68),(R u71 Z746 71),(R u71 Z746 71)⟩,Z2166,Z4022,(R Z5640 u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6056,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u57 Z1254 57),(R Z6943 u80 80),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u121 Z2548 121),(R Z4796 u120 120)⟩,⟨⟨(R u71 Z331 71),(R (R Z6294 u80 80) u82 82),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u1 Z1663 1),Z7272,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2958 121),Z5271⟩,⟨⟨Z576,(R Z6518 u88 88),Z576,Z576⟩,⟨(R u104 Z1951 104),(R Z7714 u88 88),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3443,(R Z5492 u60 60)⟩,⟨⟨(R u1 Z823 1),(R (R Z6764 u68 68) u80 80),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2242,(R Z4199 u93 93),(R Z5741 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6108,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u92 Z1373 92),Z7031,(R u92 Z1373 92),(R u92 Z1373 92)⟩,(R u116 Z2645 116),(R (R Z4846 u100 100) u120 120)⟩,⟨⟨(R u65 Z415 65),(R (R Z6352 u82 82) u83 83),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1726,(R (R Z7404 u80 80) u82 82),Z1726,Z1726⟩,(R u116 (R u92 Z3115 92) 116),(R (R Z5338 u60 60) u93 93)⟩,⟨⟨(R Z649 u93 93),Z6616,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z7812,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3521,(R (R (R Z5530 u60 60) u93 93) u100 100)⟩,⟨⟨Z1034,(R (R Z6802 u68 68) u82 82),Z1034,Z1034⟩,(R (R Z2293 u100 100) u107 107),(R Z4315 u93 93),(R Z5828 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6172,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u92 Z1443 92),Z7141,(R u92 Z1443 92),(R u92 Z1443 92)⟩,(R u126 Z2818 126),Z4953⟩,⟨⟨Z476,(R Z6404 u83 83),Z476,Z476⟩,⟨Z1771,(R Z7471 u80 80),Z1771,Z1771⟩,(R u126 Z3306 126),(R Z5401 u60 60)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z6672,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,(R (R u104 (R Z2082 u100 100) 104) u120 120),Z3823,(R (R (R Z5582 u60 60) u93 93) u117 117)⟩,⟨⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R Z6848 u68 68),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,(R u43 Z2402 43),(R Z4464 u60 60),(R Z5958 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6004 u68 68),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1198,Z6910,Z1198,Z1198⟩,Z2486,(R (R Z4711 u117 117) u120 120)⟩,⟨⟨(R u7 Z317 7),(R Z6236 u80 80),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z7223 u83 83),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),(R Z5220 u60 60)⟩,⟨⟨Z546,Z6472,Z546,Z546⟩,⟨Z1897,Z7656,Z1897,Z1897⟩,Z3378,(R Z5441 u60 60)⟩,⟨⟨(R Z754 u80 80),(R Z6741 u68 68),(R Z754 u80 80),(R Z754 u80 80)⟩,(R Z2185 u110 110),Z4055,(R (R Z5647 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6070,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1288,(R Z6964 u83 83),Z1288,Z1288⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4805⟩,⟨⟨(R u7 Z336 7),(R Z6304 u80 80),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u1 Z1678 1),(R (R Z7293 u80 80) u82 82),(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u121 Z2962 121),(R Z5296 u60 60)⟩,⟨⟨Z599,(R Z6530 u88 88),Z599,Z599⟩,⟨Z1960,Z7769,Z1960,Z1960⟩,Z3471,(R Z5499 u117 117)⟩,⟨⟨Z873,(R (R Z6784 u68 68) u80 80),Z873,Z873⟩,(R u43 Z2247 43),(R Z4239 u117 117),(R Z5772 u60 60)⟩⟩,⟨⟨⟨Z159,Z6124,Z159,Z159⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z7040 u83 83),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,(R u116 (R u84 Z2701 84) 116),(R Z4880 u120 120)⟩,⟨⟨(R u65 Z430 65),(R Z6366 u82 82),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1746,(R (R Z7416 u80 80) u83 83),Z1746,Z1746⟩,(R u126 Z3195 126),(R Z5349 u120 120)⟩,⟨⟨Z653,Z6628,Z653,Z653⟩,(R u71 Z2016 71),Z3547,(R Z5560 u93 93)⟩,⟨⟨(R Z1072 u117 117),(R (R Z6811 u68 68) u83 83),(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2310,(R Z4391 u93 93),(R (R Z5835 u60 60) u120 120)⟩⟩,⟨⟨⟨Z269,(R Z6180 u82 82),Z269,Z269⟩,⟨Z1464,Z7154,Z1464,Z1464⟩,(R u63 Z2827 63),(R (R Z4967 u93 93) u100 100)⟩,⟨⟨Z484,(R Z6416 u83 83),Z484,Z484⟩,⟨Z1788,(R Z7531 u82 82),Z1788,Z1788⟩,Z3319,(R (R Z5412 u117 117) u120 120)⟩,⟨⟨(R u7 Z707 7),Z6706,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u57 (R u43 Z2095 43) 57),Z3895,(R (R Z5596 u60 60) u100 100)⟩,⟨⟨Z1129,(R Z6857 u68 68),Z1129,Z1129⟩,(R u63 Z2415 63),(R Z4539 u117 117),(R Z5968 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5978 u68 68) u83 83),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1141 7),(R Z6866 u68 68),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2448 u107 107) u127 127),(R Z4642 u60 60)⟩,⟨⟨Z291,(R Z6192 u88 88),Z291,Z291⟩,⟨Z1553,(R Z7193 u80 80),Z1553,Z1553⟩,(R u63 Z2833 63),(R Z5019 u60 60)⟩,⟨⟨Z490,(R Z6428 u83 83),Z490,Z490⟩,⟨Z1820,(R (R Z7581 u83 83) u88 88),Z1820,Z1820⟩,Z3325,(R Z5423 u93 93)⟩,⟨⟨(R u7 Z719 7),(R (R Z6717 u68 68) u82 82),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u121 Z2128 121),Z3974,(R Z5614 u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z6018 u68 68),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1207 u20 20),Z6925,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u57 Z2509 57),Z4745⟩,⟨⟨(R u71 Z324 71),Z6260,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1614,Z7257,Z1614,Z1614⟩,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R Z5233 u60 60) u93 93)⟩,⟨⟨Z553,(R Z6498 u88 88),Z553,Z553⟩,⟨(R Z1920 u117 117),(R Z7697 u88 88),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3388,Z5468⟩,⟨⟨Z777,(R (R Z6751 u68 68) u83 83),Z777,Z777⟩,(R u43 Z2198 43),Z4082,(R (R Z5691 u60 60) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6086,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1339 u82 82) u94 94),Z7009,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,Z2613,(R (R Z4822 u93 93) u117 117)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z6324 u80 80),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u65 Z1700 65),Z7379,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5310 u60 60) u120 120)⟩,⟨⟨Z621,Z6586,Z621,Z621⟩,⟨Z1977,Z7791,Z1977,Z1977⟩,Z3498,(R Z5513 u93 93)⟩,⟨⟨Z928,(R (R Z6790 u68 68) u80 80),Z928,Z928⟩,Z2257,(R Z4266 u100 100),(R Z5780 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6138,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u92 Z1430 92),Z7059,(R u92 Z1430 92),(R u92 Z1430 92)⟩,Z2738,(R Z4892 u60 60)⟩,⟨⟨Z453,(R Z6376 u82 82),Z453,Z453⟩,⟨(R Z1760 u100 100),(R (R Z7441 u80 80) u88 88),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z5380 u60 60)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z6644,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,(R u71 Z2023 71),Z3642,(R Z5567 u93 93)⟩,⟨⟨Z1077,(R Z6822 u68 68),Z1077,Z1077⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z4416 u60 60) u93 93),(R (R Z5860 u60 60) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5986 u68 68) u88 88),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1148 7),Z6884,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2452 u107 107) u127 127),(R Z4679 u117 117)⟩,⟨⟨Z296,Z6206,Z296,Z296⟩,⟨(R u63 Z1562 63),(R Z7203 u82 82),(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R u63 Z2842 63),(R Z5045 u60 60)⟩,⟨⟨(R u43 Z503 43),(R Z6440 u83 83),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R (R (R Z1839 u40 40) u52 52) u164 164),(R Z7608 u83 83),(R (R (R Z1839 u40 40) u52 52) u164 164),(R (R (R Z1839 u40 40) u52 52) u164 164)⟩,Z3353,(R (R Z5428 u93 93) u120 120)⟩,⟨⟨(R u7 Z725 7),(R Z6723 u68 68),(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z3995 u93 93),(R Z5629 u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6044 u80 80),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 Z1244 57),(R Z6938 u80 80),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u121 Z2541 121),Z4784⟩,⟨⟨(R u71 Z328 71),Z6272,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z7265,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R u121 Z2954 121),(R Z5245 u60 60)⟩,⟨⟨Z561,(R Z6506 u88 88),Z561,Z561⟩,⟨Z1924,(R Z7708 u88 88),Z1924,Z1924⟩,Z3425,Z5483⟩,⟨⟨Z811,(R Z6757 u68 68),Z811,Z811⟩,(R (R (R u43 Z2210 43) u59 59) u171 171),Z4191,(R Z5715 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6100,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1358,Z7018,Z1358,Z1358⟩,(R u116 Z2640 116),Z4833⟩,⟨⟨(R u1 Z398 1),(R Z6340 u80 80),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1718,(R (R (R Z7400 u80 80) u82 82) u88 88),Z1718,Z1718⟩,(R u121 Z3059 121),(R Z5323 u117 117)⟩,⟨⟨Z632,Z6602,Z632,Z632⟩,⟨(R u7 Z1995 7),Z7800,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3505,(R (R Z5519 u60 60) u93 93)⟩,⟨⟨Z1023,(R (R Z6798 u68 68) u82 82),Z1023,Z1023⟩,(R (R Z2289 u100 100) u107 107),Z4291,(R Z5821 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6158,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z7075 u80 80),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4935 u60 60)⟩,⟨⟨Z470,(R Z6392 u82 82),Z470,Z470⟩,⟨Z1765,(R Z7465 u80 80),Z1765,Z1765⟩,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z5397⟩,⟨⟨Z683,Z6662,Z683,Z683⟩,(R u104 (R Z2078 u100 100) 104),Z3663,(R (R Z5577 u93 93) u117 117)⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z6833 u68 68) u88 88),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R Z2344 u110 110),(R Z4455 u117 117),(R (R (R Z5869 u60 60) u117 117) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5998 u68 68),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1175 71),Z6905,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z4695 u117 117)⟩,⟨⟨(R u7 Z314 7),Z6222,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1574,(R Z7211 u82 82),Z1574,Z1574⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),Z5203⟩,⟨⟨(R Z543 u107 107),Z6460,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1885,(R Z7627 u83 83),Z1885,Z1885⟩,Z3373,Z5436⟩,⟨⟨(R u71 Z748 71),(R Z6728 u68 68),(R u71 Z748 71),(R u71 Z748 71)⟩,Z2171,Z4026,(R Z5641 u60 60)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6058 u88 88),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1270 121),(R Z6952 u82 82),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2560,(R Z4797 u60 60)⟩,⟨⟨(R u71 Z332 71),(R (R Z6296 u80 80) u82 82),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u1 Z1666 1),Z7274,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2959 121),(R Z5275 u60 60)⟩,⟨⟨(R u92 Z582 92),(R Z6520 u88 88),(R u92 Z582 92),(R u92 Z582 92)⟩,⟨(R u104 Z1953 104),(R Z7715 u88 88),(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z3446,Z5494⟩,⟨⟨(R u65 Z854 65),(R (R (R Z6779 u68 68) u80 80) u82 82),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u43 Z2243 43),Z4203,(R (R Z5748 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6112 u80 80),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1393 u83 83),Z7035,(R Z1393 u83 83),(R Z1393 u83 83)⟩,(R u116 Z2647 116),(R (R Z4847 u60 60) u100 100)⟩,⟨⟨(R u65 Z418 65),(R Z6356 u82 82),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1729,(R (R Z7407 u80 80) u82 82),Z1729,Z1729⟩,(R u92 Z3116 92),Z5344⟩,⟨⟨(R Z650 u93 93),Z6618,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z7827,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3524,(R (R Z5540 u60 60) u93 93)⟩,⟨⟨Z1044,(R (R Z6806 u68 68) u83 83),Z1044,Z1044⟩,(R Z2294 u100 100),Z4319,(R Z5829 u120 120)⟩⟩,⟨⟨⟨Z247,(R Z6174 u80 80),Z247,Z247⟩,⟨Z1458,Z7145,Z1458,Z1458⟩,(R (R Z2821 u117 117) u120 120),Z4958⟩,⟨⟨Z479,(R (R Z6406 u83 83) u88 88),Z479,Z479⟩,⟨(R u43 Z1773 43),(R Z7483 u80 80),(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R (R Z3315 u120 120) u127 127),(R Z5406 u60 60)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z6690,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z2083,Z3854,(R (R (R Z5584 u60 60) u93 93) u120 120)⟩,⟨⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R Z6849 u68 68),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,(R u63 Z2404 63),(R Z4490 u100 100),(R Z5960 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6006 u68 68),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1202,Z6913,Z1202,Z1202⟩,(R u104 Z2488 104),(R (R Z4715 u60 60) u117 117)⟩,⟨⟨(R u71 Z319 71),(R Z6240 u82 82),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z7227 u88 88),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z5222 u93 93)⟩,⟨⟨Z547,Z6478,Z547,Z547⟩,⟨Z1899,Z7657,Z1899,Z1899⟩,Z3382,(R (R Z5451 u100 100) u120 120)⟩,⟨⟨Z770,(R Z6744 u68 68),Z770,Z770⟩,(R Z2187 u110 110),Z4058,(R (R Z5648 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6072,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6968 u83 83),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z4807⟩,⟨⟨(R u7 Z337 7),(R (R Z6306 u80 80) u88 88),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u65 Z1689 65),(R Z7298 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2963 121),(R Z5303 u117 117)⟩,⟨⟨Z609,(R Z6532 u88 88),Z609,Z609⟩,⟨(R u104 Z1962 104),Z7772,(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z3472,(R (R Z5503 u117 117) u120 120)⟩,⟨⟨Z882,(R (R Z6785 u68 68) u80 80),Z882,Z882⟩,(R u43 Z2249 43),(R Z4240 u117 117),Z5774⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z6126 u88 88),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u92 Z1426 92),(R Z7042 u88 88),(R u92 Z1426 92),(R u92 Z1426 92)⟩,(R u116 (R u84 Z2707 84) 116),(R Z4881 u60 60)⟩,⟨⟨(R u65 Z431 65),(R Z6368 u82 82),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1755,(R (R Z7420 u80 80) u83 83),Z1755,Z1755⟩,(R u126 Z3197 126),(R Z5350 u60 60)⟩,⟨⟨Z654,Z6632,Z654,Z654⟩,(R u71 Z2018 71),Z3548,(R Z5561 u93 93)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R (R Z6812 u68 68) u83 83),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,Z2313,(R Z4392 u93 93),(R Z5841 u60 60)⟩⟩,⟨⟨⟨Z270,(R Z6182 u83 83),Z270,Z270⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z7155,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,Z2828,(R (R Z4977 u60 60) u93 93)⟩,⟨⟨Z485,(R Z6418 u83 83),Z485,Z485⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z7535 u82 82),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z3320,(R (R Z5413 u60 60) u117 117)⟩,⟨⟨(R u7 Z710 7),Z6708,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u121 Z2115 121),Z3907,(R Z5605 u120 120)⟩,⟨⟨(R u7 Z1132 7),(R Z6859 u68 68),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u63 (R u43 Z2418 43) 63),(R Z4543 u120 120),(R (R Z5970 u68 68) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5980 u68 68) u83 83),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1143 7),(R Z6870 u68 68),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2449 u107 107),(R Z4643 u60 60)⟩,⟨⟨Z293,Z6200,Z293,Z293⟩,⟨Z1554,(R Z7194 u80 80),Z1554,Z1554⟩,(R u63 Z2836 63),Z5031⟩,⟨⟨Z491,(R Z6434 u83 83),Z491,Z491⟩,⟨Z1822,(R Z7597 u83 83),Z1822,Z1822⟩,Z3326,(R Z5424 u93 93)⟩,⟨⟨(R u7 Z720 7),(R (R Z6718 u68 68) u83 83),(R u7 Z720 7),(R u7 Z720 7)⟩,Z2136,Z3982,(R Z5615 u60 60)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6020 u68 68),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1235,(R (R Z6933 u80 80) u83 83),Z1235,Z1235⟩,(R u57 Z2512 57),Z4746⟩,⟨⟨(R u71 Z325 71),Z6264,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z7258,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R u121 Z2949 121),Z5239⟩,⟨⟨Z555,(R Z6500 u88 88),Z555,Z555⟩,⟨(R Z1921 u117 117),(R Z7699 u88 88),(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3413,(R Z5470 u120 120)⟩,⟨⟨Z779,(R (R Z6753 u68 68) u88 88),Z779,Z779⟩,(R u43 Z2200 43),(R Z4107 u117 117),(R (R Z5698 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6090,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1341,Z7012,Z1341,Z1341⟩,Z2626,(R (R Z4823 u93 93) u120 120)⟩,⟨⟨Z387,(R Z6328 u80 80),Z387,Z387⟩,⟨(R u65 Z1701 65),Z7380,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 (R u121 Z2998 121) 126),(R Z5313 u93 93)⟩,⟨⟨Z623,Z6588,Z623,Z623⟩,⟨(R u7 Z1990 7),Z7793,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3500,(R Z5514 u93 93)⟩,⟨⟨(R Z938 u20 20),(R (R (R Z6793 u68 68) u82 82) u83 83),(R Z938 u20 20),(R Z938 u20 20)⟩,Z2280,Z4271,(R (R Z5783 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6142,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z7061,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4894 u117 117)⟩,⟨⟨Z456,(R Z6380 u82 82),Z456,Z456⟩,⟨(R Z1761 u100 100),(R Z7457 u80 80),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u63 Z3231 63),Z5392⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z6652,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,(R u104 Z2058 104),Z3645,(R (R Z5569 u93 93) u120 120)⟩,⟨⟨Z1079,(R Z6826 u68 68),Z1079,Z1079⟩,Z2334,(R Z4422 u100 100),(R (R Z5863 u117 117) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5988 u68 68) u88 88),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1149 7),Z6892,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2453 u107 107) u127 127),(R Z4683 u120 120)⟩,⟨⟨Z297,Z6208,Z297,Z297⟩,⟨(R u63 Z1563 63),(R (R Z7204 u82 82) u88 88),(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R u63 Z2843 63),(R Z5047 u117 117)⟩,⟨⟨Z514,(R Z6446 u83 83),Z514,Z514⟩,⟨(R (R (R Z1844 u40 40) u52 52) u164 164),(R Z7609 u83 83),(R (R (R Z1844 u40 40) u52 52) u164 164),(R (R (R Z1844 u40 40) u52 52) u164 164)⟩,Z3355,(R (R Z5429 u60 60) u93 93)⟩,⟨⟨(R u71 Z742 71),(R Z6724 u68 68),(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z4002 u100 100),(R Z5630 u60 60)⟩⟩,⟨⟨⟨Z35,(R Z6048 u82 82),Z35,Z35⟩,⟨(R u57 Z1245 57),(R Z6939 u80 80),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u121 Z2542 121),Z4786⟩,⟨⟨(R u71 Z329 71),Z6284,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u94 94),Z7268,(R (R (R Z1656 u80 80) u88 88) u94 94),(R (R (R Z1656 u80 80) u88 88) u94 94)⟩,(R u121 Z2956 121),(R (R Z5256 u60 60) u100 100)⟩,⟨⟨Z564,(R Z6508 u88 88),Z564,Z564⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z7709 u88 88),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,Z3427,(R Z5484 u117 117)⟩,⟨⟨(R u1 Z814 1),(R Z6760 u68 68),(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R (R u43 Z2212 43) u59 59) u171 171),Z4194,(R Z5730 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6102,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z7019,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,(R u116 Z2642 116),(R Z4835 u120 120)⟩,⟨⟨(R u1 Z404 1),(R Z6348 u80 80),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1723,(R (R Z7402 u80 80) u82 82),Z1723,Z1723⟩,(R (R Z3069 u107 107) u127 127),(R Z5327 u93 93)⟩,⟨⟨(R Z646 u93 93),Z6604,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u7 Z1996 7),Z7802,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3517,(R (R Z5525 u93 93) u100 100)⟩,⟨⟨Z1025,(R (R Z6799 u68 68) u82 82),Z1025,Z1025⟩,(R (R Z2290 u100 100) u107 107),(R Z4299 u117 117),Z5823⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6160,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z7078 u80 80),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,(R u126 Z2815 126),(R Z4950 u60 60)⟩,⟨⟨Z472,(R Z6398 u82 82),Z472,Z472⟩,⟨(R u43 Z1767 43),(R Z7468 u80 80),(R u43 Z1767 43),(R u43 Z1767 43)⟩,(R u126 Z3302 126),Z5398⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z6664,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,(R (R u104 (R Z2079 u100 100) 104) u120 120),Z3756,(R (R Z5578 u93 93) u120 120)⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z6835 u68 68) u88 88),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R Z2346 u110 110),(R Z4459 u120 120),(R Z5954 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6000 u68 68),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1177 u83 83) u88 88),(R Z6906 u88 88),(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z4699 u120 120)⟩,⟨⟨(R u7 Z315 7),Z6224,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1600 u93 93),(R Z7219 u83 83),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z5206 u60 60)⟩,⟨⟨(R Z544 u107 107),Z6464,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1893,(R Z7636 u88 88),Z1893,Z1893⟩,Z3375,Z5438⟩,⟨⟨(R u71 Z749 71),(R Z6731 u68 68),(R u71 Z749 71),(R u71 Z749 71)⟩,Z2177,Z4030,(R Z5643 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6060 u88 88),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1271 121),(R Z6959 u83 83),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z4799 u93 93)⟩,⟨⟨(R u71 Z333 71),(R (R Z6298 u80 80) u83 83),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u1 Z1672 1),Z7275,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2960 121),(R Z5288 u117 117)⟩,⟨⟨(R u92 Z588 92),(R Z6522 u88 88),(R u92 Z588 92),(R u92 Z588 92)⟩,⟨(R u104 Z1954 104),(R Z7727 u88 88),(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3469,(R Z5496 u120 120)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z6780 u68 68) u80 80) u83 83),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u43 Z2244 43),(R Z4206 u100 100),(R (R Z5750 u60 60) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z6118 u83 83),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z7038 u80 80),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,(R Z2665 u83 83),(R Z4866 u60 60)⟩,⟨⟨(R u65 Z424 65),(R (R Z6358 u82 82) u88 88),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1743,(R (R (R Z7412 u80 80) u83 83) u88 88),Z1743,Z1743⟩,(R u116 (R u92 Z3117 92) 116),Z5347⟩,⟨⟨(R Z651 u93 93),Z6620,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z7829,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3545,(R Z5545 u93 93)⟩,⟨⟨Z1046,(R (R (R Z6807 u68 68) u83 83) u88 88),Z1046,Z1046⟩,Z2295,(R Z4371 u93 93),(R (R Z5832 u117 117) u120 120)⟩⟩,⟨⟨⟨Z267,(R Z6176 u80 80),Z267,Z267⟩,⟨Z1459,Z7148,Z1459,Z1459⟩,Z2825,(R Z4964 u60 60)⟩,⟨⟨Z481,(R (R Z6408 u83 83) u88 88),Z481,Z481⟩,⟨(R u43 Z1779 43),(R (R Z7494 u82 82) u83 83),(R u43 Z1779 43),(R u43 Z1779 43)⟩,Z3317,(R Z5408 u117 117)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z6698,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,(R u57 (R u43 Z2086 43) 57),Z3866,(R Z5588 u100 100)⟩,⟨⟨(R (R Z1126 u88 88) u94 94),(R Z6852 u68 68),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,(R u63 (R u43 Z2407 43) 63),(R Z4494 u100 100),(R Z5962 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6008 u68 68),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1203 u20 20),Z6916,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u104 Z2497 104),(R (R Z4716 u60 60) u117 117)⟩,⟨⟨(R u71 Z320 71),(R Z6244 u83 83),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1604 u127 127),(R Z7240 u88 88),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R Z5223 u93 93) u100 100)⟩,⟨⟨Z548,Z6482,Z548,Z548⟩,⟨Z1902,Z7659,Z1902,Z1902⟩,Z3384,(R (R Z5452 u60 60) u100 100)⟩,⟨⟨Z771,(R Z6745 u68 68),Z771,Z771⟩,(R Z2188 u110 110),Z4071,(R (R Z5650 u60 60) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6074,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6989 u88 88),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u116 Z2589 116),Z4808⟩,⟨⟨(R u7 Z339 7),(R (R Z6308 u80 80) u88 88),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1692 65),(R Z7300 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2964 121),(R Z5304 u120 120)⟩,⟨⟨Z615,Z6572,Z615,Z615⟩,⟨(R u104 Z1963 104),Z7778,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3488,(R (R Z5504 u60 60) u117 117)⟩,⟨⟨Z884,(R (R Z6786 u68 68) u80 80),Z884,Z884⟩,(R u43 Z2251 43),(R Z4243 u120 120),(R Z5776 u120 120)⟩⟩,⟨⟨⟨Z163,(R Z6128 u88 88),Z163,Z163⟩,⟨(R u92 Z1427 92),Z7045,(R u92 Z1427 92),(R u92 Z1427 92)⟩,(R (R u116 (R Z2713 u100 100) 116) u120 120),(R Z4887 u60 60)⟩,⟨⟨Z440,(R Z6370 u82 82),Z440,Z440⟩,⟨Z1756,(R Z7431 u80 80),Z1756,Z1756⟩,(R u126 Z3200 126),(R Z5356 u100 100)⟩,⟨⟨Z657,Z6638,Z657,Z657⟩,(R u71 Z2019 71),Z3550,(R (R Z5562 u93 93) u117 117)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R Z6814 u68 68) u83 83),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z4407 u93 93) u117 117),(R (R Z5848 u60 60) u117 117)⟩⟩,⟨⟨⟨Z287,(R Z6184 u83 83),Z287,Z287⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z7157,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2829,(R Z4979 u100 100)⟩,⟨⟨Z486,(R Z6420 u83 83),Z486,Z486⟩,⟨(R Z1814 u100 100),(R Z7543 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z3321,(R (R Z5415 u60 60) u120 120)⟩,⟨⟨(R u7 Z713 7),(R Z6714 u68 68),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u121 Z2117 121),Z3931,(R Z5606 u60 60)⟩,⟨⟨(R u7 Z1135 7),(R Z6860 u68 68),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u63 (R u43 Z2420 43) 63),Z4622,(R (R Z5972 u68 68) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5982 u68 68),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1145 7),(R Z6871 u68 68),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2450 u107 107) u127 127),(R Z4659 u117 117)⟩,⟨⟨Z294,Z6202,Z294,Z294⟩,⟨(R u63 Z1557 63),(R Z7195 u80 80),(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2837,(R Z5034 u60 60)⟩,⟨⟨Z493,(R Z6436 u83 83),Z493,Z493⟩,⟨Z1827,(R Z7601 u83 83),Z1827,Z1827⟩,Z3351,(R Z5426 u93 93)⟩,⟨⟨(R u7 Z722 7),(R Z6719 u68 68),(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3983,Z5626⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6026 u68 68),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1239 57),(R (R Z6935 u80 80) u88 88),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u57 Z2515 57),(R Z4749 u60 60)⟩,⟨⟨(R u71 Z326 71),Z6266,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z7261,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R u121 Z2952 121),(R Z5243 u117 117)⟩,⟨⟨Z557,(R Z6502 u88 88),Z557,Z557⟩,⟨(R Z1922 u117 117),(R Z7701 u88 88),(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3415,Z5481⟩,⟨⟨Z780,(R Z6755 u68 68),Z780,Z780⟩,(R u43 Z2202 43),(R Z4111 u120 120),(R (R (R Z5703 u60 60) u100 100) u117 117)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z6092,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1352,Z7013,Z1352,Z1352⟩,Z2632,Z4830⟩,⟨⟨(R u1 Z389 1),(R Z6336 u80 80),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1712,Z7396,Z1712,Z1712⟩,(R u121 Z3046 121),Z5314⟩,⟨⟨Z625,Z6592,Z625,Z625⟩,⟨(R u7 Z1992 7),Z7797,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3501,(R Z5516 u93 93)⟩,⟨⟨(R Z940 u20 20),(R (R Z6794 u68 68) u82 82),(R Z940 u20 20),(R Z940 u20 20)⟩,Z2281,Z4274,(R (R Z5784 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6144,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z7073 u80 80),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z4899 u60 60) u117 117)⟩,⟨⟨Z459,(R Z6386 u82 82),Z459,Z459⟩,⟨(R Z1762 u100 100),(R Z7461 u80 80),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R Z5394 u120 120)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z6658,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,(R u104 Z2071 104),Z3649,(R (R Z5570 u60 60) u93 93)⟩,⟨⟨Z1082,(R (R Z6831 u68 68) u88 88),Z1082,Z1082⟩,Z2339,Z4443,(R (R Z5864 u60 60) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5994 u68 68),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1169 71),Z6894,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2454,(R Z4685 u60 60)⟩,⟨⟨(R u7 Z304 7),Z6212,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1564,(R Z7207 u82 82),Z1564,Z1564⟩,Z2848,(R (R Z5052 u60 60) u117 117)⟩,⟨⟨Z540,(R Z6448 u83 83),Z540,Z540⟩,⟨Z1871,(R Z7614 u83 83),Z1871,Z1871⟩,Z3357,(R Z5431 u100 100)⟩,⟨⟨(R u71 Z745 71),(R Z6725 u68 68),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2164,Z4010,(R Z5636 u60 60)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6052 u83 83),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1248 57),(R Z6942 u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u121 Z2547 121),Z4794⟩,⟨⟨(R u71 Z330 71),Z6292,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1659,Z7269,Z1659,Z1659⟩,(R u121 Z2957 121),(R Z5266 u60 60)⟩,⟨⟨(R u92 Z575 92),(R Z6512 u88 88),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z7712 u88 88),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,Z3428,(R Z5485 u120 120)⟩,⟨⟨(R u1 Z817 1),(R Z6761 u68 68),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R (R u43 Z2213 43) u59 59) u171 171),Z4195,(R Z5736 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6104,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z7021,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,(R u116 Z2644 116),(R Z4836 u60 60)⟩,⟨⟨(R u1 Z405 1),(R (R Z6350 u82 82) u83 83),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1724,(R (R Z7403 u80 80) u82 82),Z1724,Z1724⟩,(R u116 (R u92 Z3106 92) 116),(R Z5332 u93 93)⟩,⟨⟨Z647,Z6614,Z647,Z647⟩,⟨(R u7 Z1997 7),Z7804,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3519,(R (R (R Z5529 u93 93) u100 100) u120 120)⟩,⟨⟨Z1032,(R (R Z6800 u68 68) u82 82),Z1032,Z1032⟩,(R (R Z2292 u100 100) u107 107),(R Z4303 u120 120),(R Z5826 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6168,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z7100 u83 83),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,(R u126 Z2816 126),(R Z4952 u93 93)⟩,⟨⟨Z473,(R Z6400 u82 82),Z473,Z473⟩,⟨(R u43 Z1770 43),(R Z7470 u80 80),(R u43 Z1770 43),(R u43 Z1770 43)⟩,(R u126 Z3303 126),(R Z5400 u120 120)⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z6670,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,(R (R u104 (R Z2081 u100 100) 104) u120 120),Z3821,(R (R (R Z5581 u93 93) u117 117) u120 120)⟩,⟨⟨Z1112,(R (R Z6836 u68 68) u88 88),Z1112,Z1112⟩,Z2401,(R Z4462 u60 60),(R Z5956 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6002 u68 68),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1197,Z6909,Z1197,Z1197⟩,(R u104 Z2485 104),(R (R Z4709 u117 117) u120 120)⟩,⟨⟨(R u7 Z316 7),Z6232,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z7220 u83 83),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R (R Z2877 u117 117) u127 127),(R Z5219 u120 120)⟩,⟨⟨(R Z545 u107 107),Z6468,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1894,(R Z7640 u88 88),Z1894,Z1894⟩,Z3376,(R Z5439 u117 117)⟩,⟨⟨(R u71 Z751 71),(R (R Z6733 u68 68) u80 80),(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z2183 u110 110),(R Z4042 u60 60),(R Z5644 u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6068,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1276 121),(R Z6962 u83 83),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z4800⟩,⟨⟨(R u7 Z335 7),(R (R Z6300 u80 80) u83 83),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u1 Z1677 1),Z7287,(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u121 Z2961 121),(R Z5290 u60 60)⟩,⟨⟨(R (R Z594 u68 68) u80 80),(R Z6524 u88 88),(R (R Z594 u68 68) u80 80),(R (R Z594 u68 68) u80 80)⟩,⟨Z1957,(R Z7729 u88 88),Z1957,Z1957⟩,Z3470,(R Z5497 u60 60)⟩,⟨⟨(R (R Z859 u82 82) u83 83),(R (R (R Z6782 u68 68) u80 80) u88 88),(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,(R u43 Z2246 43),Z4231,(R Z5766 u60 60)⟩⟩,⟨⟨⟨Z156,(R Z6120 u83 83),Z156,Z156⟩,⟨(R u92 Z1423 92),(R Z7039 u82 82),(R u92 Z1423 92),(R u92 Z1423 92)⟩,(R u116 (R u84 Z2696 84) 116),(R Z4879 u117 117)⟩,⟨⟨(R u65 Z428 65),(R (R Z6360 u82 82) u88 88),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1744,(R (R Z7415 u80 80) u83 83),Z1744,Z1744⟩,(R u126 (R u121 Z3156 121) 126),(R Z5348 u117 117)⟩,⟨⟨Z652,Z6626,Z652,Z652⟩,⟨(R u104 (R u71 Z2013 71) 104),Z7837,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z3546,(R (R Z5549 u60 60) u93 93)⟩,⟨⟨Z1049,(R (R Z6810 u68 68) u83 83),Z1049,Z1049⟩,Z2306,(R Z4390 u93 93),(R (R Z5833 u60 60) u117 117)⟩⟩,⟨⟨⟨Z268,(R Z6178 u82 82),Z268,Z268⟩,⟨Z1461,Z7149,Z1461,Z1461⟩,Z2826,(R Z4966 u93 93)⟩,⟨⟨Z483,(R Z6414 u83 83),Z483,Z483⟩,⟨(R u43 Z1782 43),(R Z7505 u82 82),(R u43 Z1782 43),(R u43 Z1782 43)⟩,Z3318,(R Z5409 u120 120)⟩,⟨⟨Z705,Z6700,Z705,Z705⟩,(R u57 Z2089 57),Z3868,(R (R Z5595 u100 100) u120 120)⟩,⟨⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R Z6856 u68 68),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,(R u63 (R u43 Z2413 43) 63),(R (R Z4506 u60 60) u100 100),(R Z5964 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6014 u68 68),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1205 u20 20),Z6920,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R (R Z2503 u80 80) u110 110),(R (R Z4723 u60 60) u120 120)⟩,⟨⟨(R u71 Z321 71),Z6248,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z7241 u88 88),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R u57 Z2946 57),(R Z5227 u93 93)⟩,⟨⟨Z550,Z6484,Z550,Z550⟩,⟨Z1908,Z7660,Z1908,Z1908⟩,Z3385,(R Z5461 u120 120)⟩,⟨⟨Z772,(R (R Z6749 u68 68) u80 80),Z772,Z772⟩,(R u43 Z2194 43),(R Z4074 u100 100),(R (R Z5670 u60 60) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6076,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z7002,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R u116 Z2598 116),(R Z4810 u120 120)⟩,⟨⟨(R u7 Z340 7),(R Z6316 u80 80),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1694 65),(R Z7329 u83 83),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5307 u117 117) u120 120)⟩,⟨⟨Z618,Z6576,Z618,Z618⟩,⟨(R u104 Z1966 104),Z7779,(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3489,(R (R Z5506 u60 60) u120 120)⟩,⟨⟨(R Z885 u20 20),(R (R Z6787 u68 68) u80 80),(R Z885 u20 20),(R Z885 u20 20)⟩,Z2253,(R Z4248 u60 60),(R Z5777 u60 60)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z6134,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z7046,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,Z2731,Z4889⟩,⟨⟨Z446,(R Z6372 u82 82),Z446,Z446⟩,⟨Z1758,(R (R Z7437 u80 80) u88 88),Z1758,Z1758⟩,(R u126 Z3201 126),(R (R Z5361 u60 60) u100 100)⟩,⟨⟨Z663,Z6640,Z663,Z663⟩,(R u71 Z2021 71),Z3609,(R (R Z5564 u60 60) u93 93)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R (R Z6815 u68 68) u83 83),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z4411 u93 93) u120 120),(R (R Z5850 u60 60) u120 120)⟩⟩,⟨⟨⟨Z289,Z6188,Z289,Z289⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z7167,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R u63 Z2830 63),(R Z4989 u60 60)⟩,⟨⟨Z487,(R Z6422 u83 83),Z487,Z487⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z7548 u82 82),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,Z3322,(R Z5418 u93 93)⟩,⟨⟨(R u7 Z714 7),(R Z6715 u68 68),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u121 Z2119 121),Z3935,Z5611⟩,⟨⟨(R u7 Z1137 7),(R Z6863 u68 68),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2429,Z4623,(R (R Z5974 u68 68) u82 82)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19131 ok19131)
