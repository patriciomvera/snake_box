import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s16852 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7969714097152671875092) (lf 155653) (lf 155653)) (lf 125905692565667) (lf 1728707) (lf 1008889888475185176)) (node (node (lf 112710479126669) (lf 882806692772347936) (lf 112710479126669) (lf 112710479126669)) (lf 16040468655) (lf 8265136760400524181660) (lf 136353670332460)) (node (lf 7822122132367603810436) (lf 1564735) (lf 1957999) (lf 118760812511306)) (node (lf 121506840682637) (lf 15503777987) (lf 3293455) (lf 792708308187611144))) (node (node (node (lf 1597587) (lf 7969885233938512265236) (lf 1597587) (lf 1597587)) (lf 1035923583015338118) (lf 14967054535) (lf 15302557831)) (node (node (lf 1433735) (lf 8191246171619522560036) (lf 1433735) (lf 1433735)) (lf 16174686383) (lf 15101321433) (lf 15302557876)) (node (lf 48930482233367) (lf 106115691389105) (lf 1859795) (lf 6493920521460625080328)) (node (lf 12819112095) (lf 14564270277) (lf 3211559) (lf 7969885227341442498568))) (node (node (node (lf 11074117765) (lf 6494019608349008805910) (lf 11074117765) (lf 11074117765)) (lf 90068884478223274941366282) (lf 15101272217) (lf 125356406407192)) (node (node (lf 1187977) (lf 972886383511928902) (lf 1187977) (lf 1187977)) (lf 12550824099) (lf 15504007363) (lf 136353670447162)) (node (lf 6789122479188201341064) (lf 15235326147) (lf 17181819070) (lf 8781325793804024987656)) (node (lf 123708011454623) (lf 15906480331) (lf 3211591) (lf 7969669056758351577100))) (node (node (node (lf 9731907717) (lf 999881587628425238) (lf 9731907717) (lf 9731907717)) (lf 97318390243469) (lf 122610245066907) (lf 125356406439964)) (node (node (lf 10182728842672787832836) (lf 8191327254005001420868) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12416622745) (lf 131407143297191) (lf 136355549708400)) (node (lf 981871590655615122) (lf 117111478853765) (lf 3318163) (lf 6493992579054663139336)) (node (lf 2886000675) (lf 16175079629) (lf 3285391) (lf 7453376395475658784780)))) (node (node (node (node (lf 548875) (lf 7305658332095684329492) (lf 548875) (lf 548875)) (lf 15369347237) (lf 119311307530437) (lf 116559776374828)) (node (node (lf 112711552966797) (lf 101165808025632) (lf 112711552966797) (lf 112711552966797)) (lf 12819226791) (lf 15101321435) (lf 116560716267578)) (node (lf 7822230220957885309060) (lf 12953575611) (lf 16175194287) (lf 5903588682303826657288)) (node (lf 990879889489084556) (lf 57729259987013) (lf 3227925) (lf 999900281473581064))) (node (node (node (lf 1409359877) (lf 909808495569223700) (lf 1409359877) (lf 1409359877)) (lf 12416589989) (lf 122060287918230) (lf 1035951068658057312)) (node (node (lf 1140957193) (lf 7305793449980110340134) (lf 1140957193) (lf 1140957193)) (lf 16174686381) (lf 141302345490593) (lf 16644735156)) (node (lf 48930482233353) (lf 141300197695649) (lf 141303956054201) (lf 7453151213295266594824)) (node (lf 14966579355) (lf 58829979623499) (lf 3375405) (lf 7969903241739952013320))) (node (node (node (lf 13221798021) (lf 792716004769005590) (lf 13221798021) (lf 13221798021)) (lf 837765199746654370) (lf 123709622493385) (lf 1026926278357811224)) (node (node (lf 1204243) (lf 118759604682840) (lf 1204243) (lf 1204243)) (lf 101716973740181) (lf 130307497435301) (lf 1117015865775882304)) (node (lf 7969822190145161560200) (lf 14161633475) (lf 2105585) (lf 6051252706886319079432)) (node (lf 123705863938193) (lf 13758931085) (lf 3391821) (lf 7969687071156861091852))) (node (node (node (lf 7379382255801213173892) (lf 7969714100451206758426) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1062946280693907596) (lf 990912328639266970) (lf 1116998271173656604)) (node (node (lf 117108257235091) (lf 7969903275824812474438) (lf 117108257235091) (lf 117108257235091)) (lf 16711622809) (lf 62129454243913) (lf 16644866154)) (node (lf 1286173) (lf 125907840311429) (lf 3211529) (lf 828753600028393480)) (node (lf 15235063971) (lf 16174882961) (lf 3252619) (lf 6124994653782087483412)))) (node (node (node (node (lf 1106053) (lf 7305703368091958116372) (lf 1106053) (lf 1106053)) (lf 125906229502117) (lf 119311307415701) (lf 16644472967)) (node (node (lf 918828892453732493) (lf 7453376406470775062560) (lf 918828892453732493) (lf 918828892453732493)) (lf 62126769446957) (lf 1827035) (lf 116561655791688)) (node (lf 10671562903) (lf 12819325087) (lf 62129856913457) (lf 828739306377019400)) (node (lf 2214846487) (lf 57729259986953) (lf 3277079) (lf 7969849198544423469064))) (node (node (node (lf 4630618117) (lf 6493974572352735019030) (lf 4630618117) (lf 4630618117)) (lf 828759099600830600) (lf 1777753) (lf 6346382606463792283672)) (node (node (lf 3288473609) (lf 891803992664358950) (lf 3288473609) (lf 3288473609)) (lf 12953460881) (lf 17248821465) (lf 15302295658)) (node (lf 101715094462613) (lf 1153027620231053472) (lf 140754200232120) (lf 5903633718300100444168)) (node (lf 1318945) (lf 13691871426) (lf 3359035) (lf 1071931485487693832))) (node (node (node (lf 319495) (lf 101165136936982) (lf 319495) (lf 319495)) (lf 1417261) (lf 119311307448473) (lf 1117015863091527704)) (node (node (lf 10403094675) (lf 882809987549134910) (lf 10403094675) (lf 10403094675)) (lf 101167217918100) (lf 1062975421309026468) (lf 136353670594636)) (node (lf 102815008792731) (lf 117111478853827) (lf 17249018081) (lf 828750301493461000)) (node (lf 123708011454609) (lf 130305886822541) (lf 3342687) (lf 7305658327697637818380))) (node (node (node (lf 614411) (lf 7969885237237047148570) (lf 614411) (lf 614411)) (lf 3288719399) (lf 14832853197) (lf 1026943870812553244)) (node (node (lf 117108525703317) (lf 999907975907491910) (lf 117108525703317) (lf 117108525703317)) (lf 172627486793754) (lf 199018987479082) (lf 87970325725196)) (node (lf 18143888187405) (lf 8412634141899923931268) (lf 3326217) (lf 747672311913824264)) (node (lf 12013887651) (lf 131955087179920) (lf 3416479) (lf 675621314945531924)))) (node (node (node (node (lf 1204359) (lf 101165002719252) (lf 1204359) (lf 1204359)) (lf 10846928735012479320070) (lf 972894631594852500) (lf 116561118552128)) (node (node (lf 1187975) (lf 909815092638990368) (lf 1187975) (lf 1187975)) (lf 11879702701) (lf 1585320401457315872) (lf 125358017249356)) (node (lf 18143619768341) (lf 175926223028272) (lf 16175194289) (lf 630578721601978376)) (node (lf 4228112407) (lf 57730333745161) (lf 3375389) (lf 8191237149027105013768))) (node (node (node (lf 10000343173) (lf 6272631657866327261206) (lf 10000343173) (lf 10000343173)) (lf 101166882275464) (lf 16711885013) (lf 8264916047727113371672)) (node (node (lf 11879456909) (lf 7969885249331675054128) (lf 11879456909) (lf 11879456909)) (lf 8855301943827497320592) (lf 9445746397716005191840) (lf 16644472938)) (node (lf 119307817394325) (lf 5033746499) (lf 17181802716) (lf 7231799291609604079624)) (node (lf 53328528744465) (lf 1679437) (lf 3375425) (lf 6051207673089068548108))) (node (node (node (lf 1368199) (lf 7969885235038023893014) (lf 1368199) (lf 1368199)) (lf 26941055082509) (lf 52232909840411) (lf 7084324429206577840156)) (node (node (lf 12013756563) (lf 7969885260326791331908) (lf 12013756563) (lf 12013756563)) (lf 34638307581975) (lf 57731273252903) (lf 136354475966560)) (node (lf 120409073885339) (lf 125908377182403) (lf 17248821441) (lf 7969714090555602108424)) (node (lf 8265006124671624773776) (lf 7449731147) (lf 3514795) (lf 909828289194442764))) (node (node (node (lf 81000833945388945089052676) (lf 7305676353091263610912) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 7449468967) (lf 15101304989) (lf 116560313548844)) (node (node (lf 99516339626117) (lf 1071975465952804952) (lf 99516339626117) (lf 99516339626117)) (lf 104466155454634) (lf 16175177901) (lf 118757993938976)) (node (lf 86322065875085) (lf 12027736546106338197510) (lf 3260685) (lf 765686710423339016)) (node (lf 11611185315) (lf 14698586323) (lf 16644104203) (lf 6493974571253223391252))))) (node (node (node (node (node (lf 286725) (lf 720657311219318804) (lf 286725) (lf 286725)) (lf 125906229436579) (lf 1728659) (lf 1035911486239457304)) (node (node (lf 112711552868493) (lf 891813892027105312) (lf 112711552868493) (lf 112711552868493)) (lf 11745452199) (lf 1826911) (lf 1117015864433705004)) (node (lf 7822230220957885309074) (lf 35738356244535) (lf 62129856929895) (lf 5460866824533992112136)) (node (lf 121506572181645) (lf 1035937878814244998) (lf 3326223) (lf 882806691161735176))) (node (node (node (lf 1597603) (lf 8191246162823429537812) (lf 1597603) (lf 1597603)) (lf 11879637157) (lf 14967054487) (lf 126458065379430)) (node (node (lf 1433759) (lf 7231916401692590342182) (lf 1433759) (lf 1433759)) (lf 132504104607919) (lf 123710025179297) (lf 126458065748070)) (node (lf 48929945346057) (lf 106115691389089) (lf 1859763) (lf 828743704423596040)) (node (lf 14966595743) (lf 13490495625) (lf 3309863) (lf 8191246156226359771144))) (node (node (node (lf 13221601413) (lf 7305703369191469744150) (lf 13221601413) (lf 13221601413)) (lf 102816082665643) (lf 16711885001) (lf 136351522684952)) (node (node (lf 11879587985) (lf 999907981276201030) (lf 11879587985) (lf 11879587985)) (lf 12550824083) (lf 15504007331) (lf 136354744188986)) (node (lf 7969714099905612644488) (lf 13624729795) (lf 17181687998) (lf 5903651732698609958920)) (node (lf 106113677893785) (lf 13758980237) (lf 3227975) (lf 675616916899020812))) (node (node (node (lf 13490004101) (lf 1071939182069088278) (lf 13490004101) (lf 13490004101)) (lf 130303739076749) (lf 122610245001371) (lf 136351522717724)) (node (node (lf 10182728842672787832836) (lf 972885278631592004) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 16711622837) (lf 130857387704518) (lf 136354744451162)) (node (lf 981886983952629915) (lf 125907571875973) (lf 3514795) (lf 7305649318299359805448)) (node (lf 11208532131) (lf 15101173905) (lf 3342703) (lf 7969885229540465754124)))) (node (node (node (node (lf 286739) (lf 747678908983590932) (lf 286739) (lf 286739)) (lf 12148056197) (lf 117112149942421) (lf 109963243479112)) (node (node (lf 774704907479523460) (lf 7305793446681575456800) (lf 774704907479523460) (lf 774704907479523460)) (lf 16040452263) (lf 1843423) (lf 136351925567546)) (node (lf 84022336846697872777953286) (lf 12953575599) (lf 16040911023) (lf 6051162634893771505672)) (node (lf 990878240020267148) (lf 40136939708425) (lf 3162391) (lf 101164197412872))) (node (node (node (lf 2483101701) (lf 972858890352525332) (lf 2483101701) (lf 2483101701)) (lf 11879620745) (lf 118761350283414) (lf 136354475335776)) (node (node (lf 2214731789) (lf 7969876236634862157862) (lf 2214731789) (lf 2214731789)) (lf 106114751766673) (lf 15101305049) (lf 125358956773466)) (node (lf 10330573015638421438472) (lf 869299194036617376) (lf 17181909208) (lf 7969660047360073564168)) (node (lf 12819095703) (lf 99739700883462732043010058) (lf 3178801) (lf 972852293282758664))) (node (node (node (lf 1105927) (lf 882806692101259286) (lf 1105927) (lf 1105927)) (lf 95669055742114) (lf 136904298930389) (lf 1116998270905221144)) (node (node (lf 1543675923) (lf 130854232637544) (lf 1543675923) (lf 1543675923)) (lf 99517816152213) (lf 129757741859012) (lf 136354744238144)) (node (lf 1269787) (lf 15235375299) (lf 2105569) (lf 6125039683181291503624)) (node (lf 123708011454621) (lf 14832738445) (lf 3391835) (lf 7231844329804901122060))) (node (node (node (lf 106507) (lf 891813891624452122) (lf 106507) (lf 106507)) (lf 1062944631225090188) (lf 999919527894007962) (lf 1117004868243521564)) (node (node (lf 99516339626131) (lf 909835983359918150) (lf 99516339626131) (lf 99516339626131)) (lf 1116998273120764056) (lf 197919610052680) (lf 136355549839472)) (node (lf 18143888236565) (lf 125908377182341) (lf 3227913) (lf 7231871349203642138632)) (node (lf 11476983971) (lf 16175079569) (lf 3449251) (lf 6493929535256949604372)))) (node (node (node (node (lf 1204357) (lf 792714905257377812) (lf 1204357) (lf 1204357)) (lf 125905692565637) (lf 121510330671253) (lf 16644472843)) (node (node (lf 918828892453707908) (lf 7969885240535582031904) (lf 918828892453707908) (lf 918828892453707908)) (lf 62125695672337) (lf 14967070879) (lf 125357748813896)) (node (lf 10671546515) (lf 864796144299262110) (lf 1657386792662138928) (lf 7231754255613330292744)) (node (lf 4228128799) (lf 57730333745221) (lf 3293463) (lf 855758702970912776))) (node (node (node (lf 2483200005) (lf 828750302432985110) (lf 2483200005) (lf 2483200005)) (lf 101166882275492) (lf 53332287234073) (lf 1026906487148216344)) (node (node (lf 3288604689) (lf 972868785957175334) (lf 3288604689) (lf 3288604689)) (lf 16174817457) (lf 15101272225) (lf 131956697628784)) (node (lf 119307280507029) (lf 1153027619828400288) (lf 2105581) (lf 6124994647185017716744)) (node (lf 35736342732825) (lf 14631403723) (lf 3473723) (lf 7305577262904345001996))) (node (node (node (lf 581639) (lf 7305793441184017317910) (lf 581639) (lf 581639)) (lf 26941055131685) (lf 123709622395033) (lf 136354743910424)) (node (node (lf 12013707411) (lf 7969885257028256448574) (lf 12013707411) (lf 12013707411)) (lf 828761849185206420) (lf 129757741613220) (lf 136354744336460)) (node (lf 120407194837147) (lf 125907571876035) (lf 17249018049) (lf 7231844327605877866504)) (node (lf 7084274890716363292816) (lf 8707854107422429315212) (lf 3408225) (lf 7453250294686092181516))) (node (node (node (lf 1155085) (lf 891797395594592282) (lf 1155085) (lf 1155085)) (lf 4228259887) (lf 14832853149) (lf 1117015863359963164)) (node (node (lf 99516071190661) (lf 1071965570348154950) (lf 99516071190661) (lf 99516071190661)) (lf 105015911276715) (lf 199018785882154) (lf 12349341728)) (node (lf 1279039888305635348) (lf 8412670170696942895236) (lf 3178765) (lf 6494019600652427411464)) (node (lf 15235113123) (lf 131956429389968) (lf 3383707) (lf 7231817312605183361044)))) (node (node (node (node (lf 1335431) (lf 7305793440084505690132) (lf 1335431) (lf 1335431)) (lf 10847144907794593103878) (lf 990909030104334484) (lf 1035933476472012864)) (node (node (lf 1302673) (lf 972865487422292000) (lf 1302673) (lf 1302673)) (lf 106114751783085) (lf 193520556769312) (lf 136353133527116)) (node (lf 13745439023113) (lf 175926223028256) (lf 16175177905) (lf 5682263782215928414216)) (node (lf 6375596055) (lf 13490512069) (lf 3244321) (lf 882780300735184904))) (node (node (node (lf 11074084997) (lf 6493992586751244533782) (lf 11074084997) (lf 11074084997)) (lf 101166882259080) (lf 14564368537) (lf 774702705905336344)) (node (node (lf 1187981) (lf 891809490222497840) (lf 1187981) (lf 1187981)) (lf 12550840499) (lf 15504023779) (lf 136355549446256)) (node (lf 119307280490633) (lf 13356277955) (lf 17248805055) (lf 7305586267904576503816)) (node (lf 53330676293657) (lf 182524098199620) (lf 3408193) (lf 6272568601973985820684))) (node (node (node (lf 1630343) (lf 8191246163922941165590) (lf 1630343) (lf 1630343)) (lf 1351106279510458404) (lf 190221619118106) (lf 8264916049926136627228)) (node (node (lf 14161240211) (lf 8191246189211708604484) (lf 14161240211) (lf 14161240211)) (lf 12953526453) (lf 61029808136231) (lf 16644866260)) (node (lf 102815008776339) (lf 117111747322053) (lf 3187075) (lf 720650714149552136)) (node (lf 8265006124671624741008) (lf 6375989319) (lf 3342697) (lf 101164465848332))) (node (node (node (lf 81000834017446539126980612) (lf 765699904562872352) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 11879702699) (lf 14832804045) (lf 125356406571052)) (node (lf 117110136348821) (lf 104466155454618) (lf 15906676941) (lf 10738270240)) (node (lf 121506572230805) (lf 13490512067) (lf 3162383) (lf 7231916385199915925512)) (node (lf 12148056227) (lf 14295916739) (lf 702645113813434392) (lf 828750302298767380))))) (node (node (node (node (node (lf 548869) (lf 6272631656766815633428) (lf 548869) (lf 548869)) (lf 12148121765) (lf 14698569923) (lf 136349643497496)) (node (node (lf 95118293049477) (lf 972878685319921696) (lf 95118293049477) (lf 95118293049477)) (lf 12819226795) (lf 1576312652513787934) (lf 136354744074284)) (node (lf 7822230218758660702340) (lf 11732417495893935505438) (lf 110620845065368920025317422) (lf 5534653800828964536328)) (node (lf 720662262378037388) (lf 1646665) (lf 3178773) (lf 891813890416492552))) (node (node (node (lf 873787397950718084) (lf 891794097059708948) (lf 873787397950718084) (lf 873787397950718084)) (lf 12416508069) (lf 14966907031) (lf 131955623518320)) (node (node (lf 95668115996806) (lf 7305703377987562766374) (lf 95668115996806) (lf 95668115996806)) (lf 12953460909) (lf 17248821471) (lf 14228553834)) (node (lf 18143619751945) (lf 106115691323553) (lf 1728691) (lf 7231790284410349322248)) (node (lf 10671579287) (lf 119310502109321) (lf 3326247) (lf 891787499989942280))) (node (node (node (lf 11074183301) (lf 7453277321781414592534) (lf 11074183301) (lf 11074183301)) (lf 102815948431523) (lf 14564270233) (lf 136349642833944)) (node (node (lf 1319057) (lf 108864000032838) (lf 1319057) (lf 1319057)) (lf 837768498751226002) (lf 1035953273856082082) (lf 136353670496320)) (node (lf 7969822186296669536392) (lf 14161600707) (lf 15973728446) (lf 7305604282303086018568)) (node (lf 123705863938201) (lf 14832738501) (lf 3293511) (lf 7231817308207136849932))) (node (node (node (lf 13490069641) (lf 7231844337501482516506) (lf 13490069641) (lf 13490069641)) (lf 792728653582860428) (lf 999920078253867210) (lf 1116994972638724124)) (node (node (lf 86321931657363) (lf 999906876395864132) (lf 86321931657363) (lf 86321931657363)) (lf 12953526425) (lf 127008761233574) (lf 136354744500320)) (node (lf 981886983818403986) (lf 125908377247941) (lf 3383707) (lf 7969732104954111623176)) (node (lf 11476967587) (lf 16174915729) (lf 3408241) (lf 891789699013197836)))) (node (node (node (node (lf 548899) (lf 6494019607249497178132) (lf 548899) (lf 548899)) (lf 15369412773) (lf 121510599237829) (lf 14228553863)) (node (node (lf 918820095555379332) (lf 8191237162221244547104) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040583343) (lf 15101321375) (lf 116561118920768)) (node (lf 10256524826167014998022) (lf 12953575583) (lf 131957436235950) (lf 6272523563778688778248)) (node (lf 990879889489035404) (lf 57730333745223) (lf 3211543) (lf 7231979435594699227144))) (node (node (node (lf 4630585349) (lf 999880488116797460) (lf 4630585349) (lf 4630585349)) (lf 12416491657) (lf 122060287819926) (lf 16644866183)) (node (node (lf 3288473613) (lf 882796793409601574) (lf 3288473613) (lf 3288473613)) (lf 132504104607917) (lf 123709890961569) (lf 136354073051226)) (node (lf 88520954929301) (lf 1153027620231119024) (lf 17181909176) (lf 8191020976244990836744)) (node (lf 14966579351) (lf 120410282221763) (lf 3211569) (lf 8781623031379431981064))) (node (node (node (lf 73735) (lf 891813891356016662) (lf 73735) (lf 73735)) (lf 102266259734699) (lf 123709622493337) (lf 136353670168600)) (node (node (lf 1812127763) (lf 7305793463174249873470) (lf 1812127763) (lf 1812127763)) (lf 101716973625493) (lf 129757741858980) (lf 136353670561864)) (node (lf 50031738724379) (lf 8338874188302428700867) (lf 2105537) (lf 6272613635771236352008)) (node (lf 106113677861009) (lf 15906480269) (lf 3473755) (lf 7305631306099873546252))) (node (node (node (lf 221195) (lf 7305793443383040573466) (lf 221195) (lf 221195)) (lf 1062946280693858444) (lf 15101305051) (lf 136353670201372)) (node (node (lf 117110136283283) (lf 8191327255104513048646) (lf 117110136283283) (lf 117110136283283)) (lf 1531963) (lf 61030076604459) (lf 9127657480)) (node (lf 18143888236557) (lf 8412670172896167502018) (lf 3260681) (lf 7305658325498614562824)) (node (lf 12013854883) (lf 131956429390024) (lf 3187075) (lf 828744804740546580)))) (node (node (node (node (lf 1335429) (lf 891813891221798932) (lf 1335429) (lf 1335429)) (lf 125906229436549) (lf 990910679573217476) (lf 14228185142)) (node (node (lf 253969) (lf 891800694129475616) (lf 253969) (lf 253969)) (lf 11216124826914795126800) (lf 1826975) (lf 136352865091656)) (node (lf 711652314142883974) (lf 1581121) (lf 16175194349) (lf 7305541231908302716936)) (node (lf 6375612447) (lf 48933166948361) (lf 3424537) (lf 7305793433487435923464))) (node (node (node (lf 4630683653) (lf 720658410730946582) (lf 4630683653) (lf 4630683653)) (lf 96768164659336) (lf 15101272277) (lf 1116978479695626264)) (node (node (lf 9731940489) (lf 101166479114282) (lf 9731940489) (lf 9731940489)) (lf 16174686353) (lf 141302345441441) (lf 16644866228)) (node (lf 88520954912905) (lf 4765294659) (lf 2105565) (lf 6493929528659879837704)) (node (lf 53328528777241) (lf 119860459299010) (lf 3162431) (lf 7969660049559096819724))) (node (node (node (lf 1122439) (lf 8191237156723686408214) (lf 1122439) (lf 1122439)) (lf 26941055131661) (lf 9150593986187708924056) (lf 136349643259928)) (node (node (lf 14161191059) (lf 891817186803892286) (lf 14161191059) (lf 14161191059)) (lf 99517749035156) (lf 61029942616135) (lf 136354073313370)) (node (lf 102814874558611) (lf 117111747289283) (lf 17248952545) (lf 7305631303900850290696)) (node (lf 8264866511433774596240) (lf 5302214727) (lf 3440993) (lf 7305703363693911605260))) (node (node (node (lf 42334217805837) (lf 8781623041275036631066) (lf 42334217805837) (lf 42334217805837)) (lf 3154468903) (lf 15101305045) (lf 136354743943196)) (node (node (lf 117108257235077) (lf 8781623067663315697738) (lf 117108257235077) (lf 117108257235077)) (lf 105015911276699) (lf 16175177957) (lf 108862389141536)) (node (lf 88521223397517) (lf 8412670172896167501956) (lf 3195149) (lf 7305676339897124077576)) (node (lf 8338730055520019054755) (lf 131956429357200) (lf 83571943604235) (lf 7305604288900155785236)))) (node (node (node (node (lf 1597575) (lf 882786897804951572) (lf 1597575) (lf 1597575)) (lf 11745419427) (lf 990910679573102740) (lf 116561655423048)) (node (node (lf 1433745) (lf 8781623044573571514400) (lf 1433745) (lf 1433745)) (lf 132503030849709) (lf 15101321437) (lf 119860995981402)) (node (lf 48929945346069) (lf 1441187619047604256) (lf 17248952497) (lf 5903624711100845686792)) (node (lf 10805829787) (lf 119310502125765) (lf 3277089) (lf 8781532959386884407304))) (node (node (node (lf 13221568645) (lf 7305658333195195957270) (lf 13221568645) (lf 13221568645)) (lf 1400875) (lf 15101272265) (lf 1116987275788779544)) (node (node (lf 10805715081) (lf 891820490707484740) (lf 10805715081) (lf 10805715081)) (lf 12148170915) (lf 15369789635) (lf 16644735030)) (node (lf 119309428007061) (lf 13624713411) (lf 16040845503) (lf 7969669054559328321544)) (node (lf 87045020344130017658339344) (lf 13758980293) (lf 3506497) (lf 6493929530858903093260))) (node (node (node (lf 9739988966106397196292) (lf 891795196571336726) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 97318390292645) (lf 122610379350219) (lf 1116987276057215004)) (node (node (lf 7748434236364146507923) (lf 891820485338775620) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106115288703129) (lf 131407143526599) (lf 136354878619750)) (node (lf 120409073868947) (lf 125907840344261) (lf 3195139) (lf 8781370829800298774536)) (node (lf 8265006124671490523280) (lf 7449862223) (lf 3391851) (lf 7305793435686459179020))) (node (node (node (lf 95117487743109) (lf 7305703374689027883040) (lf 95117487743109) (lf 95117487743109)) (lf 11879702695) (lf 14832803997) (lf 136351522848812)) (node (lf 117110136283269) (lf 104466155389082) (lf 15906676909) (lf 111062486171696)) (node (lf 121506572230797) (lf 127007083520195) (lf 3211535) (lf 7305703361494888349704)) (node (lf 15369281699) (lf 14295916691) (lf 864774700399067160) (lf 7231844334202947633172))))) (node (node (node (node (node (lf 286731) (lf 6493992585651732906004) (lf 286731) (lf 286731)) (lf 11611185285) (lf 14698569875) (lf 1035913685262712860)) (node (node (lf 112711552835717) (lf 999900283084193824) (lf 112711552835717) (lf 112711552835717)) (lf 16040452267) (lf 15101321435) (lf 14228553782)) (node (lf 7822230220957683957892) (lf 106115691405471) (lf 16175194343) (lf 5682227753418909384712)) (node (lf 990879889489084564) (lf 48933166964805) (lf 3195157) (lf 972878683709308936))) (node (node (node (lf 872488965) (lf 8781541973183208931348) (lf 872488965) (lf 872488965)) (lf 11879637129) (lf 122060287918278) (lf 16644735111)) (node (node (lf 1187857) (lf 101166210678822) (lf 1187857) (lf 1187857)) (lf 11879686289) (lf 15101321377) (lf 131955623886960)) (node (lf 48929945329673) (lf 106115288670369) (lf 15168323762) (lf 7305577260705321746440)) (node (lf 12819095707) (lf 972888033719779464) (lf 3195179) (lf 8781541966586139164680))) (node (node (node (lf 13221666949) (lf 7969786155846221561878) (lf 13221666949) (lf 13221666949)) (lf 102816082649251) (lf 16711884953) (lf 1116994972370288664)) (node (node (lf 1450129) (lf 111063023288394) (lf 1450129) (lf 1450129)) (lf 101716973740197) (lf 125909316706469) (lf 1026943873228472384)) (node (lf 7969822190145161576584) (lf 15235342531) (lf 2105593) (lf 693629116385280008)) (node (lf 106113677893777) (lf 15906480325) (lf 3195211) (lf 7305604284502109274124))) (node (node (node (lf 13490135177) (lf 7305631313796454940698) (lf 13490135177) (lf 13490135177)) (lf 1062946280693907620) (lf 999920078253867162) (lf 1026926278626246684)) (node (node (lf 99516071190675) (lf 1071964470836527172) (lf 99516071190675) (lf 99516071190675)) (lf 16711688377) (lf 130857387475110) (lf 136354878750822)) (node (lf 981886983952621714) (lf 117111747289221) (lf 3178761) (lf 6494001586253917896712)) (node (lf 12013838499) (lf 16175079625) (lf 3482023) (lf 8781541968785162420236)))) (node (node (node (node (lf 77978150488493595035746308) (lf 765693307493105684) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 15369281669) (lf 121510599237781) (lf 14228553739)) (node (node (lf 918828891648401540) (lf 882793494874718240) (lf 918828891648401540) (lf 918828891648401540)) (lf 1450033) (lf 15101321375) (lf 125357211942976)) (node (lf 10268893331) (lf 12819325103) (lf 1974385) (lf 6493884492663606050824)) (node (lf 2214846491) (lf 48933166964745) (lf 3227927) (lf 7305766411889671651336))) (node (node (node (lf 1409392645) (lf 1071938082557460500) (lf 1409392645) (lf 1409392645)) (lf 12416589961) (lf 122059885166742) (lf 136354877988966)) (node (node (lf 2214731785) (lf 7969885243834116915238) (lf 2214731785) (lf 2214731785)) (lf 132503030833297) (lf 15101304993) (lf 125359359426656)) (node (lf 84122774184073) (lf 1153027620231119008) (lf 140754200232120) (lf 666607518621007880)) (node (lf 14966841503) (lf 119860459299010) (lf 3309873) (lf 999873891047030792))) (node (node (node (lf 188423) (lf 972878684648833046) (lf 188423) (lf 188423)) (lf 102266259726498) (lf 136903762026697) (lf 1026943870544117784)) (node (node (lf 10134659219) (lf 7969876249829001691198) (lf 10134659219) (lf 10134659219)) (lf 101167217918116) (lf 125909249589412) (lf 136354744303688)) (node (lf 85231410240267290920763402) (lf 1613893) (lf 17249018097) (lf 6493974564656153624584)) (node (lf 123708011454617) (lf 121509793800333) (lf 3318163) (lf 7969714092754625363980))) (node (node (node (lf 352267) (lf 882790196339834906) (lf 352267) (lf 352267)) (lf 3288719403) (lf 14832853205) (lf 1117012564825030684)) (node (node (lf 99516339658901) (lf 972886378143219782) (lf 99516339658901) (lf 99516339658901)) (lf 172627486793770) (lf 199018987479114) (lf 81373255860236)) (node (lf 15944730714125) (lf 7822338331541218279556) (lf 3293449) (lf 7969741112153366380552)) (node (lf 15235080355) (lf 123158994157712) (lf 3219847) (lf 7305586274501646270484)))) (node (node (node (node (lf 1597573) (lf 972878684514615316) (lf 1597573) (lf 1597573)) (lf 8412526040113556504708) (lf 990910679573217428) (lf 16644104246)) (node (node (lf 81605370723245044590002182) (lf 8781541979780278698016) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 91882494649641645491191824) (lf 1843297) (lf 116561924227148)) (node (lf 1253401) (lf 35738356162593) (lf 17248952559) (lf 7969624018563054534664)) (node (lf 2080595991) (lf 57729259970569) (lf 3162395) (lf 7969876220142187741192))) (node (node (node (lf 9463472261) (lf 8781370837496880168982) (lf 9463472261) (lf 9463472261)) (lf 101166211170440) (lf 14564368585) (lf 7084324427007554584600)) (node (node (lf 10805715085) (lf 882802290967740464) (lf 10805715085) (lf 10805715085)) (lf 132504104607889) (lf 17248821409) (lf 136354878357606)) (node (lf 101715631349909) (lf 5033730115) (lf 1941725) (lf 828744803935240200)) (node (lf 53330676293661) (lf 14631395522) (lf 3350935) (lf 666609717644263436))) (node (node (node (lf 1237127) (lf 882787997316579350) (lf 1237127) (lf 1237127)) (lf 24741897609229) (lf 1794139) (lf 1117024659184680984)) (node (node (lf 10403111059) (lf 7453376426261984362564) (lf 10403111059) (lf 10403111059)) (lf 101167217803412) (lf 61029942616103) (lf 125359359688800)) (node (lf 120407060603027) (lf 125907840311491) (lf 17248952513) (lf 7453205256490795139080)) (node (lf 8265006124671624773784) (lf 6375989323) (lf 3490145) (lf 891813890684928012))) (node (node (node (lf 80999653353768227677749252) (lf 7305649331493499338784) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 4228243495) (lf 15101305037) (lf 136349911695388)) (node (node (lf 117110136316053) (lf 999917871512141912) (lf 117110136316053) (lf 117110136316053)) (lf 105015911211163) (lf 16175177933) (lf 111061412429856)) (node (lf 121506840682651) (lf 98531217785703672605851654) (lf 3244301) (lf 7453250292487068925960)) (node (lf 1351717) (lf 1745107) (lf 126452897726475) (lf 7969687075554907602964)))) (node (node (node (node (lf 1335443) (lf 7453376399873705295892) (lf 1335443) (lf 1335443)) (lf 15503515811) (lf 14564352199) (lf 136352864723016)) (node (node (lf 1302663) (lf 1071944679627227168) (lf 1302663) (lf 1302663)) (lf 12953460911) (lf 123710025212065) (lf 123159530864736)) (node (lf 18143619768329) (lf 175926222913568) (lf 1153054011731837104) (lf 6124985639985762959368)) (node (lf 10805829783) (lf 13490512009) (lf 3162407) (lf 7453376393276635529224))) (node (node (node (lf 10000375941) (lf 747680008495218710) (lf 10000375941) (lf 10000375941)) (lf 58827831877675) (lf 16711950553) (lf 116560313384984)) (node (node (lf 11879456905) (lf 107764488405060) (lf 11879456905) (lf 11879456905)) (lf 12148170899) (lf 15369789603) (lf 16644866102)) (node (lf 119309428072601) (lf 14161584323) (lf 17181819102) (lf 675614717875765256)) (node (lf 87046200935750735069642768) (lf 14832738507) (lf 3162439) (lf 7305586270103599759372))) (node (node (node (lf 9740205138888510980100) (lf 972859989864153110) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 97318390292621) (lf 121510733439131) (lf 116560313417756)) (node (node (lf 1220629) (lf 8781541999571487998020) (lf 1220629) (lf 1220629)) (lf 136902151184565) (lf 127008828350631) (lf 16644735082)) (node (lf 837756402579759250) (lf 125908377215173) (lf 3252619) (lf 6272631650169745866760)) (node (lf 2885984291) (lf 16174915785) (lf 3457387) (lf 882782499758440460))) (node (node (node (lf 95118293082253) (lf 7969786161343779700768) (lf 95118293082253) (lf 95118293082253)) (lf 12819243183) (lf 14832738461) (lf 8265006130714777223212)) (node (lf 6641530511650192507012) (lf 102816283967642) (lf 15906480301) (lf 13154189380)) (node (lf 121506840682645) (lf 15503794375) (lf 3244303) (lf 7969786148149640167432)) (node (lf 99517413499043) (lf 1794259) (lf 116558434197528) (lf 7305631310497920057364))))))
set_option maxRecDepth 524288 in
private def p16852 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x27a605d808e93cf0cf41b749e58a4613424f1c46f07f2105a4f0c3f90835277e10882d493bb0d9420d49db8aae0acc28f49d986be275e1fb841893ab083416b49d387ee105a4e8c36509a1273e2ac81cb065d273625f80249397155c15983329393155c29c49c78376126a2cfc4bf0b3d27161fc8464938705644e0c3ff08cd0abe14e82ae937f14241f549bd8a1202924ddc435097126e607d82d4928b083416745998be616622e2c4910a850fae1f580a4800f01442e285c3128a15fc003821a936f01c41ec856e936b02dc052498788e211a22dfc0c5130d0dde1bb85bf009926ce0d189b1818a02924d7c037011926b614085190a1926ae1ff84649353069406b815e934f13fc1e94131826204522d1c52703ce168a085c19905b2042a4d2c3ff08da121c23241df822a108c0a441bd84a6077c0de49a3896214e24d0c4dd0a4d267e23e8538868b0d1c1a28526933b0f2c0c0808c9337098c1b7499987ee10524cbc057035602924cac4a703b5264e2a5848b0a85264602280cf059a263e09880fe931b06b408a498b877201e24c4c51d0a3614e24c3c4a703b126162a68540930706bc189498188f614e24bfc5490a71173e13f81af0b9d257627b890692a7040408480d3059d0d6e21b83f706b5252e1318372928f009c0b6894a8be325740df45ef813a026c18940e182de03822f6c56712b5060e05d8183079602322efc33b06dd169e01183708b2f0a3428645798bbe16122b9c33b070509be189828d0a7d09060678114837b09bc2d3824080db03340c785730af2165c2ae806d037a0bb418a83128ad715ac02e45eb831e05ac014894a8bd30cec1b945e78b1e04322f1c94700b90cfe23b81d884c70d0419f85268083010413183d1011d17862a5848b0a7d177e2c5810c8bb303141f745a3842e167e25e8024843301ac2cf405380a20862002c053000916861eb89528b0306442c0414f80d6168a02fc2750b410136026805e80bb013402e406d80da053a03dc06b00f50906037824086ef014c1bb407780d601da1bcc05306f10436027810c8217013c08543ab80e20eaa03cc06b00f116562f585948b9317c42e445898bd216222b7c5ed0add175e2ec85d68bb7179c2ef45b78b6e178a2e8c5b70bb516762db85d08abb17842ce400f8bde1574007494b815e01344a5497d809a063c0588125005205ac4a5497b850a0c24127422180b2088208ac057022901a602a806891f7016447d49798a9614e24aac4fb0a71252e4aa805c825b067c02b812d1295256e058895a920715644814977888614aa4bac4b50a71128e0d184a303a925ce29a832c8b2f17b42cb43a386fe10aa01ec03d0745086e028821a8b3f167c03d496f80aa25ba4b8c2a1014925be05f80a492db128c21545bf8b7e159a4b5c0bb0115171e2f785c6855f0abc0524969808602324a7c05b0b9d252602080928b9f031c052400b85b2002a2d1c02700f50f961f280a48b070a1c12740978b06025a2c0c04d023e04322bdc35709a115be2bd80968433160410d402b809a00ac02e400b809a15bc2e785a30432002c00189488adf01342b78593129d15f600780970afa15724b3c1e504d12596067895e8b3f167c04b495592ba06f2498c56b0aed098605c826112a90a0e0f58283049d172e2f885ca8b6324c42d849638632158e2b185b092c303440b3455b816a156a4afc057035604524aec59b0ad717a42b5495b80a2256a2f9c5f30b6116b606284b303b5169e2d385ad052904d601c813492b700a402e45758bde15d24aac04101151686037805103c2255412085a10bde169a4acc1cb0665255e04b80790b3f15ec2f685728ac3010c047455b806e022a002c59f0b46156c2b085670b8a00122bfc57f012d0016002805e8b8717a42e1495583c2086a4a9c33906f12546142824e929f0174000810a8b5b17bc2d6458f8bd2163a2d7c5610b5d001600283768b1717b42c5494180ba025c4a08566929b0e6c1b845bf8bda16fa2bec5ef0af9157e04b857f0abe163c086494b819e04524a4c10b00ba251e2c585ed0acd161e2f78586928b15842d145dd8be217722c0c5a3012e15842c0424d850a09324a1c0d702cd25062f6857a927f0834182493d8a92141c2a0435b86b624ee23d84148a5f10e429741ef83da07bc2934939839a24de158833282e705340b94935818a07622dcc54f0a5515960f380248ac715942dc431b8bae158c2de831a926703ec20b49318aca16e418d492f87ee10ec23e80f1082d24b617d82fd0582092a495c9290a4d0a8e15b82a3014924a600f80210989249e141824a924b132c491c537082924862a3852c923f004c010836e8b6b0bec17f81e50b570a14125430585b60b3a14bc12d019e03fa139c273052e0c142d585ed0b6924762a68538826b015405e813500d116462f0859083d30aec16741e783ce07a4293438380b60e0a48dc5210851246609c8454922f033c08041dd8132027c0ec41d783ba026c0eb44b7896e12bc29c4915894a244e24e853892230834269449f8346074c0ea8559093e14e2486c33d1219243e02d839b06760e0a1d1c05501820e8c034490d877a0eba485c401080614941678909842a080c012490788fe14e2482c2870499240e23b853892030ea422d40db81b6058247fc3fb07fa009247ec30305dd23ee0f582830441) (q (ReplayFast.packedGroup 6 0xfd452a84d50ed229ba26ac50100b6016426a84e70c0606ec4ed861a8ed3136c3b44765870a02641fa8385149a01543b28a6708aa103c3ce8a5510291e763d883890f391d961c2809900aa00643b287ad07de29541668a0b0a2e2602537c05900aa1dc23b4c501149a016c02c84e70c5d126606680550931165606680550b2a126624c878a8b2b03341c28a4d0132016402a813d0ede16541fa85d589b2292c3174595819a01543d54499870a0154066878700b21da4526801d00220e2426c878308220dcc2db862e8257015424c85d50b2a04ac5378604918310cc30288c10c4d29be537878702721d42537c13d026e1d62462c4bb0999224e1c28a5501320fbc1fa81f700b20154449851d118a08da523c40f0a71231629c8019002211ec23f88c510d52506290842a912701640fb8055046921ae00c8011120e040240cc9b70acd1bfe13b800a819b03341ecc3850132292c1fa40cd87b203341c2809f0132016c37f886b07320e5c40c894111b2224c1fa83ef14aa04dc4abc1db078a27224a0ca4d0132016c533813d111611541fa8a55081e209a40cc397070a293402d80571282299c09e881910a52506057839707320e14526809900b6015c42c88d9023e0fbc1dc83c90fc6009c02e85690aea01e40b486050032004446088c585c2041a460c0f70c2121ae1c28a4d10d622fe218888394ba189a435c05b14aa02641fa805710ba2934477813d08aa103c41388951033047c30246ff87160e4440c86fe904f272438e4819871e29341c280cd07b2299c1c8809907de0f1452a83f500b222cc31784db102a23e21ecc385149a026402c83d907160e44405881d07ea0fbc52a83c51496205441784db0c5d1fa602587e9032225021ecc0cd070a026402d882507ea0fbc52a8399072e0ee4410881b077a0f241e2881f0f66009c05483d9104e205628b853887b301c402d882500ae1fbc02c88090096140413c84d707b2139c4ed871d0c361ffc0db819112ad1d0e23d89d28e3b027c04c8742819b016c066881507222062066c0cd10d604e438e486b80b6219e4338399071e231238ec385149a016c38e40cd870a293402b80cd022e10cc523838b10d6115420888819096047c440486b909e047c44240cd949a015c02a80cd028e1812433c8c107222322066c385149a016c066871d88aa10442c8c5910e130e5c1c588c48b2322f41c888be819b0e1421d80cd070a02641fa83910716016402a801d002222fc1b985b7114e08e428c871d1195033604c805b00ae213444183ef015e1c2443580cd0b0216442b6805d004e00b43eb83c911791c2652a809907de0fd4384809907de0fd402c805508e21f364c482388f8f1f1c433816f0f991f1e0b8816b0f8d29b602d882494d7293430249dd87ee11ec4ee47098a921c22534c01d002213dc27a837094cf04f420884548e8704fc0ed471d89b6188a1bbc01d06ed1c2604f8019120e0582381c7070e3a1c0c0b6871a8e0f1c1c384816f0e851c1e0b8816b0e0d0dde27b83b080070034001837694cb10e42ff4a6389ea132a52bc05700aa295a48ec4fd1239298627e8538949b293452fc5470a55297602d805707ee10aa52dc78702421cda52bc7fb14ae1c8c02b805514b3046439b4a5780ae1fec02a87508ff71fec08f81250fd91fee3fd811b1065295604c83f514a713dc1f74a5185c60412527c4f90a3d293649082e3087218323f4c05b00b2015c08f81250fd21fbc26c87f09497016c02c850709cd29261848330948f016c02b8055109a1e1408f8882948b13f41088a4393ca0b3a2dbc05b00b2086e25d84e480a709c40294005800a086a2d2c5210a4a07d2282c473031900de01b80b500d10a4e200834b0a4d017e03884ed03c2014c10d805f0b4a0a4c2db850494830dac02284d0945f0d2c1d845db8a9610d45138a1b025a28ba2e6c5db0b9928fe283853e947b156429c4a3b87fe11941ba842e94730b9c2964a378a6e28d60c48187007e023a519c4bb0995279e26684cb0092279a518c2bf01da0b521a9c35306c600924a3c20505ad154e1bf84e4831f063c4a3452d8aa614b2298c43f0a6128be1fb848b085128b60e783329457112420a4a298a6e09a2513c475086a274a512c5370311288e223854705d214c2510c4f904d116ce2ed85b2943f12ec2934a1d87fe12442354a1b891612e250cc16f0f9d07c60f881f30a4d285e29381f305fd285606383f294270f6419c84db06f128461d883b708e22702507c07107ae15ba056c0ad01661c2212ec0f305ad030e06181a30149092613d825d03ca092201dc03b00d124ce0d081db12661782506c057141924ce0d081d303b6283c1758a1108f210d41fb89329423068450781db0c4e26fc0d0828d0a7a029402b805900b610bc286852109c9283e0d08a0103b5283602d842c89bb10841a3853f09ba0e0a0dec4ed0379282e0228104940310fc5004a0984fe0c4a4c5c0a9004e16fc25383ef02d2262a503c03501c5281614280a48abf0684052404f809e157a501c049004928062a8852a93ff069c17b8285062527f621a843d06dd27ee23f8089031927e62e7833293ef0b8c16849f581de0b424f9c205059d27c607b82dd05a127be23a8414821303440af41038212004c08149ed882a148426549eb87f210521bac34307050db61b6801706e9) (ReplayFast.packedGroup 6 0x92c3cf877507ae09d410c832184aa095c3be82290ec5025e0278435012d02b62998099079a1d941f8409780d6000402a80970e4a0e242414097809e04f4000802b005a10fc00c8011020a0b2408081b1095612941ed81950142027c04c801b0aba0f8427f83cd078217e41258189134a059c17c8485012e0c8415c409783620154025844b012e02b4055870e889709c4225448587b6065424b859d090915761c2809907e213d431044a59346013a241c00100aa1bb2225c2750ee50e4e02b8055029f1ce41c4873e805b0004035805b00b201543b6876b07121dc2000c04f005a000409cc4b1095614e2000c02d029e0e5c000804f070a026402d83f5072604e4412813711290e4e1c2802d029e0e5c000806b009e016c2c8805b104a02641fa83ef00b6015c09e885d023e0e4c09e8601089611544e485fd036e17ec07d82ea88b317c402e444b80320044207810108f21152016c14f072e000409c802d14d904e60358138805b053c01683970002013c015838500b6015c00c8011027a21740cd8a550812125c44a80af023e01742b6855d037e05a421a8100881312cc52a43ab864624ca0a7c05b00d6000445e804f1036015c42983850132053c1f783f514aa0eac08f813711150eae09e8605072714a40ccca4710d5053e02d806b000222f4027881b027a015c4298019002212cc445811f0c0a112c528407189ea28ca000c391071601ac038804f071601ac1c8814f0966000408f888e829f00041c8838b00d6013c1c28057027220740a7811f10ad053e04c83f514aa223c09bc137104d04e602d8590800301ac02d8591009e01ac1c58391000204f440e4001805601ac1c5839100e2066c1ed81390bea016c02c804b115a000445b851909ce0e4c473413981320e1402783f5019b10fc302407180ae215a035c04f00d60e1400e8011013227f41f7406b870a0664027806b027a104400c8011020a0b3400e8373019a00ac241840880d70e14027806b08ee04e2035c02b00d606641c2804f07560e441d583b907b6026402c805710161fc431283c5077a0f241fa819b10521edc0388339004e02a40a78379142620bc28c881304e21fa44138802829f02a4038805910160284025801b0b82170c2ba857f029e09d4128824b101d0eae02a83b907b6027c04c80590096006438f8625078a0ef41e483f50e520ce439784d90b4217042e383ab08ae116438d8161104e0632204c4cd00b6015c290842e80d7013c1c2806b095604e631289a280d70e1402d8199009e00ac04c805707de0ef409c87ef103e066c1eb806b0812016c02b8483085d01ae02d809907de04e41e487b300d60f14312853900b6015c3f7805910120154393809907ea012c294851d08aa204408b8000827304f45338529027106661c2804f0132016402a81990c4a268c1c3c7cd07e906661c2804f003a004420683c506dd05fe292842e826f027c04c817f026e0752027c02b09062832000c0b104e215bc027856700020172095c12b11b20e6446e412b872a1752015c385025616540158387094a0e2c1c781990ed212744704199870e12942ca802b03320e3c1c8838b070a14e431288e2894b16540158387094a06641c2805b093a1e2447783970f0623623c4c38707320e542ca802b094a12740cc838500b623743c1c5390c4b02641e38a6907e1186630c82910c49129602d87828333016c0cc84a50f0723b41cc88f083330e441c784a511ed002e0cc800a8ed3007400884130c5711dc1b7439389b6180a1c3c595005628341c2809900b6015431583f10ed20e1c1c683930f061e521c3c769070e0e1404c83f10f0729a448a438780b601543d283870f351da604c838507e21274252805500b61e841c285390f5629a41c487968ecb00444f4872d89f214e2315c02b00b6015439687650c561e823b2c72d00b601543b2879507261e923b2c055070e0e343cd472d8b2a00ac50683c7122900ae2ca812b070a016c02a801d002200ac25084b10f121e8c09e87af07121cb43cc4139882221ac066c411027100ae2ca802b07160e5c02d84a111e100ae2ca812b019a12840154139803a00441b984fb06dd00ae1c2801d002200ac258876502721cb620883730e5a0dba09cc13d0272221a3b2c4b311191cb627d886a80571cb402d805700320044057876511b6230c42d8411027a06440828101059a05a401588a08ecb0e141c884ab096210d4472801d00220dcc4aa836e805717c4015472d870a007400c8011022e1cb4208837306de040427d84b1120d1cb602b84a10966215408f888c8b2b03342ca472b8f160e243c1462b8f2e0e243d545d5872e23ba095c12b019a015402d8727104620941cc882109421656526862a825703341c2809900b204ac1c58391071e20ac40e880b105a12841fa83ef14aa0f14525862909b62054417412b949a0154396805502560e34397412b80aa1cac2508594819b125c0668a4d025616561c2809907ea015402c871f00b61c9c2ea872e89331364317412b8b2a125c52680cd070a026402d805900aa126409587850f420fd452a813d08aa103c4e48765102a139c301861b8376186a3b2c05500b6125c04c838507ea29543d0813d08aa103c02c805b00aa1db43d2881509ae1e9a2caca4d117d126652688c1112603341c28a4d013204ac2ca84990eca))) (q (q (ReplayFast.packedGroup 6 0x3c128824b116900b602a800101be015c0a08a6a801b066c086400b80b60034005859100820034000805700b6002c426811b005a00a41c280990c4a12cc1f783f507720f141e487d7015201742b4857500f205a44e481dc8083003402d8867001700b4006800100b6014c04a800b11720e6445d400b812a022c0168001001a002c02d83850132010403584b707dd002e04b80cb023602c406f8385013e026402d8059009602b4059800b073222c4475827112b6159c2b4858b0aea042c46a8323131602ac478400b823602c404f809900b6016402588af001623a4138895b0646159c2b48575131602ac47640b3803a00441de890d13c60dba056c7e507321f8a055c19b141d025e02d805710b20e6442e4095870a01b4016408b805a003402d838500da04aa03bc4a7141901be16d860c80db027c04c813f081212cc0ea83ef07ea11fc413400b8162016c02c805710b222bc46982710015014e0298385081201ae1c2805b0c4a04aa029c05b01be0e1404c801d002201ac029812b07de0dbc1b884af082e148411484cc80a70c9c38e84ad00a501ae193804f070a026425b898907e9014e19389750e39013e04f809908fe0cfa020c3c9025500b6016805b0de900b6020819100ae016c0ca885b001a0004092805501be0e140278915094212740168143015a06342fd404f80ae016c09280af00520e1404c83ef077221741cb885300ba0f242b487bf0aea00ca020c00d000204940578029070a027c04c805b003201041f78a5507ea0ee4029804f00d611fc23883c502c21f1c036839700de15dc01987e480df049405780290ad501b6050809f00b6015c3ee885310da00cc065806d0aee23342c7810a80d70ee409280af0052016c02585391312145c035839700ba159c2b4857500661f543f387dd04e20ef44db87e080d7049401487e5117600cc498895a809f02641c283f514aa0fbc1e483c307960494057802900b6012c29c89890a2e013c13c806b072e235c40c805c80d709e409280af00b6012c47588bb136e17b2029c099070a0fbc006805b0002016402987d1079222a41cb88b080a7015c02d8059107a032c04c83ef077200a401985770b1e1602027c8df072e23ca020c00d000204940578029008215ac2cd4041892e00340008125015e06fc016c09f02d2006402d8001001a00b43e3816108da05c41c280410c4a1f741cb87e48083245429c84b1141900b60b58169013e026400c8011011a11dc1e483c3005a26940b0402d80b60e144368219072a21c2006c05b00aa00041c280570f0a1cec065800d0f4200b43aa8119032204342c7859b008212ac02980ab009d014e255849700aa016c02b873b032204640df8171009f086438a404180aa016c02b873b00021e1401687550322032c08c810d0b2616bc2c6838500aa016c3aa809907de0fd42878041009e00bc01a871507921e52027c3b90aea015402d80570e76032c02c876d009600cc38a83c90f2a0f0c027879f0eea0cdc007404f81320044045825100b2016c02a876d04be1df413880b3052900ce0b8803280830ee42c3857500aa016c02b873b0eaa0464065816900821c541e48a070f29003e03781e1001d01060178033815601e2016c05b00aa00343d08385013200b4019871d06520fbc52a89068067016c02a800d09661e82016c13f013e026425981d4801b015402d80570e76047421880df013e0064016800d0e2a00cc3a2816102fa05d40a189d30bfd00ce02a805b00ae1cec08e80df005a003438a8431070a02640088033011a022c02083cb09fe016c02b842d0a720ca425481dc8083015402d80570e76047421880df0eaa050c0b585fa8067015402d80570e7604740658197021a16342c3800d0e2a10c406f816901c600d401987950ec601040a185ff08fa274a020c0990082015402d801d0022060429c832904521df44e985490c320dbc0448608801b015402d80570e76032c0278745032e15e4006404f805e015402d80570e76032c02c876d013e00640b0816702d2038c2c285890b1615dc085810d0f1e025417b807706421dd2016c43113c600ae5268626801b00bc0704009803a004423a862a800f148420d4001870a026402d80550056013c0358001005a0fbc1fa8a55012e001c393805500b604dc3aa87a5027a01643b6800900a6145c3d384d70019014e09e8198801b016c02c84e70a3e18a430185570c35002609e851d0331001e1c28a5501320fd402d805900ae01541ed81b90e4a1dac39c879b027a04dc0cd84d90ea6001c3bd851909ce1e7426a8628800f136413880b3000e0de4004800d00a506e61c283db01320fbc52a83f500b2015c02a833507121cbc39f813d026e066c3ad87710372145c0cc41b980b6016402a84e70f3a012c13c84db0c52180c2fb83790b8606e42bf4097800201ac02fc05b00aa017a016c00100d6013c02d8055005a025c2598754812f015404b84b30ea5025e02a838909661d6a016c00100d6016c02a802d00bf1cac3c2402d805a0004035804f0056016c02a84ab012e1e5402f87a4843312c410c405f80b601541c284b100be1c5410cc0ad0a71017e2588195070a02ac01885390142016c02a801b0432146c27c851506ee1df412587a70f3e09c43ba83dd09ae017a10cc0a10132016c02a804b00360fc41dc84ff0782) (ReplayFast.packedGroup 6 0xd2423886a1003a0e3c1ef83ad02ea0ef41eb43d98bba13ba1dec3bd09961484291820f0b450f5e26984cd06d227321e1c2b306590e5629185b4870f0ad44b8437986fe109a1a4c6a104eb09d41d8401d86f20d241ca83c3070e0ec400e82af014a0f1605d8268870f026c1d88017011a0e1a1e1c09d053a0ec4134801701190e36154838c877309a41038399817602321cac3790d4209141d8801d00420d2c4f383530996134c1a5821300490e4e035826c867b0cf41d8438f880e0574233434386860ec21a4c47302b2119c1a483b0871b08241334387855209a21bcc47112fd0dde0db81b30c9d0cfe0aa818a8323064433343398a8e150a000c0010c3d0cde010801702090ca62008024864f153429f432389e6173422d43218d420b661db8275869609d214ac1a501ae058213cc0c507e909d619e84ca84e30d740cc425f8806033c2174219822a10ba0f5c0250586077e201852683bb0bcc2a141bf83ca13420dcc369042613420d8c04904d9066e000860a833308242694197841209b20c8c1b50c91060e1bf84e682eb000430e4169854e09b20a7c1ad03bd04fe2a58a1a827b04942f5413988ea28aa057c46f015d012e25a804a826f11cc4e14131834616fa095c2db13a9043605b899c82170aec17c40e388722972070c5510a6103362a48a3e819700fc0c140b58a8e1502059c3b307620fe419e841a816310dc4cc40af82b200ca056c4910a7d02ae222842c81431d0c1b840978322047c37f400585760bea001c003000902561ff8491084d022e24889c080f701140834077918e232c27688b48083010450c886880df11d420b406d89d21b9a035c0b5135d017601c80cf025e0402019c3f908cd006e2618024801f07ac493400d88f21554396400b819e04c2004c1e30441000602b800b001a0004004838f0722217a004c05700aa1cf41c6873e8003015c02a800d001e002c1c28001001201b43984009870a0e4402b806d1069000600d800d0016000406f8385036200cc1c5839100ba0024027806b00ae026402d805914aa0fd429c85170f8620fc43184e702e2136c303406b80ae0f1442b4009870a0e2c1c880570012215a02ec38501320fba019c01b070a02641f78001001a015c02a80330e0a05c40d8801b0016037c1c28099009e29541fa805d078a053a02ec05500ae0164399805b0a72145c39f84e709b2181a027c47f031900ce006800b00aa015c1c28009029d006e006800b0002006c1c884a10966015c019804f032a2182027c057106900ce1c884b300ae20d41c8838b070a015c019885700ae00243e14033824a02bc014849702e2116200dc00d001604e41c286250725003600d800f070a01b40198001009e006c06f838501320034037402b88f6106a006c00100ba046c0058391071600a4027801b01960e1424b84a1111e02bc015800c80bb013c019801b0002003c005838500aa01ac08c80770966017203cc1750119017602e83890ea501de06f8385013201be526845507ee106c23d83ee80d7013c019801b00020e14035806f14ca1152037c0df013e026402a801900220fdc20d847d08f611bc0ea85fb02c20234383406b8066033400d405f89f6014e23b8978809f0e1400d800f0016000402c805500a6013c08d805d00be10e4035806f09321d2a037c38500d901ae1c2805b00b2139c037862500d501be04c84b10a2e0fd2035c11b070a017c206853880bf007400883730b6e016402a805d0c461364036874a80bb0154036875a809f006c0278439006617fa029c03300020464535404f80661812025c3290e3900ce00782e905c21842006c191019600342c7859b037e05c43ef402b815e00242f1800d801a239200dc02b0002006c08d80df00ae01540198143144e17fa020c17102d61f22019c0770057002c00d80010236003c06f805700aa29343028143149a0e141c7838b0722026402c83ef14aa0fd4015853911660f6428b862f09b623e2015c059009e0f1419188ab119e0b6430b401b8002006c06f803300ee0e1404c83ef0e8600aa019c11d01be015c02a80408037000406f805700aa006c0198041828629742ff403380aa01643b7800f070a026403b83ef14aa0fd4019855706461e4429c82d908f61852019c385013201dc1f783f514aa013c4bf402d863e126c2eb85bc803701540078001070a027c04c811702321d6400d802d00ee076a016c0df065200b4257841d00dd00b604f809907de295448381d48037015400081190eb2045c1c280770c4a027c04c801a801f000402a800f005a00cc08d811d0f0d00ce016800b00ae015439b838f109d00b600080df001e295c08b805500160e1402b80330e6e0e2c016884a80670004007811b00be003c0008385022e037c52b802d813e026420484b300370fbc4ab83f4801f0154007800b0e56015402c83850132006c1e2838700360ee40008055001e0e140048711005e015c39b80cb005a1d440c880330bce15da016c4b300ed006e00080df070a026400e801107de289c1b740098c4a02641e483ef07e215540048538801f002c1c2809900b60e4400780a9015e164443387db11120f2425983ee801f0004014805d00160e440008029070a028404c805b00b2015c025801b0ad215d42c88867114e214401684b301960fbc1dc83bd0792231c3ed833900f6)) (q (ReplayFast.packedGroup 6 0xb1413146d789fa132a26ac4d5033e061a36ac03902091b3627a89da8d6713e413346b188de022a303c1cf0c0d1aae07b82d68d33012410b464f85c2193a349c5af004a039c168439f873e08e2272c4c10702139233dc0f708a21062327c4f5041a0c8448884cd05a60d0402380e70049192606b842e875f14fc24883ae8c5f1494214462b880610aa314c2ad0aae0cc22c9c4910b25188e121804a8303060429c4621818201540d780a48c3f049408f87ea806711bc019461d86be298a30dc2e5028d046608d81190eb5186627c8557055a147a1cac549072916560448594837313fc0dc419989fa066230bc4fb13a1121e23684868b2311cc2c8420189fa0802155c46f13d50a6e155829b01491856023891f0201182e10488c48c13142c2a046078a96264c186830b126e0292301c4f505be24f21b7c04706dd180615f82d0889b1504143831905fa03640b0406f889a01ba061c281018517fe186830b0149176e23a85da8bfb205c3c3811b109d17ee02180470309145e27a83690a2d17e625e8359099517de26984cd097a0dba2fac12502321cd22f8c4f506d6145a2d5c36b0b5506760ce81668bdb011c0824155804a055428e434d88020d3212dc23f04b5121e24389c08bd71fec3a88a590e45179e1ac83fb0835178e27a84cc8baf06bc17d45d581de076a2c8c1570b21173604d83ee8b97012426545c985760b4206bc1a501ae04522e3c1a702cd170e156826c8b7b16f433e45c1821e050a0a9c15308cd16fe19d85ae8b7b1a2c11f86b88b77133429184bd097e0b542dbc0eb004916be15e82bf004916ae1ac85aa8b270ffc2c945ab81f6168a0bdc64d02f61b622d1ca3105aa0af401245a181f60b5a2cec0ef05ad166e06980d50a4d165623f89a68b2711cc2324591880e119a2c4c4791479161e1e085388aef10ac4c684268aeb08e401d82328ad30b6c4e5452f869e0b3a279c48b019912b61848992875707141d543e38622054417d4395861e14242a04319861e12b417c42d987c602920bbc42f06fe1152025c04b02ee1ad40bb804b05760c6407d82d505b211f4316839489c70e0427144ef8a4e006e260801a890b130c2ba444786aa106a1e1c55707850eee21b89d2872b082c0fd834f11fe098c20d434f83f6082c0124323851a0a24273431f85ca272a18cc17700961b6a16fc5490a0e03342e7851e82ef05dc02586d705be1aba16cc01f09e5080e21c852a83cb285c1ee4177809605dc0f286a10a8e0b9c2974177944605dc1018547120e13dc02582d90d661a3c349867b0c820a4421981bb00590b6616c82df857603ec4fb42d98096052c35041e586120aec16f810b0632079416742038096052c358814b02ee012c34986a1040604dc35542038d32115c1d483b3040624bc3204203886610e438041778a8e25da0a5c2e31241012e09b814b092e151c2bb804b02ed05ee21986cc82ef125c2a38202829705ec2bb8a3902f6012c34f817b00961a940bd85770296297c27a82d90952012c34e860d0d1a1a5c1d484470c7e06ec37b80c502ee0e541f7417b829612a415d856902f602ba18cc30902160c64125414b8096052c2bb8a390d4a0ecc34e868d0cf21a5c35382910752285437e4319850e26120a5c14b0576012c2c386d88297052c02585890da9052e0a5804b0b121b7a0a5c2bb127e0aec025814b0b0e1a020a5c5910576012c18f85890d8a1934368829101de0ea416a85b502960c8c11e810b06020c642dd85cb12010c7e2c882bb042a012c2c386c50da2189c14881bb075213bc10684cf069e0c7c24283ba8b230aec02585870dc1163e20085268b1b0b844fa458b8a9e25da2c4c2bb0b0f0b8c4a24585841a133a101c627057613ec1018155042a13bc26584cd06ae242210ac0f9042a0b522c0c56b0086062a2bfc363099d15e629983328aef012c354439584060e5416082c306a515d610f84e48adf13d4462456d89ea134a2a9c4bb0aa5052617281488ad7061c0c580b7011d15a627a82028acf0054011836e8abb0ea41914203840616d42664517841e134a277c4bf097a145a09bc491026d080e29184bf07b9038e26d82f8810305542da404b8102012c1ac836b07ee038c2528516809702041b5835906ca11f42ae82bb01f60b4416a84c9040614e427785170096274a2aec08106d60d641fb84a50c22145a057c20d05a90206057847d095202041fb8415086e0fb222cc50309e1020623e84a9010211641de408186b613ec23e83d301020fd22a8c32f04520cc2298c43914bd147626d82fa8a370fdc293451789b60094279c15507b913be0c681870ac2055404c802489b70b04161802489ab061c0c580b703b512d61db83d289630f4c05d83f4815f124405744af8a9a0c2449682fd095b0a1c2a044ab8a9a0c242a144a989ea25fa19ec3650679129616084bf0a4d12660e38330872b132c1ca84d2892f13ec48344858b9216ea241c4bb099d116e2a3853e88b30d2c1db443f86ca0ef627d84ca803b00741de8409887216e21dec3bd071e1ad21fcc4c30a4d0f7617f85ab05f509d627a8274877b1ad427a801d08de25fa190c4bf03fa1332100c4bf0402133200ec01d077a13dc19043bd803a0eca0dfc1bf04950e3e27a82d882fb05f413541bf897e06fa1a4c01f049505d629184e2803b007427a86a0803b) (ReplayFast.packedGroup 6 0x11440a2814701e20762055c05500ae20842298147038a016c02b81310155074e02b8055088a051a08bc1171242184208bc1171242189a08bc1171042027c04c805700aa208c0ed81d3089203ec08e48239042015c02a843704ad20864908000903f03ec0b8852505a1206e27a891080df10ec037467b8bfe16fa18fc2e5127101be07b82dd00de051602a8057028901be07b89f10a4a105c23d82dd00de206c33d83ed0bb20c7a33dc7390d260d4433d481b857a27c2227c35f089e14ac299853513d9159625281ea8817166c20585648f7b1ef42ff856290330a0c133481789f62312193c32706250df61be81748d5f03d420c467b91fe19ea203c527080b101c2028024820f1484357407b80f6041c2684815879e25a2409c1231139204625083ec8ec3057420380dc85eb069c17a8760901f00743ee472780aa00e4393450587fe10a2275c4eb0ddd030e2a080c30a8511360c285050899202e2a68a488feb13f43fa820106a5202629283fb07fa0d3c4dc4807811213fc25a45b1829a16c2178c14d05e116c618185b105e1200e0d0871490030824154856d079209b209fc48b0a8604fc0d087a68ff701ac13247f58fea132a3fbc38312811fd62cf821309a509be245826e83f307e410380248fdf0fdc4f746af81ba006a178c30305e11a3e4018119106919863578661036e1a3a3f6c3ff0922022c4d484288fd71b9c20d47e992d209923f3ca2f08c91f8e104856c8d6328ec234c423135227021d6c3ff09221ac43ee89a9068610ba0afc15f08d103d607480f5004905a61d681688f97068c4ca42df85be24f239cc4510f9512762ac873884e313fc13843cb893a0f2a223c47b088d1d2e170874a8d670ab435947e1886e27622e1c4f90b851f7623789c4889b06944a143c981760f221d5c30f089907260e483aa85bf292c16f438d89fa0e323a8c751047102de05b896880f302dc03c4565808a1592231c463076d1f6e19d894c8f6703343d9893c8f9b03dc3c246b98f9a1ae2016c1b700591f5e248846f012a0d0c4e247cd8a8e1f323eac4f9133d0136026804a8f9b1f3429547d18562071c19945bf8a9a16fa3e6c4390d49086e462822504351f2e07a836108311f262ac89f9139d1f1e25d86168f770dfc1fb84268e7311e439c43b583fa0ed217cc7bf11f60be2249c49302a51ede062828c84a710443db407380e6094c3dd47c58856033c2bb47c3808e104448f8104846308c43dfc289044105ce0a681b3060605cc2cc82f08b7f16fc2a14717823e048438b47bd8bfe1d944de47b986ba12122dfc54d065e0cb4061854082cb016c2df415f82be05940d484648f6f011c19b837280e701cc129883904b221023dac015003e04023d9c2891305159e00f80230ace0f5c1b947b181f203ac00d47ad808e252a3d3c26f0a851e8e0d58289062500fe0c4803f030d16ce0d081d9013a0c4a194c0d5065113c627885b305dd1e8610885a28f3f03440b0479d807e0e623c1c5370f06279416a47998b5e149a2b1c5490a810c7618188fd0ac60c72036c6cf00da1baa2cec2e10b391e5e0d7893c876b167c267434b86960ed239ac0f90ee90a862a482a10e691e562d782d48f23133c3c4c52305a900ae1b3802a8aff12ec2bf4737854e08d2271c4c109c51c8e27f826c8bfb008400b80fe824f14cc196411d8bfa04743f681270e6d0476091811d0e451e1e27c84ff07e11c0606383f484af1c0412b471b87ee1c6a3c2c43b13a51e0e1ac836b0826168a3bfc2bf01d6277a2afc5350a6625ac1e9428d851a157a3bac2bb05a909f613e82208ee707c4127476d868a0e0a131c26314051dae4b6842e8ed30ad4060823a8e670fdc399473b89f20aa439d441f883e149a3a8c0090475095e4428751024620ca12ac0150441094e12a825704a61ef212ac7b904aa20ea0a9c47302a51d962a48714820f011c083476385fe069c17c43cb81760f2c1f7476181b2057a387c1b702e515be2b7822104691c3623f81888e0f08fc0b7c29102dd010602087068ba311e44bc457186be02c2275c25704aa201a026c4ff120d009e01384eb009a17442b847058f8e1c12385c70d0ec21c2c129870e8ec3095412b87608ebf13d428f470d8e1a1d7c12c87728eb30ffc23543d789f60f5a3a5c2050b39187e074810f08760512003c47b06ca001c30b4169804210144c3861f08c9020e04184ff02d11d163a2824501c51d16012815d0a391cf613580b901191cee1028266817b02f401d4739839612e21e4c3c912d11cd6284851e8e6710bc214843707051cc627a8547016a147a1e1c2db07851cae0d184aa8e53108427347278b360092392c24505fd169e00a85a68e4300fc049471f84121c7627e84cc8e3711ec1b284148e2b12542a145d7846608d403382ea88b706a42eb40b588b6173c05a46f587ee274c20a80470de91c4602384148c1713f4305448589f6134a0b8c47d083502a624284e500490136054804c82df23f4181896282d705c40b7816b0f9505c63e2817110c91c1638287b28e0f1ed43fb816d10011c163ff816d0fe91c0652d8129023e213a37fc6ff0252047c42346ff8e6a04843bf46fd803e03fa37bc59b01fd136622b81608007136400146f5819e263a376c09b07e11b9e00986e68c3f06a40af45f58c3e17d439046e780420dc2162c0230042)))) (q (q (q (ReplayFast.packedGroup 6 0x27a324c54d1071188e106835305c20b3a1a9c523057a0afc1a985848b2f10dc3dd40ab85c202ac2e4457f848a07d2222c20f0afd073e2488649138105260e7814886f30dfc3ac8379085e111406b43179326165c2f04273886e275a0a8c35f0ad9042e18b827281530dfc0544005800a042c0a88623014906b6290852301ba06b445dc1ab0a851cee24a853e87270aa427c873b11f608141c94819903208d20adc0210026038c28e824302b60292161c2c30806044c0ad80dc917302944cb84950851189e214839d085d158e2a487150c4e158a3b2c3110ec922ce16d88b28ec30b0c3b04127856608ec11c800905160a24093410985ea069c08482d0916703ec40f82d1115f0d841a885ae892722cc10581fb115d086624983ff0b22086245ac525057e15da459c2cf05ae03e42d748af802216bc168442d835e06ac2164809857a2022433c86110ce25ca228c45105551a4e2e68692900313e439d8205055223ec136823504660b8401b45f789fa17da205c2ad0815122627c880088db11b424445f781de09b404285f691570a8411043c5878a0fba2d5c4ff130110fe25d843e889308342d584488b3b08342ce48a981ea1e123e9c3a9047e01d43e94817841a205a453c34f0ee91f9e1c085ae8913148424487e687270e4c11a48a186ae0ef22cdc59b0201224e248846f14750f5e27d83d6910f12444d5413986be04e2224c20d110d04e6224813911120fec1fe888d841e07f401244b9865e16dc25c472389fa1c8a444c4cf09a614844914887899e1e44442c4bd097e10623d0c4190f41220e2cf84ca90ff173449a487189a613341b5859e87af134c1ab83d690db10ec38d486b897a1fda434c9290b35219e3db833290cb0fdc217449387fe124a093c557024e147a431c4a30a4d214e3888024883b0fa4052441981fa214a1b3c47b06ce105c20a835501e90d9e23d83fb094603d41b3841c8143028420c47118e22105a430c5370a6a147a42ec1af0149216e1a8802490a703b4012484f8a16029239bc0650e6d0c1616d85c905760c140fd820b109e0ca442c84ef0f6203b4073885290b30ca42934857880213ba42ac1d1126d214e15d830505b6082c2da85c910a30344080484f85760b6c4f9484d93b613dc2ec47ef886a1fba425c9c107fe1ef622a80d708511c36044870c893b156451641cb83961ef424e43b586060ed2423c2a107c921063ea804a907f13dc16f483d8b8e160241dc50d0a8120e618f867a90670fdc277482f8a6e09b218ec291063910f6248843c8b070a6415380a48317160c13440c38a9a0c94061405580aa062a2e3c5c70e2a059a416c2bb028920ae16283708dff1bfc43f4829835610ba413c237046602fc03445618136158226ac0d709a9208e119896f046d20860d381a10dda0f3451248098f6a0b52205c3090a9a12643a240b981720242000c00108150f9600083e48cf7000433d44078002101a202c0010809041e00081068d5f00043574565800215923fac0011011030e00080c283f300040fc40f5800203d23e4c0010fe91ede00087b68f7b00043e445bf800216fa1c3c001070d1e8600087a08f2b00043ca45678002159a194c0010651006e000801a89df000427747b180021ec23c1c0010f051e6600087988e8b00043de42638002098a146c00105191cc600087448b3f00042cf41eb800207aa301c0010c0502d600080b48d63000439840a9800202a2071c00101c50a6e000829a8bff00042ff46078002181a349c0011361193e000864e8c5b00043494627800226f20aac00102a916ee00085ba8b5f00042d745ab800216aa16cc00105b10fae00083ea8b4700042d1434f80020d3a26dc00109b51476000851c87af00041eb435380020d4a312c00114090abe00082ae8c2300044da4605800226fa2e7c001136516de00085ce85470004151452f8002242a052c0010149009600080248947000447f449b89f20b7a23bc2bb05c227ca229c34308d510f635887ec81330ffc2488098876b08fc278431b849e160c142854085cf13fc044826a827f152c23b813e84af06ac3d3419d85c207a20a9c2c3057603fa08ec43b13c502ae073809f800214ba04cc1530f4d016e248842880b30c6c24d405780020ed202ac19d031900661aa893a8023000407c85b6800302ac00082e7000214b405540018c4e0004008847d01622084000401188a602ac159805900ae015400c80110c220b6c302843d00b602640808257086a1c0204cc0590032004430880ab05b6016c080843d013e02640ea843508ea1fbc3128a3c80b7026402b805505a2047452b84a300b510f6055861105b6016404f809900ae015400c8011087a040421b8a0d04ae129c0ea443d813e026402b8055023a295c21e81d480b302ac172805900aa08dc316820d0c2120861af862c8e470844136460d89f6240a229c6110156016402a82db0471110e27b898083b715644ac419b83360b520b8c0fb137214940b841d981f626e4292841680b7016c02b817e83a713dc4e441c581f605c20a3c46f13c104c6286853e815702ac0988443086e189a055c1470155066e292841a828f0004171819a828b08144dc413194be220a08bc5030d7103be04487228157248408b8605015604c4410809f013211140e9814503b203bc30641319042027c04c805700aa) (ReplayFast.packedGroup 6 0x4d404f80bf8a9a0cca04fc077017e0fd203bc077013e0b6c4e781db0b1211e4410807705b6027c0ed89cf04fe0d5405240c78042237204fc07705b6027c0638557065a0ccc0e3828d14a6147a063c2db11c5027e159870080ef0b6c0e9809f0ab20ccc0e88077093a0f0c2ba409f856601de0638205018e074c2ac82db00ee127419981c10c02027c1688525057e0af43b5855905b60d3c1c083fc813f074c03b80c7008a0b6c24e85590666070430081fb06520c9c1fe4077813e074c03b8441029101de16d81d305a20d5414f80c7057e0d3c197832501c2083411184e500da172412483f112060b641e089ad035617ac03b8654813f031c0e982db041a027c0c7836d078e240a0c7c375064a0a7c0e982db06aa063c22089970c35063e16d81d3018e0dd4192809f053e083402282cb04c2038418a87bd020203440fb8305060e01b4367894f0e121f7c319818f0e321d6c0b6874683ef074c16d80c706ea0c04106828f03ee038437486c30d0a096c11f85a90be60bba063c1d305b6031c167852505ae15641998231025a0c9e26f876a818f074c16d860705b6074c1ba8325013e0b5c0f482cf0a46156442680c70c1a16142688537064e12e2063c1d305b6038436d409f886a027c23a80c686eb0a7c16d81d306aa0cbe2ac832f038202920e9c2db0a5a1fcc16d837503a6157c2ab88668abf0acc1bac78b10b21fcc38087ad06ea0b6c3ff820d040a07ec10585e90abe0ff23d6c78b05b60e043d682d705a20afc1a747ad8f161c0416d84df8476011416581fb0fca137c11c478b90b2217c3d6855705b615a4159823103f6082c3c58919025a0ca421547ad85b61fcc42c885f11020b3c1688045127e01b444d857f03f627cc3d682930abe1c041fe489b88aa05ec464488185b60af4380854d07f9217e42c82db10be07ec10588810f171e2c168488185960ca427780e708aa1f1242fc2db059e1e2e29282bf0c92236a37cc3810df11c26384878a90b31fcc16d847b03a6238a099c133085d215e1678237057a088237cc6f90a360afc15e88588fe71fcc1f647ff85b608ea099c133084d1fce15987f28ffb23040b247f38aae0b6c2ec83328c0304b430081148fe303ac07c82c90f9f167c293447988f22622063c0c713120fc2382c42106861f72381ca6708aa22f416a468f88221852092c4cd118a1e0a08fc68f024a047c3f8416b8e0a1c0c1c5816b0dde1f3c0b687f28fcb077c42b80248f9f1ff41c587fe8f07148429184bd05aa0e0c3e2419b8f06066a3e0c4150a6e134205ec0bd10bd1c5e3e087170f9d0fae23e847f06d9046608c873e865708e41fe87510f7e156419543c38ad207041e1828907d50cae0ea832a8db316bc36c47098e1222020c7c39707162254439818f0fc9217e09a82d68f57226c3d5811f10bd2136023859a8f6f011c1b942dd85ba155c115849d06660cb43db884c8fbf223c43787df031e1e6a451c38b116108c616782bd046121561df83b08f77228c1c588a48ee70b74296441789fa105a376c021002e04020eac09d01460752250c4fb06ae290a193c27f09421bb44d683268e470aec203441785ae03cc0f487cd0e46099c046c08d013a1dca1fec2390f7e0cb2118c23106590d562ac8854813f11ec1fe893b082e0d5407687bb013d1be629184c109861b6620c82d08c9b19b432686d9036a1be2474c23f0d01238e2a6870104f20cca3dec2cf05a2011448b428185021432108ca4504221ef416b42e788e6298213dc0ef05ce09ec3b94099826e0262145c28b0a811f360dc8211148a0b3c07988e280b70ffc02d457b88e2221a0dcc21109fe0b540dc85230af506e610882d50f2a148c0dc45e788f61f320cec20d0339066e2f3819b06d6168a078c0f111ce03d20ffc1ff0f29193e327820d0a46178a473c2c1048a239617f87630f3d238e1ab85ae91c311fc254467f836a19fa46fc9a1085d23761c088db88aa15da46ac3590b5d23464348100916b15244ae4095812a0dd444348a1886e2212396c5490e59221645a837b0b5d1e8627e84cd0a4608523bfc20d0f71085610a85ba8d8f1dfc3e441c58fea0712333c5490fa9185e1b28484800f185c442800686ef13f42fc820109a60dac3d041918cce0ddc0c886c68f7714943dd40ab857602aa435c4bb10d5076623e81d882d311c40b447cb818a1f2a338c4bd1141111e1fd84468757028c1d540038722000a2b3c0150acd199e3338633037619c22c2c2db097608342c2812b0f7b011c4a941cf8882152c4c9848b04de06ac317408b88e20ffc24881cf0f7a022a0bbc177123512d604380470969087e07e883283eb087c0fa47af91ca23c41c587ae8f2723543c9838b11a1236613688cf04d5234e17380ef119f0a6412748bd8a4a0b2445e48cb892a0292463ca3110c70dfc1fb84370aed1ece1a9894484bb082c12e473b819a0c2c2e744e78a92141c39d893d0f660c4c27382df013a0dfc529401b8036218a461c4c10b1d2306105804705ad22fe29288bd888e1eea42dc49306aa207a42cc419069e0b5a41cc38111691eee15e8419005616ba316c311061e02920e7c37f07fe073a2bfc2e10b5e18b21fec2db0a4a0ff41fd809e82e3087c2bf4145828a05c451882bd06c2216a2a9c47d0ae111161a9820d05aa111425d8553043e2162316c62d003e)) (q (ReplayFast.packedGroup 6 0x9f405787b3007502be18b83ec81231af436f86dd0d8a1b040e986e10a060c0c278403b8da61ba436186750dc600dc0a6855c806f076c374400d857a00ea002c2e305c20244102803705761dd403180af0e6a20b400680b905f2004419480e1068a1154217873711960c3c00240b987c6091417f81790b060992057c03705c2024415d82050eea018c057849107fe1414145842f0a4e1c141a28809098902be048803705c20aec102877500c60b8c47388e505f2090c05786db040a13f438f89110a42185439b88cb0c4d02be17180af00ba0b840488205006e1dd415d88e70726018c1bb83f701da0924070843700db01b405c40af81220e4c18b403785c200dc24880af0b260d0c10c40af806e024417082e300ba09f402d8393062e1154046809f057e052204fc05b07fe124416e80af085e14d41a1815e806f0b8c048820505c2017409887a1001a04dc15f82c9061a1b6c15f82bd040a05140e2847d00aa01fc042803702ca027c4328299119504de09882e3012208143d089b90db50036006831682630b8c048820505c201741c9813105aa05c418b825482630b8c0488393040a0b8402e8523057a1c7c0988254813f206411a85330441024617082e301220aec0d6849107fe04dc293846d03ca035c282842f0e0a0d0c1a28455110e0c7c1ce85370f6a244404f41ad81220aec17081ad042a0f8c025821d0c0a178210ac1f30a36085210ec317009508563da825a835b06b40488775041a08c20d6c0910eea08340fd82bb0bb608bc02585b5029205820cdc3f707761faa0a4c4031255024617181490db6024402e820d033606b41ff87f0835b024402e820d033603ac07c82c90b3e1fc410a85e3065214cc12685c70b4a087441d83130136200c51b419b8f220b5429182bf099a14cc29b809910790526048832505c2017407d847d038a11241dd858109aa1b9c0ab829e815f12441ff805b0f4e150c21781a7029101060bd8455008219b2048c2e3012202bc36d413584fa0952057c2e304fa0244192805d05c20952048c32505c2083404884f50bc615b41508521097a02bc0cd80470c2a12a442883e90902232c09a419b812208343c485e2815f08342f185230a4215b417081510ae602bc20887c481230b8c02e832505c2075c048830703361b1412586f10d021b4403a866c83370fdc0cd82c901da03f43e7419b841a066a06ec1ad01ba108c3d3432585c60c942ed86da864b264c02e854b04de06ac245820d062e178c1f3852112361374217428b8592081427e82010e3e0ddc48882f9097a011c4cd87370e62067c188862482e3081427e8377011a185448841318a960c6c0b88221046a0a6441d8313091e04c2110c2210f7e0a2a0b9c6750d961afc37181730d850c7e3ba8761069d09563658191063d02e60eb81910df502464a480b90ab602440498235013a0952182c98d06090936482824d0a810c7e37186750d8616c435f430d89aa257c16d8114860f191c32b863d0c8a192c3838654860b257c2a142fb82c6069c177c1a90a85063e0128329019e10a201cc039031d0b7608a895f08d20b6e29a8714823717d43fc874f023620c2165c35908310ae60fb851a856713ac40242b18a92110a04fc37b013d09861a38132837706ec130405b89221fb402d853511761e9a14fc055051b010c047415788fa055c146849114750a360e280fb06a222bc1a782d484fb11bc3f68437087909860d9865a849706ec0d98672825704ac12581bb0ce507ce47281f304b70f74117879e8497192c0958668845f028c1258762811b08343dc84fd0d8e066438f820106c6148446c808d033d05c611787fa823f130c0b8407380e6046c3854101820218d208cc11f02321cba124c419114d08c617186da844f089c3c9422b841a178c29182d2844f089c3c683911199089e1cb83890f1d01a6190876900d2063a111c3a5031d07de1b588d48067035c211803283b71b0c11f8684813f131420f408f80aa023c04d81668077063c413809f0075074e36f88e90d81074610288d28397059c02a85d50311071e06083f2817b02f408a85610899070622286da835f097410287cd09fa067c4f982bd0a4a233c20b419f8e7a099a0c7c23b04fa08da0a4c42108a504ee223846f0166057a09ac46710aa11aa095c1b503661b22080c651036e192a05ec19f0c01027e04e822080cb028c04d82b880c7035c4b282fa80bb01742a6831f05b619ea02ec2db00c607ec105820d0296017436c86da80bb0b6c2df830d0a9a018c0fd820b00ba00841bd8401022a15dc217867b086e14f403282b10fa20404168837d065501de29281af105101be21b835106f60e9a031c05d05b60b3c296835300c622cc36d406385b6017403b806300dd01de16d823b05b614b416d829f10ae0b3c02e8353057e218c36d406f859e0b5c02e8885086e254a02ec09f00ee0b6c1aa803b00de1274220822b044e0a7c0e582d7059e0174317848d104500ee01d806900720b5a04fc2db0256027c05e806f0ee602fe2ce86da817b124c00b8077017a01a415880be825715a403b8135017a0b7416b409f813e01dc49f820d025614bc29182bd0e4e052409d812f08561ff42674149826a00e42cd806906b20ac42bc84d0813f027c296814900de1b6a0a4c077045602f405f40e1868a10aa04fc07705ae) (ReplayFast.packedGroup 6 0x1c15d801b0eea081410685b501ae00ac36d40338bc2122c46f402b800e1dd4102820d0b920174114822d0036176c0eb8033000e172400287750576230c1a7820d040a08a4283802b10c2066a019c6eb0d0a194c36582910235006e002800705760b8423b80ab0b1a09742e4802309821c8c12d400d800e1dd410581fb000a1c8c260831e800f052c0028007001a0ffc248801b01e6039c09987e709dd006e006800705c2275408e86da801b001c006892f017d003602e801b001a037c01e8005000e017427388170c460fb200dc007001a03cc002805d039e230c2bf400d800e0b844a389d500ba001401c84e70019001e002805d0036001c1ff84910076014c02d80370066022c376845507620de2019c491000a1be4019886480a7124400284930702086201bc05d000e00ec24883ff0036001402d82d105ae0afc105834f070204ec063842f015211a408a87a305b5001e00280070c161b6c02e8005000e182c01b80df01f601a2003c01b000a014c00380550926230c41c81c108a90156003803700361bb436d8005041a251440b835306de120a003c05d00a600dc00d80fb000e0952029c03700ba264c2ed854b04de068404d81a70db6083403640378036275401b86da8073251c002805d09e617844c9854b04de06ac03281a700720afc03b838109c20d3c1194039800a0b4c0fd820b00c500de00d89d5128e01742ed825510b6071423e819b1182023c2c0401b800a017400d83ff092200ec01b82c91186149c1fc87b10832022c0bb809f0226090201bc05d003600ec2488005006e00e4239821906fe212a01cc01b000a017401d8037011612441ff805b08aa0dfc217809f01ae11a415f81df0a6a037201bc05d003600ec248800508de278c0a385970fba00dc10280388077264c2a58487034e09ba01bc005003612444f1814700ba03343ee859708de176c01b80398e0602ca00dc00500be00ec164801b00a6006c002805d09ce00e200dc00507ee03b407e83f9003500ee02a805d000a017c273803b00a5015602f805d000a139c01d803980ba00e201dc05f000a0174041820505aa28c404681c508fa135402a807f010a021c0b2850b0075023600280830c16017402f8254810f081400284e30f29020e02e8083006f08343758685006e1b2c361816f0d7d020e02f800500ba020c4638255038a11f40ec8a310e06015414685808107001425d82b9090501b600288c5102e120c2228a370c29018e08387e480bf017400285db09e600e4029c60b0db5003633a86eb0d0a00dc37286cb0d861afc0db831c800f0014106894503ee120a002c14b001a001400380418eca0e541f2402b89ee0aec3ba81fb045e211a003c00d0576001400383e3005608142c180ee8057001c10e800c800f001c00682bb000a00ac102847709fe020c3ba80630082202437688d1098a021c293826d07fe0a6425a853510760c44052404186b60fdc449852711ce23942628243068a00ee46588648057003415d800500560b8405582d10b1e0a4c2bd81f28057001c36d8041000f0034002820d033a1dfc27d800700be1154092400d80560014006847f00ba22d401d820503a213fc041808901de09ec18b8015003e008c0ff829907fe232c2dd880703961edc2868545121e0e84216403b80ba001400688b5005600e636086bd0d8a1a0437081d302dd00ae002800d01f61fd42248447117e00ac2d18149069d001e1068006801b003403680390c9e1b6a01cc03b001a0234036805300710236006803b04561b6c036c00d05620012034c1730ca5014e00284f7041a1dfc28b8068807b1b2c36186750dc61b9402985990e1d003600680050bce00ec36d820d128a128401e40538d861afc17886e2801b014c00686da80a70034020c05d000a0d6c2ed806c801b0174002820d0efe001c006403d89f6148c2d7836909a100ee002803b007a0f7c400403d807a1b6c01e805d0076001427f805305c20d6c036403d8076001427f8053040a0b843bf81b9000e11543da88d90f06021c2cd403b85c2001402e803b059a07ec106820b058e00f4046854908860f841ef82fb03ae25ac020408d862e04d436d403d82d20ffc2628526807700ec36d803b00ba0b842ed81348077001400384fb0efe0b8402e800d0bc6206c1f082a10a4212fc2b9803d08aa15dc215856f02260e1a006c00d027e075c0bd864c801b0c5c22a40058076001400685c901d607a410581fb057616344f9849307c6045419483450096122c217400d829600ec0028091040a1684006808d0db5003601d80050122251c07c89f3040a1d2c0064091800a2484048820d0db60244105820d0076001407d881f08fa1e140cd8581017a055c0474091807600142d086db00ba001401d82cf0a46178c2d080908077001401d81e9041607ec0578405041a172415d80b90a4e12444688261098902e60578005007607a410581fb057611bc36c8293110d02be002803b03d207ec2e482bb13e6096a023c35f111100ee0a580050076011c36d81af0421011e4a389f3040a1aac07e88a1001900ee002805d015e152401d849107fe150c08487590686095c217403991a21ed41058038807702bc0a5803b000a0834115881b09ea178c02383410ed20a84190852311960b2c4cd8223031d02be0028921015e017404840af800a))) (q (q (ReplayFast.packedGroup 6 0x14dc0d8401f80ba004400c801f002e010c029401f80ba10ec008801906ce0e6200cc43b00360fdc00a801f0046129416080a101e220cc23780948023017421d800507ee018c008801500ee21b435a40118876004400c8367006e1e74015403788760d9c0358005058a010c05b80f5006d004621d800507ee07c40088535082a0b1445440198876018c002801b04d609a400c802b0e860124104882a80c713fc031401981d210ec2ed801b07ee079c00c82a907d9018e002801b07ee14dc27e87111056105202ec5db00360fdc031854d0b5601bc02e801107da13e4156874500fa09a202ec06f00c615342d585db0036081c02e83ec80df018c2a685ab00360a94037880b01de12aa010c0e300420bf2037c063054a15342d583f7002201bc1dc819e80df006c031854d0b56176c27c83ec80cf01fc34540638bb604940eb81010de500c64b3826c8037006c018835f017d006e018801b086e0fdc4bb853507760e6c3e24031816214d44bb8199017d006e033806f003602c449780670a6e00c413980e908a2014c0fc88e7103100c600d87ef06b60aa450a401b82560d441fb8739003603dc3ca401b87ee24bc1ad801b02560d7c39c81f1033e14cc10186b480370d44454812b00c60d441fb8739125e0d6c29b8413033e00c400d853711b2093c04e88148037043c1fb8739125e0d6c21b851d0586006c2c1826c82570d441af83f70e7210dc1ad81e7004a043c3ed862a80c7018c1af83f703ce019c2ed8351125e10dc0fc80f5021e187c1d1814305ca052c2d94063925e0d6c21b87d706a20d7c1fb873902560dfc0a6815b00c617ba0adc969117209fc1428264829b0c440a58161029904ae497835b086e1f5c1a883f70e7210ac08782950256053601284db0e4904ae1fb8437084e14ec215842d000a1ce4497835b0022067c29b83bb0dea0a5c09585ef14121fa2095c29b0af100c61398361004900661fb847b003100a601880290ddd04060958100816b1eac05a814c82af12f41a64153834602920a6c73f025220d20a4c1490bfa0e0a0a4c1490205052e00f8013125207aa055c0ab0b5905261fb87c4828f1d744098836828b05143188637036e18e20a2c1bb0cfe196209fc7bb0ecd04ee29b817c80d70d9c0354125800a0baa054c0a9024900be21989c6805300a401740ef818a03ba086c4bb0e39015e00f805681c3100407040df89ea0c8410487e30792236201ac54f091208243ea803481131864100855709fa022406f83e90f9204ec0868a60827713f4100808901be0fa42ff410d80260ab4314815b021a062a044c5570111037e2ec80df12f618a209bc40d06d904d62a684990662068c427407b8576034c29185250a6a14cc03d80b31482105421d8152826712cc13c4131870615cc25e8a6281bf0ab41e2403589120aa406f85f6805f00bc01a8712824b2254447838b0eb5045e08b86ba8247001408fc123023e0494321863f0872190438d83ec824b280432141238c8618fc2278640823f18fc2048642823b0b9c244411589a6132c25e888c81fb280407e410787220e5c46b40fd800a041c07e8555022a1aa208dc6770cde0ea4335411588ea26ea089c0050d2904262e584cc820f13d42aa891281fb13d425b40e5897a134200cc01910a500fe0c4803f0176039207dc023002e085a07cc0050d3d03ce17b895081df129c1f740e5879a1e1c4f440d788ae0eda06ac10301fe035420a408d886a040a026c5470099022627e8209090a185c13880850912182c29c8089079e0a3c13580050d461a9c11e86a50a0611642ee85e501ae144a044c539079e09b2042c0850e1a27ec068820907ad021604680ef011211fc27e82090402021446c80e5067d03be1ab84bd0dad023604684fd096d023647080ef0ce20232077c0c501dd023604283b7011a1f2c2c840ef8b2a0d741fa40ed800a1ada075c0050d71039e20885ec81bf153c2b683a10a55037600286a081af1a9c274869081030014354407380e6020415940c7802a1bf205fc0050d6902f62cf83bc81730c2427e8541095620ec140809d050e0cc41348181093d02d609081230eb502a60548389072e1d52059c3f706b20dac2b240af877e161a055c1a103460ce2054c88b07221d4a04fc5190169024614983b0811f02741f7408d854a0824077408b8a6a0cca043c01f0026085a042c201004a084c1eb407783ce01da041c4350e35020637784eb04b2203203fc14d0d5901e6341863d036a197203bc1f1033d01b6022821680bb1acc02e85c2804300840b040698b4e1a6202bc01500ad00661fd801880cb00142eb406385ca192202fc73b1279017618482430c521cac308405b81820fba02ac27d0922203a029c3f708761aba01ec86b0bc500ee2a6899e8073124425540378b820092019c59f080d00ae21d89d6803701ac03c8142802307c418d400d8a9a0c2c3044007838e0e9a002c14b000e0aec00288c3001a00ac00d8205023e00443ba401b800a001c15d88c3001a00ac24983e300361dd439a87b10022012c0fa8247132617440e482f7144a0b644f4401b800e0aec040834e801b001400382bb118612440068a110eb1003600d800705760ffc2938491000a035c0ae800d0066087c0bb402b800a001c15d88c3005600dc102860b023e106436d4037800e0aec00d82148057) (ReplayFast.packedGroup 6 0x15242958339084200d4176850f07d602a41138423006204fc02a8277012e000a018c1930215005639684f90a9201d41f780bb105e288401880c1018a00dc01a800d00e20bcc3b6806300be21040308a2310d20052031c6e704c5017e00286610151016e04f80708027004c151880a8057016c1f280750096107443f802b013e005c00280750096003411a806901f60e0c00b8a23006a01d40c880a880bb058406d80d9125500ae01580be80b701d41f2841d00b500ae00b802a803b00741df83b280072124421884507aa000a019c005006501563c0877b07121df200cc0550032005c06e405588120062019c2c506e500560028a0b00aa041400a8234804f07bc1104015802a088200cc0bf0056001400c86b4801f003427a832111550036031849b127a003c02e800d06121524283883f019a001416f824d0a6e017c42e80bb09c602b41d78033004d018e51c800f8a92141c03b875f149e24f402e8507001e10741448182801f003c03180be801f141c03b883f019a01d41f780bb014e24f403c80ef011e019c02e850f044a003c189804b017e16e41748423084205d4048806d0e1605143a4874f0eae1d340de875c80db20fc283807702ea02442dc80cd00ea0fbc05d80a701de00d4002850f00da0514054868f00e60e4408c889f10f62264276863a80e721f443b8879112e06f4448406d80da01cc08f406d8812040a033c077107e24f402e80cd00ea001403d80ef00f208ec11c808703c601b40a7806680f71074144839f064501e6047862080ef01741c34075940203f405f4071806e02fa037c4fb06ae0392035c49100410196232802080c309a4079818480ab21a436a40518876266201dc4fd097628cc084803b0bbe086a020c471004300140108a5f08721a7201dc4bb016500d601a8531022500d6002869080530c6441d4013861200a400981cd0386153425583ab02a5004e25680350022004a01aca390612153400985c5006a120448e86da806b12ac2a68309130a030c0098a39081604d405c86da806706244b0818c805315342e240078686001a00bc0fd144628e401a8017005e00a4019401980320e34154820901be0a0c03280110bed00de27e8549006e1c7c29184bd007200ec2a183110c5a0abc05d819680771cb427e8049040203f422d853d083a0abc1f2801107961204136821302a900e62a4851f0a8216dc29f40378a920472017c0050d1900a601a8a39000a03e431f86b90052001433c86b10a020ed402086888053162c002827500521a4434b869d0d6200bc1d4850107b2174a019c0050d0d00ae00b8080805315241ff85c5013202b450e8509034e0bd418984a502ba00cc052820f070e01840144017805613d4301801700720c841508037056a03042b7403986b2039200bc0170562180c07e854909ea0a842fc8203111a00dc15a869301821d44092843b0002170201bc563119602940d58732805713d430e87e102a210dc2fc84bf008a063c15083e9119500a62f184bf0add00062fc80f5097e132c00084cc802f005c1b284f500760dac049854901fa00140098203067a09341d68026802f13d401d800500e2015403884f5007603f401c80130e8a026c1f2801709a6030401b401781fa00e43a2809b07ca0fa42ec83f70836275c21c802b01fa13d401d8039000a1b341c781bf00261d1404d83e507d20adc053854905f601c418a8331011614f42f881310ada045411682250126032434a80a902d6005c03c8665023619dc11f81070eed005e3d7819500d6014400b886f0f3622dc4be881c802f00a400b4051904a1e9409e8872802f01441c583db066a1de422581e1002d01ae45688a30ee100de51c8037024d00e618585091309004e2a684ab095e0c2401c804b075612540b083490025005e00b857c80cf17ac0a0812280c716e42838729019901763cb80cc80a7069c0d4833880931524284829d0a3d008600286ac8027058c0b080130041010e34d866300ea19f201bc209059a1ae434d86630d5a16f4033855c804f1ae434d86630d5a1a2c3e9867c804708b416685fd1322011407f80d1004600dc081871b018e128c49282ab01aa14d4021834b097614dc21480cb0452089402480530a7a147c08f83850e3602d40768027022e051c09081290e81009e38b86ff00ba046c013889d02da21d2013c51109ae009c3b7405d8f5223d4288802680a71544092404983aa173a021c4bb0fed00de16684c7008a1bda011c023099200da011c2cd020611d406380450946008c20a4037859a040c23a8a3d0249008e166808c803f0f44512818d01a2039a00ec45d0039006607e8088802f005c29880050c1d005e0028612802314c400886670bb6006c1f68085017d004602e8011087600641b387d7002e0a9c21d83f7003e044402187110a6a0eac052401f88760fdc21484950b05005e02e843b002200641b387d7003e0fdc00b8023008610a424a80371195010e08880a5006f0c3c12180208047017421d801f0022006401183670fae0ecc05f8019002e043c01284fd0b3e0d640ab82690a3600ac212807b03b9008e02e801f0022006400b843b06ce006c1fb842b00460cec26d81eb06e2287c3fb402387ee017421d842b0022006404e801f003610543578535145203841c082f3107604c405f401788760fdc00b871100a6)) (q (ReplayFast.packedGroup 5 0x2e00080070012000c2fd801700220034017800b08fe247c4cd85df060a05fa006c40108060092005c007001200d40018005030e00042f68337004e0e0c12f40098016000c004400b807200bc0358015006d002601a8007000a00bc00480010072001c00d802f06da247c00e804b14c2004c38f82090276148c0188028801311fc00f8538800f00d400d800b07da0fd405d800f005a001c00680d1009d001e000803500360fb4016847f001e0fd405d800b000a00240c28007066e035a007c02f00d60104057800e805b000401040138076004a001c005000600043504003802600d4016802b000604cc01a400d8072007400684d8802307f4008401786da00340194003802e000a01cc0530005002e00580ab000500360068002806f002c3d3403594be000a018c00b13fd00be2a38002805b14a4001402b92ee000a010c0050042197a013c0e704a6034c50f4021800a1a1c0108023000a18fa011ca230005008606e80190036002c00180f9005e06cc28780050a8e297c218802d00b20a4418083030cf21a24104871f021a148c014401b9402000a00cc00301ba005c00286a68027248400140118ace015a005ca390005001e25883ec8007001435480018a6202fc0008007144e277400183ec800f000c0058045000200441b2843f017a19c41c180cf000d002e009800b00020064208803c803315b4009c00b000200443e3806f0706001e432800106ca020c27d800707ea02ec1e980d708c60062008c5db00020fb2005c00b00260dac067859f0a35002e0098365000e0dac1ac80cf0b3e0044120812f001600940f68236802304b41fb809b034a044401080111469004e003805104821fbc000801309f61732009c0cf10e1001e00083f70a6e11f4209840f000e1f0407284bf097603d420c8148800f001c06784130a6e01144414007881e104c29b800110d6132a000c0030a62000409c80be8003009c21b801b06b614c4002802b06be154c2b880470e4214dc00980eb000e1a6c02180010752008c3ec402b8a6202fa013c5310fc202fa00cc013003100863cc86f6801f003c0324019801e01ac00c401d88ae059a00cc467004100560ac8020802711bc010400f87fe0082006ca010099002629b803e800700640048003001a01d42a488fb0096088401382c1001e005429c801305fe117c02e401580ea012c00685490a2a004c17f853f08c20172004c4f90092000c00680390a3223ec004826680071d9400140138622028c177892c80070e5403a8005083a0f94009802b04a200dc396801d00b60fbc05380c50182005405f803500ea152429583390842000c09b805e8007) (ReplayFast.packedGroup 1 0x4001850f0031000e017802b004600040108001000e00d40178009000617ec00b800b092e000400b802f14c200143e1856a801700d4005847f1021)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16852 : (runProg 6 (evenMask 217) (s16852,get4 s16852 0) p16852).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6657 := (m.poolC false [36, 43] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h84 h91 h94 h103 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s16852 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z7078,(R u1 Z5 1),(R u1 Z5 1)⟩,Z897,(R u121 (R u107 Z2123 107) 121),Z4022⟩,⟨⟨Z288,(R Z7445 u28 28),Z288,Z288⟩,(R u71 Z1165 71),Z2396,(R (R Z5275 u42 42) u60 60)⟩,⟨Z488,Z1553,Z2825,(R u58 Z6657 58)⟩,⟨Z693,(R u107 Z1805 107),Z3388,(R Z6837 u116 116)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z7154,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z969 u91 91),(R u107 Z2220 107),(R (R Z4566 u42 42) u50 50)⟩,⟨⟨(R u71 Z328 71),Z7549,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u84 Z1215 84),(R u104 Z2485 104),(R (R (R Z5376 u26 26) u42 42) u50 50)⟩,⟨Z553,Z1637,(R u121 Z2961 121),Z6737⟩,⟨(R u71 Z739 71),(R u104 Z1855 104),Z3500,Z6865⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7227,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1046,(R u107 Z2275 107),(R (R Z4793 u26 26) u50 50)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z7750 u28 28),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,(R u121 Z1279 121),(R u121 Z2547 121),(R (R Z5549 u42 42) u60 60)⟩,⟨Z593,(R u65 Z1695 65),(R u127 (R (R Z3259 u123 123) u125 125) 127),Z6763⟩,⟨Z794,(R u104 Z1953 104),Z3644,Z6913⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z7290 u116 116),(R u84 Z179 84),(R u84 Z179 84)⟩,Z1114,Z2334,(R (R Z4946 u26 26) u50 50)⟩,⟨⟨(R Z461 u26 26),Z7812,(R Z461 u26 26),(R Z461 u26 26)⟩,(R u84 Z1434 84),Z2658,(R (R Z5786 u42 42) u60 60)⟩,⟨(R Z647 u69 69),Z1753,Z3326,Z6795⟩,⟨(R u1 Z823 1),(R u104 Z2070 104),Z3823,Z7016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z7100,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u84 Z903 84),Z2164,(R Z4214 u42 42)⟩,⟨⟨Z293,(R (R Z7451 u28 28) u116 116),Z293,Z293⟩,(R u71 Z1172 71),(R u127 Z2430 127),(R (R Z5330 u26 26) u42 42)⟩,⟨Z492,(R u127 Z1583 127),(R u127 Z2860 127),Z6716⟩,⟨(R Z702 u94 94),Z1821,Z3415,(R Z6845 u28 28)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z7161 u116 116),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z1007 84),(R (R u107 Z2238 107) u123 123),Z4654⟩,⟨⟨(R u7 Z335 7),Z7605,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u84 Z1221 84),Z2490,(R (R (R Z5380 u26 26) u42 42) u60 60)⟩,⟨Z564,Z1651,Z3116,Z6742⟩,⟨(R u71 Z746 71),Z1879,Z3527,Z6870⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7246 u116 116),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1070 u69 69),Z2279,(R Z4832 u50 50)⟩,⟨⟨Z387,(R (R Z7764 u28 28) u116 116),Z387,Z387⟩,Z1317,Z2605,(R Z5636 u60 60)⟩,⟨Z598,(R u65 Z1703 65),(R u127 (R u126 Z3292 126) 127),Z6779⟩,⟨Z799,(R u104 Z1963 104),Z3672,Z6928⟩⟩,⟨⟨⟨Z189,Z7303,Z189,Z189⟩,(R Z1126 u94 94),(R Z2346 u125 125),(R Z4989 u60 60)⟩,⟨⟨Z470,Z7819,Z470,Z470⟩,(R u84 Z1440 84),Z2672,(R (R (R Z5858 u50 50) u60 60) u117 117)⟩,⟨Z652,Z1757,Z3352,(R Z6808 u28 28)⟩,⟨(R u65 Z847 65),(R u104 Z2075 104),Z3854,Z7040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z7121,(R u65 Z19 65),(R u65 Z19 65)⟩,Z908,Z2177,(R (R Z4306 u26 26) u60 60)⟩,⟨⟨(R Z297 u69 69),Z7468,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1197,(R u127 (R u107 Z2439 107) 127),(R (R Z5353 u26 26) u42 42)⟩,⟨(R u107 Z526 107),(R u127 Z1595 127),Z2885,(R Z6721 u28 28)⟩,⟨(R u7 Z710 7),Z1828,Z3427,Z6852⟩⟩,⟨⟨⟨(R u1 Z42 1),Z7191,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u84 Z1017 84),Z2242,Z4734⟩,⟨⟨(R u7 Z340 7),(R Z7616 u116 116),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u84 Z1225 84),(R u104 Z2497 104),(R (R (R Z5404 u26 26) u50 50) u117 117)⟩,⟨Z575,(R Z1656 u94 94),(R (R Z3123 u116 116) u122 122),Z6749⟩,⟨Z758,(R (R (R Z1920 u69 69) u103 103) u117 117),Z3589,(R Z6883 u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z7255 u28 28) u116 116),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1076,Z2283,(R Z4887 u60 60)⟩,⟨⟨(R u65 Z418 65),(R Z7774 u116 116),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1337 u94 94) u122 122),(R Z2611 u122 122),(R (R Z5715 u42 42) u60 60)⟩,⟨Z628,Z1740,(R u126 Z3302 126),(R Z6783 u28 28)⟩,⟨Z804,Z1969,Z3757,Z6964⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z7379,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u7 Z1135 7),(R u126 Z2382 126),(R Z5036 u50 50)⟩,⟨⟨Z479,(R Z7830 u116 116),Z479,Z479⟩,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z2741 u49 49) u54 54) u61 61),(R u58 Z6041 58)⟩,⟨Z663,Z1761,Z3359,(R Z6816 u116 116)⟩,⟨(R u65 Z854 65),(R u104 (R Z2079 u103 103) 104),Z3875,(R Z7051 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7135 u28 28) u116 116),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z938 u20 20),(R Z2186 u122 122),(R Z4430 u42 42)⟩,⟨⟨(R u71 Z319 71),(R Z7477 u116 116),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u84 Z1209 84),(R (R Z2479 u40 40) u64 64),(R (R Z5367 u26 26) u50 50)⟩,⟨Z547,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u104 Z2914 104),(R Z6729 u116 116)⟩,⟨(R u7 Z722 7),Z1838,Z3451,Z6860⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7203,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R u84 Z1021 84) u116 116),(R u107 Z2271 107),Z4777⟩,⟨⟨(R u71 Z363 71),Z7714,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1232,Z2503,(R (R (R Z5413 u26 26) u60 60) u117 117)⟩,⟨Z585,(R u1 Z1672 1),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z6756⟩,⟨Z776,Z1924,Z3614,Z6903⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z7274,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1088,Z2310,Z4924⟩,⟨⟨(R u65 Z430 65),Z7799,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1358,Z2623,(R (R Z5772 u42 42) u60 60)⟩,⟨Z635,Z1746,(R u126 Z3306 126),Z6789⟩,⟨Z808,(R u7 Z1993 7),Z3763,(R Z6995 u28 28)⟩⟩,⟨⟨⟨Z269,Z7427,Z269,Z269⟩,(R u7 Z1148 7),(R u126 Z2390 126),(R (R Z5198 u26 26) u42 42)⟩,⟨⟨Z483,(R Z7851 u116 116),Z483,Z483⟩,(R (R Z1495 u94 94) u125 125),(R u126 Z2813 126),(R u58 Z6333 58)⟩,⟨Z683,(R Z1791 u43 43),Z3376,(R Z6827 u116 116)⟩,⟨(R u84 Z891 84),(R u121 Z2115 121),(R Z3967 u60 60),Z7071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z7080 u116 116),(R u1 Z6 1),(R u1 Z6 1)⟩,Z899,(R u121 (R u107 Z2125 107) 121),Z4030⟩,⟨⟨Z289,(R Z7446 u28 28),Z289,Z289⟩,(R u71 Z1167 71),Z2401,(R Z5296 u60 60)⟩,⟨Z489,Z1554,Z2826,Z6713⟩,⟨Z696,(R Z1814 u103 103),Z3390,(R Z6840 u28 28)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z7155,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z997 84),(R u107 Z2222 107),(R Z4570 u42 42)⟩,⟨⟨(R u71 Z330 71),Z7580,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1217,Z2487,(R (R Z5377 u26 26) u42 42)⟩,⟨Z555,Z1638,(R u121 Z2962 121),(R Z6738 u28 28)⟩,⟨(R u71 Z740 71),(R u104 Z1857 104),Z3505,Z6866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7241,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1051,(R u107 Z2276 107),(R (R Z4797 u26 26) u60 60)⟩,⟨⟨(R u71 Z368 71),(R Z7751 u28 28),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1280 121),(R u121 Z2548 121),(R (R Z5575 u50 50) u60 60)⟩,⟨Z594,(R u65 Z1698 65),(R u127 (R (R Z3260 u123 123) u125 125) 127),Z6764⟩,⟨Z796,(R u104 Z1954 104),Z3645,(R Z6915 u116 116)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z7292 u116 116),(R u84 Z183 84),(R u84 Z183 84)⟩,Z1121,Z2336,(R (R Z4950 u26 26) u60 60)⟩,⟨⟨(R Z462 u42 42),(R Z7813 u116 116),(R Z462 u42 42),(R Z462 u42 42)⟩,(R u84 Z1435 84),(R (R Z2660 u116 116) u123 123),(R (R Z5826 u50 50) u60 60)⟩,⟨(R Z649 u69 69),Z1754,Z3337,Z6799⟩,⟨(R u65 Z840 65),(R u104 Z2071 104),Z3825,Z7018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z7105 u116 116),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z904 84),Z2171,(R Z4266 u26 26)⟩,⟨⟨(R Z294 u69 69),Z7461,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u71 Z1174 71),(R u127 (R u107 Z2433 107) 127),(R (R Z5338 u26 26) u60 60)⟩,⟨Z514,(R u127 Z1588 127),(R u127 Z2869 127),Z6717⟩,⟨(R Z703 u94 94),Z1822,Z3422,(R (R Z6846 u28 28) u116 116)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7168 u116 116),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z1008 84),(R (R u107 Z2239 107) u123 123),(R Z4666 u60 60)⟩,⟨⟨(R u7 Z336 7),Z7608,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1222,(R u104 Z2491 104),(R (R Z5391 u26 26) u50 50)⟩,⟨(R Z572 u28 28),(R Z1653 u94 94),(R (R (R Z3118 u116 116) u122 122) u123 123),Z6744⟩,⟨(R u71 Z748 71),Z1893,Z3545,(R Z6879 u116 116)⟩⟩,⟨⟨⟨Z88,(R Z7249 u28 28),Z88,Z88⟩,(R (R Z1072 u69 69) u117 117),Z2280,(R Z4836 u60 60)⟩,⟨⟨(R u1 Z389 1),(R (R Z7768 u28 28) u116 116),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1322,(R (R Z2607 u116 116) u122 122),(R (R Z5641 u50 50) u60 60)⟩,⟨Z599,(R u65 Z1704 65),(R u127 (R u126 Z3293 126) 127),Z6780⟩,⟨Z800,(R u104 Z1965 104),Z3735,Z6938⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z7355 u28 28),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R Z1127 u94 94),(R Z2347 u125 125),(R Z5010 u60 60)⟩,⟨⟨Z472,(R Z7821 u116 116),Z472,Z472⟩,(R Z1443 u91 91),(R (R (R Z2692 u20 20) u50 50) u60 60),(R (R Z5860 u50 50) u60 60)⟩,⟨Z653,Z1758,Z3353,Z6810⟩,⟨(R u65 Z849 65),(R u104 Z2076 104),Z3861,Z7042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7126 u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,Z909,Z2180,(R (R Z4307 u26 26) u60 60)⟩,⟨⟨(R Z298 u69 69),Z7470,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1198,(R u107 Z2440 107),(R (R Z5357 u26 26) u50 50)⟩,⟨(R u107 Z532 107),(R Z1600 u91 91),(R (R Z2900 u54 54) u64 64),Z6723⟩,⟨(R u7 Z713 7),Z1832,Z3428,(R Z6854 u116 116)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z7192 u28 28),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R u84 Z1018 84) u116 116),Z2260,(R Z4745 u50 50)⟩,⟨⟨(R u7 Z342 7),(R Z7628 u116 116),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u84 Z1226 84),(R u104 Z2498 104),(R (R Z5405 u26 26) u50 50)⟩,⟨Z576,(R Z1658 u94 94),(R u126 Z3201 126),Z6751⟩,⟨Z770,(R (R (R Z1921 u69 69) u103 103) u117 117),Z3594,Z6894⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z7265,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1077,Z2286,(R (R Z4892 u50 50) u60 60)⟩,⟨⟨(R u65 Z421 65),Z7778,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1338 u122 122),(R (R Z2612 u116 116) u122 122),(R (R Z5741 u50 50) u60 60)⟩,⟨Z629,Z1741,(R u126 Z3303 126),Z6785⟩,⟨Z805,Z1975,Z3759,Z6976⟩⟩,⟨⟨⟨Z247,(R Z7381 u116 116),Z247,Z247⟩,(R u7 Z1137 7),(R u126 Z2384 126),(R Z5040 u60 60)⟩,⟨⟨Z480,(R Z7832 u116 116),Z480,Z480⟩,Z1484,(R (R (R Z2744 u49 49) u54 54) u61 61),(R u58 (R Z6309 u28 28) 58)⟩,⟨(R (R Z675 u30 30) u46 46),Z1762,Z3372,Z6818⟩,⟨(R u65 Z856 65),(R u104 (R Z2080 u103 103) 104),Z3881,Z7060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z7145,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z940 u20 20),(R Z2187 u122 122),Z4450⟩,⟨⟨(R u71 Z320 71),(R Z7484 u116 116),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1210,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R Z5371 u26 26) u60 60)⟩,⟨Z548,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u104 Z2920 104),Z6732⟩,⟨(R u7 Z723 7),(R u104 Z1845 104),Z3471,(R Z6861 u116 116)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7204,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R u84 Z1022 84) u116 116),(R u107 Z2272 107),(R Z4780 u117 117)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z7716 u116 116),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,(R u121 Z1268 121),(R u121 Z2535 121),(R (R Z5415 u26 26) u60 60)⟩,⟨Z587,(R u65 Z1689 65),(R u127 Z3247 127),Z6757⟩,⟨Z777,(R (R (R Z1945 u40 40) u46 46) u54 54),Z3615,Z6905⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z7275,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1098 u30 30) u54 54),(R (R (R Z2320 u41 41) u46 46) u61 61),Z4930⟩,⟨⟨(R u65 Z431 65),Z7800,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u84 Z1431 84),Z2632,(R (R (R Z5777 u42 42) u50 50) u60 60)⟩,⟨Z637,Z1749,Z3318,(R Z6791 u116 116)⟩,⟨Z809,(R u7 Z1995 7),Z3800,(R (R Z6999 u28 28) u116 116)⟩⟩,⟨⟨⟨Z270,(R Z7432 u116 116),Z270,Z270⟩,(R u71 Z1158 71),(R u126 Z2391 126),(R (R Z5202 u26 26) u50 50)⟩,⟨Z485,(R (R Z1496 u94 94) u125 125),(R u126 Z2815 126),(R (R u58 Z6341 58) u116 116)⟩,⟨Z685,(R u107 Z1793 107),Z3382,Z6831⟩,⟨(R u84 Z892 84),(R u121 Z2117 121),Z3974,(R Z7072 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z7083,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u84 Z901 84),(R u121 Z2126 121),(R Z4042 u60 60)⟩,⟨⟨Z290,(R Z7449 u28 28),Z290,Z290⟩,(R u71 Z1169 71),(R (R Z2426 u43 43) u63 63),(R (R Z5301 u50 50) u60 60)⟩,⟨Z490,(R Z1577 u63 63),Z2848,Z6714⟩,⟨(R Z699 u94 94),Z1818,Z3412,(R Z6841 u28 28)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z7156 u116 116),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z998 84),(R u107 Z2233 107),(R Z4578 u42 42)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z7581,(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,(R u84 Z1219 84),(R u104 Z2488 104),(R (R (R Z5378 u26 26) u42 42) u117 117)⟩,⟨Z557,Z1640,(R u121 Z2963 121),Z6740⟩,⟨(R u71 Z742 71),Z1859,Z3506,(R Z6867 u116 116)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7242,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1054,(R u107 Z2277 107),(R (R Z4811 u60 60) u91 91)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z7752 u28 28) u116 116),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,(R Z1282 u91 91),(R Z2556 u117 117),(R (R Z5615 u42 42) u60 60)⟩,⟨Z596,(R u65 Z1700 65),(R u127 (R (R Z3263 u123 123) u125 125) 127),Z6772⟩,⟨Z797,(R u104 Z1961 104),Z3649,Z6924⟩⟩,⟨⟨⟨(R u84 Z186 84),Z7299,(R u84 Z186 84),(R u84 Z186 84)⟩,(R Z1123 u94 94),(R Z2342 u125 125),(R Z4977 u60 60)⟩,⟨⟨Z467,(R Z7815 u116 116),Z467,Z467⟩,(R u84 Z1437 84),(R (R Z2663 u116 116) u123 123),(R (R Z5841 u50 50) u60 60)⟩,⟨(R Z650 u69 69),Z1755,Z3341,Z6802⟩,⟨(R u65 Z843 65),(R u104 Z2072 104),Z3827,(R Z7020 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z7107,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u84 Z905 84),Z2173,(R (R Z4274 u26 26) u42 42)⟩,⟨⟨(R Z295 u69 69),Z7465,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1175 71),(R u107 Z2434 107),(R (R Z5342 u26 26) u42 42)⟩,⟨(R Z515 u43 43),(R u127 Z1589 127),(R (R Z2874 u103 103) u117 117),Z6719⟩,⟨(R Z704 u94 94),Z1826,Z3424,Z6848⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z7170 u116 116),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z1010 84),(R (R u107 Z2240 107) u123 123),(R (R Z4686 u50 50) u60 60)⟩,⟨⟨(R u7 Z337 7),(R Z7610 u116 116),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1223,Z2493,(R (R Z5395 u26 26) u60 60)⟩,⟨Z573,(R Z1654 u94 94),(R (R (R Z3119 u116 116) u122 122) u123 123),Z6745⟩,⟨(R u71 Z749 71),Z1902,Z3546,Z6880⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z7250 u28 28),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1073 u69 69) u117 117),Z2281,(R (R Z4866 u42 42) u60 60)⟩,⟨⟨(R u1 Z398 1),Z7769,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1328,(R (R Z2608 u116 116) u122 122),(R (R Z5670 u42 42) u60 60)⟩,⟨Z609,Z1706,(R u127 (R u126 Z3294 126) 127),Z6781⟩,⟨Z801,(R u104 Z1966 104),Z3738,Z6939⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z7370,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R Z1128 u94 94),(R u126 Z2377 126),(R (R Z5019 u42 42) u60 60)⟩,⟨⟨Z476,Z7827,Z476,Z476⟩,Z1447,Z2735,(R (R u58 Z6021 58) u116 116)⟩,⟨Z654,Z1759,Z3355,Z6811⟩,⟨(R u65 Z851 65),(R u104 (R Z2077 u103 103) 104),Z3866,(R Z7043 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7130 u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,Z910,(R Z2183 u122 122),(R (R Z4330 u42 42) u91 91)⟩,⟨⟨(R u7 Z304 7),(R Z7472 u116 116),(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1205 u20 20),(R u127 (R u107 Z2446 107) 127),(R (R Z5361 u26 26) u60 60)⟩,⟨(R Z540 u91 91),Z1606,(R u104 Z2907 104),Z6724⟩,⟨(R u7 Z714 7),Z1833,Z3434,Z6856⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7200 u116 116),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R u84 Z1019 84) u116 116),(R u107 Z2269 107),(R Z4749 u60 60)⟩,⟨⟨(R u71 Z361 71),(R (R Z7650 u28 28) u116 116),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u84 Z1227 84),Z2499,(R (R (R Z5406 u26 26) u50 50) u60 60)⟩,⟨Z583,(R u1 Z1663 1),(R u126 Z3202 126),Z6753⟩,⟨Z771,(R (R Z1922 u69 69) u117 117),Z3606,Z6897⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z7269,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1079,Z2294,(R (R Z4899 u60 60) u117 117)⟩,⟨⟨(R u65 Z422 65),(R Z7780 u116 116),(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1339 u94 94) u122 122),Z2619,(R (R Z5766 u42 42) u60 60)⟩,⟨Z631,Z1743,(R u126 Z3304 126),Z6786⟩,⟨Z806,(R u7 Z1990 7),Z3760,Z6985⟩⟩,⟨⟨⟨Z267,Z7394,Z267,Z267⟩,(R u7 Z1141 7),(R u126 Z2386 126),(R (R Z5045 u50 50) u60 60)⟩,⟨⟨Z481,Z7839,Z481,Z481⟩,Z1485,(R u126 Z2809 126),(R u58 Z6321 58)⟩,⟨Z680,Z1764,Z3373,Z6822⟩,⟨Z859,(R u104 (R Z2081 u103 103) 104),Z3895,Z7061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7150 u116 116),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u84 Z944 84),(R Z2188 u122 122),(R Z4474 u42 42)⟩,⟨⟨(R u71 Z321 71),Z7485,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1212,(R u104 Z2482 104),(R (R Z5374 u26 26) u42 42)⟩,⟨Z550,(R (R Z1630 u30 30) u64 64),(R u104 Z2924 104),Z6733⟩,⟨(R u71 Z733 71),Z1846,Z3472,Z6862⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7220,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1023,(R u107 Z2273 107),(R Z4782 u60 60)⟩,⟨⟨(R u71 Z365 71),(R Z7741 u28 28),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u121 Z1270 121),(R u121 Z2541 121),(R (R (R Z5471 u42 42) u60 60) u91 91)⟩,⟨Z588,(R u65 Z1692 65),(R u127 Z3257 127),Z6760⟩,⟨Z779,(R u104 Z1951 104),Z3618,Z6906⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z7276 u116 116),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1103,Z2323,(R Z4935 u60 60)⟩,⟨⟨Z436,(R Z7801 u116 116),Z436,Z436⟩,Z1432,Z2651,(R (R Z5781 u42 42) u60 60)⟩,⟨Z644,Z1750,Z3319,Z6792⟩,⟨Z810,(R u7 Z1997 7),Z3803,Z7009⟩⟩,⟨⟨⟨Z285,Z7437,Z285,Z285⟩,(R u71 Z1161 71),(R u126 Z2393 126),(R (R Z5206 u26 26) u60 60)⟩,⟨Z486,(R (R Z1497 u94 94) u125 125),(R u126 Z2816 126),(R u58 Z6509 58)⟩,⟨Z687,Z1794,Z3384,Z6832⟩,⟨(R u84 Z894 84),(R u121 Z2119 121),Z3998,Z7074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z7084,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u84 Z902 84),(R u121 Z2128 121),Z4102⟩,⟨⟨Z292,(R Z7450 u28 28),Z292,Z292⟩,(R u71 Z1171 71),(R u107 Z2428 107),(R (R (R Z5317 u26 26) u42 42) u91 91)⟩,⟨Z491,Z1582,(R u127 Z2856 127),Z6715⟩,⟨(R Z701 u94 94),Z1820,Z3413,(R Z6844 u28 28)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z7157,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u84 Z1002 84),(R (R u107 Z2236 107) u123 123),(R (R Z4582 u42 42) u60 60)⟩,⟨⟨Z334,(R (R Z7595 u28 28) u116 116),Z334,Z334⟩,(R u84 Z1220 84),(R u104 Z2489 104),(R (R Z5379 u26 26) u42 42)⟩,⟨Z561,Z1649,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z6741⟩,⟨(R u71 Z745 71),(R Z1868 u116 116),Z3519,Z6868⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7244,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1060,(R u107 Z2278 107),(R Z4824 u60 60)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z7757 u28 28) u116 116),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,Z1316,Z2596,(R Z5632 u50 50)⟩,⟨Z597,(R u65 Z1701 65),(R u127 (R u126 Z3291 126) 127),(R Z6777 u116 116)⟩,⟨Z798,(R u104 Z1962 104),Z3663,Z6925⟩⟩,⟨⟨⟨(R u84 Z187 84),Z7300,(R u84 Z187 84),(R u84 Z187 84)⟩,(R Z1124 u94 94),(R Z2344 u125 125),(R Z4985 u50 50)⟩,⟨⟨Z469,(R Z7817 u116 116),Z469,Z469⟩,(R u84 Z1438 84),(R (R Z2664 u116 116) u123 123),(R (R Z5855 u50 50) u60 60)⟩,⟨(R Z651 u69 69),Z1756,Z3351,Z6807⟩,⟨(R u65 Z845 65),(R u104 Z2073 104),Z3830,Z7021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z7116 u116 116),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u84 Z906 84),Z2175,(R (R Z4275 u26 26) u42 42)⟩,⟨⟨(R Z296 u69 69),(R Z7466 u116 116),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1182,(R u127 Z2437 127),(R (R Z5346 u26 26) u50 50)⟩,⟨(R u107 Z523 107),(R u127 Z1594 127),Z2878,Z6720⟩,⟨(R u7 Z707 7),Z1827,Z3425,Z6849⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z7172 u116 116),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u84 Z1013 84),(R (R u107 Z2241 107) u123 123),(R Z4702 u60 60)⟩,⟨⟨(R u7 Z339 7),Z7614,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1224,(R u104 Z2495 104),(R (R Z5397 u26 26) u50 50)⟩,⟨Z574,(R Z1655 u94 94),(R (R Z3120 u122 122) u123 123),(R Z6746 u116 116)⟩,⟨(R u71 Z751 71),(R (R Z1919 u69 69) u103 103),Z3550,(R Z6881 u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z7253 u28 28),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1075 u69 69) u117 117),Z2282,(R Z4883 u50 50)⟩,⟨⟨(R u65 Z415 65),Z7772,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1336 u94 94) u122 122),(R (R Z2610 u116 116) u122 122),(R (R Z5696 u50 50) u60 60)⟩,⟨Z620,Z1712,(R u126 Z3301 126),Z6782⟩,⟨Z803,Z1968,Z3756,Z6942⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z7375 u116 116),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u7 Z1132 7),(R u126 Z2380 126),(R Z5034 u60 60)⟩,⟨⟨Z478,(R Z7828 u116 116),Z478,Z478⟩,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z2740 u49 49) u54 54) u61 61),(R u58 Z6029 58)⟩,⟨Z657,Z1760,Z3357,Z6814⟩,⟨(R u65 Z853 65),(R u104 (R Z2078 u103 103) 104),Z3868,Z7046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7133 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,Z915,(R Z2185 u122 122),(R (R Z4362 u60 60) u91 91)⟩,⟨⟨(R u7 Z317 7),Z7473,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1206,Z2454,(R (R Z5363 u26 26) u42 42)⟩,⟨Z546,Z1614,(R u104 Z2912 104),Z6727⟩,⟨(R u7 Z716 7),Z1834,Z3441,Z6859⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7201,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R u84 Z1020 84) u116 116),(R u107 Z2270 107),Z4771⟩,⟨⟨(R u71 Z362 71),(R Z7710 u116 116),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1228,(R u104 Z2500 104),(R (R Z5410 u26 26) u60 60)⟩,⟨Z584,(R u1 Z1666 1),(R u126 Z3207 126),(R Z6754 u28 28)⟩,⟨Z774,(R (R (R Z1923 u69 69) u103 103) u117 117),Z3613,(R Z6899 u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z7270 u116 116),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1082,Z2295,(R Z4901 u60 60)⟩,⟨⟨(R u65 Z424 65),Z7797,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1340 u94 94) u122 122),Z2620,(R (R Z5768 u42 42) u50 50)⟩,⟨Z632,Z1744,(R u126 Z3305 126),Z6787⟩,⟨Z807,(R u7 Z1992 7),Z3762,(R Z6994 u28 28)⟩⟩,⟨⟨⟨Z268,Z7404,Z268,Z268⟩,(R u7 Z1146 7),(R u126 Z2388 126),(R (R Z5052 u60 60) u117 117)⟩,⟨⟨Z482,(R Z7849 u116 116),Z482,Z482⟩,Z1487,(R u126 Z2812 126),(R u58 Z6325 58)⟩,⟨Z682,Z1788,Z3375,Z6823⟩,⟨Z864,(R u121 (R u107 Z2112 107) 121),Z3955,Z7064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7152,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z947 84),(R u107 Z2217 107),(R Z4506 u60 60)⟩,⟨⟨(R u71 Z327 71),(R Z7488 u116 116),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u84 Z1213 84),Z2484,(R (R Z5375 u26 26) u42 42)⟩,⟨Z551,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2926 u116 116),Z6735⟩,⟨(R u71 Z736 71),(R u104 Z1851 104),Z3498,Z6863⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7225 u116 116),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1032,(R u107 Z2274 107),(R (R Z4789 u26 26) u42 42)⟩,⟨⟨(R u71 Z366 71),(R (R Z7746 u28 28) u116 116),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 Z1271 121),(R u121 Z2542 121),(R (R (R Z5497 u50 50) u60 60) u91 91)⟩,⟨Z591,(R u65 Z1694 65),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R Z6762 u116 116)⟩,⟨Z780,(R u104 Z1952 104),Z3642,Z6910⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z7288 u116 116),(R Z164 u20 20),(R Z164 u20 20)⟩,Z1105,Z2328,(R (R Z4942 u26 26) u42 42)⟩,⟨⟨Z440,Z7802,Z440,Z440⟩,Z1433,Z2655,(R (R (R Z5784 u42 42) u60 60) u117 117)⟩,⟨(R Z646 u69 69),Z1752,Z3322,Z6794⟩,⟨(R u1 Z817 1),(R u104 Z2068 104),Z3806,(R Z7014 u116 116)⟩⟩,⟨⟨⟨Z287,Z7440,Z287,Z287⟩,(R u71 Z1163 71),(R u126 Z2394 126),Z5240⟩,⟨Z487,(R (R Z1498 u94 94) u125 125),(R u126 Z2818 126),(R (R u58 Z6621 58) u116 116)⟩,⟨Z691,(R u107 Z1799 107),Z3385,Z6835⟩,⟨Z895,(R u121 (R u107 Z2121 107) 121),(R Z4010 u42 42),Z7075⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16852 ok16852)
