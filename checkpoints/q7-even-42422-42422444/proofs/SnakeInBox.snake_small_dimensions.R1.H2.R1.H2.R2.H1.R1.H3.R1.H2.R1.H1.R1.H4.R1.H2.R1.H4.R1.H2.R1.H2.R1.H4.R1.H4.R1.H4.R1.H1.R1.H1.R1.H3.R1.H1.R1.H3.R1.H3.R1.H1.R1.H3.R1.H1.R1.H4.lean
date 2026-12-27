import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s13298 : Store4 := (node (node (node (node (node (lf 57349) (lf 1466419) (lf 3195157) (lf 98963563511860)) (node (lf 81000833945388945089052676) (lf 13691822274) (lf 7517011979) (lf 6711574600)) (node (lf 30238247673875) (lf 62127843418185) (lf 119853479051288) (lf 8456552548)) (node (lf 55528894275589) (lf 60480320979018) (lf 918828889097732140) (lf 114360215797796))) (node (node (lf 1597575) (lf 1499191) (lf 3178801) (lf 981884781036519478)) (node (lf 1695889) (lf 99739700883462732043010058) (lf 94565113888792) (lf 981896875395989580)) (node (lf 14698127515) (lf 14698569923) (lf 810733699665920028) (lf 114358336749576)) (node (lf 1450121) (lf 1958062) (lf 94566456524844) (lf 114362363281476))) (node (node (lf 13221568645) (lf 12953575607) (lf 3342687) (lf 918839885556187200)) (node (lf 5436088337) (lf 14027432139) (lf 105557948629016) (lf 7114326100)) (node (lf 4228128799) (lf 51683154018330) (lf 85769423847452) (lf 82473304375316)) (node (lf 95119232770189) (lf 1859763) (lf 918833285130944564) (lf 95119232770189))) (node (node (lf 1122313) (lf 13356277955) (lf 9060384840) (lf 105560230592576)) (node (lf 12013707411) (lf 7449731147) (lf 8456306712) (lf 119854284439642)) (node (lf 87046200935750735069642768) (lf 6510329936) (lf 819749697295401004) (lf 122055857782806)) (node (lf 12819243183) (lf 3178761) (lf 98962758074420) (lf 12819243183)))) (node (node (node (lf 155659) (lf 1482931) (lf 3277079) (lf 98963563561012)) (node (lf 112710479093893) (lf 56630151028807) (lf 8456552459) (lf 119854284357704)) (node (lf 10256632915856673923078) (lf 101553310987325458780586000) (lf 119855223881752) (lf 81372987424776)) (node (lf 12148056197) (lf 1679533) (lf 94564443127852) (lf 107763280150566))) (node (node (lf 1089541) (lf 104465887019174) (lf 3211591) (lf 100062672486454)) (node (lf 1695903) (lf 8043708269824413548682) (lf 98962757812248) (lf 112157031956556)) (node (lf 18143888236565) (lf 46734747664404) (lf 810733702350274588) (lf 81373255860236)) (node (lf 11611234467) (lf 62129856716849) (lf 819754094670823476) (lf 114362497499206))) (node (node (lf 11074183301) (lf 4362584112) (lf 3219847) (lf 105559962058816)) (node (lf 14026940557) (lf 14027432133) (lf 105559827677208) (lf 7517012052)) (node (lf 6375596055) (lf 122060489244826) (lf 85768618639388) (lf 91269397528596)) (node (lf 1433647) (lf 8523800631) (lf 98962892193844) (lf 1433647))) (node (node (lf 9740205143287027277830) (lf 13624729795) (lf 9060532296) (lf 105560633278528)) (node (lf 1220629) (lf 14027448523) (lf 112156897542168) (lf 119855224012890)) (node (lf 2617548835) (lf 6913040483) (lf 8043645201829859950636) (lf 108861986488346)) (node (lf 16040583343) (lf 3326217) (lf 98964502904884) (lf 16040583343)))) (node (node (node (lf 77978150488493595035746308) (lf 1466531) (lf 3178785) (lf 100062403821622)) (node (lf 385041) (lf 113263053914246) (lf 85768349646872) (lf 6845923400)) (node (lf 18143619768341) (lf 14027440332) (lf 6845923352) (lf 84671522357256)) (node (lf 56628540203047) (lf 69826572574827) (lf 981879283209945132) (lf 122056931524646))) (node (node (lf 4630585349) (lf 12819194011) (lf 3195211) (lf 105558754000960)) (node (lf 1140957193) (lf 44535388921925) (lf 98964502642712) (lf 112158642618444)) (node (lf 86322065875085) (lf 1827015) (lf 864776897073512476) (lf 91268860657676)) (node (lf 26941055131661) (lf 7583957040) (lf 864790089333997620) (lf 122059750096976))) (node (node (lf 73735) (lf 1581246) (lf 9060614168) (lf 981890278326222912)) (node (lf 1204243) (lf 936861435992506508) (lf 112155286896664) (lf 8456552532)) (node (lf 12819095703) (lf 69825498701903) (lf 85768752889884) (lf 114359142055956)) (node (lf 7449485359) (lf 69826908110910) (lf 918833285667848244) (lf 7449485359))) (node (node (lf 352267) (lf 1613893) (lf 6443139079) (lf 105561572851776)) (node (lf 46732801155093) (lf 13893198023) (lf 119852807913496) (lf 7517012064)) (node (lf 15235063971) (lf 15235301538) (lf 94563637723180) (lf 13288128544)) (node (lf 35737416605713) (lf 3260685) (lf 981883682330198068) (lf 35737416605713)))) (node (node (node (lf 1335429) (lf 3557064724) (lf 3211559) (lf 100062269702198)) (node (lf 1187979) (lf 44535120437257) (lf 85770362912792) (lf 8456552520)) (node (lf 17593863929864) (lf 14027423888) (lf 8456552472) (lf 96766150443016)) (node (lf 1368201) (lf 69826438324327) (lf 981879285223211052) (lf 107763951239216))) (node (node (lf 4630683653) (lf 12752076954) (lf 3260753) (lf 8043699256020504772672)) (node (lf 2214731785) (lf 43985633099844) (lf 100062269456408) (lf 119854284357716)) (node (lf 86321998758028) (lf 1794139) (lf 85769021095964) (lf 111060070252556)) (node (lf 26391299309580) (lf 811059) (lf 864790091347263540) (lf 26391299309580))) (node (node (lf 1122439) (lf 4765294659) (lf 98965375500340) (lf 981890279399964736)) (node (lf 1812127763) (lf 6376005711) (lf 6711476248) (lf 119853479100506)) (node (lf 53328528777241) (lf 14967070927) (lf 810742495758942252) (lf 91269531746326)) (node (lf 4228243495) (lf 3227907) (lf 918833287546896436) (lf 4228243495))) (node (node (lf 1400971) (lf 55530505183301) (lf 9060515936) (lf 112157031759944)) (node (lf 85771907383428) (lf 16040845519) (lf 7114227736) (lf 8456552544)) (node (lf 1351717) (lf 61029808136231) (lf 94564845682732) (lf 936856480001851424)) (node (lf 12953460911) (lf 3244303) (lf 98963160825908) (lf 12953460911))))) (node (node (node (node (lf 90117) (lf 3691421747) (lf 3162391) (lf 98964503035956)) (node (lf 81000834017446539126980612) (lf 112163408068740) (lf 8456536075) (lf 7516880968)) (node (lf 30238650343447) (lf 62128917192781) (lf 119853613269016) (lf 7517061220)) (node (lf 10773132750418740527108) (lf 60480320978986) (lf 918828889500385324) (lf 93469628776486))) (node (node (lf 1335443) (lf 531458844581576742) (lf 3211569) (lf 981884781439172662)) (node (lf 1433735) (lf 99740291179273090748661770) (lf 94566456066072) (lf 981896875664425036)) (node (lf 14698111123) (lf 14698569875) (lf 8043591149838238384156) (lf 122054918258696)) (node (lf 1400875) (lf 16040706222) (lf 94566456573996) (lf 122058944790596))) (node (node (lf 10000375941) (lf 12953575599) (lf 3285391) (lf 981890277923520576)) (node (lf 5436219409) (lf 114912724082829) (lf 105558753935384) (lf 7516979284)) (node (lf 6375612447) (lf 50033282596890) (lf 85770363371548) (lf 84672327663636)) (node (lf 97318390243469) (lf 1728691) (lf 981883680853655604) (lf 97318390243469))) (node (node (lf 9739988966106397196292) (lf 13624713411) (lf 119855827861576) (lf 105560633245760)) (node (lf 14161191059) (lf 6375989319) (lf 112155823800344) (lf 119855223963738)) (node (lf 87046201075363972919820304) (lf 6510329888) (lf 819749698637578284) (lf 7674728322658879438870)) (node (lf 11745452199) (lf 3211529) (lf 98962892292148) (lf 11745452199)))) (node (node (node (lf 548875) (lf 1499315) (lf 3195163) (lf 98964503085108)) (node (lf 6346382602072256233604) (lf 12027628456416746422278) (lf 7517061131) (lf 119855223881800)) (node (lf 10256632915856606773254) (lf 101553901283135817486237712) (lf 6711672856) (lf 7231790284410349322248)) (node (lf 810742502000967812) (lf 1671340) (lf 94565114216492) (lf 108862791794726))) (node (node (lf 872488965) (lf 100617260679318) (lf 3227975) (lf 100063075188790)) (node (lf 1695919) (lf 927853687049044106) (lf 98962892029976) (lf 112157300392012)) (node (lf 18143888236557) (lf 5704810516) (lf 810733703289798684) (lf 82472767504396)) (node (lf 783720904639398026) (lf 7584202832) (lf 819754094939258932) (lf 122059079008326))) (node (node (lf 13221666949) (lf 4362584096) (lf 9060286475) (lf 105560230494272)) (node (lf 11879456905) (lf 114912724033677) (lf 105559961894936) (lf 8456536148)) (node (lf 6375858207) (lf 120410617757850) (lf 85768752857116) (lf 96766955749396)) (node (lf 3288719403) (lf 7986798647) (lf 98963160629300) (lf 3288719403))) (node (node (lf 79174032212100) (lf 14161600707) (lf 9060614216) (lf 105561572802624)) (node (lf 29139004465171) (lf 14027448519) (lf 112157300195352) (lf 119855224062042)) (node (lf 2885984291) (lf 7181475939) (lf 864785693971841068) (lf 114359544709146)) (node (lf 1450033) (lf 3178765) (lf 981883681524891700) (lf 1450033)))) (node (node (node (lf 1106053) (lf 1466515) (lf 3244321) (lf 100062672257078)) (node (lf 385031) (lf 44535120453701) (lf 85768618082328) (lf 7114358856)) (node (lf 13745439023113) (lf 114912791199888) (lf 7114358808) (lf 9127067656)) (node (lf 10846928735012479320070) (lf 69826572574823) (lf 981879283478380588) (lf 130853024677926))) (node (node (lf 1409392645) (lf 12013887643) (lf 3178833) (lf 981890277923422272)) (node (lf 2214731789) (lf 44535388921869) (lf 100060390408216) (lf 112158642667596)) (node (lf 86321998758028) (lf 1826967) (lf 864776897207730204) (lf 7453232280287582666764)) (node (lf 24741897609229) (lf 974947) (lf 864790090139303988) (lf 24741897609229))) (node (node (lf 188423) (lf 12953567408) (lf 94565113888779) (lf 981890278594658368)) (node (lf 1543675923) (lf 1695823) (lf 5637734424) (lf 7517061204)) (node (lf 14966841503) (lf 12913153249393756454942) (lf 85769423978524) (lf 130851816718356)) (node (lf 3154468903) (lf 69826907979838) (lf 8043699249423435006004) (lf 3154468903))) (node (node (lf 614411) (lf 55530505150531) (lf 9060483156) (lf 105561572900928)) (node (lf 46732801187861) (lf 14966972619) (lf 6443139096) (lf 8456536160)) (node (lf 11476983971) (lf 6778798148) (lf 981879282807144492) (lf 13959299104)) (node (lf 62126769446957) (lf 3326221) (lf 981883683269722164) (lf 62126769446957)))) (node (node (node (lf 1597573) (lf 99517816152213) (lf 3309863) (lf 100062672355382)) (node (lf 1187975) (lf 43985364615176) (lf 864785690750451736) (lf 8456585288)) (node (lf 1269787) (lf 6107603027) (lf 7517061144) (lf 107761266884616)) (node (lf 11879620745) (lf 61030076833839) (lf 94564711661612) (lf 114361021104176))) (node (node (lf 9463472261) (lf 11946770586) (lf 3342673) (lf 918839883811356736)) (node (lf 3288473609) (lf 43985633099788) (lf 100062672109592) (lf 119855223881812)) (node (lf 10537304204) (lf 52232909840411) (lf 981870486714220572) (lf 114358605185036)) (node (lf 24741830492172) (lf 679987) (lf 864790091615698996) (lf 24741830492172))) (node (node (lf 1237127) (lf 5033730115) (lf 98963563118603) (lf 981890280339488832)) (node (lf 5570224147) (lf 7449747535) (lf 6845693976) (lf 119854284406874)) (node (lf 53330676293661) (lf 14967070879) (lf 810742497369554988) (lf 107762206408726)) (node (lf 7449468967) (lf 3252619) (lf 918833288486420532) (lf 7449468967))) (node (node (lf 1663115) (lf 55531042054213) (lf 7114326027) (lf 112157300195400)) (node (lf 98966516703378) (lf 1712209) (lf 7516880920) (lf 7517061216)) (node (lf 29140078338083) (lf 531485236082262086) (lf 94565114118188) (lf 91270471270436)) (node (lf 12953460909) (lf 3260687) (lf 98963563479092) (lf 12953460909))))) (node (node (node (node (lf 155653) (lf 3557187603) (lf 3211543) (lf 98963563528244)) (node (lf 81000834017453136398098442) (lf 13222035588) (lf 7114375179) (lf 8456405064)) (node (lf 10256524826167014998022) (lf 62128917192777) (lf 119853881704472) (lf 8456634468)) (node (lf 10773348923200854310916) (lf 60480320782378) (lf 918828890439909420) (lf 96768163708966))) (node (node (lf 1597587) (lf 531458844581576726) (lf 3350935) (lf 100062269800502)) (node (lf 1695879) (lf 120410416455883) (lf 98960878764056) (lf 981896876067078220)) (node (lf 8043492070650799079562) (lf 5704925252) (lf 810733701544968220) (lf 130851011411976)) (node (lf 25841543503907) (lf 16040706222) (lf 94566456623148) (lf 130855037943876))) (node (node (lf 11074117765) (lf 1581121) (lf 3252619) (lf 105559559405632)) (node (lf 9731940489) (lf 112713566560397) (lf 981890277923356696) (lf 8456503380)) (node (lf 2080595991) (lf 122610245001371) (lf 981870487116922908) (lf 9932374036)) (node (lf 11879686285) (lf 15168323762) (lf 98962489540660) (lf 11879686285))) (node (node (lf 79791760533807327459983364) (lf 14161584323) (lf 9060483144) (lf 105559962189888)) (node (lf 10403111059) (lf 7449731143) (lf 981896874993221656) (lf 119854284456026)) (node (lf 87046201075363972919787536) (lf 53332622835744) (lf 864785691287486508) (lf 10335027226)) (node (lf 12819226795) (lf 3227913) (lf 98963160727604) (lf 12819226795)))) (node (node (node (lf 548883) (lf 12282388643) (lf 3244315) (lf 98964503134260)) (node (lf 7526974222789667537028) (lf 98531217785703672605851654) (lf 85766739034136) (lf 6711672904)) (node (lf 12282159251) (lf 101553901350691461298487312) (lf 6845890584) (lf 7305577260705321746440)) (node (lf 1368103) (lf 1957999) (lf 94565516869676) (lf 111061815083046))) (node (node (lf 1409359877) (lf 12819259563) (lf 3260743) (lf 100064014712886)) (node (lf 7600842271574581133446) (lf 981897982089117834) (lf 98963160465432) (lf 112158642569292)) (node (lf 15944730714125) (lf 1728711) (lf 819740900531290140) (lf 84671790792716)) (node (lf 1417261) (lf 7584202800) (lf 819754095341912116) (lf 130855172161606))) (node (node (lf 13221798021) (lf 4362469408) (lf 9060286488) (lf 105560633147456)) (node (lf 14026940553) (lf 14027432077) (lf 105560230330392) (lf 7114375252)) (node (lf 10671579287) (lf 1826911) (lf 85769423945756) (lf 107762072190996)) (node (lf 3288719399) (lf 69826438225983) (lf 98963563282484) (lf 3288719399))) (node (node (lf 106507) (lf 15235342531) (lf 9060728904) (lf 105560633294912)) (node (lf 29139004497941) (lf 14966989007) (lf 112157702848536) (lf 6845923424)) (node (lf 11476967587) (lf 6778806339) (lf 864785694911365164) (lf 11140382752)) (node (lf 35737416622125) (lf 3195149) (lf 981883681659109428) (lf 35737416622125)))) (node (node (node (lf 1138821) (lf 3557179428) (lf 3277089) (lf 981884780365381686)) (node (lf 385055) (lf 40136939708425) (lf 85768752300056) (lf 8456536136)) (node (lf 18143619768329) (lf 114912791199888) (lf 7517011992) (lf 90169080578056)) (node (lf 10847144907794593103878) (lf 62129856897071) (lf 981879283881033772) (lf 108863060230186))) (node (node (lf 2483134469) (lf 12752142506) (lf 3211601) (lf 105559827742784)) (node (lf 3288473613) (lf 42336231399437) (lf 100061195714584) (lf 119853479051348)) (node (lf 10537353364) (lf 1630359) (lf 864776897878818844) (lf 107761535320076)) (node (lf 26941055082509) (lf 974931) (lf 8043645206227906461748) (lf 26941055082509))) (node (node (lf 319495) (lf 1581232) (lf 98965106786356) (lf 981890278728876096)) (node (lf 1812111379) (lf 5436465227) (lf 119852807815192) (lf 8456585300)) (node (lf 53328528793625) (lf 105785658228184424664121374) (lf 85770363502620) (lf 7305793440084505690132)) (node (lf 4228243499) (lf 69826371108926) (lf 918833286473154612) (lf 4228243499))) (node (node (lf 1155211) (lf 55531042021443) (lf 6443139083) (lf 981896874993221704)) (node (lf 83417800140907063963435012) (lf 16040714443) (lf 6711574552) (lf 7114375264)) (node (lf 15235113123) (lf 6778798116) (lf 94564443029548) (lf 14898937888)) (node (lf 62126769446929) (lf 3162383) (lf 98962758172724) (lf 62126769446929)))) (node (node (node (lf 1204359) (lf 12148162724) (lf 3195179) (lf 100063075008566)) (node (lf 1302673) (lf 1663051) (lf 981879282806915096) (lf 8456634440)) (node (lf 10404098780955983101962) (lf 1794259) (lf 8456585240) (lf 108860778528776)) (node (lf 1450149) (lf 69826438291503) (lf 94565114314796) (lf 108864805060676))) (node (node (lf 10000343173) (lf 1564735) (lf 3162463) (lf 918839884214009920)) (node (lf 5435957257) (lf 42336164282380) (lf 100063074762776) (lf 6711672916)) (node (lf 2214846491) (lf 51683154083914) (lf 85768618541084) (lf 122055186694156)) (node (lf 26391299260428) (lf 64877763379250) (lf 864790092018352180) (lf 26391299260428))) (node (node (lf 1368199) (lf 5570601027) (lf 98965375549492) (lf 105559827939392)) (node (lf 10134659219) (lf 5302214727) (lf 7114129432) (lf 119853613351002)) (node (lf 53330676293657) (lf 122610177917086) (lf 819749695013699628) (lf 108861718052886)) (node (lf 7449600047) (lf 3260675) (lf 981883680853753908) (lf 7449600047))) (node (node (lf 1155085) (lf 55531042086981) (lf 7114358795) (lf 112158642372680)) (node (lf 98966046916740) (lf 62128917192783) (lf 8456405016) (lf 8456585312)) (node (lf 55528894275619) (lf 531485236082262054) (lf 94566456295468) (lf 107763145932836)) (node (lf 12953460881) (lf 3293455) (lf 98964503003188) (lf 12953460881))))) (node (node (node (node (lf 548869) (lf 12282405043) (lf 3227927) (lf 98964503052340)) (node (lf 112710479126669) (lf 13691822212) (lf 7517028363) (lf 119853479051336)) (node (lf 10256632912558071889926) (lf 62128917192721) (lf 119854284357656) (lf 8456634474)) (node (lf 12148121765) (lf 58830449360938) (lf 981879282807242796) (lf 104464745218086))) (node (node (lf 7158066364012550996100) (lf 105015642841239) (lf 3162439) (lf 100062672453686)) (node (lf 1433759) (lf 120410282221763) (lf 98961684070424) (lf 981896876469731404)) (node (lf 1286173) (lf 5704925204) (lf 810733701679185948) (lf 7674728314962298044424)) (node (lf 10994466657705893576714) (lf 16040706222) (lf 8043600170231632674868) (lf 111063962566726))) (node (node (lf 13221601413) (lf 35738356162593) (lf 3187075) (lf 105559827841088)) (node (lf 11879456909) (lf 13758980237) (lf 105559559241752) (lf 7114358868)) (node (lf 6375596059) (lf 122060489244874) (lf 981870487385358364) (lf 90169885884436)) (node (lf 11611185293) (lf 8523800679) (lf 98962757976116) (lf 11611185293))) (node (node (lf 9740205138888510980100) (lf 15235326147) (lf 9060515912) (lf 105560230625344)) (node (lf 12013723795) (lf 7449862223) (lf 112156629106712) (lf 119854284488794)) (node (lf 1335331) (lf 6510215200) (lf 864785692092792876) (lf 91269800181786)) (node (lf 16040452267) (lf 3260681) (lf 98963563380788) (lf 16040452267)))) (node (node (node (lf 548899) (lf 12282388627) (lf 3277083) (lf 100062269603894)) (node (lf 7527046280383705464964) (lf 12027736546106405347334) (lf 85767544340504) (lf 7114326088)) (node (lf 819742003734659206) (lf 101553901350691461298454544) (lf 7516979224) (lf 82472499068936)) (node (lf 56628540137507) (lf 62129856929895) (lf 94566456393772) (lf 114360350015526))) (node (node (lf 2483101701) (lf 12819259547) (lf 3162443) (lf 918839882200711232)) (node (lf 1187857) (lf 1679437) (lf 98963563118616) (lf 112157703094348)) (node (lf 18143888187405) (lf 1728663) (lf 864776896805077020) (lf 9395503116)) (node (lf 26941055131685) (lf 62129789599792) (lf 819754095744565300) (lf 114362765934666))) (node (node (lf 1105927) (lf 12953567408) (lf 9060483096) (lf 105561572671552)) (node (lf 14027202705) (lf 13758931085) (lf 105560632983576) (lf 7517028436)) (node (lf 14966579355) (lf 69825498701915) (lf 85770363469852) (lf 108861583835156)) (node (lf 4228259887) (lf 69826908110942) (lf 98964502806580) (lf 4228259887))) (node (node (lf 221195) (lf 15235375299) (lf 112157300195339) (lf 105560633327680)) (node (lf 46731190542357) (lf 16040730831) (lf 112158642372632) (lf 7114358880)) (node (lf 12013838499) (lf 7181492323) (lf 918828887084433452) (lf 13153894432)) (node (lf 62126769446959) (lf 3244301) (lf 981883681927544884) (lf 62126769446959)))) (node (node (node (lf 1204357) (lf 3557179412) (lf 3195173) (lf 100062001266742)) (node (lf 81605370723245044590002182) (lf 44535120453641) (lf 85769423388696) (lf 7114375240)) (node (lf 18143619751945) (lf 14027440272) (lf 8456536088) (lf 91268592222216)) (node (lf 1450151) (lf 69826572574767) (lf 981879284283686956) (lf 114360618450986))) (node (node (lf 4630618117) (lf 12752142490) (lf 3244369) (lf 105560230395968)) (node (lf 5435957261) (lf 44535388872717) (lf 981884780365135896) (lf 119853881704532)) (node (lf 10537353356) (lf 122059885166742) (lf 85768618442780) (lf 108861046964236)) (node (lf 26391299309604) (lf 811091) (lf 864790090944610356) (lf 26391299309604))) (node (node (lf 581639) (lf 1597507) (lf 98963160465419) (lf 981890278997311552)) (node (lf 5570207763) (lf 5436465223) (lf 6443040792) (lf 8456634452)) (node (lf 35736342732825) (lf 12913288357932668928030) (lf 7084360466799689891884) (lf 10066591766)) (node (lf 7449468971) (lf 3195139) (lf 918833287144243252) (lf 7449468971))) (node (node (lf 1269899) (lf 46734412161093) (lf 9060614228) (lf 112156629106760)) (node (lf 810733704834072708) (lf 16040714439) (lf 6845792280) (lf 7517028448)) (node (lf 8338730055520019054755) (lf 55531914428452) (lf 94564711465004) (lf 15972810784)) (node (lf 11215908654132681342992) (lf 3211535) (lf 98962892390452) (lf 11215908654132681342992)))) (node (node (node (lf 1335431) (lf 12148162708) (lf 3244331) (lf 100064014532662)) (node (lf 1433745) (lf 58829979623499) (lf 94564711235608) (lf 981896874993287244)) (node (lf 85232590831888008332066826) (lf 1728659) (lf 774704905331245084) (lf 111059801817096)) (node (lf 1351817) (lf 1958094) (lf 94565114347564) (lf 111063828348996))) (node (node (lf 11074084997) (lf 69823350956087) (lf 3244383) (lf 918839884616663104)) (node (lf 3288604689) (lf 114912724082885) (lf 100064014286872) (lf 6845890644)) (node (lf 2214846487) (lf 51683154083866) (lf 85768752758812) (lf 130851279847436)) (node (lf 97318390292621) (lf 1859795) (lf 864790092957876276) (lf 97318390292621))) (node (node (lf 1630343) (lf 5033746499) (lf 100064618414134) (lf 105559962157120)) (node (lf 10403094675) (lf 6375989323) (lf 7516782616) (lf 119853881786458)) (node (lf 87045020344130017658339344) (lf 53332689952801) (lf 8043600165833586163756) (lf 114359276273686)) (node (lf 11879702699) (lf 3318163) (lf 98962489638964) (lf 11879702699))) (node (node (lf 80999653353768227677749252) (lf 55531042021381) (lf 9060614244) (lf 119852807913544)) (node (lf 98966516703364) (lf 53331750395977) (lf 119853210615832) (lf 8456634464)) (node (lf 55528894341157) (lf 61030076604459) (lf 8043699245025388494892) (lf 108862657576996)) (node (lf 864788446912544912) (lf 3326223) (lf 98963160858676) (lf 864788446912544912))))))
set_option maxRecDepth 524288 in
private def p13298 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x119c2348191031e11ac18382fd0e1e1c6c081810104e911de182805908ee11fc13fc27b0e3509d613f82750fb905563f080bd1106016c0108013050a2224225846508be11a4235819105fa222c027803100ce0f8421d815506c5223608181010fb9222e3ad811506c5222602f8887852e0a643ce48839106017402d8759022a1db2442c3e1084e0a2a441c05d00b21c5a439c02100260a12228c0f10655113e227830508a11f8643987e091030444387487f90fe045408b874090ff1d14089875690e7029404d831710e521f608a877490f708fc3e8487981a60bc243bc05f00b601643ae871d022a1dc243ac05d00b6081c115487380b60164404c75f0e4204543b947e186c2113a1efc3e7085a0a5c145800700c90efe0e683de82ef0efc1e181768bc30c244048436807700ec062806a85ef0bdc14842a984c60aa229ec1d1016a0fe20a2c1450fc1149629285e1092603c429e45e181da03cc27a45258952149407785e090e309ec437c36b06e521b619e83b70701023e09b81350086023a435c36906e50cf61a7833c90d30e3c1b7838090cf08fc125486583d60eb2431c7170f120a543c5486187960dbc1de485f860a0eaa42ec27d06e51d0e3a2874302561ca23e7c203042d04e63e7813890b70c6c078832690b30dac1ba4857869e0cfa401c07b00ee200a42ac31b064d05d61e28175047520e61308290855b20e4156485380e60b7c21d4851818e06fc047403f807e01aa1bbc36b06ed213e0f98248905320a4145484d80560acc040484b86760a82207c04901f9047620783f1010103660a280d902391fde3fb83ee87b71fa403f42f180a60f6a026c04d004d0a1e178828690930e0c11e8847834608d21d9c3b3079d2116120820b046912261b4837481ff07ec12a40fb81fe005c07d448787220f42242c487091201cc038838509090a1e134829085030a0400d82869087011c162884184c60a0a41fc20304290896101823f04490e161c8838486830d3c1a0483d82ba0d9a41dc12110730c741a441b983e606e241bc16d03550aee039806d057520d60398071106120ce0fd824e85770c0c15d483186d60e1a417c07305c210ea046c047011920b63ff8066905704bc03f48298ffe0192413c03b01190e8e050809f0745209605b8037056e020a135c26d04d60f12411c2eb05212086103821c903f0b6421d481d80560a6415b80650fd2020240dc36906ed2066058802b00c5205e0558312902b096414547e582a2016c3f2481384ca0a12408c22707891f160f487c4901f0adc040480d820a1024008480b84c20a0a3edc43b0fb520261f28066851b0964146480782a2201606e810e8ff710cc18447f9847a092a3fbc3e500c51fce13082848837018c1f084030885099e20d806284cb099c13283c4828f051c21d47ef839a108e05a8035036a108a3f0c0d90215108e036842287bf01541ef444981661f82223c0bd0ff5111616c87ee888704fc3fb444180da1fe2033c05100cd018e028806280cb0144032411d80de04720c9c0550325020e0368082823f01bc08f428d80ae0a3203fc06d00fd0a8e03982a28517015c145428f80ae0a3a085c053021504160298104820f014c08342a180e60a82040c06d01010216036808485730c0c15c43d9888a0f6221dc4470fe510be223842e884b10942204417884a10ea20ac44308290f5e22483d687bb112420b401187ba00421ecc3d900210f5e1eb80108fd702e402887ea83c701e40f142a980f60aa2047c075011d0aae03d82aa835701e40d5429180be0a42087c05b021d023603a808c811701d4045412580ee04923f2c1e90fc91fae3f5806290070c741a5480180da02d40da803500fd0fee02087b683cf079c1d3419580aa0652035c05900d5025e1fd809686170ea418547ff884e0f82214c4290863112421847fd80f2077c05642ad80f60ab23fdc29906111fe6015808287ff0ffc04b43f5812e0fd422383e100cd1fde028811502091eee1af87ba8feb0f9421b47f387ea025a1efc3df032901a605c805100d11fc602887d68fdf0d7c187410980a2045408447d9812e1f640b2440d880e10323eec011012e1f741eb47ed81560c5a1fbc3f7012d1eee04b830f0f760fd23f5c7e302bd1fa61f283ee834f01c40d347e7887610941f947e585de02b23f1c41307cb11141f243ed88920fb220ec44908391f8609e812b012e02041fa844707d50fe61fc809688571114215442380fe07dc1f6844908451f7e03d82e90159101e22284068807111c20147d780c6025c3eb83e0881f110c207440b8892102a213c447084d1f7622483f68fb710440b047d98fae10421edc09707f20f6c20381048837100c22383e08803112420043fd86d60e021efc41b012e0f7c1fe47d7888e0fd20cec19d04a91f561e383d08fa705bc01347d187920f4a3e7c0e9042d0dc611b8239042206aa18cc023004a0dc2043c087026d078e0f181aa86230c44050831884470f2411f82228f9b005c01282828f9708dc11d807902da07940d547b984d21ee23e4c07b05e209a415647c7885a1026221840882e3082410e416f82de05c41e247c585f202b23e1c2d506191f061a78364887b111c21e47bf85da0c5a3dec309084e1eee22384328f7301ec17882a88f6f0164066806a86870a7c1a147b583e60ec23d9c1f3036d) (ReplayFast.packedGroup 6 0x6e642a8857090505e6251837f0112126c03e85770b160e4442f857080fb0824051815d00fa06e4241407d89f2114c03e81790439126e24d84c58b2a0e4442f857289370ebc051815d0a0a21c426a43af8d6e0e4442f867e86ff02241bf83af093615a42ab885b0acd0ebe1bf8089075e13142d985bb10b613322d9c08909460dfc1d784c50aef0dac1c88383869e0f542418383047a1f72262c5b30c950ebe26285b502fe2244321437f894602240de834f06fe0d8431b437f894602240de834f053a0e4444d83d4853b192c1c8885f0c6106f632b839110be18ca03ec29d03e606f403e87b306ee0dfc13888a3075d12c60f285f2894715dc25188a10aee16fc28e845f0961228604485770dd22284251c4a302ba0d9c182857c91430824051815d054e13f20dcc11b047604dc0d1807d03711ba62cc85090b7f07cc12945778112196c338856d0aee117c2df45778412193c153c5e110a908460bc817083cb117c37440898242022441d831d06b20d2c0ba82ab0412084c09ac01b02690226090880310760c741a6834b00260a9c0ba8211011204da0bac17503c9127e2bb88a1093d0ee60bf8375842a0ee41ba4361860a0d82451c2fb05a12286182883c912b0dac1c147f98ad2117c3294023912a079200cc019004603f23aac15d0ff112ee25082bd0975191e07887ce8b67191c3aa85b2913f010c07e489d81520c4a1a1c1f30685119e0ae849c8687092411e84670685226e44d848288cf046c233489b823608f423345e181d2087a2e8c5d10bba179414f85e0875f07cc1d7489982ba0d8a44bc3910da5225600c8023026907c60f881ed012d224e1c786f8912303c410c488f83e60e441d6488b83e60c0c1c883ae91130bcc15547b586061ed21c3c303070d094e0ae824c83bf077c12948578236215a441c27708a10d0e18d8342826b03f409a4877842208d243ac60b069e17ba1b7c36f071e0e0a439c39107920f3a11bc237047201e4108486d80ee01e411c42118422084c01348698b3a213c330484984c60aaa19ec29f06791f5614f84528d130c0c17f868887330dbc1cc88490fa9211e18183aa904b0ed411e8383067e1f760d187dc8403080410a438787220eaa1a0c20b108d0cf61a78341067a046c1db83b5070e0f4c0d188248e6707cc399485781d204d2422c303076120d60f983ac906320fc313482b869e0f4a413c1730469079611d823703ca06aa412c23d0471207611f8248901f0e641e383ce8fc30c6c13e83248fbb046c11c47c581de12c23cac20b108a09040b982288e67093439981bc8eab117c2b34733825e086222fc17f10b10af60bf883e836709f441882bd0366117a38ec36b10b91c360ad81570a151c2e0ac836688f711ec29846f7804a006c07e46d3879208fc1e845e18bba17842f246cd847a0f4234cc14d01ca04922f0c5e10bd11a5e10082368bc3179c22985de8a7b1b4c1c986cc89930e441cc86f689330e441cc86ce891703cc0788498890b0e441cc8604863f0c7c086833689070c6c42b4481871e1b4223fc3930fa911f607880f3092111ee0ac84c888f303cc1954477860a0d9a239c32707770eec10b446f817a178222dc2f505590c1e1e3830687bf02f41ef445780da14f202cc07500b110b601a842c88a70e44436444f816e203a222c0331055110605b881c8837030422241e385aa078a0a7c14f08350e16063844e809f00cc02742bb81621102022c045031506ee0dd848b106a12020ddc457070a06ec15d847a870b01cc0388835070906ee0dd848108fa01cc0388385870a120a0ddc1bb08a60e2422d41bb80e201b40bf81ba88d7082c1144453906a114a22dc83508dd115e22d848508ae01cc434446980160a2a233c209046d118617a81e685f30be40a9835c88bf09f41bb445588aa1a641c7869a88ab0e4c1c8869687b7171c34080f30a6d0e8601583a080b3016406287c48543031441341e384b60ac4150417382e6078a1d0c0b107b6018a1cfc39f01560e82227c1bf008e022a226c25905ae20941f7844b88560a2a224c04100d5109610183bc832710640c9441b868a04920e9c13f03a50ffe03680730e6509d60e8843a83a702fc178418f827e04160698104814b052408240a383e6093204dc13f0fd501760698117017200b420d404f825e02cc040401f814a026c18b801f10e6017c02c871d0e360a4c390401f80be01741ff878b084a00c414c83ff10e6004c05280a30136017c02d804f003e063c3ae827502920c543d388770ee20e2403982df017206ac3ca81d30fad10b60da8082884b0ffc439805f0f390ffe14b8873014a026c02f8317031d0efe1ff842506a50dee0b48192860f0e4c1bd42c1872608fc3ea427f82fe086213ac0a501360b0418a4009885a10ac20483f9001204120edc06f089106463ad81150edd063e3d48155852a1e82089c1db105d040e0b483be8203097c150402186360c9200ec8870e39004e3f08013089e1132009c7e100be016c02c801d0026008443a80fd020221cc081811302aa0a4c38e415580b21c6a089c29902261d6a081c05f02060a5c14c87548207017c02c870d05261c2a080c01d002603f402d805908c21154078887f0e11008602c80210026220c0aa828502021194239827f08f1040601080130fc20a1402d8059009e11dc225845f08c2)) (q (ReplayFast.packedGroup 6 0x65c127429d8696153a0cac1cd032909ce05e829c82c70d7c0b1418580a202ec0e58096825b091c0e78422801f0ed409683a6800f06d4007800708320fb41ee80b5030a0db4139837281c7037c0718348876b04bc1d343b38162019a1d3c72f02521cb2096c12d0ec90e3e01780648227044c208407f805601fa179c2f3068a0aa21c3c1cf0fb10e0e015806486ff152c24a815d0a650dde01e80fc86e3098c44442b98572121a1a5c34b0a5d0ae611e82b8869715342a5839310ca152c127823d08fe1532185c0c306150d0e02883f4820b0524082433f85ba097c145433d81aa04f408f414f81ca053a193c76110fa1c8a06dc0db01a60c9a194c0b902be1f8c032422b878208aa18dc01f08c90ae60f5824e831f04440c7405982a6016205ac0b508590a9e0598444853f014c446400980a6002214ec29900620192002c11507be0a5c2048443001a00144144253807a01aa121c0ef064d08ee086822a84730b7c19d8100844b102c1f1421f809603f2100c87f0e262204384407b80f6080210cc09d1139085601b844e8423082410f420d829a0394087420184c6009a0f4c1e9074d07961e48224837b08340de41df865e0f120dec20f004d06ce1768312835f1a7417f86b2833b038407183c482f30c14344867482eb0ac423741398fce0c32043c38f010d046e3f38308814710bc1f5408790b20eb40d788948047028c01186bd0236021c051802302361e5431286ef0db20c6c09c807d0237008c051865d0236189401180a30de2166c0bc81348237028c011865d0de2046c37741398bea080c43086ec8237225c37940a38046028c2ce81390bf205fc08d8795106104e603e811b8146008c37d86fd0236189c09a823d10d1046e330823f10d1028e01180a30236117c2ef88710b8904d6105882708d5046e2c488710ae9028e10888588113132444986fe8047008c03e80a3023617fc28980890dbe216c36340898f2a18a403e85ff0406048441d831d02ea0d641a5821301120b1c09c411b8146008c03e8795037a046c09a819d069e06cc1c1885b072214520d9c61910e61b220cec6210a02191c35a41358dc6145c42d86ca8237180c2f5834f0339028e0118795037a028c09a811b0f2a06cc0ef885b0975077e30d82bd0b15046e1b581df069e0f3c100831b10b6120c08d81e50979080630e82bd0b19077e0ef820102fe157c323849c8403085410c820301e212da0efc587057a185209ac0a3037a008c03e8795026a17bc43a84590b5a0f241e9823d0bca120c08d823903be0dc209ac36b014606f4011807d0f2a04d41a783cf0bce0c6c241811b0b5e07961e487d1077a08f434b41358bba21c42e140a3837a008c03e8795014604d42d182bd0c5904d60f28201040608540bf8134840312fc42d861e83cb07942cc40a38146182a0dec087004506ce31182bd0b2906762ff85ab10e6180209ac58f10e215f2051c5e910e2173a043c07d0242200c41d831d069a0d641ad834b02ea004c1098089010e02b412182390ffa093a044c135055501f6104819d0439008e044802300fa028c0d981bd04020cf42cf87b50e0508061a786ab101e1aa20dec6ad0e0a1ed42d041b38dc6164c36f86a311161b82051c6530cce19ac31d87d50cd101f601180a300fa06cc0de820104a60cf41a7887b0c56082c11d817308d61d5428d42538d5e160c22f85d88403028c04482a6837b008c05181b30ce618fc19e866e83670224051807d094606f203ec0a3004606cc100807d069e094c1d9833d0a35094e44c84ec8403022405186e70112028c1bf86ea8373057443341b38146008c0d9863f0fc219320d9c089004618e432b864304fa08441bb40a38046022405181b904a606cc1a783cf04021604181836502ba1282100c29d02fe1ecc0d1820104770d3c11a823b047a046c1e983b5067d0a760f988450bad06ce0d985850b460a7c15c827d0b1d06ce0f981b3108a1ac20d9c45f0bb60a7c0d985d084a7022401180a30372094c14e857f070e165214ec1f3111e211435242538112028c0dec4b10b3106e60dc82530cae1fe42da41b98c8215b432d8671053e06cc32740a3804602240dc81bd0936028c14e858109420c0c0ae87c0853b0e44229885f053e15ba051c209079e028c0ae84eb09f20c6c13e85e1065106f637481bd0b0a1f842c741bd81460574277851d068613f20dcc1b9037a094e14e82530fc218f2129c39108a6217c14f862e8373190432d87e10c9d008e044802303721c1433486e1069e226428a41b9804602240dc84c5099a094c2cf81f307a9094e04480230372127c26284cd072207cc1c1825309e913362d085bf0a2d0ece1a7889887070d3c1d98382898b164c2df8500837319ac329834f06c218d2011c08900460a9c251834f037219bc44c851a8373022401182a709460d3c40781b90d9d128e2cb86e706fe117c2f8437f84120e6437242a78dd61694383807d08be183203ec209054e1b5a011c4a306fe01f4262834f099a135443d85610416162c241811b0045135625183cf0989133625184c506fe07cc1e783d58372094c27c43cf869e0dac1c883d5104a0f3a262c4a301121334262447381e211ca266c07d06fe128c044888f0bde05fc41f87b30c46068c105823502f308f4427407d86fe128c044849b069e01f40bc88990941) (ReplayFast.packedGroup 6 0x7441c680cd0e2e01440648731005601b43b680af05ce050c22b842b07ca020c43187f1019a053e19a842c81071c5c1c1842d066a0a3c3c5407f87c60fb41f0804d0f12033c3c281d1019a1c5c02880c90e6200ac036876d015e05bc0a0843b0f0e04fc3ac8083056a1e340a7812700fe086a041c0830362086e118878282df0b94170878b050e1e32026c76d009a050c0abc13f0f220ccc3ac404d849e1e2c17280cf0f0a0744066871700a20324398802b00da1db4057809d0132115c1fb843b07ca0fb421087f1077610b40db81570e920cbc086877b02de013410d821e849f033c3c281d1019a1c5c0648731005601b43b680af06620cd43c8842d05ce050c3f842098e2e1e3c231829903e320e43c441b78eda1c5c2168117100a1d220d2c4f302b6123a0c3c24f089905ee104818682bf0f341b2415384f6114204bc3f105be01cc05982a7012e057c0bd81a503e206da051c25b056a1034051808082430bb40a9405980b20482151c39b05450a3e40a828f0f4a0de43c443ad847a20ca1bdc68309be05c423985cc85bb015c03982dd07f107de0e6837a82af02fc0da880102ae07da1bfc821043d08261bf820902b2197a127c3ad02b2093c331448b8e3e1c8c19d8710831705b40b8818a888f05fc40d428d856e1ef414642d585aa0ac42234489813e205a242c2e705ca1eaa07bc1cd0909009601280f6874b0bbc1d24485800e0dea241c78b05c61e42077c0f301da0e4c07742418d2a0d3c343423b865e2042107c20f047508a61058241045112061828444809301240c5447b890a060a232c3a301d50fd606f821e857313a427a827709b107ce15c81f284cb03041324209848a082208ec13d0239002e1c8800a80f709f413c8684802701ec00942bb85762062181c46506050df601783f4831b06341b4837c83d309640f4446f83460dba0f9c4d303e613620c4c189093214f20c4c6d709021b5200fc01f0981061e10484ca82e305c40c3802302e2061c0c441e9806207a2236c2eb062d0c0e26f84d10606135a232c4650a1e0c04273446388c61c5a232c2ff060a13b2231c78b052e1e3a22dc2810039116605880b90e5d114e175824c82ab02e40b2401d803a114c0aa8720832b05a4003819488a7221c149871a849f055c1d640f381e6093c27d43ad8a6a05742a6430f875a1c3423d865c8187030c187407f816201fa1abc2d906ad058e0608162800b02e400241e9852e07a20a0c0bf0281102e0a1840a86af050c1ab41638286058a091c86d02450eb6298849302ba152215cc27b04f2138a112c39105720eb210ec33b0449084602480268027004c1a3420986fe055c0ad850c833b0c640ce41bd8ebe0454390415382a602b207bc1bd047603da0c4c209043a06243e5821101be03e21dbc3b705660ac439a43b78f3e0adc39c4321819601aa18dc03b0275004e0098320846f004c1db421380261f7a026c0130099048e0098122840b004c11b407b802601ea0dec013037902b600980ac804f004c01341f384fa134202fc1f30409016e109820901ed007e0ad84d68027007c009834d0636017c02d8337063a118c1a7846c879f1c4c391835f0e410e0616b828a867b050c0b0400d84660f12005c38107550026006800b00110c8e1af83ce86430c8c1908026861f0b6c1d4830e844b0cf411283ba85eb022437d42ab85ea0aaa0a3c06f028d0f3e16a80c1079e1fea05dc0bb00a2074417287d688530274054831687030ac41c040f3849e125c07984ae877700b405c811700c50bc603881cb07f10936067831682030404214833e81db0934178854301da17a2121c0ed0776090a227c1d903aa1e0a226c50f099e056c24b41a9827a06a2137c26f08b5042609f8108830b01c40c2430b85b60c2a080c2dd0201106606780ea86870b5c1a1438381620e0a1d9c02b07650cf6094833c87bb0a4c22643b780921f4a0d4c0b3035101fe0d8807e803b00743d4436783de0e541d6432584f60c941db837285370e240114183895a172c2f2829b030617fa14dc5f90c120c1414d8367022e0caa0c1c27b0bc903ae1778316800f05a402a81b5006a01b420c800707da0f741eb880101d6060a222c3930755110e02587cd01f910b63b68759022a1c5a211c1fd04a9048609b812105f1001616b800486bb04fc0b0409b822a026a142c04b0dee0a12077c35d084603bc07984aa884713dc07685e2881b0b7c42541e987ea0b5c442417983ce07a411a412581be049208fc1790d121a9a08ec037016604ac08e811e804b009400d80f6849f093c07780f10a51093e2a080ed0bcd08a6127822887bf02fc1ef440b8182207a1abc35f06ad019e018829900cd0fd614b806687bf07441fc428d85ae0a4c14643d584c20bda1e7c14310a50ef6215833e84cb050c13243b586120abc3dc83a786720d4a004c00905150d0e1498814817b02f41a1426585b21eea0a0c141039e10ea026c2650099019e05e8066828b0b9414740d9828a103406c400f801e1d0a178c24d09f906460c8871a801b0bc4004800d05150d7624a853f01e2149a126c48b0f8a14aa11bc35d100602b210bc0cd04a508160ad824c835304ac0b04123824606a443b4123804e048c11b40eb840a03ac10b42bb8fd20aea1b6c0d3020d0c563ff833e85870b0c06482e906290d2e0bf8488849f))) (q (q (ReplayFast.packedGroup 6 0x52c3c1805b0e62031406387170f0a1db40c2835f048e10540db815480b7000c041812704661e0c038822f0f0e113c00487910296025438b876d025e1d2401e805a812b01343c780090f220b6409c802b0179020e3b680cd0e6201343c780090f220b640018139015e02741af814301061e1c061875901961e241a9843f080e063c04a40cb856e046c10a408380121e440a1804d0f1e0d7c0668731015e03540b08163048e1e140658717085a0cd4041878a81ab00243c88143009a1e3c1af82d9082210f41aa83cd02dd0336026878f00121e4416c8003013a031c3c2876d06be050c01b80c30f0e091c0b18411087a0d4a061c0e7044e043a01bc04d0f1e00243c8876d06be03140578759085a0d7420983e501850026066800906621e2a004c0090f12031401b8730819b00243c4804d0f1e1c5c19881e90f150026026878f00120b6c16b80cd0f25030e38b813900d10026026878f06620ccc3ac80090e2e01fc3b6400981861e2c09c80af01961e143b6813f001207440b740c380061db408880958e9205c4070821e80ff0cc403f878a80cf04943b340038006019c3c580950e62030c0a280370f1101662158342806f01343c782b701961e1409c80370f260c2c21a83ed049d00de02b804d0f1e0b5c15b80590f0e00dc17c40598eda032c3c2806d02820fac1274037809a1e3c15b82d700ae04e419c80370ece0d14080878c806f00dc026878f056e1db4065878503b604740e780d101aa1e1c3a48059007a03e20a2c0c30082204a061c0950e62019c3c580030e2e030c0a2804d0f1e0b5c1a68139015e0ecc1f4841706c60c220a2c2af00060254398804d0f1e0acc3c682b706e21e22061c717009a01fc3c740b58ece0bcc3c64095809a1e3c00180670f16031438b876d00ff0ccc002875880cf0cc4001c003009a1e3c3c8835f0ed9000e3c880030f16019c398876d00da015c026878f05b204e405780a100fe102c2198309055e0acc15b80950f1901fe03f804d0f1e0b6409c80830e2e032c3c281cf03961e1c3c180c3086e10d421583ed016a0cfc3c640b5809a1e3c057809f028a02d43bd8837035a08c40ab8084828b0abc15b82ab04c61e22061c139009a1e3c0578309056611843c64083828601343c782d9027202bc0508083086e10fc18482af05660adc3c68789074e0aa2041c061027201343c7809d013210ac1f28383085a045c0db874901ba0cbc1a183810f12095c11b837e80ff015c026878f05b204e405787930eda01fc3c6825f05660c241918437086a030c21882a280ff1e4c03f878501961db402b8139009a1e3c0418145083610dc21980c3087a0e741ab41458eda050c026878f05b204e405780a1072a0e5c1468789018610dc21f830906aa0abc19c82a8818704e4215814481071c5c3b6814300da01343c782d9027202bc20583f907c210cc21583830612045c15787490106012c420407f80da015c026878f027207441d482650ed9019e001878b0f22019c3c680c50e2e01343c787910272030c03f878881870b64018817480ff1e3412f876d0286031c3c28057009a1e3c16c8139015e01fc3c1844b05e101fe023878d018a01343c7807f0186038e0e0818a81871c5c1be877a80ff097c026878f05b204e444240678eda050c063878500ae01343c782d9027202bc033830901860abc3c984610f060bc4071842b00fd038e0508259012b21243c4407f827201343c782d90515019e3b68057009a1e3c16c8139086e10cc215806708d2102a033c0c70f0a02840e881790f25000e026878f0f22000c03f878d04d2025439880c5018e1c5c3c281d103e21e4c21b82ab07ca0b140334095812a0fbc1f983e5082e07c43c280cb029e1c5a04ac791000601fc3c682690132025438b80cb0f0a1db40e881cb0f261e0c15582af0f9202d4027877b0e92038c0b68210812b01fc3c68095009a1e3c16c8139015e053c1f083e9087a105c1da415782561d9a0a7c0610272053a03fc04d0f1e0b6409c8157086e10d41f2843100fe1e1406380cb0e621c5c0a7c14f070501fe026878f039e072c3c3878300fe079c3c4407f83c60cec03f41e7814220e2033c0670f11055e09c804d0f1e02bc18482b305621cc43c480c70f0a07440f340038f22055c39880c5018e1e140f887170eda01343c78139015e053c028843708660f94205800300c907c609c804d0f1e030c0b74157809a1e3c3c882d9027202bc03683350eb2014c0a4815683cf0f543c9415788760efc219833906120abc15987b90f1904e60ab804d0f1e028409c83d5066a0cc410482870eb21e4406580c5076e0ffc02987850e621db412783eb03ce102a09cc15701421e4c0f8828f0f2201343c782db015e0a6438b80cb018a1e14398876d07520adc127835f02710a3e1988157809a1e3c05784630f16032c062805705ae0a4c3c287310eda1e24036828f07d60fb41d1879303a20fdc2058156854f01343c780a1055e0acc424878c851f010412782af056621043c6424f816a067c3bd41e78396079c3c1404d809a05be1d18792819b0f543c5407f84621d9a026c0cd0e2e0324398802b015e01340b78791049e218c03f806503630ccc216407f849e1e2c172816f0f22033c3c281d1019a1c5c02880c90e6201b43b680af07c201fc21d813d0ecd05be02680cf0f0a) (ReplayFast.packedGroup 6 0x22c3b38785037e070c0728699002605dc1a34039802200fc39880310f12010c3c7835f0182050c00180390f0a012c203841302c205940938385089e0922025c01f031e1d22020c011007e1cc40188789008e075c3c182cf10a100e600f8749008600443c7835f018200143c682df00720c3402d84368073007c3a480d3008600443c7835f0182050c00181ef02ca104c20380a48063004401f873100861e3c1af80050f1a000c018802580761c5a008c04d0f12010c002878d003e1d240088731056a013c1f783ed080e00e4012878a80230134020878b002200ec4314041800211b2008c0110086050c002878d00ca0ef416e4039802200143c6804305be050c039805700ca0fda008c091003e1d240268789007200143c6800300221d640258717066a1e2c4318040809700443ac80590002073c0e581d10f0e1e0c3c980790fc9004604981c9000a1e34026878904b6007c3a480390086050c039800301a6063c406804b0e2e0044398806900ce1e12034c16703361dec0b58783037e06aa033c00103a203ac3c9404b88120f9c025404d803e1d240268759031e10241f383fb07761c5a026c0050f1a010c16f814300e6007c3a4800307f61c5c01680b9009a1d9c0a687f100ee00040e480ad05de1e4c0ee81d704361e1a026c717003e1d24002878d043a010e3c883310086013401f846300761cc2026c79100021efa021c0430f2100fe00f8749025e00fa021c3310f1600143c6801f0e920ccc19f80690eb1001600287310eda007c3a4812f007e0ba40264005858e010c3c7876d000a1e2400f874900ce0cc4199878b0eb20b5c149881500d31f1c0c740678eda010c3c780c1000a1e24001879102860d7c0348161024e0a8438b827300ce0f82034c41100cf00143c4842708060d0c3c58331004a1e42002c843000a1cc2032c0b9017e1c5c02cc1a10f09010618a8064807f1e3c05b801f0e9200cc00180410e2e00fc3c687f7109900fe002803e808301a401fc78f0f12000c2208717008200fc3c54041842a01641f7403f816e007c3a4803306621e44012840507da08540408789055e01044054025803e1d240018335007d001614380050f1e0afc0214005800a01a438b400580ce1e2c002875906661e443b6801f0e9204bc1af8024800b00143b6406980021122033c2fb00021124231405b880e063a008c13f003e1d240698053025e00cc03980030002063c202840708120fb42008413009e03d415782b50f12010414181b304ae1e4404b8010809b000418b404b803e0eec3a4404385d20004189403f820a1d6201bc2af05660a0c0238730806309cc3fa82d4804b02c40018383004a0f9c3c8841506790096060800300560e0c1f183e707da1054040884d03520abc05a401f8eda0004129803f00060094018807d003e1232018c0fb004b00041298717006e1e24001812700961e3c01284410e61009601281270002010c098876700de04f41bd806b0182000c000871700a200c4139832907c20f9c122841502c20bf421d81c903de1e140e281fe8097000410b87170172012c3b3804d00b60f8421787bf06220c5c161879105d61e343c582af0471016e01b8789042e1c5c0188003007e0192026c137009700dc3c482170e2e00c4093800302621cc4025808107de0f9401f83828097000415782b504321224109878c807f00dc3c48001004a218c236878e806f000422482810e2e00dc164878e806f00dc3c58003052e1db403f879106be135a01bc04b0fe50096000829904a61c5a001c0030ed9003613182ac8013037410f40038002000c38b80090eb2044412987488013000c38b80090f1e00042248789066a067c0d0878b00761dec3c28731036a0f72004c00900ee000c38b8001033e085c01d81a10ef61d24398878500da02cc097812d10021e1c1f5833506661f943c5879109061e4c02b814304e90026001871700020024006801700d5003619987910e920004224878900721d9c094803f00761dec39880b301461e340d08785025a20043c383eb02a2043c19a823b0f16120c1378057028e07443c9400981ba000c38b817106ed000e030842d066a01840d884830f16045c3a4842d01ba02e40b8821f0f12218c018882d1029000604c809d00061db40008731018a1c5c01b81270012045c0db8749040e010c012400980021cc40628717018e1e1400487910eda01343c78139015e016c006878280b701440a182d905e20f94034400d80021cc4062871700a2031c3c280090f221db40a1804d0f1e0d7c16c800307820f0c057800d045a1d9c3c3806f048e0e1a01bc0010e62031c3c280c50e2e00243c8876d028601343c782d9027202bc01b8413082a0f940c2878300b60e3c032877b0052038a02dc00300021cc4062809d041606da01bc0010e6200dc0638785018a00243c8876d028601343c7835f000602bc04e816302c2091c3c38227036d000600487910eda01343c7835f05b204e4057806d01060c2421a843308720fb420a805b02c6020400080350056102c3bd871703361e140f6808480b701c43a4876d00b60274093812b00cd020e026878f056e0a9c3c44071809a1e3c00487910eda0d7c16c8139015e00cc09780cb0f120a9c08d808080b7002400183c306720d24026878f00121e4416c8003013a08bc3c382330416)) (q (ReplayFast.packedGroup 6 0x2c1d8817108ba181430680ad078e20ac03880368083027c020825503422024052c29b0621028e3c087ef0f35017e1a7805e813f01040b880fb0402068412a4099869a0d3c19b8287006d0196032800a80e301c41c5409782e2061c07d8744812b03c408c40938a320d3c286409180860dca041c083091601ec3d5876906761e9a046c311055e093406780ab03fe06b415d406b810e1d32034c7a10e4201f43d4401380be004c034806b0409020e04187ae81171e9403e87ac811307cc15c40878e1201f43a740858ebe04443b940838f620cec3b5407f80be00da00fc289003d01f614a801e80f70a5c00f40798532007a03bc305003d004e1a4801280e30a94009406b86b2004a034c35b0025017e18e801280af0d8400f404988b6007a023c20b078900de1a38012804f0c9400f402387da008a009c013006e196400f8013006e009c1828650804f004c01b8659002600dc02386548027009c157801f00ae0bfc188804904f2004a024c027003e012413b86b48093009c157804880af015c013807d003e002c441800480af13c401382af003e09dc024c281004e0abc00f83110f420bfc18086da803b007400f4027804e0a6c34f86a10622047c03e85d309ca03c400f875108861e8413d86a2808f1114034403782e2011c2f58171008e01a42f88037072617b201bc0470bda01a41e3818d008e00dc2d385f100d211fc11e846a806f05c402385f100d208fc1e48036808f015c1dc80690092011a02bc05700be01a4024804700d60014228827d07121a82023c0470c4101ae034806b075e1ae2035c47300ad017e122806b0b22007c23b859680af140402b83b90939015e02b838909c9015e157850509ca13c438e85008093080c11f8049037213c40f282230492092c43d81cd06a2036c0384049800a191c27f404780d2082c36f83990db9010e13d801e807f092c00f830500f1009e00f8171004e002c2a2800508f209ec36c4027803e05c4013803f0a46056423b85f0807f007c01f853b02a6151a01fc01f02b200fc02b86e0807f007c23b81530d71009e034801f0a0612042834025800a11f40054023855e013a00fc37b02e2008c0128047003e16c41c4829b0ab2148402f8026804b007c2e08183004a00fa011c5cf003f00fc02180490086011c00f856508be18da00fc37b0086007c2bd8023112e1572011c043003e15ec1c88579078e01da00fc835003e010c1c880230a71010e1c4837b008619ec3478455108d010e03f83890cfa01ec021407f86d60dec1c4839100fe19dc1fe8679101e0c1c1a7810080ff0dec012c39106d6009203dc68500f61142023c0ff008e01f40c1803f0452011c30982bd0af5011e1bd804700fa00fc2e7845f01fe15f2023c03f0452011c03e86110b920f2422f8487075a15e2024c69b08be15f201cc2c10071011602280490e5101e60af83aa80ef1b3409a406d8c62193400286490902193a018c00508a200c202dc06d032500e602d803880eb016c05d407380b60f7a038c05b03a501be02d829e80db016c1eb406b8ad2119c2c840698d16142437181710be6054c35d4033822e050c09780b307760f9c20a816106be0f8c1f6804f055e0c4409783a1028600cc3f581ad00d607b4034824880d7016c1dd83e1080602cc01981430fe20b8c3d4818f066a1d7a034c1d903aa00040b9879680cf0b3c09b83f502750196078800480b705c40dd4059813e1fb202bc3050e1501360d284c28097022437a404389ba138402184db06f6011e1e382248087138402183c709b5010e270803f09820dec44b84b307220f4444a823d068100e611f881d049607d401c404180fa004201fc03f0c6a0104114860e808300fc31a807d0b8e1a0432384d8807f1a3401f86950c1e05c4020853710f60d3441d82408083171c09383db0f9d00fe1bd803f041608d40d1869306de1a4201fc23d0d2a0dec23f86908073080c369887b107e088c17381430205002e2fd8183004e17d41b585fd10de0e2400585d4806f121c0c140318bee17f42db85fb058211fc2d4823d0416060c2378234804f17ec0c185f70bea021c2ad402587fa0eac1588372803f05fc399401385021e82008c4a509520c9425340058022191400286bc80231afc0b885df048a1b0c35e86450026185c10580110d89004e1ba818102fa05fc435836908e211d41e584250f9e097406b83d9083e0d9c0d3836f0d8100461cc86c0800b1afc36286c3002200142c4401182e20d2c2ef40058d7e0e4c1e386cd1065000e0b8828480031db400180010086050c008878f007e03041af873100621e2400982af011a049c0b08413009600443c780310f12004c002878d04c200da009c011007e1cc400980510049004e02180110f1e0d7c06080050f1a0b7c0a18073003e1d24001801307f20fdc3ed841d024e04a43b3804b002200c43c4878f018200143c6804305be050c039801f0e92000c130802710f21d62013c001002200fc39880310f12011c04581ad00ea039434c8027024608c40b381a70f05004e018878900721d64009804b07aa1e4c0e880410f09012e008803f0e621e2c025803b08c5012e002878d04be10ac00883810f1d004e008803f0e6200c43c4804700ea010c3c7835f0182050c1a680050f1a007c3a480030002104c21b816102ca1f0c093812903de) (q (ReplayFast.packedGroup 6 0x36438840018002002c0b8800d01f60a14052801c800700dc01280ef00ee1c942328002801b0024000870900160034007c29b006900060b880050332083c1bb800100760684007813b0019003e00282210e961ca407b8746801b00dc0b8802501de010a005c00b066a0014115819904da208c17b83310012001a005c32d008e0012004c0050012002c411820b04d5002e004800300f2002c143833100fe0e7c01081890f49002e001807900120cd4006830300b6002c01b886b00ee142a005c17100cd00260308171001200b40058003003a0a14020400b805600bc0168311059201840b8806b00aa003c00c81c700890026009807d00f6000c004800b022e00c40ae832b00d900360308171050a0802005c06102e2023c14082bf050a08043a2833300ca1dd403f834f053603b2004c01300f6000c03e806102e20c4402c82af074a006c03183e107c6100c1f68017003e002c04787770596002439787450102049c077400b802601f403d80030622006c03183e307da0f842018017003e0ccc02c83a50016022c3d18143001a01d400a87988017004c03e807b00060c4400d806307c60fb41f08403002e007c19982af02e20044028800b0102049c23c802880170c4415f807f059610bc02c83a5055e1cf439c800b0e7e050c049825f054620ba00fc2af02e21d5c3ad828505961d04027872a8037018422c80b90596023a00bc061000a08840b8836d0212041c047874501a2087a009c0050442004c199875d0ee202e4084811504cd004e002831f0f5601840b880130ee2005c3ce8311003e003c44f801b00d5007e03081710066021c14d80fa80371e740198117001e0b3404440178ee205c4142828105961d3c019873680271eac03081710006007414282810e9e0a6c0468024801f1cd403e8736801b01f4166873480170b4c242831701921cfa003c3cf00961c92002c007000a043c073831903bd0016003820d06660cd400280a7013a02a4214801d002600340414005800e08340b88097007604cc01b800b000601dc0078004801710a43db8017021d00160b8800b000a1244323852c800f006c003801f007a01740388068803f006c003801f0046143c02f887a8047006c0b88011000e00e400fc4b9004e12d200dc01f00360264002401b8036001c0ae805f06c5007e00d8007079208fc00f805f07a5007e0b8803e803701b400f809f003601ba00fc06d000e012402f8057004602141dc8369003e21741c4809a809305c4026847b008701dc1d5403f801601943e7403586220122003c0a1000e00fc01a870500ee20f201ac095006a028404883890146158c30f8043088d028e15e86470b1d025601f8311012a000a050c517004e13f2048c03502e2180c1b48171012217a201ac03500b713dc0138510806b05c4380860701421b42003c17100da001c02d8035007a02860218450800f01b400d8006806f05c401b4099804e189202fc05f0131012e01f804b07260bd2018c171006102361af871300f61dc200ac015011900c600a8030813f005432f406d802a01b204dc0150c7d021600a866880df005432e4069802a133a02ec015098d016e00a85b8809b00542de403d802a132a01ac0150cc9008e00a866c803f00542b54007802a19aa001c0150ee6001c3a881710006007c02680230f42010c292402384e20054187886b02f5007e003831b003e1dcc003875100061c8401a873b017200b4031828100460f8a01ac01f059e0a0200fc773000e1d4418d872100d20cd402e875e800f05c414287a1000e000c143808905a2067444f400781d205c40018011050a007401d819f03421cec0cc87810f36000400387cf03ed000e3b9817100061c8408b81bd0ea20024055400382e2026c0428751007a0c843cd803b0e76094c05780a106ee034437b875f00a606640cf8003052200043c087a10f5205a40ca81cd006a096400f806f00b5026e0b88773012e1d44032803b02b2057439d8199033e06840518000812f03741bb409580ee06ba047c7710e2601f43b7403f800a1bcc021886b0df100a60028015005201b40ad817101f603b43a2402982e200a401bc01501e6025a014c01500da056c01f4015802a00dc0b880fb011e03cc01485410aa609fc021851f0e9a0e241404029811e00dc01485150d921bc40ac870b012a01e423c402982e2005404780f3045200dc01487cf0c3900a60b880150052023e04d8027002a027c04785110dda1c2c2a8409f802a026c01b824500ee0a74121850a811f023c1c9801502e2149407d87510ea6106412a408f81360054047801b0a2e1bcc2aa80770e15026e00a800500ee026c27e870b0a85026e0028077002a111427b870b0a7d023e013870080e301dc22240558efe1df403e87148053010c079832a8037010c435401584aa07ec12a81a1002a0a6c21181710502027c07e80df011d005614d83110846094412a81e1024e091400a801b0052065c140809f0452201c04d819110120074038800100f20bdc143832700aa1c4c392871f0286058c060811281370a04188824506060224393877901361d8a04fc311013e0804055c3350039027e188830301121e82038c3310242007201bc171001600dc03b85e70c02010c437818280831c2403d874e806f01041288151047a09540fe81f903f607ac199832f02e2) (ReplayFast.packedGroup 2 0x819f001205c4005870900060024002800b0e120884007833506620a1c38787230e3e014c069814902160b7c203800708a601641d287190e2601cc39240078012003c198839f000d002e0028001001208840b880fb081e049c08680df0e1e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13298 : (runProg 6 (evenMask 217) (s13298,get4 s13298 0) p13298).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h80 h84 h93 h94 h107 h108 h110 h116 h117 h124 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u124 (R u108 (R u107 Z2271 107) 108) 124)
  have u112 := (R u124 (R u108 (R u107 Z2274 107) 108) 124)
  have u100 := (R u124 (R u108 (R u107 Z2276 107) 108) 124)
  have u76 := (R u124 (R u108 (R u107 Z2278 107) 108) 124)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u124 (R u116 (R u84 Z2701 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2707 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2710 84) 116) 124)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u124 (R u121 (R u107 Z3047 107) 121) 124)
  have u128 := (R u124 (R u116 (R u108 Z3114 108) 116) 124)
  have u92 := (R u124 (R u116 (R u108 Z3117 108) 116) 124)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u118 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126) u128 128)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u140 := (R Z3433 u208 208)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s13298 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1235,Z3413,(R (R Z5405 u114 114) u120 120)⟩,⟨Z269,(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R Z4683 u114 114) u120 120),(R (R (R Z5666 u100 100) u106 106) u114 114)⟩,⟨Z496,Z2042,(R (R Z4877 u76 76) u114 114),(R (R (R Z5856 u114 114) u115 115) u127 127)⟩,⟨Z884,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z5264 u117 117),(R (R Z7526 u28 28) u92 92)⟩⟩,⟨⟨(R u65 Z27 65),Z1341,Z3545,(R Z5482 u114 114)⟩,⟨(R u71 Z322 71),Z1893,(R (R Z4780 u76 76) u117 117),(R Z5725 u112 112)⟩,⟨(R u93 Z635 93),(R u121 Z2126 121),(R Z4940 u100 100),(R (R Z6843 u28 28) u92 92)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R (R (R Z2873 u115 115) u117 117) u120 120) u127 127),(R (R Z5302 u114 114) u127 127),(R (R Z7743 u28 28) u92 92)⟩⟩,⟨⟨(R u65 Z65 65),(R u93 Z1580 93),Z3757,(R Z5607 u127 127)⟩,⟨(R u7 Z343 7),(R u118 Z1953 118),(R (R Z4826 u76 76) u100 100),(R (R (R Z5770 u106 106) u112 112) u117 117)⟩,⟨(R u7 Z713 7),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z5018 u106 106) u120 120),(R (R Z7043 u28 28) u92 92)⟩,⟨Z1108,(R u121 Z2962 121),(R Z5352 u100 100),Z1108⟩⟩,⟨⟨Z141,(R u65 Z1689 65),(R (R Z4474 u100 100) u106 106),(R (R Z5634 u112 112) u117 117)⟩,⟨(R u65 Z421 65),(R u7 Z1993 7),(R (R (R Z4848 u76 76) u100 100) u127 127),(R (R Z5825 u114 114) u120 120)⟩,⟨Z780,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R Z5218 u117 117),(R (R Z7254 u28 28) u92 92)⟩,⟨(R u71 Z1163 71),Z3351,(R (R Z5376 u106 106) u114 114),(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u1 Z12 1),(R u121 (R u93 Z1268 93) 121),Z3427,(R (R Z5412 u117 117) u120 120)⟩,⟨Z291,Z1771,(R (R Z4707 u115 115) u127 127),(R (R Z5684 u100 100) u120 120)⟩,⟨(R Z518 u43 43),Z2052,(R (R Z4882 u76 76) u127 127),(R (R Z6738 u28 28) u92 92)⟩,⟨(R u84 Z904 84),(R u126 (R u118 Z2818 118) 126),(R (R Z5270 u106 106) u112 112),(R (R Z7589 u28 28) u92 92)⟩⟩,⟨⟨Z35,(R (R Z1389 u92 92) u123 123),Z3644,(R (R Z5495 u114 114) u117 117)⟩,⟨(R u71 Z331 71),Z1919,(R (R Z4793 u76 76) u114 114),(R (R Z5738 u114 114) u115 115)⟩,⟨Z653,(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z4949 u120 120),(R (R Z6891 u28 28) u92 92)⟩,⟨(R u93 Z1054 93),Z2888,(R Z5320 u112 112),(R (R Z7749 u28 28) u92 92)⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3868,(R (R Z5612 u106 106) u115 115)⟩,⟨(R u71 Z364 71),(R u118 Z1962 118),(R (R Z4832 u76 76) u114 114),(R (R (R Z5776 u106 106) u114 114) u120 120)⟩,⟨(R u7 Z723 7),(R (R Z2344 u110 110) u125 125),(R (R Z5036 u112 112) u114 114),(R (R Z7097 u28 28) u92 92)⟩,⟨Z1129,(R u57 Z3031 57),(R (R Z5358 u100 100) u115 115),Z1129⟩⟩,⟨⟨(R Z166 u20 20),(R u65 Z1698 65),(R (R Z4494 u100 100) u115 115),(R (R Z5640 u114 114) u120 120)⟩,⟨Z440,(R u71 Z2007 71),(R (R Z4853 u76 76) u114 114),(R (R Z5834 u117 117) u127 127)⟩,⟨(R u1 Z814 1),(R u57 Z2509 57),Z5239,(R (R Z7355 u28 28) u92 92)⟩,⟨(R u71 Z1175 71),Z3359,(R (R Z5381 u106 106) u127 127),(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R u121 (R u93 Z1279 93) 121),Z3469,(R (R Z5449 u100 100) u115 115)⟩,⟨(R u7 Z305 7),(R (R Z1814 u100 100) u115 115),(R (R Z4744 u76 76) u112 112),(R (R (R Z5693 u100 100) u114 114) u115 115)⟩,⟨Z547,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z4889 u76 76) u114 114) u115 115),(R (R Z6769 u28 28) u92 92)⟩,⟨Z935,Z2827,(R Z5285 u112 112),(R (R Z7594 u28 28) u92 92)⟩⟩,⟨⟨(R u1 Z39 1),(R u93 Z1487 93),Z3663,(R (R Z5588 u100 100) u106 106)⟩,⟨(R u7 Z335 7),Z1925,(R (R Z4798 u76 76) u127 127),(R (R Z5749 u117 117) u127 127)⟩,⟨Z683,(R u108 (R u107 Z2220 107) 108),(R Z4985 u114 114),(R (R Z6961 u28 28) u92 92)⟩,⟨Z1079,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z5340 u100 100),(R (R Z7760 u28 28) u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R Z4038 u76 76) u120 120),(R Z5625 u112 112)⟩,⟨Z387,(R Z1972 u110 110),(R (R Z4838 u76 76) u100 100),(R (R (R Z5782 u106 106) u115 115) u127 127)⟩,⟨(R u71 Z748 71),Z2409,(R (R Z5042 u114 114) u115 115),(R (R Z7132 u28 28) u92 92)⟩,⟨(R u7 Z1139 7),(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z5363 u106 106),(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1712,(R (R Z4561 u106 106) u112 112),(R (R Z5649 u117 117) u127 127)⟩,⟨Z456,(R u71 Z2016 71),(R (R Z4860 u76 76) u106 106),(R (R (R Z5840 u112 112) u114 114) u120 120)⟩,⟨(R u65 Z847 65),(R (R (R Z2556 u114 114) u115 115) u117 117),(R (R Z5248 u100 100) u106 106),(R (R (R Z7446 u28 28) u80 80) u92 92)⟩,⟨Z1196,Z3376,(R Z5394 u120 120),Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z3500,(R (R Z5467 u106 106) u114 114)⟩,⟨(R u71 Z318 71),Z1831,(R (R Z4750 u76 76) u127 127),(R (R (R Z5701 u100 100) u115 115) u127 127)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z4897 u76 76) u115 115) u127 127),(R (R Z6829 u28 28) u92 92)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z2836,(R Z5291 u127 127),(R (R Z7689 u28 28) u92 92)⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R u93 Z1497 93) u94 94) u125 125),Z3692,Z5600⟩,⟨(R u7 Z339 7),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R Z4807 u76 76) u114 114),(R (R Z5765 u106 106) u120 120)⟩,⟨(R (R Z703 u94 94) u110 110),Z2295,(R (R Z4998 u100 100) u117 117),(R (R Z6995 u28 28) u92 92)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R u57 Z2946 57),(R Z5347 u115 115),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u1 Z1663 1),(R Z4300 u117 117),(R Z5629 u120 120)⟩,⟨(R u1 Z398 1),(R u7 Z1986 7),(R (R (R Z4843 u76 76) u100 100) u114 114),(R (R Z5817 u112 112) u114 114)⟩,⟨Z771,(R u107 Z2438 107),(R Z5196 u100 100),(R (R Z7217 u28 28) u92 92)⟩,⟨(R u7 Z1146 7),Z3321,(R Z5370 u120 120),(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1724,(R (R Z4650 u112 112) u114 114),(R (R Z5658 u100 100) u115 115)⟩,⟨(R (R Z488 u76 76) u106 106),(R u71 Z2023 71),(R (R (R Z4864 u76 76) u106 106) u117 117),(R (R (R Z5846 u112 112) u115 115) u127 127)⟩,⟨Z864,Z2632,(R (R Z5253 u100 100) u115 115),(R Z7463 u80 80)⟩,⟨(R u84 Z1213 84),Z3385,(R (R Z5399 u112 112) u117 117),(R u84 Z1213 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),(R u57 Z1239 57),Z3422,(R (R Z5407 u114 114) u127 127)⟩,⟨Z270,(R (R Z1760 u100 100) u106 106),(R (R Z4691 u114 114) u127 127),(R (R (R Z5669 u100 100) u106 106) u120 120)⟩,⟨Z499,Z2044,(R (R Z4878 u76 76) u115 115),(R (R (R Z5857 u114 114) u117 117) u120 120)⟩,⟨(R Z885 u20 20),(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z5265 u120 120),(R (R Z7568 u28 28) u92 92)⟩⟩,⟨⟨(R u65 Z31 65),(R (R Z1363 u28 28) u155 155),Z3546,(R Z5484 u117 117)⟩,⟨(R u71 Z328 71),Z1894,(R (R Z4783 u76 76) u127 127),(R Z5726 u114 114)⟩,⟨(R u93 Z644 93),(R u121 Z2128 121),Z4944,(R (R Z6845 u28 28) u92 92)⟩,⟨Z1023,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z5309 u117 117) u127 127),(R (R Z7745 u28 28) u92 92)⟩⟩,⟨⟨(R u65 Z66 65),(R u93 Z1581 93),Z3823,(R Z5609 u106 106)⟩,⟨(R u7 Z344 7),Z1954,(R (R Z4828 u76 76) u106 106),(R (R (R Z5771 u106 106) u112 112) u120 120)⟩,⟨(R u7 Z714 7),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z5020 u106 106) u127 127),(R (R Z7058 u28 28) u92 92)⟩,⟨Z1114,(R u121 Z2963 121),(R Z5355 u100 100),Z1114⟩⟩,⟨⟨(R Z162 u20 20),(R u65 Z1692 65),(R Z4482 u100 100),(R (R Z5635 u112 112) u120 120)⟩,⟨(R u65 Z422 65),(R u7 Z1995 7),(R (R Z4849 u76 76) u106 106),(R (R Z5827 u114 114) u127 127)⟩,⟨Z782,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R Z5221 u127 127),Z7267⟩,⟨(R u71 Z1167 71),Z3352,(R (R Z5377 u106 106) u115 115),(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u1 Z14 1),(R u121 (R u93 Z1274 93) 121),Z3443,(R (R Z5414 u117 117) u127 127)⟩,⟨Z294,(R Z1787 u43 43),(R (R Z4711 u117 117) u120 120),(R (R Z5686 u100 100) u127 127)⟩,⟨(R Z519 u43 43),Z2053,(R (R (R Z4883 u76 76) u112 112) u114 114),Z6740⟩,⟨(R Z915 u114 114),(R (R u118 (R (R Z2821 u114 114) u117 117) 118) u120 120),(R (R Z5273 u106 106) u117 117),(R (R Z7590 u28 28) u92 92)⟩⟩,⟨⟨(R u1 Z36 1),(R (R Z1391 u92 92) u123 123),Z3645,(R (R Z5503 u117 117) u120 120)⟩,⟨(R u71 Z332 71),(R Z1920 u117 117),(R (R Z4794 u76 76) u115 115),(R (R Z5739 u114 114) u117 117)⟩,⟨Z654,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R Z4951 u127 127),(R (R Z6907 u28 28) u92 92)⟩,⟨(R Z1072 u117 117),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z5321 u114 114),(R (R Z7751 u28 28) u92 92)⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z3927 u100 100),(R (R Z5613 u106 106) u117 117)⟩,⟨(R u71 Z366 71),Z1963,(R (R Z4833 u76 76) u115 115),(R (R (R Z5778 u106 106) u114 114) u127 127)⟩,⟨(R u7 Z725 7),(R (R Z2346 u110 110) u125 125),(R (R Z5037 u112 112) u115 115),(R (R Z7118 u28 28) u92 92)⟩,⟨(R u7 Z1132 7),(R u57 Z3033 57),(R (R Z5359 u100 100) u117 117),(R u7 Z1132 7)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u65 Z1700 65),(R (R Z4502 u100 100) u120 120),(R (R Z5642 u114 114) u127 127)⟩,⟨Z446,(R u71 Z2010 71),(R (R Z4855 u76 76) u117 117),(R (R Z5836 u120 120) u127 127)⟩,⟨(R u1 Z817 1),(R u57 Z2512 57),(R Z5244 u120 120),(R (R Z7357 u28 28) u92 92)⟩,⟨Z1182,Z3372,(R Z5391 u114 114),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u121 (R u93 Z1280 93) 121),Z3471,(R (R Z5450 u100 100) u117 117)⟩,⟨(R u7 Z312 7),Z1819,(R (R Z4745 u76 76) u114 114),(R (R (R Z5694 u100 100) u114 114) u117 117)⟩,⟨Z548,(R (R Z2078 u100 100) u112 112),(R (R (R Z4890 u76 76) u114 114) u117 117),(R (R (R Z6783 u28 28) u80 80) u92 92)⟩,⟨(R Z938 u20 20),Z2830,(R Z5286 u114 114),(R (R Z7596 u28 28) u92 92)⟩⟩,⟨⟨(R u1 Z40 1),(R u93 Z1490 93),Z3689,(R Z5590 u100 100)⟩,⟨(R u7 Z336 7),Z1928,(R (R Z4801 u76 76) u100 100),(R (R Z5751 u120 120) u127 127)⟩,⟨(R (R Z699 u80 80) u94 94),(R u108 (R u107 Z2222 107) 108),(R Z4986 u115 115),Z6965⟩,⟨Z1082,(R u57 Z2939 57),(R Z5342 u106 106),Z1082⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z4239 u117 117),(R Z5626 u114 114)⟩,⟨(R u1 Z389 1),Z1977,(R (R (R Z4839 u76 76) u100 100) u106 106),(R (R (R Z5783 u106 106) u117 117) u120 120)⟩,⟨(R u71 Z751 71),(R Z2423 u43 43),(R (R Z5044 u114 114) u120 120),(R (R Z7136 u28 28) u92 92)⟩,⟨(R u7 Z1141 7),(R (R (R Z3234 u61 61) u64 64) u191 191),Z5365,(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1718,(R (R Z4562 u106 106) u112 112),(R (R Z5651 u120 120) u127 127)⟩,⟨Z459,(R u71 Z2018 71),(R (R (R Z4861 u76 76) u106 106) u112 112),(R (R (R Z5842 u112 112) u114 114) u127 127)⟩,⟨(R u65 Z849 65),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z5250 u100 100),(R (R (R Z7448 u28 28) u80 80) u92 92)⟩,⟨Z1197,Z3380,(R Z5396 u127 127),Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1322,Z3505,(R (R Z5469 u106 106) u117 117)⟩,⟨(R u71 Z319 71),(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z4771 u76 76),(R (R (R Z5704 u100 100) u117 117) u127 127)⟩,⟨Z599,(R u57 Z2089 57),(R (R (R Z4898 u76 76) u117 117) u120 120),(R (R Z6840 u28 28) u92 92)⟩,⟨(R u84 Z1008 84),Z2838,(R (R Z5292 u112 112) u114 114),(R (R Z7692 u28 28) u92 92)⟩⟩,⟨⟨(R u65 Z62 65),(R (R (R u93 Z1498 93) u94 94) u125 125),Z3696,(R Z5602 u114 114)⟩,⟨(R u7 Z340 7),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R Z4809 u76 76) u117 117),(R (R Z5767 u106 106) u127 127)⟩,⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z2310,(R Z5013 u106 106),(R (R Z6996 u28 28) u92 92)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R u57 Z2947 57),(R Z5348 u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u1 Z1666 1),(R Z4303 u120 120),(R Z5631 u127 127)⟩,⟨(R u1 Z402 1),(R u7 Z1987 7),(R (R (R Z4844 u76 76) u100 100) u115 115),(R (R Z5820 u112 112) u120 120)⟩,⟨Z774,(R u107 Z2440 107),(R Z5201 u112 112),(R (R Z7249 u28 28) u92 92)⟩,⟨(R u7 Z1148 7),Z3322,(R Z5372 u127 127),(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1726,(R (R Z4659 u112 112) u117 117),(R (R Z5659 u100 100) u117 117)⟩,⟨(R (R Z489 u76 76) u106 106),Z2030,(R (R (R Z4865 u76 76) u106 106) u120 120),(R (R (R Z5847 u112 112) u117 117) u120 120)⟩,⟨Z869,(R (R Z2634 u52 52) u179 179),(R (R Z5254 u100 100) u117 117),(R (R Z7491 u28 28) u92 92)⟩,⟨(R u84 Z1219 84),Z3386,(R (R Z5400 u112 112) u120 120),(R u84 Z1219 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z1245 57),Z3424,(R (R Z5409 u115 115) u120 120)⟩,⟨Z271,(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R Z4695 u115 115) u117 117),(R (R (R Z5671 u100 100) u106 106) u127 127)⟩,⟨(R Z515 u43 43),Z2047,(R (R Z4879 u76 76) u117 117),(R (R (R Z5861 u114 114) u120 120) u127 127)⟩,⟨(R Z887 u20 20),(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z5267 u127 127),(R (R Z7578 u28 28) u92 92)⟩⟩,⟨⟨(R u65 Z32 65),(R (R Z1364 u28 28) u155 155),Z3613,(R (R Z5488 u112 112) u114 114)⟩,⟨(R u71 Z329 71),Z1899,(R (R Z4787 u76 76) u100 100),(R Z5728 u117 117)⟩,⟨Z647,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R Z4946 u114 114),(R (R Z6847 u28 28) u92 92)⟩,⟨Z1024,(R (R (R Z2876 u115 115) u120 120) u127 127),(R (R Z5311 u120 120) u127 127),(R (R Z7747 u28 28) u92 92)⟩⟩,⟨⟨(R u65 Z67 65),Z1606,Z3854,(R (R Z5610 u106 106) u112 112)⟩,⟨(R u71 Z361 71),Z1957,(R Z4830 u76 76),(R (R (R Z5773 u106 106) u112 112) u127 127)⟩,⟨(R u7 Z716 7),Z2336,(R Z5029 u112 112),(R (R (R Z7072 u28 28) u80 80) u92 92)⟩,⟨(R u118 Z1118 118),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R Z5356 u100 100) u112 112),(R u118 Z1118 118)⟩⟩,⟨⟨Z163,(R u65 Z1694 65),(R (R Z4486 u100 100) u112 112),(R (R Z5638 u114 114) u115 115)⟩,⟨(R u65 Z424 65),(R u7 Z1996 7),(R Z4851 u76 76),(R (R Z5829 u115 115) u120 120)⟩,⟨Z783,(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z5235 u100 100),(R (R (R Z7297 u28 28) u80 80) u92 92)⟩,⟨(R u71 Z1169 71),Z3353,(R (R Z5378 u106 106) u117 117),(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u121 Z1276 121),Z3445,(R (R Z5416 u120 120) u127 127)⟩,⟨Z295,Z1788,(R (R Z4739 u76 76) u100 100),(R (R (R Z5687 u100 100) u112 112) u114 114)⟩,⟨(R u107 Z535 107),Z2054,(R (R (R Z4884 u76 76) u112 112) u115 115),Z6741⟩,⟨Z917,Z2825,(R (R Z5274 u106 106) u120 120),(R (R Z7591 u28 28) u92 92)⟩⟩,⟨⟨(R u1 Z37 1),(R u93 Z1484 93),Z3647,(R (R Z5505 u117 117) u127 127)⟩,⟨(R u71 Z333 71),(R Z1923 u117 117),(R (R Z4795 u76 76) u117 117),(R (R Z5742 u114 114) u127 127)⟩,⟨Z657,(R u108 (R u107 Z2217 107) 108),(R Z4959 u112 112),(R (R Z6922 u28 28) u92 92)⟩,⟨Z1076,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z5323 u117 117),(R (R Z7753 u28 28) u92 92)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z4002 u76 76) u100 100),(R (R Z5614 u106 106) u120 120)⟩,⟨(R u71 Z367 71),(R u118 Z1966 118),(R (R Z4834 u76 76) u117 117),(R (R (R Z5779 u106 106) u115 115) u117 117)⟩,⟨(R u71 Z742 71),Z2401,(R (R Z5039 u112 112) u120 120),(R (R Z7129 u28 28) u92 92)⟩,⟨(R u7 Z1135 7),Z3231,(R (R Z5360 u100 100) u120 120),(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u65 Z1701 65),(R (R Z4510 u100 100) u127 127),(R (R Z5644 u115 115) u120 120)⟩,⟨Z452,(R u71 Z2012 71),(R (R Z4856 u76 76) u120 120),(R (R (R Z5838 u112 112) u114 114) u115 115)⟩,⟨(R u65 Z843 65),(R u57 Z2515 57),(R Z5246 u127 127),(R (R (R Z7413 u28 28) u80 80) u92 92)⟩,⟨Z1184,Z3373,(R Z5392 u115 115),Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z3472,(R Z5465 u106 106)⟩,⟨(R u7 Z314 7),Z1822,(R (R Z4746 u76 76) u115 115),(R (R (R Z5697 u100 100) u114 114) u127 127)⟩,⟨Z551,(R (R Z2079 u100 100) u120 120),(R (R (R Z4891 u76 76) u114 114) u120 120),(R (R Z6796 u28 28) u92 92)⟩,⟨(R Z940 u20 20),Z2832,(R Z5288 u117 117),(R (R Z7645 u28 28) u92 92)⟩⟩,⟨⟨(R u1 Z41 1),(R (R (R u93 Z1495 93) u94 94) u125 125),Z3690,(R (R Z5592 u100 100) u114 114)⟩,⟨(R u7 Z337 7),Z1931,(R (R Z4803 u76 76) u106 106),(R (R Z5762 u106 106) u114 114)⟩,⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R u108 (R u107 Z2224 107) 108),(R Z4988 u120 120),(R (R Z6993 u28 28) u92 92)⟩,⟨Z1088,(R u57 Z2940 57),Z5344,Z1088⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z4266 u100 100),(R Z5627 u115 115)⟩,⟨(R u1 Z392 1),(R u7 Z1981 7),(R (R Z4841 u76 76) u100 100),(R (R (R Z5785 u106 106) u117 117) u127 127)⟩,⟨Z765,Z2425,(R (R Z5046 u114 114) u127 127),Z7145⟩,⟨(R u7 Z1143 7),(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z5366 u112 112),(R u7 Z1143 7)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1720,(R (R Z4563 u106 106) u112 112),(R Z5655 u100 100)⟩,⟨Z461,(R u71 Z2019 71),(R (R (R Z4862 u76 76) u106 106) u114 114),(R (R (R Z5843 u112 112) u115 115) u117 117)⟩,⟨(R u65 Z856 65),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R Z5251 u100 100) u112 112),(R (R (R Z7450 u28 28) u80 80) u92 92)⟩,⟨Z1202,Z3382,(R (R Z5397 u112 112) u114 114),Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1336 u92 92) u94 94) u122 122),Z3519,(R (R Z5470 u106 106) u120 120)⟩,⟨(R u71 Z320 71),Z1871,(R Z4776 u76 76),(R (R (R Z5706 u100 100) u120 120) u127 127)⟩,⟨(R Z620 u29 29),(R u121 (R u107 Z2121 107) 121),(R (R (R Z4900 u76 76) u117 117) u127 127),(R (R Z6841 u28 28) u92 92)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z2843,(R (R Z5294 u112 112) u117 117),(R (R Z7741 u28 28) u92 92)⟩⟩,⟨⟨(R u65 Z63 65),Z1553,Z3750,(R Z5604 u117 117)⟩,⟨(R u7 Z341 7),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z4810 u76 76) u120 120),(R (R (R Z5768 u106 106) u112 112) u114 114)⟩,⟨(R u7 Z707 7),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z5015 u106 106) u114 114),(R (R Z6998 u28 28) u92 92)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z5349 u120 120),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u1 Z1668 1),(R Z4304 u120 120),(R (R Z5632 u112 112) u114 114)⟩,⟨(R u65 Z415 65),(R u7 Z1990 7),(R (R (R Z4845 u76 76) u100 100) u117 117),(R (R Z5823 u114 114) u115 115)⟩,⟨Z777,(R (R Z2451 u112 112) u127 127),(R Z5210 u100 100),(R (R Z7250 u28 28) u92 92)⟩,⟨(R u7 Z1149 7),Z3323,(R Z5374 u106 106),(R u7 Z1149 7)⟩⟩,⟨⟨Z247,Z1729,(R (R Z4679 u114 114) u117 117),(R (R Z5662 u100 100) u127 127)⟩,⟨(R (R Z490 u76 76) u106 106),Z2038,(R (R (R Z4867 u76 76) u106 106) u127 127),(R (R (R Z5849 u112 112) u117 117) u127 127)⟩,⟨Z873,(R (R Z2635 u52 52) u179 179),(R (R Z5257 u100 100) u127 127),(R (R Z7523 u28 28) u92 92)⟩,⟨(R u84 Z1225 84),Z3388,(R (R Z5402 u112 112) u127 127),(R u84 Z1225 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z1265 121),Z3425,(R (R Z5411 u115 115) u127 127)⟩,⟨Z288,(R (R (R Z1764 u100 100) u106 106) u114 114),(R (R Z4699 u115 115) u120 120),(R (R Z5681 u100 100) u114 114)⟩,⟨(R Z517 u43 43),Z2050,(R (R Z4880 u76 76) u120 120),(R (R (R Z5870 u117 117) u120 120) u127 127)⟩,⟨(R u84 Z901 84),(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z5269 u106 106),(R (R Z7588 u28 28) u92 92)⟩⟩,⟨⟨(R u65 Z34 65),Z1379,Z3642,(R (R Z5490 u112 112) u117 117)⟩,⟨(R u71 Z330 71),Z1902,(R (R Z4789 u76 76) u106 106),(R Z5729 u120 120)⟩,⟨Z652,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R Z4947 u115 115),Z6858⟩,⟨(R Z1044 u29 29),(R (R (R Z2877 u115 115) u117 117) u127 127),Z5319,(R (R Z7748 u28 28) u92 92)⟩⟩,⟨⟨(R u65 Z68 65),Z1614,Z3866,(R (R Z5611 u106 106) u114 114)⟩,⟨(R u71 Z363 71),(R u118 Z1960 118),(R (R Z4831 u76 76) u112 112),(R (R (R Z5775 u106 106) u114 114) u117 117)⟩,⟨(R u7 Z720 7),(R (R Z2342 u110 110) u125 125),(R Z5030 u114 114),(R (R Z7085 u28 28) u92 92)⟩,⟨(R u118 Z1121 118),(R u57 Z3029 57),(R (R Z5357 u100 100) u114 114),(R u118 Z1121 118)⟩⟩,⟨⟨(R Z164 u20 20),(R u65 Z1695 65),(R (R Z4490 u100 100) u114 114),(R (R Z5639 u114 114) u117 117)⟩,⟨(R u65 Z427 65),(R u7 Z1997 7),(R (R Z4852 u76 76) u112 112),(R (R Z5832 u117 117) u120 120)⟩,⟨Z811,(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R Z5237 u106 106),(R (R Z7322 u28 28) u92 92)⟩,⟨(R u71 Z1171 71),Z3355,(R (R Z5379 u106 106) u120 120),(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u121 Z1277 121),Z3446,(R (R Z5448 u100 100) u114 114)⟩,⟨Z296,(R Z1790 u43 43),(R (R Z4741 u76 76) u106 106),(R (R (R Z5689 u100 100) u112 112) u117 117)⟩,⟨(R Z540 u76 76),Z2055,(R (R (R Z4886 u76 76) u112 112) u120 120),(R (R Z6754 u28 28) u92 92)⟩,⟨Z932,Z2826,(R (R Z5276 u106 106) u127 127),(R (R Z7592 u28 28) u92 92)⟩⟩,⟨⟨(R u1 Z38 1),(R u93 Z1485 93),Z3661,(R Z5587 u100 100)⟩,⟨Z334,Z1924,(R (R Z4796 u76 76) u120 120),(R (R Z5747 u117 117) u120 120)⟩,⟨Z663,(R u108 (R u107 Z2219 107) 108),(R Z4984 u112 112),(R (R (R Z6936 u28 28) u80 80) u92 92)⟩,⟨Z1077,(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z5324 u120 120),(R (R Z7754 u28 28) u92 92)⟩⟩,⟨⟨Z88,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z4022 u76 76) u112 112),(R (R Z5616 u106 106) u127 127)⟩,⟨(R u71 Z370 71),(R u118 Z1969 118),(R (R Z4835 u76 76) u120 120),(R (R (R Z5780 u106 106) u115 115) u120 120)⟩,⟨(R u71 Z746 71),Z2404,(R (R Z5041 u112 112) u127 127),(R (R Z7130 u28 28) u92 92)⟩,⟨(R u7 Z1137 7),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R Z5362 u100 100) u127 127),(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u65 Z1704 65),(R Z4539 u117 117),(R (R Z5647 u117 117) u120 120)⟩,⟨Z453,(R u71 Z2013 71),(R (R Z4858 u76 76) u127 127),(R (R (R Z5839 u112 112) u114 114) u117 117)⟩,⟨(R u65 Z845 65),(R u57 Z2518 57),(R Z5247 u100 100),(R (R (R Z7445 u28 28) u80 80) u92 92)⟩,⟨Z1191,Z3375,(R Z5393 u117 117),Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z3489,(R (R Z5466 u106 106) u112 112)⟩,⟨(R u7 Z317 7),Z1825,(R (R Z4748 u76 76) u120 120),(R (R (R Z5698 u100 100) u115 115) u117 117)⟩,⟨Z557,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z4893 u76 76) u114 114) u127 127),(R (R Z6808 u28 28) u92 92)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z2834,(R Z5289 u120 120),(R (R Z7647 u28 28) u92 92)⟩⟩,⟨⟨(R u1 Z42 1),(R (R (R u93 Z1496 93) u94 94) u125 125),Z3691,(R (R Z5594 u100 100) u117 117)⟩,⟨(R u7 Z338 7),Z1937,(R Z4805 u76 76),(R (R Z5764 u106 106) u117 117)⟩,⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R u107 Z2241 107) u123 123),(R (R Z4996 u100 100) u114 114),(R (R Z6994 u28 28) u92 92)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R u57 Z2945 57),(R Z5345 u112 112),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1659,(R Z4299 u117 117),(R Z5628 u117 117)⟩,⟨(R u1 Z396 1),(R u7 Z1984 7),(R (R (R Z4842 u76 76) u100 100) u112 112),(R (R (R Z5787 u106 106) u120 120) u127 127)⟩,⟨Z770,(R Z2426 u43 43),Z5195,(R (R (R Z7192 u28 28) u80 80) u92 92)⟩,⟨(R u7 Z1145 7),Z3319,(R Z5369 u117 117),(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1723,(R (R Z4578 u106 106) u120 120),(R (R Z5656 u100 100) u112 112)⟩,⟨(R Z487 u76 76),(R u71 Z2022 71),(R (R (R Z4863 u76 76) u106 106) u115 115),(R (R (R Z5844 u112 112) u115 115) u120 120)⟩,⟨Z859,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z5252 u100 100) u114 114),(R (R (R Z7452 u28 28) u80 80) u92 92)⟩,⟨(R Z1203 u20 20),Z3384,(R (R Z5398 u112 112) u115 115),(R Z1203 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z1337 u92 92) u94 94) u122 122),Z3521,(R (R Z5472 u106 106) u127 127)⟩,⟨(R u71 Z321 71),Z1879,(R (R Z4778 u76 76) u114 114),(R Z5709 u106 106)⟩,⟨Z621,(R u121 (R u107 Z2125 107) 121),(R Z4934 u120 120),(R (R Z6842 u28 28) u92 92)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R (R (R Z2872 u115 115) u117 117) u120 120) u127 127),(R (R Z5299 u114 114) u117 117),(R (R Z7742 u28 28) u92 92)⟩⟩,⟨⟨(R u65 Z64 65),Z1560,Z3753,(R Z5605 u120 120)⟩,⟨(R u7 Z342 7),Z1951,(R (R Z4812 u76 76) u127 127),(R (R (R Z5769 u106 106) u112 112) u115 115)⟩,⟨(R u7 Z710 7),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z5016 u106 106) u115 115),(R (R Z7000 u28 28) u92 92)⟩,⟨Z1105,(R u121 Z2961 121),(R Z5351 u127 127),Z1105⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u1 Z1672 1),(R Z4322 u100 100),(R (R Z5633 u112 112) u115 115)⟩,⟨(R u65 Z418 65),(R u7 Z1992 7),(R (R (R Z4846 u76 76) u100 100) u120 120),(R (R Z5824 u114 114) u117 117)⟩,⟨Z779,Z2463,Z5214,(R (R Z7252 u28 28) u92 92)⟩,⟨(R u71 Z1158 71),Z3326,(R (R Z5375 u106 106) u112 112),(R u71 Z1158 71)⟩⟩,⟨⟨Z268,Z1732,(R (R Z4682 u114 114) u120 120),(R (R Z5664 u100 100) u106 106)⟩,⟨(R (R Z492 u76 76) u106 106),Z2041,(R (R Z4876 u76 76) u112 112),(R (R (R Z5851 u112 112) u120 120) u127 127)⟩,⟨Z882,Z2735,Z5260,(R (R Z7524 u28 28) u92 92)⟩,⟨(R Z1232 u120 120),Z3390,(R (R Z5404 u114 114) u117 117),(R Z1232 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13298 ok13298)
