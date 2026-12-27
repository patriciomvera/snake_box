import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s22972 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 126452293746699) (lf 548869) (lf 548869)) (node (lf 837764100167843978) (lf 1117002666804641864) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5302214727) (lf 792716001547780118) (lf 5302214727) (lf 5302214727)) (lf 2007269)) (node (node (lf 112711552868493) (lf 8486529189186280128556) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388627) (lf 9150612004428334268512) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 765703199876530214) (lf 52232641372183) (lf 52232641372183)) (lf 3309867)) (node (node (lf 3691175955) (lf 8486367065097252634678) (lf 3691175955) (lf 3691175955)) (node (lf 106115691405495) (lf 6272523563778688778248) (lf 106115691405495) (lf 106115691405495)) (node (lf 120960373571738) (lf 936859778536783928) (lf 120960373571738) (lf 120960373571738)) (lf 3359083)) (node (node (lf 123158188507280) (lf 8412724206189379584058) (lf 123158188507280) (lf 123158188507280)) (node (lf 8486466154191170060422) (lf 7674728314962298044424) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040911075) (lf 1008908580441292858))) (node (node (node (lf 1597603) (lf 136347898544139) (lf 1597603) (lf 1597603)) (node (lf 130304007577741) (lf 1026932872340865100) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 7969876227838769135638) (lf 1712209) (lf 1712209)) (lf 16577781975)) (node (node (lf 1433739) (lf 7084387492795500675124) (lf 1433739) (lf 1433739)) (node (lf 34638307581975) (lf 1117018059967430756) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571222) (lf 7453340380972290916390) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3522871)) (node (node (lf 153937533927432) (lf 9150503894947532996662) (lf 153937533927432) (lf 153937533927432)) (node (lf 4765294659) (lf 8191029983444245594120) (lf 4765294659) (lf 4765294659)) (node (lf 105785658228184424395685918) (lf 7969930297422576746566) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3219847)) (node (node (lf 6778429477) (lf 954868681635692608) (lf 6778429477) (lf 6778429477)) (node (lf 114912455614661) (lf 7231799293808627335180) (lf 114912455614661) (lf 114912455614661)) (lf 16644882660) (lf 963880280480464968))) (node (node (node (lf 1613957) (lf 6715425585324827770924) (lf 1613957) (lf 1613957)) (node (lf 11879702695) (lf 1008922872280514644) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322190992) (lf 747687701855387684) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1040449)) (node (node (lf 9731940489) (lf 9150539922645040398388) (lf 9731940489) (lf 9731940489)) (node (lf 3825655861) (lf 1103473177297993736) (lf 3825655861) (lf 3825655861)) (node (lf 66526963769429) (lf 999892582073303082) (lf 66526963769429) (lf 66526963769429)) (lf 3162443)) (node (node (lf 10537361549) (lf 1008906380545622070) (lf 10537361549) (lf 10537361549)) (node (lf 55531042054213) (lf 7010510420318724866056) (lf 55531042054213) (lf 55531042054213)) (lf 1013431976714764496) (lf 1116987274916986924)) (node (node (lf 3691307043) (lf 1116998268758130752) (lf 3691307043) (lf 3691307043)) (node (lf 1663051) (lf 936825693676175372) (lf 1663051) (lf 1663051)) (lf 69826438324327) (lf 112159515033676))) (node (node (node (lf 900799099506311300) (lf 7896071249239915102252) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 106114751766673) (lf 9150593984532266614870) (lf 106114751766673) (lf 106114751766673)) (node (lf 186922882998354) (lf 891802890870915108) (lf 186922882998354) (lf 186922882998354)) (lf 3162383)) (node (node (lf 10403111059) (lf 1116991671688364084) (lf 10403111059) (lf 10403111059)) (node (lf 1414162721943142426) (lf 134701314932774) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136903762026697) (lf 909831583300042808) (lf 136903762026697) (lf 136903762026697)) (lf 3359063)) (node (node (lf 10671579287) (lf 7896071256936496496698) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182341) (lf 7674638242969750470664) (lf 125908377182341) (lf 125908377182341)) (lf 1603336999258325028) (lf 954863185621057590)) (node (node (lf 3825606693) (lf 9150548940839411433544) (lf 3825606693) (lf 3825606693)) (node (lf 121510062301381) (lf 7969732112650693017622) (lf 121510062301381) (lf 121510062301381)) (lf 811091) (lf 123152819290123)))) (node (node (node (node (lf 1204357) (lf 9329049706) (lf 1204357) (lf 1204357)) (node (lf 26941055131661) (lf 954875278302806092) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 909809593067438102) (lf 7449731143) (lf 7449731143)) (lf 8121147495)) (node (node (lf 6346382602072256233604) (lf 1035922479812231212) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1482805) (lf 1035951068054077536) (lf 1482805) (lf 1482805)) (node (lf 122610110881991) (lf 7453277330577507614758) (lf 122610110881991) (lf 122610110881991)) (lf 3457325)) (node (node (lf 118209782210711) (lf 7527172402059630149686) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115691372703) (lf 7453115184498247565320) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810637) (lf 999913472794427448) (lf 1810637) (lf 1810637)) (lf 3506539)) (node (node (lf 11476967587) (lf 9150611983537613340730) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453701) (lf 7969885227341442498568) (lf 44535120453701) (lf 44535120453701)) (lf 16040911015) (lf 1116994971498381370))) (node (node (node (lf 4630585349) (lf 9150404801462079504412) (lf 4630585349) (lf 4630585349)) (node (lf 1062946280693907596) (lf 1117004865827848268) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192777) (lf 7674755344256643710998) (lf 62128917192777) (lf 62128917192777)) (lf 1693419988264353848)) (node (node (lf 1695879) (lf 864790092018352180) (lf 1695879) (lf 1695879)) (node (lf 105015642841255) (lf 1117019159479009382) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 7305793449980110340134) (lf 1777753) (lf 1777753)) (lf 3277119)) (node (node (lf 102815008792731) (lf 954863183674900534) (lf 102815008792731) (lf 102815008792731)) (node (lf 13624713411) (lf 6272631650169745866760) (lf 13624713411) (lf 13624713411)) (lf 123710025162911) (lf 819740897712504843)) (node (node (lf 125906229436579) (lf 8412724209487914467392) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564270279) (lf 738667308461096972) (lf 14564270279) (lf 14564270279)) (lf 61030076604459) (lf 1026930675532202056))) (node (node (node (lf 188423) (lf 9150395803058917769260) (lf 188423) (lf 188423)) (node (lf 12819226795) (lf 1026937271729553492) (lf 12819226795) (lf 12819226795)) (node (lf 5839167571) (lf 7674593222366639472676) (lf 5839167571) (lf 5839167571)) (lf 925793)) (node (node (lf 1187977) (lf 963869283820683316) (lf 1187977) (lf 1187977)) (node (lf 8120639543) (lf 1103489669972656136) (lf 8120639543) (lf 8120639543)) (node (lf 8120901717) (lf 891809487940681776) (lf 8120901717) (lf 8120901717)) (lf 3440973)) (node (node (lf 14832345229) (lf 1026920779055136822) (lf 14832345229) (lf 14832345229)) (node (lf 97926681079912863791333380) (lf 7674593206973476683784) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 6913024067) (lf 900818890580885556)) (node (node (lf 127005875364007) (lf 918844282663174216) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893214411) (lf 8781650055176219508748) (lf 13893214411) (lf 13893214411)) (lf 16040902830) (lf 1008922873824018516))) (node (node (node (lf 221195) (lf 864785694911365164) (lf 221195) (lf 221195)) (node (lf 105564995960976) (lf 9150611998930776129622) (lf 105564995960976) (lf 105564995960976)) (node (lf 14295916741) (lf 999889283538419748) (lf 14295916741) (lf 14295916741)) (lf 3326223)) (node (node (lf 14295474323) (lf 7822257256844736544822) (lf 14295474323) (lf 14295474323)) (node (lf 104466155454634) (lf 1103496269726875696) (lf 104466155454634) (lf 104466155454634)) (node (lf 1117012018962530504) (lf 1071961172301299768) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3514795)) (node (node (lf 14966579351) (lf 7527172404258653405242) (lf 14966579351) (lf 14966579351)) (node (lf 8412670170696942895236) (lf 882780298319167496) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15369789605) (lf 1008906378532012043)) (node (node (lf 1333096279248781348) (lf 1008916275210747976) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 130305886822541) (lf 7010510428015306260502) (lf 130305886822541) (lf 130305886822541)) (lf 2023669) (lf 125351439925259)))) (node (node (node (node (lf 1204359) (lf 9329164394) (lf 1204359) (lf 1204359)) (node (lf 1351106279510458380) (lf 963882477557563468) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966989007) (lf 1071939182068695062) (lf 14966989007) (lf 14966989007)) (lf 8523800663)) (node (node (lf 7527046286980775231620) (lf 1116987273641852972) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 169328347856932) (lf 1117015860944175200) (lf 169328347856932) (lf 169328347856932)) (node (lf 119311441649815) (lf 882796790993584166) (lf 119311441649815) (lf 119311441649815)) (lf 3391797)) (node (node (lf 963870386419851398) (lf 900819989488533558) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 864796144299327646) (lf 6124994647185017716744) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15101304989) (lf 1071978764487606328) (lf 15101304989) (lf 15101304989)) (lf 3482023)) (node (node (lf 12013854883) (lf 1035930177333149754) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453641) (lf 8191291192222633558024) (lf 44535120453641) (lf 44535120453641)) (lf 127008828350631) (lf 105560632983563))) (node (node (node (lf 9463472261) (lf 9150548916650155622428) (lf 9463472261) (lf 9463472261)) (node (lf 3288719403) (lf 1117004866230616140) (lf 3288719403) (lf 3288719403)) (node (lf 114912858317001) (lf 8781623039076013375510) (lf 114912858317001) (lf 114912858317001)) (lf 2007261)) (node (node (lf 7600842271574581133446) (lf 8486403092794760036404) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135801968320663) (lf 1117019159881777254) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401685) (lf 8191246172719034187814) (lf 5973401685) (lf 5973401685)) (lf 3195205)) (node (node (lf 6862900449933387776138) (lf 963870383332311094) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161600707) (lf 7305649318299359805448) (lf 14161600707) (lf 14161600707)) (lf 1843297) (lf 1008892084880637963)) (node (node (lf 125906229436549) (lf 1008911878103760960) (lf 125906229436549) (lf 125906229436549)) (node (lf 14564270277) (lf 7969741114352389636108) (lf 14564270277) (lf 14564270277)) (lf 1630361895557480490) (lf 109958679560203))) (node (node (node (lf 1237127) (lf 7822239236948668891180) (lf 1237127) (lf 1237127)) (node (lf 16040583343) (lf 116555749605460) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 7969759141945038684196) (lf 14295916691) (lf 14295916691)) (lf 3195139)) (node (node (lf 1712273) (lf 1008905281033994292) (lf 1712273) (lf 1712273)) (node (lf 8120639541) (lf 1103512759717183496) (lf 8120639541) (lf 8120639541)) (node (lf 123709622509781) (lf 999895880608186416) (lf 123709622509781) (lf 123709622509781)) (lf 3244369)) (node (node (lf 6375596059) (lf 100063075188790) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289283) (lf 6494019600652427411464) (lf 117111747289283) (lf 117111747289283)) (lf 15369789603) (lf 1026919680415924276)) (node (node (lf 1035927981531652230) (lf 8265096218100487585864) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388921869) (lf 8191048005539336503318) (lf 44535388921869) (lf 44535388921869)) (lf 131407076245678) (lf 1035945571099918422))) (node (node (node (lf 1269899) (lf 9150503889449974857772) (lf 1269899) (lf 1269899)) (node (lf 3959857203) (lf 1035945570495938646) (lf 3959857203) (lf 3959857203)) (node (lf 14832804037) (lf 7674737337554715590692) (lf 14832804037) (lf 14832804037)) (lf 3195163)) (node (node (lf 14295670941) (lf 837769593765707830) (lf 14295670941) (lf 14295670941)) (node (lf 1564735) (lf 134703462531128) (lf 1564735) (lf 1564735)) (node (lf 14967087259) (lf 972885277557686328) (lf 14967087259) (lf 14967087259)) (lf 3457381)) (node (node (lf 12953297041) (lf 918836586081779770) (lf 12953297041) (lf 12953297041)) (node (lf 98530627489893313900199942) (lf 972852292208754696) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15906676901) (lf 100063074762763)) (node (node (lf 58827831877675) (lf 1026930673720262728) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854109071898132620) (lf 7674593214670058078230) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2023651) (lf 125353386295396)))) (node (node (node (node (lf 1335435) (lf 9060728944) (lf 1335435) (lf 1335435)) (node (lf 130304007577771) (lf 1008918474234003532) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714443) (lf 8781505945485701529622) (lf 16040714443) (lf 16040714443)) (lf 7986667575)) (node (node (lf 1302673) (lf 7379517383576880857140) (lf 1302673) (lf 1302673)) (node (lf 1499191) (lf 1035953266137808996) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 972868784883171366) (lf 122609976533143) (lf 122609976533143)) (lf 3522869)) (node (node (lf 5973155863) (lf 8412634131997808754742) (lf 5973155863) (lf 5973155863)) (node (lf 1581121) (lf 7231799291609604079624) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 7674737355146901635140) (lf 1826911) (lf 1826911)) (lf 3408249)) (node (node (lf 8338730055520019054755) (lf 8412616123096857378880) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166948361) (lf 6124994649384040972300) (lf 48933166948361) (lf 48933166948361)) (lf 15504023753) (lf 918844284206678088))) (node (node (node (lf 1155205) (lf 1035913684658733084) (lf 1155205) (lf 1155205)) (node (lf 4228243495) (lf 963886876006727764) (lf 4228243495) (lf 4228243495)) (node (lf 123709085524113) (lf 936833390257569818) (lf 123709085524113) (lf 123709085524113)) (lf 69826438225983)) (node (node (lf 5435957261) (lf 9150503893848021368884) (lf 5435957261) (lf 5435957261)) (node (lf 1107986125593821334) (lf 136347898544240) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526426882121) (lf 792726996664057898) (lf 66526426882121) (lf 66526426882121)) (lf 3211591)) (node (node (lf 156132597514252) (lf 8486511180285328752694) (lf 156132597514252) (lf 156132597514252)) (node (lf 8338874188302428700867) (lf 8781388844198808289288) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15101321425) (lf 900814492534374444)) (node (node (lf 1026919682161262724) (lf 1035933474928508992) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 119311039013001) (lf 8781442889593360089100) (lf 119311039013001) (lf 119311039013001)) (lf 130307430383788) (lf 954875280517398604))) (node (node (node (lf 73733) (lf 819749698637578284) (lf 73733) (lf 73733)) (node (lf 4362477613) (lf 1117009264277127252) (lf 4362477613) (lf 4362477613)) (node (lf 1728707) (lf 7969786163542802956324) (lf 1728707) (lf 1728707)) (lf 3244301)) (node (node (lf 1237139) (lf 1035926877858742324) (lf 1237139) (lf 1237139)) (node (lf 8120705081) (lf 1103473179177041956) (lf 8120705081) (lf 8120705081)) (node (lf 136904298930391) (lf 7969885249331675054128) (lf 136904298930391) (lf 136904298930391)) (lf 3424597)) (node (node (lf 1302683) (lf 100064014762038) (lf 1302683) (lf 1302683)) (node (lf 125908377215173) (lf 792708304966385672) (lf 125908377215173) (lf 125908377215173)) (lf 1876069) (lf 1116991672963498036)) (node (node (lf 2617548809) (lf 954873080621727816) (lf 2617548809) (lf 2617548809)) (node (lf 1495237412451287052) (lf 738672806019235862) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 7583965233) (lf 117657073336406))) (node (node (node (lf 42334217805837) (lf 963864885774172204) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170915) (lf 1117010363386036310) (lf 12148170915) (lf 12148170915)) (node (lf 48934106587159) (lf 8781587017975575740452) (lf 48934106587159) (lf 48934106587159)) (lf 3440925)) (node (node (lf 116560313417874) (lf 7527136373262611120182) (lf 116560313417874) (lf 116560313417874)) (node (lf 69823350956063) (lf 134706147213368) (lf 69823350956063) (lf 69823350956063)) (node (lf 14966939803) (lf 936857579513495608) (lf 14966939803) (lf 14966939803)) (lf 3408231)) (node (node (lf 105563720745104) (lf 954865384040333370) (lf 105563720745104) (lf 105563720745104)) (node (lf 127008023044291) (lf 7674701293364533772296) (lf 127008023044291) (lf 127008023044291)) (lf 1892455) (lf 100064014286859)) (node (node (lf 102816082649251) (lf 1035937873914544200) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436465227) (lf 6494019608349008805910) (lf 5436465227) (lf 5436465227)) (lf 1859763) (lf 126451354222603))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 126453166358630) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 837765199679471754) (lf 109959619412040) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6375989323) (lf 855766396733685782) (lf 6375989323) (lf 6375989323)) (lf 2007253)) (node (node (lf 112710479093893) (lf 1026915280557473836) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550824099) (lf 1026943868799320160) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151126) (lf 8781415882289246978086) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3375405)) (node (node (lf 5838725143) (lf 864791191529979958) (lf 5838725143) (lf 5838725143)) (node (lf 106115691405487) (lf 6493884492663606050824) (lf 106115691405487) (lf 106115691405487)) (node (lf 122059885199514) (lf 999910174259494968) (lf 122059885199514) (lf 122059885199514)) (lf 3391851)) (node (node (lf 123158188490896) (lf 1008908578629353530) (lf 123158188490896) (lf 123158188490896)) (node (lf 8486466157489772093574) (lf 7969876220142187741192) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 15504007367) (lf 1035930178205564986))) (node (node (node (lf 7158066364012550996100) (lf 136348771008632) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 1026932873683042380) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 7674737329858134196246) (lf 53331750395977) (lf 53331750395977)) (lf 16577781943)) (node (node (lf 1695883) (lf 7379535397975390371892) (lf 1695883) (lf 1695883)) (node (lf 93696104730989123407855654) (lf 125352782200932) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076770979996205891734) (lf 7969849215037097885734) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3440955)) (node (node (lf 1269787) (lf 918834387998048310) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 8781325793804024987656) (lf 5033730115) (lf 5033730115)) (node (lf 15101321431) (lf 8191291226307494019142) (lf 15101321431) (lf 15101321431)) (lf 3416479)) (node (node (lf 55528894341157) (lf 954868682575216704) (lf 55528894341157) (lf 55528894341157)) (node (lf 119310502125765) (lf 7453160222693544607756) (lf 119310502125765) (lf 119310502125765)) (lf 15436906696) (lf 1008916276754251848))) (node (node (node (lf 13221798021) (lf 7379508371979579588652) (lf 13221798021) (lf 13221798021)) (node (lf 12819243183) (lf 9150593983432754987092) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322158224) (lf 7010510435711887654948) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 991345)) (node (node (lf 1187981) (lf 954862085505450036) (lf 1187981) (lf 1187981)) (node (lf 66524279136309) (lf 1103478674856214536) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510288981) (lf 1071950177184972842) (lf 6510288981) (lf 6510288981)) (lf 3195211)) (node (node (lf 14832345243) (lf 8486529194683838267446) (lf 14832345243) (lf 14832345243)) (node (lf 55531042086981) (lf 7231871349203642138632) (lf 55531042086981) (lf 55531042086981)) (lf 6913040483) (lf 94566456066059)) (node (node (lf 6912663591) (lf 105561572900928) (lf 6912663591) (lf 6912663591)) (node (lf 12175202411205714526218) (lf 1071933684510556172) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 110620845065368920025317422) (lf 112157702848523))) (node (node (node (lf 109960827576454) (lf 8486367059599694495788) (lf 109960827576454) (lf 109960827576454)) (node (lf 864788446912544912) (lf 1008923972731666518) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 186922681647172) (lf 909817289648832548) (lf 186922681647172) (lf 186922681647172)) (lf 3211535)) (node (node (lf 14161207443) (lf 98964503134260) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276715) (lf 134701986021424) (lf 105015911276715) (lf 105015911276715)) (node (lf 136904298930377) (lf 936853181466918968) (lf 136904298930377) (lf 136904298930377)) (lf 3277151)) (node (node (lf 12819095707) (lf 8412580091001303466042) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172896167502018) (lf 7969786148149640167432) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 195719848296484) (lf 963870384875814966)) (node (node (lf 3288637449) (lf 963880279876485192) (lf 3288637449) (lf 3288637449)) (node (lf 130306155323589) (lf 8781388851895389683734) (lf 130306155323589) (lf 130306155323589)) (lf 811059) (lf 1117015860944044043)))) (node (node (node (node (lf 1335429) (lf 136348770959466) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 9150539935839179931724) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 936831191234314262) (lf 7449862223) (lf 7449862223)) (lf 8121147479)) (node (node (lf 7526974222789667537028) (lf 1035922480751755308) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1387139475112869924) (lf 123152819372128) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 135804653084887) (lf 7969786164642314584102) (lf 135804653084887) (lf 135804653084887)) (lf 3506477)) (node (node (lf 819742003734659206) (lf 8265042165009354391606) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911309487) (lf 7674476113383164837896) (lf 105015911309487) (lf 105015911309487)) (node (lf 1810589) (lf 1071971067906097208) (lf 1810589) (lf 1810589)) (lf 3539307)) (node (node (lf 12013838499) (lf 1026922978078392378) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964805) (lf 8191246156226359771144) (lf 48933166964805) (lf 48933166964805)) (lf 16577781959) (lf 102263910547514))) (node (node (node (lf 2483134469) (lf 819740902544556060) (lf 2483134469) (lf 2483134469)) (node (lf 1062944631225090188) (lf 112158642618444) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553310987325458780586000) (lf 7969930271034297679894) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16712130777)) (node (node (lf 1433759) (lf 9150449850652492824628) (lf 1433759) (lf 1433759)) (node (lf 105015642841239) (lf 126452293779558) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287348821) (lf 7674728331454972461094) (lf 53332287348821) (lf 53332287348821)) (lf 3350935)) (node (node (lf 10537361555) (lf 954863184077553718) (lf 10537361555) (lf 10537361555)) (node (lf 14161584323) (lf 6493992579054663139336) (lf 14161584323) (lf 14161584323)) (lf 14967038159) (lf 900805692213133323)) (node (node (lf 99517413499013) (lf 1008911876761583680) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490512009) (lf 7969732107153134878732) (lf 13490512009) (lf 13490512009)) (lf 1630363545429098570) (lf 1035937874518523976))) (node (node (node (lf 319495) (lf 810742499382820908) (lf 319495) (lf 319495)) (node (lf 16040452267) (lf 1035944469642133588) (lf 16040452267) (lf 16040452267)) (node (lf 14430150867) (lf 8781397866791225835556) (lf 14430150867) (lf 14430150867)) (lf 925761)) (node (node (lf 11879456905) (lf 9150548929844295155764) (lf 11879456905) (lf 11879456905)) (node (lf 4362543157) (lf 1103490769484300296) (lf 4362543157) (lf 4362543157)) (node (lf 6510288969) (lf 909823886718599216) (lf 6510288969) (lf 6510288969)) (lf 3490125)) (node (node (lf 1302559) (lf 1035927976967716918) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 7969741112153366380552) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 6913024035) (lf 900818886352863243)) (node (node (lf 819750800901554310) (lf 9150503904843137646664) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 927853687049044106) (lf 6125012669280108625942) (lf 927853687049044106) (lf 927853687049044106)) (lf 131407076245678) (lf 116555749425163))) (node (node (node (lf 352267) (lf 900814490990870572) (lf 352267) (lf 352267)) (node (lf 105564995944592) (lf 1026938371241181270) (lf 105564995944592) (lf 105564995944592)) (node (lf 121510599237829) (lf 1071946878650089508) (lf 121510599237829) (lf 121510599237829)) (lf 3408153)) (node (node (lf 14295670931) (lf 7896044233139708969014) (lf 14295670931) (lf 14295670931)) (node (lf 104466155454618) (lf 1103500667773452336) (lf 104466155454618) (lf 104466155454618)) (node (lf 1117015867454570696) (lf 891820483057057848) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3375461)) (node (node (lf 14966841503) (lf 8265042167208377647162) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172895966150788) (lf 891787497708126216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 130307497681061) (lf 1026920779659116598)) (node (node (lf 1333096279248764936) (lf 9150593976835685220424) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 8707854109071898132676) (lf 7231871356900223533078) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2007267) (lf 125351842578443)))) (node (node (node (node (lf 1335431) (lf 136348502524016) (lf 1335431) (lf 1335431)) (node (lf 1351104630041640972) (lf 9150548943038434689100) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040730831) (lf 7453340372176197894166) (lf 16040730831) (lf 16040730831)) (lf 8523800631)) (node (node (lf 81605370723245044590002182) (lf 94566456623148) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 169328549208100) (lf 123153758945376) (lf 169328549208100) (lf 169328549208100)) (node (lf 135804250415255) (lf 891803990382542886) (lf 135804250415255) (lf 135804250415255)) (lf 3424565)) (node (node (lf 7896026205551422750854) (lf 7822338321638029361206) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 864796144299262110) (lf 6493929528659879837704) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14832804045) (lf 7674737351848366751806) (lf 14832804045) (lf 14832804045)) (lf 3359091)) (node (node (lf 15235080355) (lf 1116994970223247418) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964745) (lf 8191327221019652587528) (lf 48933166964745) (lf 48933166964745)) (lf 135805189808295) (lf 1116998270033264704))) (node (node (node (lf 1122437) (lf 8486529180390187106332) (lf 1122437) (lf 1122437)) (node (lf 4228259887) (lf 8265105231896812109908) (lf 4228259887) (lf 4228259887)) (node (lf 123709085573321) (lf 747682204297248794) (lf 123709085573321) (lf 123709085573321)) (lf 1941725)) (node (node (lf 1187857) (lf 900818889037381684) (lf 1187857) (lf 1187857)) (node (lf 855784546461073558) (lf 136347495825514) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287348809) (lf 7969930279830390702118) (lf 53332287348809) (lf 53332287348809)) (lf 3227973)) (node (node (lf 1286173) (lf 9150548930943806783542) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 7453223270889304653832) (lf 15235342531) (lf 15235342531)) (lf 53332690018385) (lf 85769423388683)) (node (node (lf 810742502000967812) (lf 1026926275673751616) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 119310502109321) (lf 7969759128750899150860) (lf 119310502109321) (lf 119310502109321)) (lf 15906676941) (lf 109960491827272))) (node (node (node (lf 1368199) (lf 8412535047308448284716) (lf 1368199) (lf 1368199)) (node (lf 1450033) (lf 1117009263874359380) (lf 1450033) (lf 1450033)) (node (lf 1761491) (lf 8781415881189735350308) (lf 1761491) (lf 1761491)) (lf 3547567)) (node (node (lf 14027202705) (lf 1026919678603984948) (lf 14027202705) (lf 14027202705)) (node (lf 8120639541) (lf 1103478675124649996) (lf 8120639541) (lf 8120639541)) (node (lf 119311441764553) (lf 1071953475719856176) (lf 119311441764553) (lf 119311441764553)) (lf 3342673)) (node (node (lf 4228112407) (lf 1116992771199942710) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 765686707202113544) (lf 125908377182403) (lf 125908377182403)) (lf 15504007363) (lf 98965375500340)) (node (node (lf 8486322024707295297670) (lf 954873079279550536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336231399437) (lf 6125057705276382412822) (lf 42336231399437) (lf 42336231399437)) (lf 7584211025) (lf 117657073172566))) (node (node (node (lf 1400971) (lf 7896161321232462676012) (lf 1400971) (lf 1400971)) (node (lf 3959873587) (lf 117655261233238) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406084) (lf 7969885242734605287460) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3277083)) (node (node (lf 14295670917) (lf 9150422830154240180278) (lf 14295670917) (lf 14295670917)) (node (lf 35738356244535) (lf 134704133701688) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832787659) (lf 999906875724562488) (lf 14832787659) (lf 14832787659)) (lf 3506533)) (node (node (lf 15100780689) (lf 9150503897146556252218) (lf 15100780689) (lf 15100780689)) (node (lf 98531217785703672605851654) (lf 999873890375630856) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15369543845) (lf 100064887177270)) (node (node (lf 90067113590792198824411146) (lf 1026930674659786824) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854107422429315212) (lf 7969741119849947774998) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023635) (lf 125352782102539)))) (node (node (node (node (lf 1597579) (lf 8456634379) (lf 1597579) (lf 1597579)) (node (lf 130303739125925) (lf 9150593979034708475980) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966972615) (lf 7305793441184017317910) (lf 14966972615) (lf 14966972615)) (lf 16712130791)) (node (node (lf 1433745) (lf 8412535051706494795828) (lf 1433745) (lf 1433745)) (node (lf 34638441930791) (lf 1035953267077333092) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804653068439) (lf 999890383050047526) (lf 135804653068439) (lf 135804653068439)) (lf 3359031)) (node (node (lf 5973155849) (lf 8486421108292781178934) (lf 5973155849) (lf 5973155849)) (node (lf 12953575601) (lf 7305586267904576503816) (lf 12953575601) (lf 12953575601)) (node (lf 69825498701911) (lf 7969885260326791331908) (lf 69825498701911) (lf 69825498701911)) (lf 3449251)) (node (node (lf 1351717) (lf 900825486107148352) (lf 1351717) (lf 1351717)) (node (lf 48933703852041) (lf 6272568601973985820684) (lf 48933703852041) (lf 48933703852041)) (lf 16711999689) (lf 918844284475113544))) (node (node (node (lf 11074117765) (lf 1116978477548830748) (lf 11074117765) (lf 11074117765)) (node (lf 7449468967) (lf 9150548947436481200212) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322191048) (lf 8191210137324945391642) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1040505)) (node (node (lf 3288473609) (lf 7896161325630509187124) (lf 3288473609) (lf 3288473609)) (node (lf 1107989974220062870) (lf 1103458883646619656) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973401673) (lf 7969786166841337839658) (lf 5973401673) (lf 5973401673)) (lf 3227975)) (node (node (lf 156132597514252) (lf 1008906379203444790) (lf 156132597514252) (lf 156132597514252)) (node (lf 1613893) (lf 6272640657369000624136) (lf 1613893) (lf 1613893)) (lf 15101305049) (lf 918828887084204043)) (node (node (lf 8412526040113556504708) (lf 1035933475868033088) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399305) (lf 855760899175546892) (lf 14027399305) (lf 14027399305)) (lf 62129856929895) (lf 1026932871938015243))) (node (node (node (lf 598025) (lf 7084387488397454164012) (lf 598025) (lf 598025)) (node (lf 7583703085) (lf 8412724221582542372950) (lf 7583703085) (lf 7583703085)) (node (lf 1728659) (lf 8781442902787499622436) (lf 1728659) (lf 1728659)) (lf 3260685)) (node (node (lf 1269907) (lf 1035926878798266420) (lf 1269907) (lf 1269907)) (node (lf 991289) (lf 1103478676735262756) (lf 991289) (lf 991289)) (node (lf 136903762043081) (lf 7969930285327948841008) (lf 136903762043081) (lf 136903762043081)) (lf 3473749)) (node (node (lf 1302679) (lf 1116992771602710582) (lf 1302679) (lf 1302679)) (node (lf 125907571875973) (lf 7231916385199915925512) (lf 125907571875973) (lf 125907571875973)) (lf 195719848542276) (lf 98964502642699)) (node (node (lf 3825606695) (lf 8265105225299742343240) (lf 3825606695) (lf 3825606695)) (node (lf 130306155323595) (lf 7010501420816051503126) (lf 130306155323595) (lf 130306155323595)) (lf 974947) (lf 1026943869403299936))) (node (node (node (lf 80999653353768227677749252) (lf 9150548925446248644652) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148170899) (lf 117656200806486) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721031) (lf 8781623046772594769956) (lf 52232775721031) (lf 52232775721031)) (lf 3490077)) (node (node (lf 116560313335940) (lf 7822284278442500816950) (lf 116560313335940) (lf 116560313335940)) (node (lf 69823216705591) (lf 1103500669115629636) (lf 69823216705591) (lf 69823216705591)) (node (lf 122060556353738) (lf 972886377069330488) (lf 122060556353738) (lf 122060556353738)) (lf 3424615)) (node (node (lf 123155906789520) (lf 963872582355566650) (lf 123155906789520) (lf 123155906789520)) (node (lf 127008023109831) (lf 7969849198544423469064) (lf 127008023109831) (lf 127008023109831)) (lf 61029808136231) (lf 100064887291958)) (node (node (lf 6862972516324592599178) (lf 109958679838792) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465223) (lf 765694403783507990) (lf 5436465223) (lf 5436465223)) (lf 1728691) (lf 126453166243942))))) (node (node (node (node (node (lf 1106053) (lf 9060614250) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 1117002667207360584) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 882787994900561942) (lf 7449731147) (lf 7449731147)) (lf 2007221)) (node (node (lf 112711552835717) (lf 9150611975841031946284) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550824083) (lf 1035951066711900256) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748167) (lf 792724797640802342) (lf 119311441748167) (lf 119311441748167)) (lf 3391789)) (node (node (lf 5838921751) (lf 9150449851752004452406) (lf 5838921751) (lf 5838921751)) (node (lf 106115691405471) (lf 630578718380752904) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843421) (lf 1071967769371164728) (lf 1843421) (lf 1843421)) (lf 3441003)) (node (node (lf 2885984291) (lf 1008908579568877626) (lf 2885984291) (lf 2885984291)) (node (lf 8486466157489704943750) (lf 8191237149027105013768) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15504007335) (lf 102263910383674))) (node (node (node (lf 1089541) (lf 810733702350274588) (lf 1089541) (lf 1089541)) (node (lf 792728653582860428) (lf 1035940071998275660) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843418185) (lf 7969885235038023893014) (lf 62127843418185) (lf 62127843418185)) (lf 16577650871)) (node (node (lf 1302663) (lf 837768495193604148) (lf 1302663) (lf 1302663)) (node (lf 93696104730989123407855638) (lf 1117018060370149476) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061472918) (lf 8191210143922015158310) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3473723)) (node (node (lf 85231410240267290920763402) (lf 8412670160794827784246) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 693629113164054536) (lf 5033746499) (lf 5033746499)) (node (lf 15101321423) (lf 8781587036667273412678) (lf 15101321423) (lf 15101321423)) (lf 3383707)) (node (node (lf 99517413499043) (lf 963875880890449984) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490512069) (lf 7674521151578461880332) (lf 13490512069) (lf 13490512069)) (lf 16644882632) (lf 1008916277022687304))) (node (node (node (lf 1105927) (lf 7896017206044386557996) (lf 1105927) (lf 1105927)) (node (lf 16040468655) (lf 1008922873220038740) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229187940496) (lf 7305658340891777351716) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 991329)) (node (node (lf 11879456909) (lf 8265105214304626065460) (lf 11879456909) (lf 11879456909)) (node (lf 466999) (lf 134699301666824) (lf 466999) (lf 466999)) (node (lf 66526426865737) (lf 855780690384846896) (lf 66526426865737) (lf 66526426865737)) (lf 3342667)) (node (node (lf 1286285) (lf 1026920778115612726) (lf 1286285) (lf 1286285)) (node (lf 55531042021381) (lf 7305658325498614562824) (lf 55531042021381) (lf 55531042021381)) (lf 7181475939) (lf 819754097288069172)) (node (node (lf 100617059360931) (lf 1116998269160849472) (lf 100617059360931) (lf 100617059360931)) (node (lf 99740291179273090748661770) (lf 8781532961585907662860) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 110621361578709332299202606) (lf 112159515082828))) (node (node (node (lf 109960827576452) (lf 864785693971841068) (lf 109960827576452) (lf 109960827576452)) (node (lf 105564995961004) (lf 1026938369899003990) (lf 105564995961004) (lf 105564995961004)) (node (lf 186922882998340) (lf 936838887815708708) (lf 186922882998340) (lf 186922882998340)) (lf 3244303)) (node (node (lf 12013756563) (lf 1116991672091082804) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276699) (lf 1103489672657010736) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008925627905638600) (lf 972881979022753848) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3318163)) (node (node (lf 14966579355) (lf 8486367067296275890234) (lf 14966579355) (lf 14966579355)) (node (lf 7822338331541218279556) (lf 8781442887394336833544) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15906676963) (lf 963870381587218443)) (node (node (lf 3825508361) (lf 8486511190180933402696) (lf 3825508361) (lf 3825508361)) (node (lf 114912724033677) (lf 6494001593950499291158) (lf 114912724033677) (lf 114912724033677)) (lf 679987) (lf 1117015862219309152)))) (node (node (node (node (lf 1597573) (lf 9060728938) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 8265105227498765598796) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 972859988790149142) (lf 14027448523) (lf 14027448523)) (lf 8121147447)) (node (node (lf 7527046280383705464964) (lf 94565517049900) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 169328549208114) (lf 1117015860944126048) (lf 169328549208114) (lf 169328549208114)) (node (lf 122610110881943) (lf 8781442903887011250214) (lf 122610110881943) (lf 122610110881943)) (lf 3522861)) (node (node (lf 963857191810515078) (lf 900819988549009462) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015911309471) (lf 8781280757807751200776) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305045) (lf 999917870841004088) (lf 15101305045) (lf 15101305045)) (lf 3285391)) (node (node (lf 15235063971) (lf 1035930176393625658) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 7674755336560062316552) (lf 40136939708425) (lf 40136939708425)) (lf 16577781927) (lf 1026926277485690944))) (node (node (node (lf 4630618117) (lf 9150422815860589019164) (lf 4630618117) (lf 4630618117)) (node (lf 1062946280693858444) (lf 1117004865827897420) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 101553901283135817486237712) (lf 8191291199919214952470) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 136905708437720)) (node (node (lf 1695903) (lf 864790092957876276) (lf 1695903) (lf 1695903)) (node (lf 105015642742935) (lf 1117019159479058534) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106603593) (lf 7969876236634862157862) (lf 48934106603593) (lf 48934106603593)) (lf 3547567)) (node (node (lf 12550643867) (lf 9150539923744552026166) (lf 12550643867) (lf 12550643867)) (node (lf 15235326147) (lf 738665109437841416) (lf 15235326147) (lf 15235326147)) (lf 14967038111) (lf 918820090991050763)) (node (node (lf 125906229502117) (lf 1008911877164236864) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399365) (lf 8781388846397831544844) (lf 14027399365) (lf 14027399365)) (lf 1630363545429098538) (lf 109960491778120))) (node (node (node (lf 581639) (lf 6863008545114027376684) (lf 581639) (lf 581639)) (node (lf 12819226791) (lf 1035944470044786772) (lf 12819226791) (lf 12819226791)) (node (lf 1745107) (lf 765702100364902436) (lf 1745107) (lf 1745107)) (lf 794689)) (node (node (lf 14026940553) (lf 1008905280094470196) (lf 14026940553) (lf 14026940553)) (node (lf 4362543157) (lf 1103500665089097736) (lf 4362543157) (lf 4362543157)) (node (lf 8120967257) (lf 936845484885475376) (lf 8120967257) (lf 8120967257)) (lf 3178833)) (node (node (lf 2080595991) (lf 1035927977370370102) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853827) (lf 8191102041038283653128) (lf 117111478853827) (lf 117111478853827)) (lf 15504023779) (lf 918833285130780683)) (node (node (lf 1035923583015338118) (lf 918844283602698312) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 693636809745448982) (lf 1679437) (lf 1679437)) (lf 16040706222) (lf 116557561593940))) (node (node (node (lf 614411) (lf 9150485875051465343020) (lf 614411) (lf 614411)) (node (lf 1466419) (lf 1035945569153761366) (lf 1466419) (lf 1466419)) (node (lf 14832836821) (lf 7305793448880598712356) (lf 14832836821) (lf 14832836821)) (lf 3522841)) (node (node (lf 12147990661) (lf 8412553067204515938358) (lf 12147990661) (lf 12147990661)) (node (lf 104466155389082) (lf 134702925594680) (lf 104466155389082) (lf 104466155389082)) (node (lf 1117015867454554312) (lf 909834881834975288) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3391845)) (node (node (lf 12953313437) (lf 900822187572265018) (lf 12953313437) (lf 12953313437)) (node (lf 8412670172896167501956) (lf 909801896486043656) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 125909316706469) (lf 100064887128118)) (node (node (lf 1400875) (lf 1008916276150272072) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 7305658333195195957270) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2007251) (lf 125353654616164)))) (node (node (node (node (lf 1597575) (lf 136347495825419) (lf 1597575) (lf 1597575)) (node (lf 1351106279510409228) (lf 963882478899740748) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13893198023) (lf 7969849206241004863510) (lf 13893198023) (lf 13893198023)) (lf 7986798679)) (node (node (lf 1187979) (lf 1116987274044571692) (lf 1187979) (lf 1187979)) (node (lf 12148170917) (lf 1117015861346893920) (lf 12148170917) (lf 12148170917)) (node (lf 122609976631447) (lf 909818389160460326) (lf 122609976631447) (lf 122609976631447)) (lf 3473717)) (node (node (lf 3825393673) (lf 7896125297933001785398) (lf 3825393673) (lf 3825393673)) (node (lf 864796144030826654) (lf 675614714654539784) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832803997) (lf 7969885257028256448574) (lf 14832803997) (lf 14832803997)) (lf 3391859)) (node (node (lf 12013887651) (lf 102263038017594) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852101) (lf 8781623031379431981064) (lf 48933703852101) (lf 48933703852101)) (lf 9076870067985174806694) (lf 105562176995392))) (node (node (node (lf 11074084997) (lf 1026906485403975708) (lf 11074084997) (lf 11074084997)) (node (lf 7449485359) (lf 8412679184486756958292) (lf 7449485359) (lf 7449485359)) (node (lf 123709085556937) (lf 7305658335394219212826) (lf 123709085556937) (lf 123709085556937)) (lf 16376496348)) (node (node (lf 1140957193) (lf 900818889976905780) (lf 1140957193) (lf 1140957193)) (node (lf 1107989974220161190) (lf 8456634474) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526963769431) (lf 8191327237512327004198) (lf 66526963769431) (lf 66526963769431)) (lf 3342661)) (node (node (lf 156132597514252) (lf 963870384271835190) (lf 156132597514252) (lf 156132597514252)) (node (lf 14161633475) (lf 7674584199774221926408) (lf 14161633475) (lf 14161633475)) (lf 15101321437) (lf 85770967695388)) (node (node (lf 1026919682631049378) (lf 9150611986836148224064) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13490495625) (lf 792710503989641228) (lf 13490495625) (lf 13490495625)) (lf 15906676909) (lf 1117002668079775816))) (node (node (node (lf 1630343) (lf 819749697698054188) (lf 1630343) (lf 1630343)) (node (lf 3288719405) (lf 1117009263874408532) (lf 3288719405) (lf 3288719405)) (node (lf 14430134467) (lf 792723698129174564) (lf 14430134467) (lf 14430134467)) (lf 3178765)) (node (node (lf 1204243) (lf 9150611980239078457396) (lf 1204243) (lf 1204243)) (node (lf 532537) (lf 134699570102284) (lf 532537) (lf 532537)) (node (lf 136903762043093) (lf 7674728336952530599984) (lf 136903762043093) (lf 136903762043093)) (lf 3375445)) (node (node (lf 6375596055) (lf 100064014712886) (lf 6375596055) (lf 6375596055)) (node (lf 117111747322053) (lf 7969759126551875895304) (lf 117111747322053) (lf 117111747322053)) (lf 15504007331) (lf 98963563118603)) (node (node (lf 3288653861) (lf 954873079682203720) (lf 3288653861) (lf 3288653861)) (node (lf 44535388872717) (lf 6272631657866327261206) (lf 44535388872717) (lf 44535388872717)) (lf 7584210993) (lf 117656804786262))) (node (node (node (lf 1663115) (lf 9150539918246993887276) (lf 1663115) (lf 1663115)) (node (lf 12282405043) (lf 1117010363385987158) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 8781541981979301953572) (lf 1761367) (lf 1761367)) (lf 3326235)) (node (node (lf 98966516678788) (lf 837769594705231926) (lf 98966516678788) (lf 98966516678788)) (node (lf 69823350956091) (lf 134704670638136) (lf 69823350956091) (lf 69823350956091)) (node (lf 14967005387) (lf 1071964470836232248) (lf 14967005387) (lf 14967005387)) (lf 3539301)) (node (node (lf 15101075613) (lf 7896161328929044070458) (lf 15101075613) (lf 15101075613)) (node (lf 98531217821735768226848774) (lf 1071931485487300616) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 130307497435301) (lf 1116992772475125814)) (node (node (lf 102816082665643) (lf 1035937872572366920) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854109071898083468) (lf 8191102048734865047574) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2023603) (lf 126453166194790)))) (node (node (node (node (lf 1335443) (lf 9329164400) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 1008918475173527628) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 7453367393773962166294) (lf 16040714439) (lf 16040714439)) (lf 16712130775)) (node (node (lf 1695889) (lf 819754095744565300) (lf 1695889) (lf 1695889)) (node (lf 34638441930775) (lf 125351842627684) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798002144061571270) (lf 1071947978161717286) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3408183)) (node (node (lf 153937533927446) (lf 918834386655871030) (lf 153937533927446) (lf 153937533927446)) (node (lf 12953567408) (lf 7674521149379438624776) (lf 12953567408) (lf 12953567408)) (node (lf 53332690001951) (lf 7969930296323065118788) (lf 53332690001951) (lf 53332690001951)) (lf 3539321)) (node (node (lf 3557138469) (lf 900825487046672448) (lf 3557138469) (lf 3557138469)) (node (lf 12101460473106039095364) (lf 6493929530858903093260) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 16711983305) (lf 954873081225707592))) (node (node (node (lf 13221601413) (lf 85770363600924) (lf 13221601413) (lf 13221601413)) (node (lf 7449600047) (lf 963886876946251860) (lf 7449600047) (lf 7449600047)) (node (lf 8265082710607389065360) (lf 6272640672762163413028) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1040497)) (node (node (lf 5435957257) (lf 8265096207105371308084) (lf 5435957257) (lf 5435957257)) (node (lf 9076653868811560468630) (lf 1103464381204840456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901719) (lf 891806189405798442) (lf 8120901719) (lf 8120901719)) (lf 3260743)) (node (node (lf 19059154956) (lf 1008906379606097974) (lf 19059154956) (lf 19059154956)) (node (lf 46734412161093) (lf 6494001586253917896712) (lf 46734412161093) (lf 46734412161093)) (lf 15101305041) (lf 1026915279751708683)) (node (node (lf 1026919682631049348) (lf 105560633327680) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14564270217) (lf 882782497342423052) (lf 14564270217) (lf 14564270217)) (lf 69826572574827) (lf 1026932874555457612))) (node (node (node (lf 79174032212100) (lf 9150422824656682041388) (lf 79174032212100) (lf 79174032212100)) (node (lf 7583834161) (lf 1008923971389489238) (lf 7583834161) (lf 7583834161)) (node (lf 1744981) (lf 855774093315080228) (lf 1744981) (lf 1744981)) (lf 3293453)) (node (node (lf 1466515) (lf 98963563561012) (lf 1466515) (lf 1466515)) (node (lf 34638576050203) (lf 134701180715044) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709622493385) (lf 882809985133166648) (lf 123709622493385) (lf 123709622493385)) (lf 3490133)) (node (node (lf 1564831) (lf 7379562422871689527354) (lf 1564831) (lf 1564831)) (node (lf 125908377247941) (lf 7305703361494888349704) (lf 125908377247941) (lf 125908377247941)) (lf 195719848542244) (lf 837769595577647158)) (node (node (lf 3288653833) (lf 963880278534307912) (lf 3288653833) (lf 3288653833)) (node (lf 114912724082829) (lf 7231862349700968775702) (lf 114912724082829) (lf 114912724082829)) (lf 974931) (lf 1035951068658057312))) (node (node (node (lf 81000833945388945089052676) (lf 963864886713696300) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550856883) (lf 1117010363788755030) (lf 12550856883) (lf 12550856883)) (node (lf 52232775720983) (lf 8781650068370359042084) (lf 52232775720983) (lf 52232775720983)) (lf 3408169)) (node (node (lf 954862087519223940) (lf 7896071254737473241142) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 69823216672799) (lf 6051162634893771505672) (lf 69823216672799) (lf 69823216672799)) (node (lf 122060556353690) (lf 999907975236206648) (lf 122060556353690) (lf 122060556353690)) (lf 3457383)) (node (node (lf 123158188507292) (lf 9150548933142830039098) (lf 123158188507292) (lf 123158188507292)) (node (lf 7896134315035445444742) (lf 7305793433487435923464) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 13208400242012121219142) (lf 918836587893719098)) (node (node (lf 783720904639398026) (lf 1117002666804592712) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 7969759134248457289750) (lf 6376005711) (lf 6376005711)) (lf 1108019663920054450) (lf 1117019160754192486))))) (node (node (node (node (node (lf 1138821) (lf 7517061131) (lf 1138821) (lf 1138821)) (node (lf 26941055131685) (lf 7896161338824648720460) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 891795194289520662) (lf 6375989319) (lf 6375989319)) (lf 8523817079)) (node (node (lf 112711552966797) (lf 1026915281496997932) (lf 112711552966797) (lf 112711552966797)) (node (lf 6863008549520194945170) (lf 1035951067114553440) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441748119) (lf 7305703377987562766374) (lf 119311441748119) (lf 119311441748119)) (lf 3440941)) (node (node (lf 118209782145171) (lf 864791192469504054) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115691372719) (lf 7231754255613330292744) (lf 106115691372719) (lf 106115691372719)) (node (lf 1810645) (lf 972891874627551288) (lf 1810645) (lf 1810645)) (lf 3457387)) (node (node (lf 11208532131) (lf 1026922977138868282) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 7674737322161552801800) (lf 1646665) (lf 1646665)) (lf 16040911047) (lf 102263910432826))) (node (node (node (lf 872488965) (lf 819740901605031964) (lf 872488965) (lf 872488965)) (node (lf 1062946280693907620) (lf 1035940072937799756) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192781) (lf 8191246163922941165590) (lf 62128917192781) (lf 62128917192781)) (lf 2039929)) (node (node (lf 1433735) (lf 8265006135112823734324) (lf 1433735) (lf 1433735)) (node (lf 93696104703966975552176150) (lf 126451354255462) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798001593970114710) (lf 8781505954281794551846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3506491)) (node (node (lf 10404098780955983101962) (lf 8486457137089800208438) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 13356277955) (lf 6125057697579801018376) (lf 13356277955) (lf 13356277955)) (node (lf 123710025162959) (lf 8781650087062056714310) (lf 123710025162959) (lf 123710025162959)) (lf 109960223064075)) (node (node (lf 125905692565667) (lf 963875881829974080) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027399367) (lf 8781325796003048243212) (lf 14027399367) (lf 14027399367)) (lf 16644866248) (lf 1026930675263766600))) (node (node (node (lf 73735) (lf 810742498443296812) (lf 73735) (lf 73735)) (node (lf 11745452199) (lf 9150611997831264501844) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 7453232293481722200100) (lf 1728595) (lf 1728595)) (lf 991297)) (node (node (lf 14026940557) (lf 8412679166894570913844) (lf 14026940557) (lf 14026940557)) (node (lf 8120639543) (lf 1103486371437723656) (lf 8120639543) (lf 8120639543)) (node (lf 5973385289) (lf 882802288551723056) (lf 5973385289) (lf 5973385289)) (lf 3375437)) (node (node (lf 1810589) (lf 9150611981338590085174) (lf 1810589) (lf 1810589)) (node (lf 97926090784102505085681668) (lf 7453232278088559411208) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7181492323) (lf 864790093830291508)) (node (node (lf 127005875298467) (lf 918844282260521032) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175328513094859710474) (lf 8781541968785162420236) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 16040902862) (lf 112158642372619))) (node (node (node (lf 106507) (lf 9150449846254446313516) (lf 106507) (lf 106507)) (node (lf 97318457409680) (lf 1026938370301657174) (lf 97318457409680) (lf 97318457409680)) (node (lf 14564368595) (lf 972867685371543588) (lf 14564368595) (lf 14564368595)) (lf 3293455)) (node (node (lf 12147990675) (lf 7379535399074901999670) (lf 12147990675) (lf 12147990675)) (node (lf 105015911211163) (lf 1103490772168654896) (lf 105015911211163) (lf 105015911211163)) (node (lf 1117015867454570708) (lf 999903577189630008) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3342687)) (node (node (lf 12819095703) (lf 9150449853951027707962) (lf 12819095703) (lf 12819095703)) (node (lf 8412634141899923931268) (lf 855758700152291336) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15369789637) (lf 1008906381149601846)) (node (node (lf 3825606665) (lf 1008916274808094792) (lf 3825606665) (lf 3825606665)) (node (lf 121509793800333) (lf 747680005273993238) (lf 121509793800333) (lf 121509793800333)) (lf 1666396739890462770) (lf 123154363039840)))) (node (node (node (node (lf 1138823) (lf 8456585227) (lf 1138823) (lf 1138823)) (node (lf 1351106279510458404) (lf 8486466156383682871372) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027448519) (lf 999881586957025302) (lf 14027448519) (lf 14027448519)) (lf 8523800679)) (node (node (lf 7527046286980976582794) (lf 1116987273641803820) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1387139475112869924) (lf 123153758896224) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 135804250415303) (lf 855775192826708006) (lf 135804250415303) (lf 135804250415303)) (lf 3375413)) (node (node (lf 963870385950048390) (lf 9150485880549023481910) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 864796144299327662) (lf 6051207670890045292552) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15101305037) (lf 1071975465952673848) (lf 15101305037) (lf 15101305037)) (lf 3309935)) (node (node (lf 11476983971) (lf 9150620990736868098106) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852103) (lf 7969930263337716285448) (lf 48933703852103) (lf 48933703852103)) (lf 15503777959) (lf 105562176880704))) (node (node (node (lf 4630814725) (lf 9150539909450900865052) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 112158642667596) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298454544) (lf 8191327228716233981974) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2007277)) (node (node (lf 1695919) (lf 7527172400960118521908) (lf 1695919) (lf 1695919)) (node (lf 135802505322647) (lf 126452293828710) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882133) (lf 7674737338654227218470) (lf 66526426882133) (lf 66526426882133)) (lf 3178821)) (node (node (lf 12550627475) (lf 954863185017077814) (lf 12550627475) (lf 12550627475)) (node (lf 13624729795) (lf 7231862342004387381256) (lf 13624729795) (lf 13624729795)) (lf 1008928926440472734) (lf 963856087935844363)) (node (node (lf 125905692565637) (lf 9150593972437638709312) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455598217) (lf 747674507715854348) (lf 114912455598217) (lf 114912455598217)) (lf 1630363545428901930) (lf 109960223391816))) (node (node (node (lf 1122439) (lf 7084369473998944649260) (lf 1122439) (lf 1122439)) (node (lf 16040452263) (lf 1035944470984310868) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 7674611236765148987428) (lf 14295916739) (lf 14295916739)) (lf 3162371)) (node (node (lf 1450129) (lf 9150593965840568942644) (lf 1450129) (lf 1450129)) (node (lf 466997) (lf 1103503963624030216) (lf 466997) (lf 466997)) (node (lf 8120901705) (lf 972874282441310256) (lf 8120901705) (lf 8120901705)) (lf 3211601)) (node (node (lf 4228112411) (lf 1035927978309894198) (lf 4228112411) (lf 4228112411)) (node (lf 125907571876035) (lf 8781397851398063046664) (lf 125907571876035) (lf 125907571876035)) (lf 15369789635) (lf 963869282075574283)) (node (node (lf 1035927981061849222) (lf 7896161336625625464904) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388921925) (lf 7010456384819777716246) (lf 44535388921925) (lf 44535388921925)) (lf 131407076245678) (lf 1008923973335646294))) (node (node (node (lf 1155211) (lf 900814491930394668) (lf 1155211) (lf 1155211)) (node (lf 3691421747) (lf 1035945569556414550) (lf 3691421747) (lf 3691421747)) (node (lf 14564368581) (lf 8781532974780047196196) (lf 14564368581) (lf 14564368581)) (lf 3162395)) (node (node (lf 14295474309) (lf 8486340043499488362550) (lf 14295474309) (lf 14295474309)) (node (lf 102816283967642) (lf 134703328297016) (lf 102816283967642) (lf 102816283967642)) (node (lf 14967087307) (lf 936856480001851448) (lf 14967087307) (lf 14967087307)) (lf 3424613)) (node (node (lf 15101075615) (lf 900822188511789114) (lf 15101075615) (lf 15101075615)) (node (lf 56630687899719) (lf 936823494652919816) (lf 56630687899719) (lf 56630687899719)) (lf 15906676933) (lf 100064618741814)) (node (node (lf 58826892337187) (lf 1026930673317609544) (lf 58826892337187) (lf 58826892337187)) (node (lf 8707800064226900869260) (lf 7453232285785140805654) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2007219) (lf 1117018061242564708)))) (node (node (node (node (lf 1204363) (lf 136348770959472) (lf 1204363) (lf 1204363)) (node (lf 97318390292645) (lf 1008918473831350348) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 8191210135125922136086) (lf 14966972619) (lf 14966972619)) (lf 7986798647)) (node (node (lf 1187975) (lf 7084369478396991160372) (lf 1187975) (lf 1187975)) (node (lf 134152566751396) (lf 1035953265735155812) (lf 134152566751396) (lf 134152566751396)) (node (lf 118211661586583) (lf 936839987327336486) (lf 118211661586583) (lf 118211661586583)) (lf 3506485)) (node (node (lf 5972877321) (lf 8265060179407863906358) (lf 5972877321) (lf 5972877321)) (node (lf 860289795624386718) (lf 7010438362724686807048) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832738461) (lf 7969930293024530235454) (lf 14832738461) (lf 14832738461)) (lf 3252619)) (node (node (lf 15235113123) (lf 1116994970625966138) (lf 15235113123) (lf 15235113123)) (node (lf 44535120437257) (lf 6051207673089068548108) (lf 44535120437257) (lf 44535120437257)) (lf 16711999717) (lf 105561572507659))) (node (node (node (lf 13221568645) (lf 1035913683719208988) (lf 13221568645) (lf 13221568645)) (node (lf 4228243499) (lf 963886875604074580) (lf 4228243499) (lf 4228243499)) (node (lf 114912724066449) (lf 855768595756941338) (lf 114912724066449) (lf 114912724066449)) (lf 8523604031)) (node (node (lf 3288473613) (lf 918833287546896436) (lf 3288473613) (lf 3288473613)) (node (lf 1107989974220161174) (lf 136347898544234) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288983) (lf 8781650069469870669862) (lf 6510288983) (lf 6510288983)) (lf 3162439)) (node (node (lf 19059154970) (lf 8412724203990356328502) (lf 19059154970) (lf 19059154970)) (node (lf 15235375299) (lf 7969732104954111623176) (lf 15235375299) (lf 15235375299)) (lf 15101321433) (lf 85770362912779)) (node (node (lf 1026915284114751620) (lf 1026926276613275712) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564335817) (lf 7969786150348663422988) (lf 14564335817) (lf 14564335817)) (lf 15906480301) (lf 109960223506504))) (node (node (node (lf 1122313) (lf 9150404810258172526636) (lf 1122313) (lf 1122313)) (node (lf 7583703087) (lf 116556689178708) (lf 7583703087) (lf 7583703087)) (node (lf 14430134419) (lf 7305703376888051138596) (lf 14430134419) (lf 14430134419)) (lf 3195149)) (node (node (lf 1812127763) (lf 1026919679543509044) (lf 1812127763) (lf 1812127763)) (node (lf 8120705081) (lf 134700241190934) (lf 8120705081) (lf 8120705081)) (node (lf 123709622509769) (lf 7674737344151785357360) (lf 123709622509769) (lf 123709622509769)) (lf 3391829)) (node (node (lf 6375858207) (lf 1116992771199991862) (lf 6375858207) (lf 6375858207)) (node (lf 112713432342661) (lf 8781415865796572561416) (lf 112713432342661) (lf 112713432342661)) (lf 1035953273856082082) (lf 98965375549492)) (node (node (lf 3825524773) (lf 9150539933640156676168) (lf 3825524773) (lf 3825524773)) (node (lf 1495239061920104460) (lf 6493992586751244533782) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 62129856716849) (lf 117656804900950))) (node (node (node (lf 1155085) (lf 8412679162496524402732) (lf 1155085) (lf 1155085)) (node (lf 12550840499) (lf 117656200757334) (lf 12550840499) (lf 12550840499)) (node (lf 48934106587207) (lf 7969930278730879074340) (lf 48934106587207) (lf 48934106587207)) (lf 3391773)) (node (node (lf 116558702723204) (lf 7379562420672666271798) (lf 116558702723204) (lf 116558702723204)) (node (lf 69823350956087) (lf 134705073340472) (lf 69823350956087) (lf 69823350956087)) (node (lf 14967005339) (lf 909835981346619448) (lf 14967005339) (lf 14967005339)) (lf 3359079)) (node (node (lf 15101075601) (lf 9150539925943575281722) (lf 15101075601) (lf 15101075601)) (node (lf 127008023060679) (lf 7305766411889671651336) (lf 127008023060679) (lf 127008023060679)) (lf 9003074083391570215076) (lf 100064618856502)) (node (node (lf 102815948431523) (lf 1035937872975020104) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695823) (lf 8781397859094644441110) (lf 1695823) (lf 1695823)) (lf 1859795) (lf 126452897808486)))) (node (node (node (node (lf 1597587) (lf 136348502573176) (lf 1597587) (lf 1597587)) (node (lf 130304007577765) (lf 8486529206778466173004) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040845519) (lf 7674728322658879438870) (lf 16040845519) (lf 16040845519)) (lf 16712130743)) (node (node (lf 1302667) (lf 819754096684089396) (lf 1302667) (lf 1302667)) (node (lf 31339772698647) (lf 125352782151780) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191327264458147414166) (lf 7305766428382346068006) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3424567)) (node (node (lf 1261056277933637640) (lf 918834387058524214) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1597507) (lf 7969669054559328321544) (lf 1597507) (lf 1597507)) (node (lf 12913153249393488019486) (lf 8781560015069509140550) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3187075)) (node (node (lf 6778363941) (lf 8412670166292385923136) (lf 6778363941) (lf 6778363941)) (node (lf 12101460473106039078920) (lf 675616913677795340) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 136354878750920) (lf 954873081494143048))) (node (node (node (lf 1351813) (lf 1116978477951549468) (lf 1351813) (lf 1351813)) (node (lf 11879702699) (lf 8412724220483030745172) (lf 11879702699) (lf 11879702699)) (node (lf 941365585509941392) (lf 6494001601647080685604) (lf 941365585509941392) (lf 941365585509941392)) (lf 1040481)) (node (node (lf 5436219409) (lf 954862084565925940) (lf 5436219409) (lf 5436219409)) (node (lf 3825655861) (lf 1103466580228128776) (lf 3825655861) (lf 3825655861)) (node (lf 53332287332425) (lf 936842186350592042) (lf 53332287332425) (lf 53332287332425)) (lf 3408201)) (node (node (lf 1286299) (lf 9150593966940080570422) (lf 1286299) (lf 1286299)) (node (lf 55530505183301) (lf 747672308692598792) (lf 55530505183301) (lf 55530505183301)) (lf 15101272273) (lf 94565113888779)) (node (node (lf 1368103) (lf 105561572851776) (lf 1368103) (lf 1368103)) (node (lf 7969930299079227113608) (lf 909804095509299212) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 69826572574823) (lf 112157300195339))) (node (node (node (lf 900799099506311300) (lf 837764097147093036) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 106114751783085) (lf 1008923971792142422) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531272257522516036) (lf 882795691481956388) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3326221)) (node (node (lf 1728659) (lf 98964503085108) (lf 1728659) (lf 1728659)) (node (lf 1414164371814629418) (lf 1103478676869480486) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 136904298930389) (lf 891817184522125368) (lf 136904298930389) (lf 136904298930389)) (lf 3539285)) (node (node (lf 1826975) (lf 7822284280641524072506) (lf 1826975) (lf 1826975)) (node (lf 125907840311429) (lf 7453277314084833198088) (lf 125907840311429) (lf 125907840311429)) (lf 1603336999258325028) (lf 900819990092513334)) (node (node (lf 3825524745) (lf 963880278936961096) (lf 3825524745) (lf 3825524745)) (node (lf 121509793849485) (lf 7674584207470803320854) (lf 121509793849485) (lf 121509793849485)) (lf 974899) (lf 123154362925152))) (node (node (node (lf 81000834017446539126980612) (lf 9150593961442522431532) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388643) (lf 1026943867859796064) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 6494019617145101828134) (lf 48934106488855) (lf 48934106488855)) (lf 3457321)) (node (node (lf 116560313417860) (lf 8412580088802280210486) (lf 116560313417860) (lf 116560313417860)) (node (lf 96114251527134608588390430) (lf 6124949611188743929864) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 122060556288154) (lf 1071965570347876408) (lf 122060556288154) (lf 122060556288154)) (lf 3539303)) (node (node (lf 1008911880251736208) (lf 963872583295090746) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 8486430125394151096454) (lf 7453367386077380771848) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13208400242012121219110) (lf 963872584167505978)) (node (node (lf 837765199746654346) (lf 109959619362888) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449747535) (lf 8781415873493153955862) (lf 7449747535) (lf 7449747535)) (lf 2040053) (lf 126452897923174))))))
set_option maxRecDepth 524288 in
private def p22972 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdfa391c32106e51c8619383a506d11c7e19383688e370cb419585fc8e27054433043e987d218d2347c69b0d1d088e11186348e23043415dc62505690ace15985f505751c3e0338dfa8e1b01546ac449f893e12820f9c06b03e51c1e05e8dec8e03145c6b246fb8a2a358a377c0671bcd01fe033807e824f01a40934373809a0dca03dc06700f50f1603683c486e301341b84375809a0dd21e1c06d07850f1e03683c680fb019c03e46e98e361bea34fc71b0d3d1b0638d86ee8d0b1c8c34246778e4619da330c71f0cc1193e38f864e8d5b1c7c36046998d5a1a62346c6ad0d1919b6356866c8dbb1ba436e46cb8dd21b2a33dc6e90cf51bf638887068def1c4437e46f18e221bc22f3c7250bcd1b9e39287008dcb1c9437b46ab8d561b9a369c6ab0da51ad635586b48dc71b9438746b18e1a1b8a001c7210005194639086b08bcf1c4c2f340038ca2000a327c64f000537360298dcc8c5b1874316444580e611126b8c0731ae1358601f8d60812301bc048408d80de02320e5c05303950f2e03a83ca83a7014c0e941cf80a6073a0e6c0530399074602981d0840701cc10141fb80e607ea0fec07303f907fe03981fe840301cc100437f80aa0dfa085c051021504460288110822701440894063809e018a045c06f0115023e037808e821f0144087410d80a204322bbc6010aed11ce301847280c3013c03042978c0a0a5a098c07102610e0602a8380870701541c1437d80aa0df26aac6051aa9353e1978d4e80bb033402e43b3806e0eca70ac2130d131a5438886889b4b01446d24dc780a2371a6c7c05102b6363a1f5c5b707d5384e0af853702f50e1602a83849c2314bc707c4530a0138360ed81df16bd302666581dd16d92fbe6048bef053a3252604c2a105363022362c6ab0d8919be32a871f0cdd382e067824104cd38260ad80b09c0f061c0db4e0586ee128a699c0731a65380e027803500c1380647882f512b137fe20d85949b57030c6d54da78062013c6d34d67806a359a6fec411016137ee6da807e9b1f363c0854065806e01926fcc24504d137de2eb842c8e2b14dc25146638e2a1be2049c0930d86198a6fac6b90d871c843614df380e608fc0584df1819e05ea6f7c053048202c26f6c397085537ae04e80af04cd37a620f85cc9bcf009c03f4de5813a09a26f1c3f9008e0c941c883729bc31b342164ddf883217326eec0c30161376e29f84428cd319a40494dd98132375e05582668cc3198404947158e461c542f34dd5815a02ac2e642ff8c720bfa354c70d0d511c5e04c80ab04d11ace38b86b29b6b36d40494da98cc6024a092c2dd012636a40924dd38c762a8a0f9c2dd03e536660298d989ba3090406782688d031b4c355865e8cbb1a04372865c937f18f44df408980de031410e80889b9f00d46a54dcd8482072a6e5c1e90d2a19fe388867e9b7b36f455b4dc980a203646e3c15b021536661208d9891bb18f446e4dc19b822ada333c66701251b5e39186d69b8b09c41464dc38c962ad26e0c643156936fe138828a9b7b19145474db99b720c5a6a3c0c11a8d36ee12885cc9b7302b42e64d8f8012363a019c04f006536de05683168caf1c8432b4da38bce368c3754089807602226dac6610e3e19526a3c06f00620222332c66501251aee38b86ba931b07c44c64033819200ca02ec0351a8d00ce019805c9b6700cc02f4db180ea10340584da1818601bc0a28da08ce71c343394daf82ba02c26d6c24d057136ae0a281788ce31c8433846b78e3e1ada6d4c6710e42198a6d3c0c100b9369606c810a9b471c9438941bd80e606f2381c7230e0506f612481fe836b06d400581bc9b4300e40444d9f82ba0c5a6cec09b062d366e029824d1b33061c0e54d9780a609340c381cc9b2b003401081b29b270c446c943af806e0eba6c9c8951b2318f44484d8f81920172188c63b0c86224a187c31101560c3a6c6c0ad06251a8630183550a2611ca329c6530d4118b630184d50c59064e0c881930bf9362e38c86918e461a426c4c0af0a5d361e30f8d858bfe18b26c1cd5100451a6e392869a9b0304141524d7f8cf21b6638d86d8964b2d9c5a982dd164935f601f81b68dc31b5439286e09af70bac176828303f935e61468d778cf21a4e38d86929aeb007400f85569ae7186425b8105090535c612481fa888b091c0fe443b887602742224d6f895a35b6224845e9ad7002400f83649ad30bac1778073031209240fe4d67809e032c02e4d638a1a358a6b2c50f1ac705f40bd815d0639358614a80dd01e9357e06c80f49abb0274056817a9ab701541bf862106f9017e02780c900bd35661bf8d578b06162c2fe4d5584ee0a5a6a9c0a30152008a6a8c18b031a17f224fc621093e015420a837e9a9f015420a837c9a9b17c42fb84a09a9703246a4c04f00b90ece064804f0766017a0c1c0d901ed05f60c1809902f9351e02783bb00c135162db86349a8710442214d418b4e168c30d862c9a7f013c1da80609a7b09142e744a5894a17cc24f4d3b8a7a18d229ac15f02f614d431a43a18942127c310840f00aa0e84193837e875f013c06683af00bd34e622a84570bf617b414b8d37836206a40114d358a2e18d2699c24b03fd34c638c86ed8e461bb2697c5ed1a5b16dc695c50f0c6910e62198439016134a622784510045286e21284291435) (q (ReplayFast.packedGroup 6 0x554333433788aa0cdc2fe47fb81ba002c13c80f48fdb14241e48e648fb30304030443989ae150475584388fa7043415e47cd80a2043400b80b08f8b014c0e680190161174603c85d08f67112c3c2c6250bf91dee27086a0851f178c147477586821dce2a2855a8bbb17742ef8ee68edb057475247578d961bca3a9c6250939198e1a7835b0045174609e8d7f08c500f601e8090858f3c242e882c70eae198c31e877a8cc73c242e882c70eae198c31e88028cc717441398f09058e1d5c2ff80a10032072c051809500de006c00b80730c2e070c3b985b50f021db411582871b0a15cc729859d0ad20dfc2fe84470ea616ec2a386628ea71d4c3d682bf167e32441c68c928ee7070c16380a10032072c71887730edb3c2405180a10b96174416387570032072c718809f003601cc30e8385062e18ac3c2876d0eea16ec641478597d2329c64f8ca30b7611fc3e9477580e20bec16e8e990fb22f2c23f8c348ee7028c05085cb038601d40398d850b46136c1de82c50f0a32045f38c9d0b523bca3abc7730ff6070c3ba87ed0ff601bc03988090a8e1ff43758e970ab6066c0d0822b0eae16dc14b87c50bea0d0c19f8d850f9a13843d947fd8ff620242a3861703861b942bf85c110391dd603780730b6a1e04114822b0eae094c0cd82bf1b9636fa163c0a10032072c78480a300ea01cc2d087810b961dd43b987fb102e202416381c30f17320464a85a919391dd605080190396190c3fe877510161d640e185bb057e32723c3c5450aba3a0c37a4785992a2fbc18d8c088f0301bc03985b5035a08aa2e8c7870c861e242e886490f011e0e6008c85054233123bfc5a919191d7614e8c428ba3005c00381750ba2137c07b45d19e021dfc782875d1c62028c050809f1b0a186c3c185d1062e1e2c3c285c1020a3064608829b17ed3c2e5d285a29e13028404f8095062e3c1e133831c974b136c7694ba19e0e2e941e78ba09e0f0f441e98c1e994b38ac18e4c1799ce305c14f8ca49e0b0284781c01903953c0626c8ed287e3145c1f84edb9db61a5a77fc6430c76207277ec4dd08e53bee2ae8ef98de21a5277bc26f051938163108e048b8b171437186669deb13243144ef3820a1f4a778c64310113bbe0cf8ee29ddb07c42d64e3380ea01c42838e329dd7027c04a817a9b0318646c04ee9889212c423044838c32041425884830dc21182773c4611dcb0a34735c6990dbd38ce22685009c63027c71948119cd608aa352c6fd0d491f9671887e48edb1db417d88109dc715142ae4ee1814202541334edf803206da76ec6050c693b6e36e84609db3110c1f84ed780ea01c47074ed58d1e0a92769c61d1b093b46123818f03993b3e1208eca832f06540cb85fc9d9b17f40cb82ee9d97061c0e64ec98a6e14ba71ac3271c693b1e1e585091d153b160b182e702613b0e0678ec182be02c275fccf1072e341a75ec41d07053aee0c481fa9d73007c7508d2901ed3ade321863b14053ad67598eb50c7a19044e04eb59572192c4e24eb38c8618ec32389c29d5701447554e7588a639d2758c5450ac13abe0218e1a9d5b0d0c19e87a69d5701542524ea9804e0f4403e4c2187360e5c6104ea7807e03ea202c65b00f90f1e20285a901720f4403e86550d5a0f1a752c073049202c2751c04300453a862a98e9f8c4617f2089c16101c2044a1b6c41b070509ae20a836c84cb09ac04d82649d3b051c31a4e9b860209f41744e9999320a745f94e978a86157274ac44909561182749c6e50dd53a46376855c9d1f143431a4e8d8a1a11ca745c45309f903fe06d813081f303fc00480f89d1311343504e8784920c52742c44d08e50db6197837e86c70d8c006836c9d071a6414548018bf215da3fcc8010c7a1fe2740c27705dd39fe36b86ed0ab6178422f4e7d8c4a0ada73dc35d0aed39e62de85ae9cef142c73ac12d09f939ce32886ce99c315442a7802285c309c41704ca1831207f2609c06d00d639ca5f7cc1317de33846504e738a8a16c26eec06f1bb939c600481b29cdf14242804c3b864e0e8c1be46638cc615fa5e8c03d01152f3e5e7814d1cdd2f3e5e88bcf02aa30ea5e8c153029e055c5e84e6f82a2053c60b4e6d8cae1ae26fec15f01a237f2735c6050c0206e2734c0310115304e5f78c129ccf03846e34ce185420a7c6704e658a56398e22984fa9cc3058407081309cbf16dc1f945cd813a026c2e64e5d81ca09dc0984e5b819634fe01b8d3e9cb3114c282852309f5395e06d8159027e04c272ac0b9005a0f5403f4e53806a0ef40304e5184ce393e057843e9c9b056c18d818087730ee40314e4b81a6099a2abc5570bf939260678da1028a00e4110821d01163884723c5130c0618d2722c5150c69390e19983310bf90496035823702493906207837e9c7f112c2394e3d8486033c18d82629c7709d414b4e3981a609a271bc41b070938d61d2837e9c67005c0854e318c92205a717c0c504d138b600e80f482d305a40854e278626389c18a4e2b848a099a704c0511c11389618d80cf1c4938a6067843e9c4f09f41774e25848609a2711c3050161388607b80ff01ba0a5a70fc4d308961a8270ec32106e1386e38d83689c33106c1be4e1787aa01f26fdc0cd1a9137b6207837c9bcf35440db4de18bfe18d26b2c6611bc1358e12885ce9ab30c9c1c24725864e) (ReplayFast.packedGroup 6 0x39a25c9c189036d2e3622684fc971717f438d8b858aaa008a590c323079e0f0a404c2ef062d1f5e2c38808888b063c222404f8fae07740274b1d81922fda585c15b1b552bee0068329066e09d45f445c982ce0c522e3c5c7015e172235cc5f10bd617dc0c98241039919461ca83d5005a02e41fd832115f62fbc35c86bb0ca21b441a384c308552bee1ca83d5005a02e425884b7068e39cc21547db896212dc25e8a428f930c841fd83d5005a3954387865902061aec1b8476781962fda39cc4df0b4d025e6888d030b523302027c1d918ad00560548739012e0e1c221805b002a01540278b6b16d20e245b7473980b600543b38055009e2dac5b483890a7e2dba1f4c20d00fd0f9e1f383e8802b1d9c2378767070e0054002873906c91e8e3d18b6b073233aa3d1c39307162da23cec38d19e11e6664c81dd199d1d9e1c380a9012e015402787a30ece2dac5b88ac507161e645b447678f460e1c054809700aa0144221876719f6045c60347678f460e1c1c683930f3a33c43b38d3a8f4701543d187c907261f3e1c88d068f9333ec3d5c39b19f11e9e0d182930f433be42b1479d8f422bea3b3c0a9012e1d9a3ccc79d0f311e8e02a804f16d62dc41c78b6e8f43005400286030c020da23cec015000a0f8423883648f3318d43b3c3e3087d1ce6237873908de2e4a3b0cb8d07a62c2a3afc6010b6634d23a4c1d918c91d162fb85f109451ce60088005163a03ea393c5a70b4a15342bb466f871a33ba245c5b7010e0fd2202c32507850d160d08dbe838301645b5410183862f9a02cc391072e33aa014c5091db9000e008800500061dac01480fa808b192440c40298916101405480a509aa13842978dcb1716013c1c8838908de2e12001c48b080a01540288003005201141c8839700b204542378c1a80b301542378cea808b122c00184e109aa10142ff87a30ebe1e8408280450f561e9c33785070c6a329c02c8799084e1eba02cc74900a237142db8bd903461ce2022c0a5012e014c0288be70582328c3a440298916000c27084d500521d7c3b087a08053122c00184d5080a00a421487d50ec21dba014c7670ec21f3a001c40500a2013c00a800500521eac02c874506d2000c3b387a30f9201143ed400389161d14272847500061012022c34116d20a7c58c40038f56168c2bc80030ebe10a43b74003802a00141b4805500a2013c02282c503822c545b48b6b02020fec190838906ea1c9c3ce87a70d720d14001476180a2013c08282c516290166014848b00b213943a2c59b0ec219245904059880a00a43d5848b002a001426d83691b9601541c8839719d62fac02c874497d7045402a805118360e443374059802a00141b48c3506c900a624584050bfe014c02880150022001402c847509b62fc40148c09022a2fac07b8365172634d2604c053002a00440028c9106d20d9461a80fa805302f4052809700aa014c1cb80290ebe0b1464983fb06420dc40bd81450d7204cc5d786571c2d2fc6029804f00aa00440028b4507f603ec07b81450266051c57f8edd01722e4c5a18389064200b41ea837117db39b403e4b93802a00142b783688cdf0b143af405980a6013c02c8b3f058a323202cc48b09ca0ec41c38053080a01540288011000a02f402c8bed17d60fec01480f7028a04cc5cc8e1707aa197c369842b0c9210b202cc0bd014a025c0298115192201640bd813f028a04cc6198baf1c2e035c0a6866f024d2e2e02a8051009e33f45c58115184d2e462da863496e71b74232476b8c3e1daa5a6cb2b022e2f5a3d5c5970f561d842148b218ede070c3fb47dd88fe2f4a3ebcc4503c6321a3b1c61d0ec51eae2cb859d0f551f4613781a10a863a5c30b8da28ec70154028844b09451d863b381c30fb91016202805500a601440278761094a1f445c98b7316422d345c5829f08fe361c3b147d1880a361420287611722186c0288055094a02a405380530b9e077c65a8cb117ea32dc23f87d10fae16fc3ea4b9180a2015425280531a1a33f46078c9b08fe361430d861f0fa2070c3b14761815202943b0448b81520294028848b17222fc408b8761181d2fc65c880a9014a1d846864b91891602a40528051022a046c61787619da614ba245c0a9014a01440278ed30a5e2e4c5b98119164110166168b910152029429784d50916025c02a8051002a0044002817b0266142c60480fb028a04fc3b58e111ca60da43b08bf119f2302c5e08c3919de009c05a80d7029a0e34093879d0ce63ab42024bf180a6014408a81df17e11d86027876116dd394e0548015186a0f2a5c8c04f185a01446048b90985b02a405284db0a5e014402783b71723342461681151721372e3db863f0f45371600280130b6616dc0dd4d7f8d220a32131c21704c535ce6e286970dba3ba2653c0a5012e328e078817a993f07740ec8c548f571d7c0e187aa991b1d9c324876e988716d40d6880190020a5a61ac011000a16cc58ecedd0a2e03da3a2c2c5059e1d123b5c05300a209d415c4761802a00141b4805300a2013c58e8b4917020a7c3af876106821daa60cc1dd19913026054809708851b862248e950dc235ca5fbc3bd00c52fbe190838b06e12fa607d80f50fb31454239403180621f625e5cd5306fd202620e837e900702b404e81808ccb08d405b86648ffb064c0e546678092))) (q (ReplayFast.packedGroup 6 0x27aa1d0cdc907413d6e2fc85511e8916be04f85ae9eb3105c2974ed980de01d404a80a31db1003e038800f1e9d07e6009819903f202c2370c51b0dc13d5e03880191e893d56303860d0c12253a7a9c10d05653d462a385bb0b593d3e17582ed00e60a0a7a6c07100e60bb2756c095013e0602547c4bd099e276a141c283050a008a0fec23f03f916c62d881ed05d9174e28a844d1c66174c0968501082e16bc2978f4d0e122a3c2268515025a14042e984171e9a38cc2d7852f0e123ab27a6c35d1e970ca41e54ead8c7a18fc7564d7b8b8e342a3e9c30104fa1f4a636c19d05152f2e2a8854d17951c2622584d508e516be055816b1af504be2d787090b6604ba5efcc6d17be0e5c1c48b3097bf2f7c2408c7098db31b42408bdc9e93007c00680f49e8f188c2aa85fc9e8317dc2f98f409e8b0bbc175824903f93d0e0ee8b6e9e83071c2ca4f3f80820d9a79ec6210bf93cee77d82929717188c5c54f398e0a1ba42bf4f378bfe09f430f85fc9e6b19145414f3386860d044e34f21857e0a2a73fc3431cfd3c5e1a1845f9e421b6c22f4dbd9b7a18ec78b4f318216129a772cee508c92dce5b986f29e5f09f474d83010c3e111415a4f2d8c3e0ad22adc3430ab53cae34a86f11d2d0d7e137828a825f1424097812d09fa17dc2fd8d690aee0d7c07d4f298c460ae276dcedb1ded1d4e22987529e4f3b947744f258dbe19b40904f23820a1d5e36f866d02391586310837709390f661ec87570ac13c8637887728b5f142c2d74a5b912a18fc43f47e9895e130452d45ab8a8e17042d5473d8c8a1fa2384c7090e7a03ea78fcaa50c7e2a0278ec27d06020baa384c01d003e1c2278dc03b01153c6620685409e2f18fc546480f8c8a203a097c45b025e13f278ac32f082a0f2a646cc8d09493c4e30d85949e2318842ca4f0f81d2008a786c0ad06293c1606d80f49dfb20643ef851b0fa93bce773863d0c762952773ca570c862962764cec90c7a18fc5204ec994ae19245224ebf93623ac6547863d1d5b18ec5484a8f93622a4c3218a94936318fc324864515711fce46887f2935f18f454748d18c7e192455a48cd935e233431e88d0935f18fc32488e28c8f26bc32286470c7626c24d7c9af0c82193454a49af938a18fc4d74e99847e080a741c01f1cf3003407d4e75801a06e221bc437016139ce22a80229cd3118c729c6dd0de5393638c8e178d221b5c1468dc58bca11826e1c0d1088537062de85c113ed36ae2de85c1150d368e2de85c1149935e62de85c111b1359622b85fc9a0702fc6b24cc19d7e2dc265bc0ab0301268665b89a30c7a268265bc6410c96295a4d6c5bb149d15f61b7857c900f26b4325864d100d26b665b863f0c7a26b265bc9c30c9226c265ac3411add327e64f864b0c9a233264fc8a70c9222a24fac5950b360df24dec9bd0c82370a4dfc9f513f526f64df89bc86af0d5c1fa42c385863bda40fc1af0aed204e6e0863d0c762aca406c80d0c7a190c40f480d903218ec4094805900a18f44064c13982618f432588ac9827238c32088a89643056405849ab8c76190c47148cb8fd618f432188e490232a0c31e8a7e901f191c4d54807952619044d647f3951e18f454547eb91c618ec47047e98c7623423f0c4c10956232a092c14f02491f2e31788108ccb019c33247c7819e39321f4c02b07d11f0e0ef8c9e8f67180c3d947bf8172385a241c44909051eee0af8ec883e708dc0f947b18a1a3bf2363c50b0d8d174e28385d28f2f0fe4590448b8a2e122a3b8c15b02191d8e2858e748ddf02d4377475584ee0ba235cc5850d711d0e26a87628e7b002c006870983fa02bc1e546cb8fc218fc40d46c7825a13fa2d7c12d09fa17ec17742e180d201ac17042138b5e201c3aa85af04250f5e20f824b0161084e10986cb079a16e4036806b0e1220541eb86c70dce16c42a385970ff11cce20d848918750f5e384881500d201b403383d907ae1cf43a187e1103619043c88d8702ea1dc4399813984de0b046bc81388e87108c3a1473d8e7a1f2c19e87438b3a1ec239ec4e109be1ec421187e08e1318ec40d46cb8c6601b403385b50fd6304c38486cb07b20cec1a1833f0f961ec4226847309ba13843f08645102916be3aa85af0c7a203a39dc63d0c961e5a364c45d01f11a1e19e83d70d921b64232468385a60a4a2eac4dd0a81174e0968b8c8b5f084c2d7806d00d6174c6098e790ba917660c381ca8bab1d0c2da87f28ba7084c2d787050d8218f43a185b50fe6151434345af80da019c03585d30b5e1c2c384868d0d96176410845d380ce01ac2e985d50421174e03680670d161b2c2e983d6842701b403582130b6a16cc3df87c30e761a0c73c87c68d07019c035870b0d1a32d2109c21300ce01ac3dd85b70e7a1fac3f48683196b096c108468380da01ac34186e71cf21fca39fc27d0569084e109873e994f18cc653473f8e7e16dc65a87be8e7f1cfc65acc130a8a1c14360868783421572109c06700d6068c10986870d261b042ae85e3052132c626f8d84994f11cc3adc5f31b091d563ad875499471b042ae45d98bb20f5a646c7531b91321e26984728eb718f43ad4c458482074261cc01d001206e261ac187039d30be2fd82b8985b09dc1754c2786863ac2604c6250c460e025f8c9f513f216ec4ff49f58b7e16f44fa4beb8182) (q (ReplayFast.packedGroup 6 0x5640984df7817e37da7efc193039d2fbe2038bee9fbb10041928370971b141c5c646bf8dae1afa022c7df008a18fc3ef4fdb99d215ec66f4bf5853a0a6c5fa4fd9967e15ec5b547e788ce17f23efc7df0c7a1f9a7b8c3591d09397e0438e5e9d73142c7b84e7b8b6639ea1f4c0b707d13a2e2828e8a8257142c0954e858a0e3a123b8c0d90ee12bee0108eb88f930cd457d43ef80921f221f6c3ef0c660fb27ebc26104be02c27eac0411ad603da7e9c2451d853f46116822b04be080a7e7c06f00ea0fca7e6c07100ea14027e5c10709463eb42504fc9820e0ae26b2cf6d1ac9003e0388073013e0284713800e859b1e4c16687589ccb142c73247a5899a133c3d24f8b8bf217c415b4e659f1614047328165016132de04d8cb69f57010407d49c59f5627127e3cc8f03b22d9a7e2c45506713da63128f688fe70b6c3f94eed8b82151c7764fc384ea3a827e0c1f1041d3a2e2918e8a9f6f00fc0d94cbb8c723172628c07100e60bba5dbc0751f6d2ece0b582ea97572eac65d8bb7041631625d5cbab040e08345d94bab97560824628484d85ee0bd44264e0f9c1e13fc208852e9f7f0bcc44f412b825622823c2c4530f0907ee11f81fa9f7b00dc02f4fbb82c204323dfc02d0f7d3ee61ea89cc9ce300747384fb78652008a7dac24904053ece15c82b502ce04327b5c60119aa18046b28f6a8f331e645b84fb1849a07327d7cf590a013eb620d837e9f433e8444a4fab932e0bcc4ad4cd784ea1c4266ac2750f091c4638882b296c32d8466a838d19ad34366728d0d0c72343a7d4cf630a013e9e0738d369f2f188c7b685fc920b3e5c48248e785ea239a7ccc3271f3d1f0e7cc8b2d0f863102547c4cd151d07a60ce81e89b7f06746df4fa58572038e07185fc9f432adc0f889969a133e846844d658c4a35927d1c0e700453e7e13c827b00453db613f8f6c8927124c243c4870bf93e667cf8f989edb0a040114967899213344e8490592ce0bec4824f5d9932319c0ec8b7094873d747b68a429f43342c31c8ce29f3f078c0ea8b3e9f3b189422b82810bf90fc604383f09f3717ec15a48eb85ea0bdc47545d38986174a7cccc850f862d623f9c2cf0fe5257e16a82c5120923ee4af82fb11f53e5e17b82f511e53e3e30f8f8e9f2b14446f04f9381ba037c2fe46138c0e184a7c8cb1505422d9a7c7c28105693e360af852e9cbf145c72f4f8b8a1613ea25fc423097d228622d84fc912f225c17d88a0897f0cf425f8d1c9c470c0c7114f878a2218d24f1cf87098e278a7c3ca3d097627624f1c4b113c521be437863d10d53e167c38f8493af275c26384b113c13e2652a84b114f121967c486410c7a21927c4c8930c9621a27c3c4c7096227727c2ca370976274a60fc9df183718f44f149d7947612ec4eb47a18f420a2a58ccc1f16320e4460d4169894605a424e4f838c0e182c53d4f7f8c0e18344ac4f758c4e169a7b8c12d0a01318e04d8099062931366268c6b0b52318a7b2c32707013d5e31388128a5b067c29686289e5f04146064eb184860c5273cc26f1ee9237e38c862891bb237446f4e6f940619044cd457d8b7615f2708c89103462382502ca050c7a2802698c1751d69184e30886131265328e36186ce984f3e0445a4be18c0a3dc25c2c2d10592226a522c4b5146926c631085fd11a3154c5c248ab9e8e008a408c021036d1fce16a88aa825f04bc758812f13611fb622a85531e791d8e1a18b73184d1b1e22a8ea08b631a0421545af833e2f82296cd311dc507e62968810825f07e4097881103f204bc296c63f0c922a8a0fcc1f90a5a04b47b28e331cdd14b665181f88a33250431e893c8793234453141f99eca07e428b8807025a1d8c76b87ed02e21464296800301620c0c176823f063907e67b287f30b62201c09685af02e217cc2fb85fb1eae0bac6b482ef1e8a0c140f6844503f20f24363841b083e16546d58ecd0e0a1b647648a451dd2234631e8a5e8b6316c44688ca39eca11342d748d19e5e16c64038e790c9218fc096850b1eca1d8c76b87ed02e214b470888cd11a2206444983c10a8a02c40d18ca306061c142d84f2f900e3cbc73c8f7e9f0309bc1608f269eff192431f88cd11a229ec52b895904de151430c84490bce1b5474a4f7d9ca6309a7b2c5ff025e142c7b8445f8682131c22f4a45948a3ba45314dab9b563d945494f7b84de0b041464e79827e39e27bbc1a1109539be30e85170bfe112c384874301de3ddc7374ecd8a8a16b2737cecd1e8916be0968e6f1cee0f242d7852e9ef330b40ae8e869eef0d441414f7583461e1a44cc2c511313dce2a386170b7610de0e1857e886310c421b477388c6394c3b94f718b7218d27b7c71b06cd2496492810514693d9e72985629eb7002c00e80fa9cf309dc7b34143807203ea097c1430ebe04ba2e9c4cb096e273a142c4c70962276a097c5d3025e3afc0968f5b0a1618047b7861d08a614ac2fe8501050a39e27b7c50b025a16bc2e9852f082e14042f98d850b3a13927b6c4cb13ad3dae22a8d369ed311542fe4f679ad20a5a0a1c277052e35a42b881431db939e673c83ca9e4309bc0ce8f209d0f0bbc74382ea9ecb16ec5444f63882e0f2a097c12d0a1604bc27f41fd831207f27b0c64f0d5e0d221b2c00b00420d9274fc6010a9a3a7a7afca1d067a27b27aec4c3098e) (ReplayFast.packedGroup 6 0x1042378d6b01f5427e7958292a13b0adc15c824d0325426e2b785a2a13304146015097852e17d46c24f6b84ea3daa84ac1e71691424e1fd842ca1231bb4348828f851e1572847cc4118ba0a845ec4f998c4e3afa6f1c3b70875015602a8f9896ff2e041e88b7e983b2e8460e4bf980823a0c1b44bd580ee2e745ea820d17f12fb605c802717da378a846c2d5058a23da845c027005600b459750899c860df2843c00b003a03da842c0ed01ce23427a8c0411c3539ce17982fb13391dce20183c28d4b07c47a8465386861dca21bc0df1ce50a8e1518653086d0b7e2d686a505bd22ae13a8ba71155420e061808b8072022a840ca6320ff192453d4f3b83423cea83ec50d1d7d41ee3028f9f0bf923f647588fc9df3068477c8292a0f32d646668397198d41de00e8009036d41d601f8e3a9df33be42af478783421e1a839c5b70459382e13a831d1c160ad23edc7db20e613242668a329d8301d420b8ec0a0e71f6c53087db098628ea838cd5d0a5d3ce62f985fb056d16ae2d585471e713cb605581cc8d73262c1cb8b88890f17fc30f8d871e5a0adc18e86b9090e3eea835c5b7087d014e029906aa01f112c80c4eb98b6a15da73bc1f1201d2ece73b8bb31d713d661378f2697672ecc7ac4daf897a18a233ac16b0a5d0fc62db83f08ce717e42f882b482930a5c06e80390292022c28980f68cb70ff40ab8660824f09446d7400187fa02e41e881270cea19cc362865b0786000403e506f8b6e41b628483f4a0d7061c4e25069864e0df2833c5871d79418e21f90631a89352e11f8d4a84c708fc13150658ab2168a0c9c19303991c8e1fd83890e45376e06884131bb526461938990a0c710fc28784429e830f2c28484fc8b2716442c985fc9d4709fc7a08f469c3b0e2470e4e09832e080a358c58f0399148623d8bef0a421ac435e4ddb876e376a6a5c21704cd34760678e089a070fe419183c4970712243dd4a438bae340a4e2c71b1d4500de01b8d4a8e2b1c542534991874a1f5a4c5c98b17060e4468e498b87120e345c749679486133c4b34963852e240601f80f691ff13242668a3e91df24044c882f3129d23b64a489b705e6262a42fc85f11fe0bec4b1485f85ee0bd4476485b92020bdc17a88ee909f123c24285fc909b2134427885b05f621a2426c84d10b20bcc42f4905920a27125ced0630416081c5ce5063972e08245eb50619eda39f282fc1090c4a128282eca8d0986294a82dc6010c0a061c0dc503b8bfe181481d47f38bfe18143f98ad4a0771fcc57746ff8bfe18143f98adc895717fc30186050dfe40ec25584b5118140ee37f85ff0c0a416c81d46ff8c0217fc37f903b095e068454046ff8c0217fc30184ab096a1bfa82dc4af119d41662ff86050fe62b125facbf5182d415e177816305d1415607281309347073415e48e785ee239a4bcc92f12f20bcc4d1505392fe24d417989a680cb032c03250518196018a76ac00b00420da2643c44b1e791d1e2d9851306ba3f3a16cc359190d0b4e16982d90e8d34d6003801903712c0e2db8d348c3318640828ed48d1336fc3448fc096032c048288afd040e2c0a828c20904162caa827c5050a01413659d85a9169d412e23783689d0301cc0388e8096032c04594820d16a12c365868b65041a2ce2143c021003e0a1a7fecffd09f5207e2da8361103d41261159047818a022a5c8c6011721411632286431279087630086050439410e0648e02a08318042ff85a6a07f18ec4714c51826640c23e5c5ef003201cc003806f18a21f2c78446ff8342291a10ec21d0369194e32986fea07b2bcc3288af0a07718043018605147e068445e50398c6210e405850378bfe3afa81ac63d147940ce35b86ae87cb0f945e8503181723f741e88bec8873149c21c4937926e2a0a817c623057910de30b8436a05b05646f84e458c063912815c1a1057e09bc3c342a98b2a409c15485fca05309346cd81cb03220a5a813c24d0ff9409630182b50572059c7d287b30219408e0fb82eea04306942dc4c71966a0e4c638501f8072024280ec279052d406e064817aa033144c1ae84729acb35940114fd3883e3f4a5d9c16517650a8e0e1827305452c6e0238049009a2c6a80bc6030a0e18d280ac63304513fae28a8feaa02714342689011808211ca807c2fb04e60b7a7cdc41f1b75228606d88a0990f112c64349658be63e6a480c9bb12ca0bec480500d849a072a805c40f070540260688540913700340304853833a067c46a48419082226c0ce8852908306840cf88409e073c0c05850079ce203d2802c01b06cd400e31d86431079362e7c980f498db035c09344b98972182c16886291b1631b20ddc573037540061b3801f01e93ffe11c8660973300245cc4ffd82ca04c25ccc01f06cd1ad6010801f050e1c6a14dcbd905362f4a1dccb9905362e7a123c6b50cbd033606683b8831f063c12381ca9ff7074405581109f7703847dd4ff9882a0cbc1c24ff7807e381a7fac2451bca34f27f9c3291ec53fc606c810e9fdf093c0e84fed82ce044278cc5251e3213ea711ce230eaa37cc18e4fc389fa140420b83291c463d3a0ddc04303752ffe7928464974f18147e1498197fe082c5d3493793020bec49b4feb9a5211ca7f4c45709453f9e0218bb69fcb01447a780e1004537f66fe840f09393f8e0fa812e9fc3)))) (q (q (ReplayFast.packedGroup 6 0x1a3a1ebc00307ad2c860018b208947000c2514ba380062e8a22cc00308b12e060018b809b5b000c6d64e7f800642d26fbc0031bed39b60018ec0886f000c21b48d1800623424d8c0031361394e00190849c47000c83d48ab800622aa6d8c0031b61271600189c49bfb000c7f341278006049a6f9c003207137760018f9699c3000c6704dcb80063faa69cc0031e0534de0018fd69a53000c7e14cd5800637f25dbc0031c452dfe0018fd2960f000c66a4afb80062eda55bc0031f4d27860018f6a93b7000c78748df80063e7a406c0031ed910c600184308507000c141480980063d3a331c0030cc51db6001876c900b000c6f947ff80062bea3fbc0031d851fc60018ea48fbf000c6ee47d5800634da3dbc0031a7102c600180b08047000c01147af800634a2381c7030df11dde7dd82b68edf16dc76e476b8c92276a3a1ce7f11bd1cd62db8de08d83394c774465d8c92242a2bec57d1dc5021e2db8087045515f67e086f487b3190c4fe41f387820f620c2cab713c101ee0ac813f02f100ae015820b030a01ec32e81f28a971204736429f800603b47d1429b96fe2c1a09bc38d195504062a3857c81f7423c14f829b17b502a61908346814f16cc2878edc814b33ec64c857b1a1d01162648d6e8023138c6c3400380060112002c6f300f219ec09e400380220014001880d014a361c3b584df01f50296861877680070b14001401580f20852001c80d002a000c7808ba51b95004e08281008007004c2a58011000a000c0ba80f680271d0c00980038fbe000c3248efc8027029c270859b0e8614342ce80130149029e00a87ae814b1fdc31e87fe80a305d407a40138af2029c05485cf0a96361c0528051002200140098d850bea05d407a8edd212e066c0db821f04360c744028809024604dc31e85c10ede304408287d4826f1cd43f881371d2e1b0433c47af8f5e18f43db4be583b22f92862c5b51c8941ce0439072903316d47ca47958f2a31822a5c54b0c82152c3258818a18718f43b74b2b83b62caa860c5a71ccb168c3e9c61b1b091e562bd8c6a8bab14342ea478f8a1a15022a5c78f0f2915262a4854a8f1f18f43c741619cc2038408981610fa509261248e6492e302bc18b496992e225a4213896c92e3108c21489708d1f180c7c9846917010a9e34782a6a17f0f443774f358c763cd25dac5a919952c860388b20816f02dc5e080bf176902de05b80b9199942f604a80609f831a347e042918522119285dc63b140142e61ea802d07120c84391903306913da604f8e810625340e449825913852a9620483748e8b16a468144a38c4a128c3a285fb1549359612c825d1121181e30586068d030fe41e8842b0d0201fa552cf691ac92a86552863d154130a623f8e6c983b18ec3218a2e974717f422cc45b08b2008a5d0cba1183a2e8c1ea8c28a0ab332423f8c009a3f0fec1ff83f91a3d10be1ff85d7085d3ff60af85409eef10641e54e6d97de39b472a43d780e60f5a389c0690e250b960b182e520a91d7604c80ad0885157e2a181a10abd0a7e14f875c9e573ff46a64a95833e3dda41dc83f0c7a20ea241c48314f1290e1ff8a4294b329642618a949beb034c2214ab788ea2a3c25b89ea95532aa455b4401880237d47ee4d6f86862dcc2ad49e1951e27842658a608597068479582ca873b12b46b786bf073942de04e80ad02f1429e8448594868b40642fb8e7a85970b2c1a250838c9223b2830c8e712dd40160039004a0bf319c66781d5193114a6294905ea02703e41f280f49ffb3eb43a24fbf9e7209344c54dad81423db46d64721808615cc3904dad8c4a36b48304fa588963a327a3c5831c6922967df88a49e3317e484e478784e21e1a735ca9109862952476c2d5059e22a211bc239046e3202148ce6b0521217e42f88ec9ccb17d42f785fb1c1138767fe85008c0f183430389349bef034485342ff82ae0bfa643c603190d360e2828f189a370ffc6fb440589ba3a22200c4010809340e1e78d0297df0fec70e40298b6e00a25c1c41b1705006e23d8bee801f006c0074d19828a420a1f2c44b2025031e06383e495f7006c57d47c98c4a1f221f7c38907dd33562298e6493eb0a047d249d78c3627d2007c007001d0b4e3028cd4859b0b4c16645d38ba6275a5e5c54f179530be13f8f46970f030c5e84b81807e360a5bec0f501f2010474242ff847a0bfa125c24b1941262e2f98c2e8b8b055c31c85c48d731ae44c58393071e0e2c5c046b98d722df41cc8395170d2df668c839b16f91ae635c8d1a8383070467c50b581de03a446850b3849a07427b0cb03025d152e2a1854b1ec142c61d487d6a0e3057c83850af89ee128a0ccc1c7033142b61398d80a15703640864f7189ba3dc2854c54d1cf5429e2098126a09712f479743a187423a32755c69b0da934863018e8e8ba30d0c22485d08d731ae46904c8d889a00fc6f34bc399862f0c1048cd295532aa455685c115652aa62de85bf15512ade5588ab90b762ada51ec621094528ce388810a93a306740cf88d2939f132451e45d3899e12f426489ce850b174c14289d1097628ca5fcc46f17f12f56020904a973b2f545ce8b9a97171134719860309a2148c7458e592026036c7558329093e37247308c8d04fa2e2c13543a187421502852c54d1e79428e0678180a143128c06c81689ad7) (q (ReplayFast.packedGroup 6 0x30346878a370b7e25540828a76946f252c0828a6c8f3b2e9427084e319c21e74545895114e629443708ab48f3b138c3ce439d820a0e72494c92914ea28dc5f34a759252070c5254a5396e20e3467d497192e2110a4fec3411ece32d2066c0cd177a27f426384bb0996294c53a8a8d101633b42d3857321c12ef625490971da636147c2861b0b4629962b89016938f1d844e340cd937a0334409439f884a0e7a52ec5710ade2ef414b49bf93a6169a066c9bf019928866c38ed31fe225447978a72941315c42d140cd819a2a2c31f8ab493ff35746e149dd8ae64064821843b198124ee49d8a85002629724e9c46f188526fe066879c935f310c0d690d28f3b19244d740cd9e02033484b8d850c36171c687866d023e1b7e4df89fe8cdb361430d85f30a1a3a3484d8edc823f00fc07b801f070233ec6d985a316e215cc3ce40cd9e02137c67080cd12a2294453989fb0892041423086df0cda016c08f439d9822302c2eb8c00819b3c0426f8ce11fe22774679839d141224a44e98a37084a016c60580cd16290e764ee8f0119e6137c832839d0a7614dc0b78b911dba393c2b880ff052e17ec27e49ef8c7a29da1ceca2114ca27bc79a8425067a0e72679c50f0b4616cc76e49dd9e02137c6708ff113ba24a44e98a3700b62c7458a49dd8b2e37744ee8a2113de2846212805b073d27762cb84df1bba0d8c7808ce11fe23ccc6028f330b2e137c1b18f010a7e14dc58e8cef19e62da46b68a11084a27726b6cd6d09021b6c67586f10b1e158c0ec8c909bbb143c2cb84df0a6e05bc3b789010bf6397427e4ce18c0a09d430f8963210e037c06c8f9f057217f435fc5851f610e7e19e839f0d7e11925c5cce1101a1eca520ca411d1233b4745813f17152db62268fa90652140245ecea111a23772043d073010e08fc70448bb80e601bc11544b58a0e0b62257cb6d16ea16a45a9435b895e22ec25a88bc869f06b43c08c43052e0d3c1ad88dea1d716cc3934fa9889a3ea45c650e98a1a0b62873c99b0c7a26722efc1a106bd0a2e14585df0c51439646f8296a1c7153464350e1a14e0a5a86fc25910f143261bc906189da05a2430c25b10c13f3627690c89e7b016c5b84e9984563a641164e4fa10e09dc6aa8f450362393a57dce7b01de03a4670448b83ba33121f8c48b15f60fc279aca9706de27ba795ce7b0e8e4182198c33108e533560578cd49e3f1534795442f8be23cf205fc0bf085d0b8e79a8f1e84930b8c1244617828e11b407c42a38c2e0a8a694cfcd1a511f2600f87c885a30b4479d45ab8b8216aa455c6051155258e13a8962948708d45214cd5814633525dbce81176d0fbe05c83ee991b180c6464bed87a22fb2290c4070a4100060a880009fcb3d347f241018c2a040255bcab7218d434e0208e20940f17cc347491386820cfc4898105140d3e9e31085f921a6237a6efc5f90bea17ec19c8ddf0b293e5e7cb83cb015a03fc7d3436b8e3601041b54f6f8c0a03cc7b750dd8c420ddc22584d302d1436e79887b0a1b30d0448950d78c0a112c1f280eb13614356740827701d62efa7b4c0a11ed1434e1bc85949daf3b5c22989b0a19f0bec8564a37820a28da798c34d1e0537a66ea8de91e61158626b8560a097399c86742c98592412a6c1c4dd1d0a3a242268d831f2e0d341e550d1899224aa2b0c4530a461582462c4bd099228e2257c4c1095e23127f1c5bd153523be13788f090b7300c08b8b66825330b43aa81291fc602c23f4c85b11dd0c363f4830c9493132452450cf9e2a12920b1c16301fd4336310837709a6432e22590a0a19317ec13d8168a18f0a5c07688dea18705ac0b384a48b8b102c2e24901852e41dc48043a18a460e8285ac5b71c8d429e1a982791e052efe3018bbe9c3b141470e508f8c8226ca7f5ced11fd542167c980f69fcf0d4c7f34e598c4e3bca520ce591e2a1d4a266c4c9099a290283dc4d71cb2360c1e550618a9e15447815039815e0e12812c4911cf93fae0e68241044d3f9e2a68361147d3f5e06884408a53112c26885289f9718947e54f2b8a9e3caa7e9c10d056d35d66ba8f9293b70d344ed4fc38a0a18d27e0c021001a06da7d3cb8d082e3e5a7d2c77105653e8e13a8e3b1fee0ad27cfc275056d3e5e22685071edb387406d85009ed73fdc7a7d0ab0571288e41a888700f2288a522c603089a17f251fc6030f5e3772186ca45147d0c2e185830d01611ffe00687fe9e0703cc78141658a5e0594280477784fa1ddc1754f3d8bee164425349cf897a273a787c1770161128e4b19087020e128a3a9c5230ea53c0e07580229c6f113c71b4efd8c86374a766c0d905713b0e4fa8fb2973f01e45cf4eb7886e3cf2739c4551361393e06d80f69b3b05746ce817a8743112c28683a099db13447d243a189a20e82502c19f0af9127e252849f06f209aa4aec63f13d123de287876e91cf3adc50242f385e623dc1798e7312b90bce83082f311ce244201dc03b03712f060cb82008dd7390c386465d8cba2432373c6eb0dce3b325dfc44b13612ef62fd8e8c974318cc1164b098136393a2c0c5890b0240923b0cba1053604541e9c3d30ec20f441e78bbc8ec333b41ea8bbe85370a6c3b083cf07aa2c221e9cbc11a020f4c6774ec198022f640f18b149d4b089c717822a8d1f17dc2fd90a6811f031404740038006) (ReplayFast.packedGroup 6 0x18140bb8267015e288627485a50b4e153407b801f1f26239c6ad86b8862f181418b4a158b4e06b472587ab015e029c6fa406b9b6601aa508c1e703ca077c61f4a0f83ae2cec1058afe941b2cc459c8afd164e2cd4597857b217116a65998b390b522ca2504cb31166a0e24597406b80d6425c14b85fb1aaa139429d89f38a6e395c27e49e38c7a24324bdc97b169127766aa8e3b139b09446dc49c9a04e27224dec1e503be312c61e85a9188d01ae0358597137a01ac30d8d851143139429b853b1141272649489d6914306ac45080f6937b0a5448049ad8a36263631e864913d925ee5a18389168925d670686f796ca16a45a8406b80d618142d18573035a15c437b80cf1c56099c05580af02f60e0c49d8d871fe234ec4bd46f79c9e181418e86f71fda25d42e38d9d125234ec1c1897b8d7224944bd811b022a30c24bdcb9502322c8a4bac4e5127714ec31a492783be04de09b8397072232a209bc137195d1dfe63f877f191124965f88a20924741345a3491b969e08f45a04917939218f44e64879822a21e458c491595fa075c57f4879872e0e3461147ff9b3a0c723d5c0d31ca119be31e8a3083831dac5ba839719e901660e080590cde2dba3cec4cb097629823b5cd0b1a0216a465f466d8cda2dbc1c78b6a8cdb0e4c3d5411f86ba10ea080c5b31c8d025e04b84a91b0e425c6c28ff10be6186c33685c71b6604043ce8bf1023d04066d985a30ae6406421d86b91aba0e0a04bc101012e1dac6c2861b0b8e343c5f8879c8edf17346ea817a8ed7040443c87ff0b8e1e745f8876b0ede0c746ae9071019e0e0c688817b19fe056c2408c108edf1bdc3b7479d93d2280c4ef8dc10f391dbe7f88c111aba41c468883830d4b120467f451b927627a2080c4df0cd9025e3028097212e36142f989dd1a81025e08086a50c3636cc04b8915063a357483880cf1bea05ec04f80ab1baa056c1cf82671f3e1fec7898d4f187611b4724876f0ec2283450a84291a11025e352861b1b661f9c3028915063a357483880cf1bea05ec04f80ab1baa056c1cf82671f3e1fec3478f131c12353c61d80970e0604142368e490ede1d84491851b122d1fee6cc8dcd0ff60a5a48ac6a50fff186c3f3859710e61ffc6ce47e78c0a1f9a3ffc6051c7641d413a83090ffe42ac15c81a508ce03ac2c08d5306fa244e2c282a88f0719244a046a58d4a0c74067817b0156214413346a58f061bdc6ce410190f204043524879863a41c4067817b02b22e32080c6050202186c43c87e79d0209dc1cf87e690f3186c2cb88730c0a367471d82750ffe06947198f0290e721cc6ce8c8d1aa921ce71d827506123daa080c10110a3274c2d141018dee04043c1cd5508da28246f046f79c7609d430f830706123b2c7a746a594be18fc53d4101837a3fc44948383020115562fc8338873f154c2aa8f0282030e7c0828bfb180e0dbc080439f91e2253442a836f03e232f2080c98d111101ae03584a90ba6361c7f88d850c36278c2e38db30202370408fcc11022e2dd2080c101137a2dd2080c5bd1b4617042568a6e80d7047c035810111cd0c5e4b186231f250a1651d8105125905465298cf08203047c03584e91b663cf2035c101050a306c14281010d4a165c37b844900d609dc0a8890080d733841428101073e33847f8828502021a942cb861b1b661bdc2248105162a01ac0a8c8f70c7a273478b89f280d7011c6c28ce10a62181448085fb04f605dc0b7853b0a7e14dc5e08fe11bc2302c6078bfb179a16e41fe80bd02a201ac1e6842b0d9a19841178231062e099c3fe87828def18f44ec46a582020a146708ff10b8e2fc4608839f020a306a1cfc63d1221040667082850d4a04042cb8ff1073e18f43ba8a6a873f36cc2248703020a117c43c4101850a1a9467085a3210e073c0bb8063014e04041cf86f682031d5c08281008d4b33847f886a50b2e36cc43988f7120209dc428487386c61c0c492891300b62da2428cff110a225d451a887304b62812428c703020a18f449746a58b4621444d78e4f0d4a40d243cc63d12911a9608286a490a3171c52589ad18211d5e3ab8ee88def284448a439f80b60e7c59f81c3141d040677486db0dee0404508891a8dcb1b9436a470380b62c52352c92711d2214408087030d490a166708285121a277c51b89d4850b338451c828500b621e43ba8a6690f3421c4d78e4f10f208044bd817703e2018c5a9477586822dcc3ba428599c20a1451cca391fe224ac082805b1b662c52525c5c71b46304251bcf231dd10a1602d8f251dd1047e51b8ebf050a13946c290970c36171c08f8bf11a1d28de75f828509ca361484b861b0b8e047c6878a219b82280a49fc105127d27be2118a2c937b0e641c98cf51eca33fa02cc05907122da249dc63f140524a60578db68547151c2dd82a2819b3e6c1544013937a004c06647f5852e00fc0c145918b220ae2009c01310251e7628d90711a21004e2cd8ba50f3a12a46c390971b0a16747f88c350be61fd44948951002629ca494c59b174a1e7425490970b3a36142f9803f1b0e30d47f889290d4203ac4f784b7127614347468edd069a0eb42dc8ffd034a05dc7988d53176e0b1a494cff1125212c44f747f5895229b43fa84b1096e292c54286a10f62143479890211db91e765d2859b0f3a28846c38ff10b8e))) (q (ReplayFast.packedGroup 6 0x3c0c2d285f90bea112c1bc831d019a0b945c649cb852e272c4f1c1ad0b4d272e07580f300d611c45df85a4894709d430284ed0945272631088d10b2901560208054914327cc450443f882210fa4dfc2410ff9249e2c1884e924b06a42a68eb6923702b46d2490f88e618cc2bb466d82ea1392035c06b02ea01ac33680f109c919b6035866d212e243c2b88911828e3782487ce650cd921ce6158c21163d1f3e3028f871d7d19b603585a982ea3afa184cff70611109e50089cb084e27aa0e5ca39039501ae6d9806a86a33eec15941498cda1f3a04bc0cf1c550246213890a80d7025c71d806b029211c414b8873214e02442868edd04f23c0c1a885b889d726f427581e10b5121ce04880971aaa01ac14b85fb1d1a14dc39cce5717191bde4e48b3e89d71bdc5af4097829201ac04b84eb08e221cc035809708de18146a044eb812e15cc035809708de0ce66c385a6812f01ac0488097067111c67408f0886733a342f98d850a1a0ce21edc2db058a243a1b3cd971d9e0c7204bc06b0122143404b87388673169c04bc5711db902460358367052e09e40a48e3b1aaa3c247818091214e11c41a88be081230d9c14b85fb00d6024484b84730c661c9a048c367052e17ec2fc806b04f203cc0a48e3b1aaa3c2478184eb0c0a11b431a8339012e08047f88d5d07b616e404885970706073c43c886f14422e7408a8b0090f304dc43c81d714110f6e1b382970bf617e40358279029238ec6aa8f091e061814236863506720f6c6a7876f9b420fb21edc36700d613ac79585a3052e09e471d85fb0bf218142fa876f13ad0ce621d8dc307b6103c19c436786ce299403548519d020b1a1b3c3670b451e764f1891086cf0d9c428857314a106163ce818490e706a41a98f0290a30d9c742806a86cf052403584eb0c36165c1b3887306390e7e09b81db124e2d745b0838916b50d9e510814980d60d9c0a48851212e16920a4c06b06ce05242868b91073e24920a4c06b06ce0a5c0a485b50b6e249448d831d1a3209241124925a12e169a48dc367052e09e471d806b1b9a097c237891b00ea353c6ef8f0292370d9c03584eb012e11bc0a4821901e616dc823829704f238ec6e6826108763fc4102831b02f61dbc0a5829a812f189c035809700250a6e48e81d703ca2d2457f8b1112362d1c14d83f9211602e4024870e923b03ec48e85a9937a16a20a4c29704f217d42fd8d550c0a3f440a48227147238220a4c29701e617e41309047029239ec3f3c7350b4d0d9e1b381ad0b451b7e49286de873f137c4df4367835a01ac1b3873914a10d9e0d68a511496294c3f385b700d606ac0d68b99034a40143d788ab0f560d9c193839f09d61dbc78947e780d6181474787e694a7292c0d6806b14a618cc18e815d14ce29b465385a694db1ce40354a6783560694302817b012a0e7c3d7829508e617f430d84ea94a701ac3028e8f14961f9e0d287e7035a29463e985a68fcf01ac275861b063a28e46ae815d0fbe08a43f38fb48f3b2a3c3ce4a4b80d6087c0d685a70c36361451ac46d1bc1285650a8c99022e2f9a50ac11b022a2fca4f9c9f316920e6465549f387360e545a149dd801a0e024ebcf130552373418e49178ec2245a3e7ccfb0f9e2dc24e4cc930722325a48cd0d9123125ee59b8c77072231ca1b4c04106d125d66ae8b2120da0f2c28148a191422d2a49dc03f1aa217f45c0854f036d22866568397196520462b988108f3331045d7820b190112be3cc81db03ba12ba3ccc79919722ed4669479983be25d21ecc79907b2076c0ef8b6287b32d2c0f38c8a842f2fd460b8c0f0542326a035cdb300d504de09b897a80d701ac10b83d9212e204a274c0af013a24a478343d987b2085c3028d41097f15c42828edc87b301ac274821707b2169c2b981b101ee007c25f44e9842e36142f9803f01ee036c00f8d5d20e23d0428143d987b227ea10bc4e5042e434c14b8d550bf613a42d1893b100113a64e4821709d2388400682970bf238ec27288a1063a05dc3fd89d69393085c7108039052e17ec6aa908709ca3f4449dc63313e5228610b84e91c42003414b85f50bf217ec6aa8e3b0c0a27744e4421789ca181410b85711275085e2748217114218ac50a87ab09ca24042d185f904f206dc0068a35063a05dc4ebc2671c5602bc4eb4a3584ee17e42fd84e90c0a27344e44a15a0ea09d415c82b7210e06dc2cb8fb0923b1d8448e481190220da23d5cd991b360c72035cdb300d5174e00f800d01ed0b26321863b12b20b2453d43178b164222035c06b1eea189c2d2854d09d2174c4d783171c9e285414b8e210f5617ec13d800d00821c9c8758633146a0a5c2fa85fb0c0a288418e902705b61e6251cc09b015605ea10bcff104ea1fd20fec21703f928de2078df4897f35744ff837d0d710c2613a8623056a0c2413a86231e9d01ae6d9806b0b4e16943028a15052e35542fd85f504f61eac71084e9135e00340208bc1100243ac31984bf146b15047f08f63209d12fe71080390082174c27484bf1443033c436cdd702f512fe5d5886d10ea21fc25f88708f570a5c2fa85fb0a9a181471089af000e00340208ded21d61eac18e8df70551285603585a50b4e15343028573035a15c40d88a151c9e0c5c51a831d1252288251acd3b13fd285603585a7035a06c42b98a151d7e) (q (ReplayFast.packedGroup 6 0x23413b8e730bfa18742d2408d88e200a402a8ab7001a05bc3af809102e20234010831d1ae20bc40358dc9087618142cb87b70c3a3f7c2a785fd052a051c6f0856f1252358c0d881c105ca3c54066863f02c5070636f886f161a2e7408a8bc2836310ec0f382e51e2a033419b409180aa05bc6f5847100522adc01081fb0ebe10ec0358ed30c0a165c3db861d1fbe153c2fe82951a7a3724724831b027e3a742b782a309123c540d886df138e02443c58c4d03b22dd20d8cbcf087607040d8829b0f1631343b581d9164a25a20d8c163036210a427641c1866e36ac0e0829b923a26f4507829a866f1d8450b42a3887626b443c8058812310ec04884ea83cf279c4f4896b1216279416282a283632a9c4a8888d058a070c3cc416f88e200a402a8ab700d61edc07885a5003e188486441638ec228aa02ac029025e00a40b180ed01e2039c14b805508e201ac30285a70c3a3b4c18e8e1b02da05c40a3814512e237840b78b810b461eac24289cd139105be19b83ed0b71058e13b805508e200a403585a3063a05c48148929024e03b47d3405588e201546cc802900d618140b780e701da06dc0c685a71da6213c2d18163139105be14a805482c705c4715405580520a5c2fa85fb01da11c40358605137e274c2d14029805201ac02a8e3b20ea058c31282750c0a23dc0d6816f12c61fd422b8715094642720b7cf6f19d9058e0148163063a01ac02a862504ea41d471d860502de0ae40c381b11f62153464390848363015471d806b0c4a09d4014816f1fee0ae20b7c06b1c76189413a90750c0a1fd42258ced0f6635442b681b682c701ac02a862504ea38ec014831b02de058c7058ced11ee06b47b741638c4a09d483a8e3b0c0a258c84287f5002e0ae4767854d085e06c42938d3680ab00a40358f0100aa278c02a803f052a11c4014806b02c60e7c78085a482c73c042d3409782c63a2a02acd55005201ac72b8e8a805301ac30280550c3a18b4014907504ea421c84287f51f161afc15c402980d6015431684af135e00a4020881121a500a602a84af00d618b44d7802910a21edc04b85b30c3a1814400856903ce17f2257c5a3005301ac02a8097005212ba276c4eb1a1112be2cb862d1202079e13b8a210ffd015602a8e3b13c601ac02a90751c76025c31282750c0a079c0d887f509da42120f3c605089603ac6a8893b0e8e06da0d8c27512010336257877f0f16079c49140558b4a025c066805500e601bc7408f09202a06c202ac06b09de025c02a803f052a169c1cfc6051249033604b80cd09de28dc32e859504d60e7c044803f0b960fb232ec00700de01d47408f0907da1e0438f45cb864e1c7c1bf81ad1bd50e7e03582970bf617d41cf459589de033404b806b0c0a18841bd8df500aa022401f82950b2a06b470d906e8b2b0a5431085951201015614b805521d6169a2cac2950c0a1edc49d85fd01b213b62768f1e8b2337ac6fa44ef8b2213bc2d245919d023c243c085a689df01ac0668591052e00fc84384ee8b2301ac3108fcc89df188421b84ed214106c674081b11e110d9e14a8e42819b025c2d2806b139603320d8c5b71db1033679585a6812f01ac30280971c7641d413a8625019a18b484287f5057216141b340cd80d6025c312827520ea18140668e43036213bc7d684ed210a1fd46a644ef80d6025c83a80cd03621894251c2750c0a42143fa8590836309d43d980eb1796169a066c5a500d6025c83a80cd04ea1fea066c0f7002e128a04bc06b0c0a033430e862d012e13bc2ca85a3036215a4842459580d63b4c24484850c5a10ec3028597124e0de41b182771472367418e80891442033c10f897489df01ac7698489092218b46aa8e21001a1f5c6ae837f0b2e163c3ff806b0c5a388401c90d308760c6c0e5865d01f60b141ed84ef03b23e42277cc9d191e2ebc6488c9b0c723ee21edcc0b19c60a8464b41cb8876072c02d870316ce2cfc15083da839713ac02d82c5122a072c5a181d7165d13ae45081e503be3122048c2c5121a024448443db96d22c145b781cb87aa246204bc0cd00d618b421d81cb0f56025c18e8d5d147205746e487df007e3f5407b801f07960b9448b40978f5601ac30e862d0c0a025c4d7825f04c2087c0d583630b46114c1ed8535094d0f6e71887f51bbe237a04bc06b0c3a181477080970b4606c43db85690ae215cc2fe8de104f6237c7e284ef1b8e129a04bc7ab0c3a18b42cb89010bf2025c2ca41cb819a01ac316843b1aaa421c71090d3001a00e40e583db0b46310c6ae82010796246c51c8dc90b960b944e384eb0f85246e035862d21a6168c6218a2087b70a5c2fc85fb0c5a421c6aa861d0c0a275c3ff829704f617ec30e82451bd10e7e2768e21001a3eb41bf891b094103362d280cd00d618142d3854d073e00fc14a81a9035a3b8475b439f8c0a01ac31080cd052e17ec4df839f07b5228659a81d716910f6e21d84ed12ce3f5445083db1eb922864508cc103ae077c59b439f873e16924e9c0971f4d0e7e066806b01e643541cf89cb852a1fee87185a6873f169c14b827900d60e7c1bc8f030f023c221cfc2970bf203ac03586210ff6112c0b4859513a6025a172c39f00b103362d2806b0c42033430284ed12ce3f542d38c430a9a11c47c987b702d2163c1ec40cd9dd6272c13c806b0c0a) (ReplayFast.packedGroup 6 0xb6c00982c98c4e232c13d8ef2811f023c7cc41cb8c86072a047c1f305b6023a152c1c3149d09ee2ee8e4d0c51023e04780130c8609ec44e8f7f21a218a438c86910dae0a9213dc08f1cb2004c321903f0c1a3bdc34c871d1de9023e7cc850d011e137416c826d9fe20b22047c50d17220b6c32180130c020c140479051008a15347bf826d0d321c74314827b07ca18846c5426d84da0f2c0ce82928797209445b88b300f21d8a182c3050c8601146d987c305e616342c790cb04f50c160098643008a3dfc2868eb30c0212a426886290e3236cc348826d0c6a0c742b78fed02ee14fc70983050f863c840ce858f121a24c45ef8c68860b227446481051d810bce6338b7103c6333a161cf491f2d0a9677b828d1b8a24aa14dc9ed084a2872142c64304f7133c25e89de84f30cdc179836f0fd109b642382c310a9071676881c51d49080e182808b0136080a01ec63b0079004e0098eb3069e00a201ec4c9007908560148eb283e705d4759401380263acc0e0c6270b5103fe31d84cf09922762022c6270b49004e71d8012807b190c52b40139aaa00f43138013014e3afa01ec4711d65004e16d8013007a190c31d80ff145e070431d81f3125e011426485db0e8507ce30681e78c763bcc264879e838318ec1718949144620d43068a490c521c6433b813b02463a2a07fc013007a3ad401485550b4100f675a86430c762564321863b145e004c01e86df0052421c0e7901f0c8618ec7798ebf155e224c41e84d7099215f201ec02909a6079c14b4013852e17ec136827904f603fc3cc80130cc600f41e582c5126620a442b89210ba224b201ec63f007a0704087863d0c26130410a828503e6215c490865d033e0d0c7b3428589ce1f6c29385af14b507ce1428831142621ec2ca819f00f23d9c23185e103e63872142c2850daa3ba2142c69b05360a9210ac82f141621d41428789033e01e434e8bdb172e1a148068d47042a2f4c0ee8b0e8983291c53484c11d563ba20e0c63d0c6e070201ec8f3131225dc4be885d12e6067c1a1810f0ed6041401e8bdc8cbb1afc49644a38a0a13f21e5c2c5128d004e07f87390f320a5c13d8279021e1dfc0148599039e004c100863d0cba128c1de83ca8e7303fc14b87390efd1e6607f829704f2080480f8ff10f311e067e38c5c81ff03fc33187808f3f190c52b874318391e0616d87808cc70a5c75a80290bf609e486d8ebe81ff0a5c13d82790bf217ec75980290cc615dc31987391c42003407f473984f200a421490710e711e6641f8a31112a117c7d0807917351e2651d90cf12591e0631d8607139e3bcc3218c1d0e86374a3bfc30f04ca1b94482895f19891dae479882d131225f442e8973020a067c03c8b968ec7016c582465d9552171c32e87631f4207c46c847639906314c0ec8b568e8f12f453d45578e36155a1fac43107e9116622c88aa8e3f161484247158c0a379a381c04f168a07545ae46e59aca27046b286e48dcf1b9c77145579aa2155a372c25b10cd16562ca8a3a8dbf166401440138026254a35fcee9126519764c788f312fa25dc4c98f730dca3ba2009c2c5002519360e78c3520391876321892a8b970a5c0d28f028b2b0d0c50943cb8796264a2bec07903862ec22b4c25b0af9156e0798bbe8aab03ac86e4527927e29821e5c89105362acc0f88bfc81ff3db41e58f63015a03fc27e4127824e28b2277c4ef0c96193453f44ef935219244d944a1804610dc06c84a086a30d4417544ed8a8615fa275c3431cd2156a260c989128e42b453444af85d2415c18a44a3918a3e22241c46f085d074e05781d288bf29f4082895a885f174c1b44185895238fc0c2442981e60a8a213c0af1e191066749855c873f17ec2aa4339813602742e74337a0a623f417d88eb12c10c16824822685ef18f484742e592f223ec17a82f711d10b1e3a081f10f11046650d8426822b045408c885a85471ebc86d429f8c961904501429b92ae041453c411b920e18f44814115982a2dec08a8ce48233046408d8b1683cf17e42fd90a7121d072e52b84c11525070652a848312ad06c654084c3148d05be2dd8fe282c73ebc27e412786862952066c63f127901ae1828c2c80ab17d42fd84a10752129a014cdb300aa38ec0cd806b0c4a00a4078827520ea181406681ad1c36049c03a80950146397c83185a71da612a42d181630f361ea43cf87630f59058e3028275124e01d403781630b0a0b4c24984470ec21f043dc845f0f79058e31282b506360b92093c05504ea01ac01486051c7603340d680910d8e168a066c02900aa38ec30280cd0ae23a72066c05520ea38ec76f805520ea09d40358625005218140738e3b1276381c2fb82b909260ce202ac02902ea00a40358055019a03c40d680e70b6a310c3c087b7052e431c19385f512224182066c055005201ac30285a701e23b4c581843b06c60334039806f012a027c05080a31d020b1c7188d3902c6049c11282e5052a249a093c02900aa1814581843b01e20d8c0668e3102c6025404f80a3014234e4037831b024e087c74e416380ea01bc3b0879a824f0d8c0e540cd805201ac2d380f100aa181458183630c3a0244010801f001a11542d188d106f2275c7e2841902da05c40938d3706390246863808d834a0a7a02ac05508e200a455b854f001a007c03587b70c0a))))) (q (q (q (ReplayFast.packedGroup 6 0x37ac2c88e3d1bde2594159848d0922142c74e84fb09fa15bc1e08141059e23740eb8137116a114445841d783ae077c5064199820205c46c3816301da1674272816d0c3e17fc18e830701623a74583852b0aca06620b1c1011b0e145426a83cb02da058a080c0f9086e0f2c08082c2886f18dc6c342d98b7e2a7a076c1f901bf03b416d80df104618f440b40ed8ed61cf413a86050eea116416c851101ce03b476b41b781da039c71d862304ea18147e08b93036e381c79482b502ea04243118b81092e3a8c128813f1c4d0b6622c87750ed61cf413a80df0ab2171471d81ab034a10dc34787f505b2169a347ce3b034a06ac3c245c588b21dd43b5873d04ea1564480827521ad11663ba86230e7a15642e28e3b01ce03b434781a508b117163ba877f0f121cf413a86231c7606ac38f85c48f131cf43bf8e3b035609d43ba85c5038e037c3b585590f0b0a8c2d3477f8e7a09d42ac877f12011c7e302871e8eff1dd439e82750ab238ec2e280f31c0d10e621c8f0e8eeb037c3b7c5590b41156e075855a8b8b188c2e2476b81be3afa3b1c2cf0eb11d1e6bb813c8e7f37c418e473d81be1ce616788ca8cc70b3c4704569859e233a06fc0df0142027c00b80190c3e15a413a8e810dae198c780810d06260ada331c0190dae3ab206fc61f0bfe15643318f011b0a138c26f856904ea19dc39e80df00520b5439f87470e711cfe4328747033e27f44d2473d8cc6187c6c284df0ad2138c39f45698e3a198c30f8d8509c6141426f84a90ad21cd439e82cf11ba15143ba8d6f115d15a6331861f1b0a138c1e584df1e021cf4167856906a222cc4fe88c88ad312a446e87750ec6210c2b488a281bf037c0768e3b1ca606945d147638342067c421467784ea19dc33981a51c751cfe01489a08e7b1cf439f47478c7a192c43289a7133a067c4fe47438c3e361426f80f88e7f0b3c45f473d8c7a0b3c46140df8c3e361426f80de8e3b23b431e86be8cc7198c32e8e3b034a1c7239cc2d513351c7640386d784ea187c0148ba50b3619ca35fc2cf05aa22b21a8c19f06a119de13a868f0ced1a6e7d98d971d960adc055810c8d1f09d471d80ed01ce381c7d94681a1060b5416788a68cef421c339c6731f623b347d94673856e0ad479690aa8cc7201c30f85590cba09d471d802920ee3fdc5d28fb283c307845088b2b164d07860f081d703ca2cf232ec2cf119918de2d184e101f118764cb863d1325184e526863d149d121e1408fc8879709f418084871e3908a6114822d03120f2a1abc4d301de0d5a306cf8f1ea5178626f8d868bbf187c2ff85f70bf63b0a0ccc26b033117567be84628ba3233c3f088c08233046454889ef1401171679480d91f6516be6bc88dc8b5740cc05445a984ea005c04f8f691fa5037e31182750c0a258c3fa80df1e520adc2c4858f122516567b485850ce516361898f388b030c0439f435793b6372a041c51701060d5a296c355170113d60d088dc86ab008473a41e785b6079a182c8f7120109ee7718e971295079e75986271d7e079c18288f704f50c167cc827b0052079c7ab8355060a14b21aac43506aa17543d884f50edd14b63138ef306221324296427b9eae09ec2c0902b2089160639e827b83ce09ec30185810b6e3a3a2c0c9ab1eae18ec32189591cf2224a13dcf57135640ac30e827b0c8643422aacef309920b221d0cd2f0f6109b633d813a83cf3e6475982db03ce155401484dd074209b22aac63b0aaa26aa2bec27111dd1556321862712b240ac40941c183823a62231c34308c5149e3138eb505b60b42273c63b0c861d1a267d011200211ca262c4d1148113062838b6c897b0afc2ef44b98c461602253c45320f511c611e85c488a3183c2d5444589ce2bd2168c451088a189c409854505a111467cc89ab1c76114407881e7088911464d5802908a235546c144519356111471d81e78c4e190c7bf81e6888b00f477e43518342211a182c6431efd0b661bb84d714790a161a185628457131477941998f0a114c0cc4203820e42720e2c1c51fd5080605c8680838300e410141998556129a0c2c0af1b1900f601e8eb282c7113472b8162807b070401e408f8bee3c6201ec03d1f3101163128350807b011401e8359011e12a4742403d807a023e022808f0026180418283590a1a0b643d885990be617dc2fd8451030a03d40058fb11d850616022830506b21ec42fb8eb9011e0c746f58dd91dc23c3c120896481ff0d841a98b8a808b03fc0cc8515008a023c31381750f4a2a3c0c2836106a603a45c5419981fe0114254808f0c4e06643d28a8f089616942a68445121d06660228013011e03fc14283e519da11c407a8017088905868088f0481ff03fc022c6271d7e05d40cc808f008a15340b082611d722f4418285b5045601cc2a68eb90c46207c1a98200833307040cc444586c20d4c311854d040320345224199808a15340b085b5045a2e1c75c41618c4e3afc300808f008a15340b08305002606540cc8ced0c4e18ec32188cb0622239c53d899504e212e20ccc08f0a9a066477f8fe6833309fc0cc41bd9d6e008c2fd8379094d065631181bd088a08040ff8d33178206540578ea3205e125c34741618c4609f41808e9b1e3a11143c28161205d10962259011084911c61f2844b09a210967a48fcb01e90f2e1808fb4860b) (q (ReplayFast.packedGroup 6 0x2eba072c0d1192e32742eb823504a6326c02483ff0166027457080670cce11c43718c8f0b8609243c58ec701ca0782386c0d1192e0e5c381c0c9167d00360688c970dae0e1c04e8733091232441be8397001a017c59f46d7870e034464b86f719260e247de8c908d4b092c64046a3874e1c3203fc07f00fa08240998ec519011a7e59f8c970dee0e5c71a8c908d3b00440f38b84845308a418e44318b3600a2009c7d500250aee40682ba87e3145c5c840838b6e10c404183f08d371d1c7bd468f84e639dc17d86a30d3e3602344ced11f4919de556863d156110de30f80290d02166c21b86768d032e9401446739a221a94608466f99ce337c23d8ce485ef09dc17b465d8ae60d8a0a8c46f1f55043e1c381511eca0e04805801f021e21ca31bc00b1c59160630085a0808b0c0413e80450b011836306885303422122306c853110917de28d802900220b3c44c416b82d61fc228dc01121190b060d69096853f280c85d829f133600a4459851b121a0a9c16089f08a3717dc1e5896c858340ac4fd42a7854e183445942a794060b04153895c85830044160890c854f146c4b682a713aa3c0460f8f59121a0f2c73745e19afe19ac08e42a794063c0460f86110bc2137c7f8890d1b0a165c16081050be627dc6d98b151d1a40640e182a7142a15cc4358d190599146e50182710a3617dc780890d183e0b0417d8d810d3a1a4477b42a784de070c1538f208c1b00a473745f794060044473829f0c7e266c4f480290bc23c0445989d51ae6307a16fc2fb05bd177e12d85cd833a1a222e2c97b18e20e6c1c78b308773001c85e41cb8396296214ec3b9053a0a845d740e58bfa35440728dfc8b53030c78d458d87aa0e2432c86b30d760c8439183490af21dba0f0c1e10f85161609781fe83bf18040ef456986ee188485043f987f2328c3cb43f987f20f3c38341b78712424a027c1b7009e15a40ea870308fe2c422b4cb3108fe2c3a027c04f03c607743ee456580f63de20dbc1b708fe2f5c5f28b128ab7087c13242d7881e370a0d8c1b110c22692069c2651c72034c16b452b815e3792257c02909270a7c8734459a16e0e0a17bc4af04861d52171c71721450b5e057906a859b063c6228224858f200c6e141df8b6634aa0dbc70318ad06c612e90de82a30e0c1c0809d113504063d1815081db102c2048cfc81bf107c6ff40a1a00620ea028c2c71015004606f805101da02842cc801101da001c04a809f01be0144050810104ea188c2d4854d0c023a7c74081df092606c40c08e3b092e35242b985711a761ae416b87b483630b6c3c941018142165c06f40a184ea004405180a1013e025400b87c51ed21c42076c0510022037c166859700a20044166809f012a03b4780818081db014400882cd012a028c04f80a10f8a037c30087cd0c1a177c0808f370625014600880df00a2165c36f80ec80a3037c008801700a200a40d8817512c613742868a5d1db906c6028801100321b5c16d87e480a3004402880ed85b61d8a028c051002202540038d490146027c05087c500e23c7406f806f003218b407685b508b23f42076c0950146028404f87c5000e006413381b303c101460088017000e014400880a3013e025405087c50f9a01d4038898b0a5e140a06fc01101be0b543c680df0022006407686d705b61fba076c0df00220b3c3a840118aca004407681b10a9a278471d41b1802203b413a86050aca1b1c295803f036e037c07681b10aca004413a855b05ee14ac01f82e30c0a41dc1328e0711a23ca4249859b1b6615a426383d8836306c40768565002209d483a8e3b0c0a1b1c0dbc1a51d6e008c2c28140836303b42b2801104ea156c01483770b3641d471d86050c4a037c38a8ff71f4624042fb8f291e2206dc2498dbb0b9a37ac6a483d911fe06c22b2c0ed0aca00442958361807e06a41b089e08acb159400880df1e160b8a2b4c2d51331159600880ed00520ace5d285a0826f15cc71d4011826e004415985971d690ace06f813705650bde16a899e85670bdc16a89b6826f004407680290b320b6c07680df002200a42cd8aa080230b6c00840e782ea1f6a008c0ed002238ec09b85711c7609d4073869b0c3e1f3a09bce3b04ea039c34d861f026d004615980ed002214ac2b886051f863afa295ce3b01d9121e0d68e3a85670044076861f04ea19cc0d48e3a802303b400880df05660b8e16d82d513690ace13a861f0cee03ac34d8e3a802303b4159802900221682159c0ed1c760acc0d280df0dae0b8a159c02904ea037c480843705c504062f8808e81db197407680110e7103b624382b301da197406f810108a318042da8fc28567037c2cb84510c7a0aca243c5a501da168c32e88190e86197222cc1411d4d114616788d2886f13846c343c19da23ec417443618c0217dc2a782038c4a203410180228587041c0a08dad039906be2da81af06c21c9a0d3c5b50aa2069c2bb42b3859e235a080c2db0201077e7df858c8283189424340ed85b61c7407681410c7a198a0ebc3590f6103b607681750e8603b20ccc4d1201d058e3378a2c826f037c55040ed85b603b42b48649026d050616788e4826f03b43314101859e2352076c6810202165c0764101820239c475381b50ae228d46c341018202058c076859d0b8e361c272816d0bfe037c58e81710332) (ReplayFast.packedGroup 6 0x40c464940b3817e003403f8c911a7e2cfc0628c99142a1dc46e4862508ea03641cd8133175e009c07283a5192640c464a845300ea2b8405940e595c203941b480f108d2078469a852c818b02fc099800d00fe324469f846f018a1c840f040c587622cfc5d78c9301ca2f542d183290af22fb464a40bf801a01fc6488d3f190a02fc2eb8c9d018a0ec424180e58ae60782062c00d1a7e2cfc50a877101b2372402081831b0e112c07a827505a612e437d8e3b1dba15ac2d040bf801a01fc6488d3f167e02fc1d883a5142a056c0bd87710ea6372205fc00d00fe324469f8b3f00b60a7a054c4cd1cd501fe006807f070e0e5c0318b3e80ff2ebc1ea833b08420314054807f1c4a02fa03fc07f167e011c1ea80b900ce2b847128c8f01ca081472a865f0cae1b4c383853105c6042c6f8814b02be056c6d48c9b17ce285411b854b0432324c31a83a90052185a085c25f040a395432a8c8f00fe2b840b68d37021608dc10c8e9c8217323c05c8067001a198432d8153029e326c5f38c33082e2c1c7dd40e59c4a323c03f8b3f008e02e4033800d01ca04cc3df86550d5a042a072ce25191e01fc59f804707aa02e4033800d01ca1b3c36686c30217099c117823f048a198432d8c81193a053c64d8745186613e464a40e58e0e14c443640bf991e01c403980751e9a30cc64083ed05ba1df2054c0c5167e2ebc64280e50d66031459f8c85175e03940f186bb008e0f54016833b00ce108405f8073000e005c03a8c81192a0fb410483230f3602a410083471926130c1d48c9881cb0f5432c86d10dde0fa468d8205041231043528c9c817f321459f804707aa00b419d806715c21aec0f081e3007e03940548c93021637243b88625017e125c2488d5109420d9c5f4410b808e2b845f38a150752042c5218c9d2162419c18f84550666213c2478349052a1564296410b82aa040c64d8489183d02a619083fb06e602a45f783490c2a117423a854301ee1dc4748813f17ce1be4619814d148613b2072c047003e035406c80db17ce2854619814d148632748588c9306420fec1b98bef069218542a4841909d903165d7800d00c60ef41d58c990ca2324a04cc66b024101fe1ff83fd193a2dfc64d400d8132026c04e87df175e032459f802700fe17d42fd800d01a2325c04a8ae101ba0314072818b052a2e0418f81b9036615642b9820519220f5472a82470691039606480cf03c1031606780c9007e0782060c3d50b621efa040c081142902fe244849914290206733827d1cad01fe12480c9167e020464c807f01a2325c04c80bf192228543288c93093242aa05fc095013a01fc04d87f701922cfc040809915c2285485580d90936125438d80b397020782040c0c901862ebc0408c9300fe003404e809b012a2cfc3fb80bf03c202cc64880c1192a1eec23a84008167066c04a809d01361fdc64280d1192e009c00683210166196432f86bb0d661b4c5f787230692346c30a84ed1d263a5a059c095013a026c3fb8c8501a2325c05986ef04b606dc36886bb0f7611d45f740c186520ec42b98bd4817f0f340618baf01a2325c1ea8c9100fe0f447f98c94810301fc04e8ae109120ea418b836c80ff034464b809d15c2326c03f85331932020464983a9017e419c1c18a071aad02fe1d4848f090a1baa040c0990136027464d87df175e030464a80bf0132026c04e87df175e033c64280810132026c04e80d1192e1f7c5d780c9167e009c02380cf190a14cc64c83fd001a02cc37786590cbe1aec36981e1085a095c387851d17de0dd464885790ae60ec42d140c181a2325c0678c850132026c04e87df175e032459f83fd064a0f4406090bf0caa1ab41e140c181360206102820d041231046508c8080ff034464b8c9b001a020464980c3175e03240678b3f190a009c03f8c9501ca0954100407f81922cfc0678c8500fe034464b83fd001a02cc05f842b0d9e078432b86ef040a082435240bf81a2325c04e83cd07aa3d2c648407f993a11c4033804d01a2325c1fe800d016602645708253046a02fc36786cd0cae198432d8713019207840aa8c8f18662cfc0728be7004e3254070807f07aa042c7dd8c91055e114c6a88dfc8103326c28f82e7192a0cbc2c38baf018203146428235046232746408f770102092c0f045878b86197c369858708e1170e64d851f0e060b9c64a8471065e08d464e8f77079a095437742e781a2325c1fe85c30d9e1b0c23880d1192e08d464e879705cd170e00680d1192e02cc21583d1079e2ebc64880c5190a08d434f451f8a3e09222c3c00d01a2325c05f8c9d0b0e0ce228fc0d1192e326c1fe800d0166027403385c317ce01240aa86610cd21b34355842b07aa324428f847508fa30ec64c45c381a2325c64d83fd0166027404d80950192347459f8c85008e039464a832f0b861c4c3338c328d3f264464e4667812a07840708ae11cce3eec31284971701170e00680d1192e02cc366842b017e0f5464e82e793223242072cb3f004e011c642806701a2325c1fe800d0166026c1e882010856081410486cd03c23204389865b1d7630cc1738c8e801b034464b800d19320e6c381400d8dae034404e800d0b0e032434f400d8dae0274570800d0e1a324471a832718763d1c2bc89270b1612442428be701920394238c0cf1909039607282498186))) (q (ReplayFast.packedGroup 6 0xc8e19787d31da6361c1918345129d0c8e3e98d8706460cbc6c38ed3068b3fc408282c5096e3032197c7d31da60ca218fc7d31da60c7c194ca710c7a29ba18fc45d0fa6112418f8029212e16740cd8329065e2a1c54c830506662892197c7d30052167484b819b0c7a0cba199c3431ece118a182c0290b3a36142fa817506090cbe54d86c11dc62aaa194c63f06510c7e18f86c8865b236c31e88d886531924557432583860afc12b8000864718f44a6431f82ea233217ac2f511e10c5e0ce887681bf028c46880de862b25341b7893085ab0b1416a89028073036c72b813f0071076e18a81db1e850c5684a800086171d245b74307835a0a5a181cee311b90bde2c78c3485cf006400381b285bf150c25e81a11df50b761a2803c859b14445c842c78052167421b42bb86c215344f0400d87120032158cc350599023e2f8808e855f034421f42218c1208820a6c14d18d906f631081bc854b3f3c1fa408f8bd6023a131c043102104a67408128800b00142ae424784ea0ad415b8187048e3f9212bcc4521660c7212ac5c719a5092e324823280ab01542d242498a7e0b1a123c2770c0a0f0415682b10d8e1dda11fc52b1c5108f60d087a0846f1934049c1c3012508d60d0825d03d6424433e4233930a18f44c140c181720302118c6b51e7d088e01f90068443183c30a8a7c843332ec634420199a631ac0f18b7483ff122c5b341b98c0242920dbc1d90f29069654a8887033a235a0bdc079002a04ec33d868a80e301c4162817a80e3004403841838c7a24aa0bdc01105b6256a0bcc011059e227a0adc01105aa241a0a5cd551ad2036c01c413181e610a401081a521c9049631e894e80e318f4038412183ea0c0c176410b8c962562072c959129e16ec4aa40d784ee1592062c26305ed02fe0ae831481772dd40ee8cd281673f645ba409f8c9a0002049c2c50001022e0ae901a80fb151c2e0807c81130e947b24081833e211203ec1f104e60b7a039c1ad04c901c6162895680c70a944974047881e1a8a01cc0f901ee00fc6aa402b869e099a013c35b0ba100365f7802d07aa16aa000c001192e018c59f8027193228543b88dc90c4a00ac0068d8712ce112c66a8dc2801b00340318b3f004e28540ad80d91b9200e4023404582f200a4809403980f604fc02281308057018c59f8027142a372406c815b0002325c006802b086600e40398071027e0c2c098407380c62cfc0138a150056011e74587708073000464b80390057000464b8063167e009c50a815b00561dc46e4862501b2011c4b28cd719aa3f5c70f8ea703c1011e0318b3f004e003450a815b02f604fc0a381811b92000464b83071b62383a015c02b1c4a000464b80398a72018c59f8027142a372406c815b1466259404084a28057018c59f8027142a1dc46e4862501b2056c01c8baf016a000464b800d02f61f1c099813f191e259466b8c3319aa20147eb8c811c3e00ac7538c40804f000464b83b7001a000464b853f004e1d740bd40278002325c29f8039175e018c59f8027016a00340998047088610ec05783f7081e103420983cd0a2e324c64a807d064a195435683c50f1616141f887e680c7003403180010776325a023c001076e325a01cc1450002325c0068da7167e011c0bd853f142a346421a8038808f369c59f80470002325c0638c91029605640af815d1866326c64780691c92346464283cd07ba02ec1198c950646100c04987728003027c0448001001a01cc0bd850f011501ce044800102ba01cc0be8e49063901ce0008da700e6324c0ad8be702be326c24080890002108459f86f7142a34646d088f701f213742688c1e813f00046d08ae10002022404f82230c6a08840f0409f97d635146a34089828a0002039c0011b4e0004210800d15c22cfc0398d191b4216dc0448039142a01fc1ef8634807300e40a28b0b0052357a044c0011b4200e40a28d1900e60034044815b03060e840bd4089967e0ea450a407f9b4200e40a28d1907d611b438080891c4101ce0008ae107ce3462000cae100fe32440398001013e02b405f8b3f142a010423780b3064e0e8c61d83691ab60dfc242854d1c463e4c0a840b380fe324403980bf167e28545f3800102b2057c64d80ad175e108464986f7090202cc64a832907623b1c60f40bf80fe32440068d3e81670f44200400180e601fc648800d0002285469f8b3e800301fc64880b300e62f9c0248baf0172003457080411c4a323c05f8179214601ec09981470a6e30cc31a8c9b01ae0ff40008125192a3204194823f043220240ff40bf95c201fc64880b308de010405f853b02ea18d407b8e210aea087c83b40bf816601cc5f38ae1001a01fc64883b3167e3894647815300922ebc05c817b026604fc74e8c3301ae02fc64d83fd024a320411f82190b0902fe05c8067001a1ccc64983fb024a320411f83d71cda327464a823d1b6a3aa2039c77102b636940a0847502b602cc03f8c91175e00340208d3f018a02fc039807519023254072813302f203d418d82751465039659f80270172108475483c70cb2327435d899119261bdc7ee40c5967e009c020847508420cac1968329064e0b4c64a8c930dee31446af40bf8082389415d40b380fe32445d7800d1a7e2cfc01380bf0266031464c8a1507361dc46e480b308ea2b843e48327192a) (q (ReplayFast.packedGroup 6 0x56c2fb800509c600da109c64b0c7a241a0fecd5503fa1d520adc15b00e9080e26f875b1d19056e1c3802902b6004431e82d48383098c47b865c82b70e1c03a802902b505e63af85a2802b067400a413b89be001202ac055000904e6218809e826b04d420583fd1a4904d669183ff1a4d03ae10d8b92811b38cc07980eb011a113c3ea90e4811b0d643d88ebe80cf019c31d8643103501b60ce8e1480cf01b4033873b103501b632080670f22019c39d4069811a3a9a033c06700d2001427180290bfe084c7e14069904218f440a406782f204ec0e083cb000a12a42ff806900ce01d410182131bc23a7428481390452136c03681350cf21a4c36c846508c21794146874b067a1d32036c06d00ce1cac39684230d0d08a611487370e5e1b84394422980d2019c09a86790db23a543a7869b0ec904e60348067119a1da409c8730840704ec0e08ec90426405a0e0c3cb086219340e0413b827610c4163825703831fe404987790c7e1da209dc6cb04961b2c2ff82131d3a2334034806705c21a9c33d813b0c7a1cda0bcc8210c7e1f8a00bc017003e172c83b41699c7641d474d83010d1218941234141802218a414585db1df5021e26c88cc80eb0b141678011113a18f40bc405589c62332007c00f089607043ec807501e218b4003860300aa1ad41a986210b3d015600381c1001e38cc28a844b0fb203c407480750c0601545c08087172208c202ac62100ea0502007c44b03821f64074813f01de1454003800f02e234a2007c00f00aa0c9c0b485f505d6430c74341c189a206f63168ebe835f302c5b781171a0d01d600390cd00e90256225856880eb06bc1ac82b280ab008c1419022800f02543018055000e01d40d786250896354426985571c0a041c71989c4835f134c7424095812a001c31685a0812b01d4269844b1c0a041c71d8603185e38cc1ab8b7c80eb001c31685a6800f12d402a87b30a9e154422581b90c5a18940088603213a041c5c8850d0a26001c0d78202800f16d4003809501460ee445d8bcb087a15b403a41418c5a169207fc14101e902166768ebe80ab09f413f805501fe16dc042803f1d3103fe02a83e504fa09fc15f844b202218cc28a8d6103810156140827f04ea38cc01180551e9218b4698405580aa18b475a405584ea18b402a827f050238cc07a83570b4d01562fc85b51c660a0407f8577216a43142d4827f0c5a180c11480cf0a6a0aac0de805485570424155873e857f135475f419386a2220a0a0c1070c4a05040c983a51fd1064e1d88141803e064c1b48b9917aa180c08386251fd203ac289842508ae0a042c981408327002422b81070502007c31286011b5a05040dc819280eb01d403783d300b21e6a045c08b06390a9e2c68e548077061c01d423d874a38620b0c4f702c108de0c78c45044d07960258ffe8293399c85784a4821f15cc75740fb8666179411e408181ca020446340e583420c5a01bc6490a31001607d87d31da6361c01b802910a2193484b859d0336043c07280050262052474b86f30dba08dc18f8934800b043c01b87d31b0e193407d800501262502002c6490009039608780051b0e0794072878283cb00dc6c285f5005216742f9817512021a842868be08293024c4a44037800a00dc6c380e50c7a227a087c63d0009039607d87d31b0e0792002c03701f61f4c7698d8701ca00140a4889d11a604142ce810f053d0526014864d0b3a024c4a2400581ca03ec6c285f30fa6361c2a18149054e00a4428864d212e066c049893d02ea00144958305089213ac48f4005904e04c43508855000a247a153c03701f61f4c6c3889d03cb095c049410f86de12ec0878ff1184905266c387d301f600dc31f88e3046e2562072c03701f61f4c7698d87126208dc4644037806e039414480fb1b0a17d42f98ed31b0e05240e18931059e3a1449580f902ea35cc5d988f08293361c3e98257059e0002092cc391d4d00de1a280e50512361c15f8945062a16742b78573054e00dc09281751a4203e2092ced30fa63d9407d8d8712620dbc49e8125096617140a481e517110c561a280e50fa63b4c6c3894510aa16742b982a71eca0c540ce82cf18c10d1619d80fb0abe068437a8699065b0b3c14940e58c7a03ec6c387d3064a0392191c3e3087503967698d87126a0c8c2ce879d097603ec7698d87126a16743ce836f05121f4c07243239b0e252407d8289034205e484f431f9dd224ba072c17919f63af40728d0e83a70e041c1802103a50afe6c387d3064a03ee07d8322837718fc4a7412588760f8439a40fb863e0a246c285f302ea0cb4746804101ea03ec06d90b5098103ee18f82891b0a17cc1968e8d02ea010407a801d03760d143e98d870bfe00cc0e781e1067614341448e3d0c6a15bc092894d1112274407d4125824a09bc15f80fb047a0674440432d8fa60cb4526832d063e1f4c7698d8714de3e044a6432f94e2253c52789f9089212b415f8eda865b0c7c3e98ed31b0e18f4538894f1f02293a18fc7d3063e184c1969097033600a42ce8d851b0e1f4c428832302ea0cbc2f98e8d068a04c43bd833b203e0d241a78943106622041a38a1e869f158c37a868d0c7a289c41c888b002b096c00a4349929a289441b8889068f04141628b9e865b1f4c19643459da6361c7f843238fa60c8c544863d150d) (ReplayFast.packedGroup 6 0x42601282e7036616940c589b082033dd401e82db042a189c08082dd215212a47aa86290e321a4431d864311963bdc4ac410185b608540ad862704560b22076c38101120cc2073c5bd11b90386265815a818305a41808623048d02a61a0815a810700946964043811a000a012c033004900ee1ca815a804f150c77c4025804a00dc0138ac5006e039a013c0830301009630085ff0b4202a4012803703c6030456e4025804e020c3178ae90b1e2b9c012803b044e063c0088ae28077020c013858f15ce2ba40128adb0c0217fc302860d0d3a2b8a012c0830c0217fc302804320b600ec0da8ae5004a2b4c10282a68087010c82d4027804e41042199036804f02a40768083004e04040f180e08203020c0808ada81c3076456f402781da410401380e101a21db2070c24d075a020c317822701c218c430085ff0c5e181401b815d0fbe18340848eb4815302a45624027804e18042ff83b70b4d009e076802701c104060ee8ad881c300dc56e4027a0820e1c08081850af2020c2f485ed02da06345618ac715960eb40268ac906420754560858915a210241b986bb01c22b3c24e81570c72009c298852081c3020c56185ed082203843328abb0a72057c3ef8027039215a2070c4110c62180c317860502a6053c55e8abf01a214e407084f90882050c1f9418d8106078c0c0c03715c505b60418acd03c62baa080c6010bfe0e9c2d340ed810602a45718ac50182039e0ee80008107020c82040cd82021832060c03f20b5009e30085ff0c06181401384ab03420c3453440838c06181407c80cd01ce04cc06780a901061c5c82c81811bf22be40608ad5043a1bfc0ec8dd10001030605480c102da2bd2060c531070e0ea41db83b10a6e03b457980c115dd05b608b877115ad033605480830bfe180c06640e78152020c2ff86031cb61d9c1d583bb1b4e05b40738af482db02a481d87f3207a2bd2066c17501ce1112041c0830153181403a40838bd217bc066808301520ad2084c2a505a102a618d818c810703340c685ef02da03343018605020e020c7538adc810718042ff819b0b4e0334156818d019e06142c78af10b122be457681070212071c1208299063215e423a85ff0c0618bc1c38aa504ce1af445d8d370d5237cc6ae82ff01062bdc168848d15ea02a40e585bd20b905b618d8e7c819b0334820818d04c2097c3e585ff02da02b46f98ebe82db06343e58d3702da180c30280f8819b18042ff8605036a03343068adc819b1804066418d8bfe3ad20c2c5ff0b0105de0bb85c10b762a8a0b7ca9702de2a620bbc2d91539056e14f898d11ce124c00284af053e18f42fb84d909be307c0ad83cb12de22d46b989d882b7239c249800509b2307c26f84af053e18f40ad41678af20c920adc9d9184e1e720a0c21918d504de0ae8eb0826b15ec67e41018c76069204bd0431f7a15da022ceb30c4e3afc32180110282025c3128eff008a38ec83a827502ea0aec38a844b1201011631d8643008a132408040458c8626ac008863b012e0c4431481370bba3bf452b819921d200f429481771ce205d4022410194ae0f94676817501fd025e321863b103a025c0ba86430022040409a81419f06139c31441358c4e004400385548203004431d802904ea04c43fa8e7d020229ea04bc175026a190c008863b0202025c53d41378346050209ac6271d6a191432180110c76189c1808a93026a18a47c184c51de617740ad89aa826b139c26484c514ad04063058dae80cf019c0f240e380ce193a06cc0670cd1023e0338da880a7019c3304047945221c40f88972802f340c12d825d10d1000e00184ae8027101c09a40038026000c0148011002e01641248100802f410c71d4013826e005c311801304ea00a4302804101b23d4423485fd0b2a22f200bc1370b45004e13a80290026188c79482b71ed20a5c0e3862304ea1814029810f04ea3f9c00b401384ea004c15b861f0b49004e0148f690b4a023c13a86050c3e0ae438d8fb11b2e431c0058d8708de4212001c0e30006004c19380290462011c7b48166808f004c193802904ea30240c6800301c6061411b8046830b0c9c0c68c0904ea00a40c24231864e06346048275005208c40c2d069015e061435882bc846306341938c0904ea00a41188237815e06141bd89a2846318147a38f9c81c7004c1938c0904ea181411b80e30462125c1694237802608dc2c18f64846f004c00181071e8e0c9c0208d528007000c0094231a0d202b4086400380320c9c001418d864e09d411b818d0462036c7a2418d864e3a04001cc091c7606340018720846f0c9c7408275090e02442e5842e84633a040b3c0410045004e00982750c0a08c4721404786fe09d43028d57092e163c81740138026011c2c78e40808f39046f6860504ea3ca424b8046802736cc13a80290026059c2d1838106fe028c05780ad057635546c383132049059e60482750c0a355c2c1858f13ea25947948167092e0432009c011181209d401486050b4a169c2a68e9f0b1e0c1c4fa896504ca3da483c80130dc908c630f858b0b4908a61a181a101f700dc07d4213986a08da01bc2c5006d07f6213867482b707f418e40c5861e318c06240cd83ce3bf201bc03700e30b6c0384037802200dc0ad895905aa001427180cc82b701d40ad80290a3500de00882130022)))) (q (q (ReplayFast.packedGroup 6 0x10c403a800501ba03d40798d4f00fe0fb207ac46f000903ce068817681bb2c7400240d181a22da418b8cea81a3056c1898b6a812b033475f40859d7e14145c88d551026232c035c0150a8a0bfa028c5011ec613f2023c0431722168431080471d0200a426b83770182052403581210871011e073800701f1010e75a801f1d7d010618c8cde800f18b400380410b4d003e0b1828e800f18b4020844b008603a4078800f000e00fc0844043800e15cc003800f008233b40be80290445003e31680070082112c0078d610285001e3168eb5008200a4003862d089606f41f280f501ba050a003c62d00a2191c07780e9010a003c0038f0901e218b4020807100a22bec21d8119008611bc068802308960254310818100be368402340d18c5a001c14381e5012b0ae46bd40438c5a01040288085001e001c7848afb023210ec02180711b6606ba042c00f025e0146316813d0ade33b2021c0071b91010631681bd21d216842698095000f18b40798007089605ec042805101e6021475a804302ea0102028c35d06a60d6402180d1023216940b6854d0316065451f81b3056a0a64028819d189d05ee1f28ebe808f05dc65f84911e2a1d84023417799de2dbc18c8cf881e71894003844b02ee03cc0e58e3a82ef05dc0bd850d09aa057a0bdd07d02ef05dc0bd818d09aa0014277418d82ee1c2419d8011031a178c2a288dd051a1a5437884f50ac506360bd817709aa001464f81770e120cec167417b9e0205de07380410109058e31f828a8297166412a413d831a3afa091c44d171a140474685251e95039e6988ebe819b11442d040a18a0a054a03cc8cb05f618f41398d93058a1864790401f803e05d4050401f902601c400f80c11e3a048c0668079119606746c9407980f20aac0f387eb04b605ea03cc2930d2e01e413640cd9d3607b40ef8015019a1514373817702c6039a00fc133027a077c0a5801f01f1052e09e802902ba04cc0a541a38a0a148c22984d709f6412c27e413d827a232c099850502a6068c0a5c2770295068e014808d0b7104f6038827d1dee1a5c33d80790279058e0d18efb044d01e66c9807902c50ace31e82b284fb098c31e827c8433141c27d411f8c820862068c359023d01ee29c80d100f62e3209ac1351a210cc61c3842c86570e1c2154327870e0d2a192c38706e1056e1c4815a863f0e3c0ad4319871a056a18bc39102b50c561c9815a86270e5c0ad43118732056a186c4c702b50c1e1c5815a860b0e6c0ad43038976056a07fc36f02b5010602080fe860300dc76042ff806e3cea0f4c03703d10bce01b8786846b00dc11a42e1806e173216ec0370bbd07ae01b81ea846f0cac11b4137863604da11ec3270479030e01b8dbe811b1674046407f818601fa0dbc037036d0b3e1678ef883ff00dc0ff4201806e080216dc0371eb90b6601b82f285ab00dc3c042d3806e417a0b6c54d0c4605b2066c19b1c760332168c1d500010b26211815a84ab0ae412a4015802a2a82023c015008d0b1600a86628587005433b4163802a058a028c01500a10afe00a861c857b00547084119802a0462093c015024d0aee00a845e8573005455442b7802a3e8215ac0150eb10ace00a8816855f005441142ad802a29e2155c01511710aa600a8a2c854f005444842a5802a21fa14fc01511290a6600a8740851f0054548428b802a2ae2142c01514610a0600a899684ff005453e427d802a256a13ac0151325098e00a895683e7005441f41e7802a21220bbc0151122223c2de889481cf005447280e70fd505be0bb816e82db09f40b641018202222412e88628203096412d89b8808b0964481403d930e0bec4a2401f82ba169a00ac0151f31002600e8009003e0b0a00ac0150a1e079c2d98152802b079c01e84bf0c4e232c00a80450e321a440f3803d03361a0a00ac101002a3072080c1e7097e00f200ac50503ce2e4401e819b0c760b6c6ca89ab03e6040427386070c521c64342869106be20ac42c801512b10406253810083cf3bf4131801103cd098e0f380450e321bb413f852703363b8c1428281089e17ec13a82631de2172a131c1e7008a1c64376827f0a4e066c131428183ce09fc293819b0502011438c86ed0ac60cec142833f02b61ec4771880f0c4e0a0402287190dda09fc168819b0ac60cec142833f02b61ec47718dbc84c71a44131428583ce396402287190dda09fc14082850336149a140cc1d04ff09d40418f98818338ec83a80c084eb0c440f380450e321bb431d86431dde2ad2131c28f060501660ad8b83055e0162130c33d02b5023e338808e84bf138c002424b895a056a124c4db0009091e2878152846f11a41b4405b80b6056a118c15b067a28ba115c02904ee00e47bc422783460a4a10ec6b9077e056a0dcc44f0aa606e210cc9a50c7a269a012c0251ae9043e012810e832b00940ca4215804a0daa0f2c0250fd907660128bc0839700946f341c9804a35120e3c0251d4506e601282a8833300945814197804a3e4a0c6c0251f0d062e0128c2e830b00943fe4181804a065a0b6c0250bf90576202815d09c2057e002880682bb101475f4157804a3d820a9c0250c69053e0778e7f147d0406080862702b608ac08082db029e190c7bf86290e32385c72c414f842a26aa080c1011eea3e64012850d0ae218d20a1c1b90b49) (q (ReplayFast.packedGroup 6 0x141d4804505e20c74067826700120114218808510a200a40028091011a0ec41cf408d80120114178831d052e087c488402b808a0bc418e80cf005600a2042c2c7001101fe2cb800880f318f417a890280ef241c12e895880e315ec60c8fd880db18e4668406b962a2dac059804d88fe0ca2022c80700070024035804d05e201142ce8003185a1d5474080db031200fc151802301d63e542e9400380120114001806b0b3630d4026806d0fd200dc00081c30236192c700404580120134036800300d63c0400f8db3066e00dc181805b16e2137c172804510be02a40e08b68808b0024026800300da007c02d80371b6601ac0d6859704ca213461a87e916b2024c12d8044809b0134036c00904be00a2026c003009a0c3c63180d6809b0024780806b000601346b3806d0a76156c0a9406d9fe20452001c0091b0e138c001404d801201ac78080711fe201b429d804c80e300240388f011fe201b42718db311ee00240358295006e07fc000809f0bb2186c2cd8b091962085417b80f280e301ac6be8187006e000401981fe80db00cc08a406b801201ac271909680d700246aa8029000636cc035861b0b2e361426f806d05ca217c01b805b01522cb45b4819f06c623dc426406d8012000c035861b1b0a137c2cb8d5500520c3c6d9803705aa010c2c782411b9a38e476a80f280d700246d9800300523554780806b04f200dc02d8b6b03a60e0c29581e080d700a46d980031aaa0c3c32682d4808700dc5b38c5d03c6331200fc009003e010a026c57102a5010e8608277052e15cc021404796b20c44663401f84ee0a5c315801f008700240148003045603c4101817c803f11bc08740198a1a057c00440158a1a2e4400484df002a3614004850d09be17cc85a84ce802b00246c282c10c36168a006c05b16b1002675a80091d7e14340218ebf003e00242268ebf001a0064023804d102601ac311818b03b20a9c3f58275002a0b840f881d704a601b402d80771f6e36cc580406b809a00640238009000e0a2c156827500f2098a026c019008e364c06182be808f002475f850d008700644658b9100d6204a00ac01505e609d2017c07d1cd9006e5b88cf1063233ea006c0950019003e2b9821c801b0ae42e385a5001200340ae8d18801b00242d285a1001e00341d383a900363afa016c44d0431006e003850d03ae38dc2a0400f801216842b88d211d7d003600485a50b42003414f844d03ae003a006c2c30012168440985470b4a001c1108019001a16b4382870b0dd21a342bf801b005a232c0ce820e805b204c16185470b5a1c143498019041a0cb4465401b902616b4385868d175a006c0ea8bb88037094c108400d86b21564003845d03da07bc0068bad178a2f1c0178207009a0c841938bb90d5e37646f586b701c6035400d8bc9080e0c94240810d1301006e0038042801b0d642ac800708ba082c1048c6f18ea316c016804d064237646f583270d5e1adc07180d5001a31ec00d8c7d00873dc4297400d82ba001c22e84dd1bc614bc0868c7918fa2f8c240800c803300640048029011a010c2278ba70b41010e00c800901e20304014815d1f2d006675f80090052011c02182b30852002401480190261011e014850d011a05745f040438012001c0148ff1055e0aec098800901e207cc014815d050a01c480f8b9f053d002603f8ee7001209fc2588085057600dc3ab400981ea021475a80291d7e00242d080a70345002675a800901ea011c03f829f00860a0412d80290b32033400a408581ea01fc0048047053e096c75a8e3b20ea021407380f51d6a00a42cc82b8810b3ad407a8e3b00fe00dc0148047010a37ac07d8599035205a469e81fb056e330a07dc04700123ad407a8e3b20ea01fc14f825b01cf00545c98e9b050203365028812810b3ad407a8e3b20ea01fc01b8009008e0a7c12d808517263a6c15b8cb8810b3ad407a807f006e0024023829f04b6052c014407d81563622023c0090c7a025403e8ebf1dce0a1475a804711961b7c00a8029010a194c40940858892158413f407f8c7a002203ec0831d7d011e073828901f1003e31f82a48013003c00481df001201f42878eb51de6011c03f82750392007a03fc2ad0fd60b146b940479d6a05d403e87eb1d6a3bcc287804704ea09c42d080150ac2148c04180a900fe0af4254829080fb3ad401480a70b421584053881301060ab475a85a100fa098c1848e3a80fb0a9c01b828b1d6a1a3c00f827480133bcc08480091dd20ab2004ceb51d7e021407a80cd008609d407d82c3054e0a2c004826300fa204a004ceb520ea05d400480f682131b6c37e80fb05863ad475f808501ea0a2c06682a7003e09d4776881281f73ad407a80290b320212066c6df019903d675a8ebf02ea03e2042cef305520054093808501ea1fac15e80fa81eb005404282a7033e0aa47798eb51d7e168401480f50665021675a8ebf002a0aa477982290fd600542d0802901ea118c36a828b0ac20ab430888130baa15140cd85e71c760214131827304e903d622485610559030e40982dd119501fe22984fd09f6398424f406d80da030a02cc59b0c36001409d80591bc6144c39a85911bc627fc6ed8dc302ae028c207831d09d206e40e3814e80b3166c21880dd000a03d403f807500b2001c0798d4f08ce086203fc59b000e) (ReplayFast.packedGroup 6 0xbc498816706510046020863f0082014c0048041002600440ba803f002200a47648009005e09c400284a91ae63b94054824920fd01060048013002200a40ba802f000a12a4764823304e201047938ee514c609247af80a90ebe2a0a020c01102ea0024017827100523b2400284a91e4e3b9431e8a5f049209840548a190ebe29fa009c0410c7a01040098175009218fc50c4049801200bc2be802902ea0014254800300ea01247648f271dca297c1248260809318fc0204013802605c40cc89cd1949004e0098041806e00a40ba80411d920024017804b000a12a470b8ee50cd602a4024811c80a719244ca404b84e209bc47a4049801200bc12480491ae64202024c8f5020a25fa020c009006e05d401fc03f03f1004e00480370026166c12b8001000a05c45fb80410072000c0148049024a0c2a024c009006e0104002817117ee004c124859b04ae01241028ff107620ea40018029024a002401b8257000200140b88bf7005e078418d82d50472012c0d08c5f18c22f641f78e491751012e0ba8052809305c40ba802f000606d40f0831b04ce01f40a080e500562102009c03700250106004803f8b3a004e02d8009005205d401780050952004c7644039801200141db800902ea00a400284e502e2350c21d84430a2e1034731402f8012000c02a8003005203e4004802f005219b4002402f8012000c04380048053002400284e100520164235909b02a500a6004800500521d9c017813b011500a6004802f0276001400384e100b200a47a4838100ea27fc079402f80120014270813b00b200bc0bc843a805f002400284e11b6600a403a8059005e001c0798d4f06da00b2017c0090a2a37840048059000a138484d402b80120414137800300ea001425485e0804b04b417540139c2e0262001c003002602144034013806e004c01580251aaa367a012c0090082166c01580131b3e01040178009007e09dc27080390b3a18ac17780eb004a37840a380f6805f00240158049002701cc0388013005e3fc4601402f809600bc0388329020a06ea039c04b005e01c41948013000624e47f8909880e300245d28040809700242cd8041801200ac0098db3011e2d9c025861b00e206142cb823719ba163c020407180e2023c0098db316ce00a4015800100e633740ff8e390a56338c834808c80e7023c0098db316ce000c18c831319be0b5c67140718012012c04780131b662d9c003807119ba01cc671831719be165c1bc836880e7004c047807119ba000c21d832307c23b72038c04b011e004c6d98b6700060c641898cdf19c60dec6e1404b811e004c6d98b67005200ac0e8800100e23374189804a80e3004c047807119be00a400188030e4901c601581d10002023c0098db316ce00a418b804b99c638e40ff402f805e023c6d98029005615e40e880010026168c16a807303fd00be0048ba5001215e4015801300e2012c002802f0b9e109c20f841d0cdd00be0258071000600bc04a80090af201c4025802f1ff20244089875b0a050246038804b0026024c6728c0308fa339a017c009000a00ac2bc81d10002004c0018fdb0b9207f4017404b80e200ac2bc81d10002000c0488ff1013e0ea41de83b1076e02cc053867507ee105c0258cf51a16341405e83f9079e1e5c35686cd0c920cc2025c04b047615ec6038cf919d633dc05e87970d8a040c06c40a7805615e40e880010ce615ec0ee81b719920c6c062409f8002004c1d48fda80e301c4048c5790b8d01c6015857903a201c404f80010752024204fc009005615e40e880010026000c00281fd1fb6025620d8f8c80e3000c03883a90792004c1d3809319ce33942998ce281270024002802b017d01c6015857903a200040098fdb00e202461de80b300263f6c0488e25183102462bd8e25017501c60048049800a02fa017c001014a04d423e847b180d00ae0048049048600bc0158005011e40a4000825101760ea403880090006012401786810862023c002824304a20edc7f88329012218fc4a7839d155d024649c839d150d023e014801f061d01260018049005232da046c31719bd01260098003008a01f467380ab0222300c0aa8049045e02bc04d802f0e7e00ac18e813302522d9c1228ce90816051472b8bbb186e02d4047814c808b2e94004402f800632da015c0dd0011004e004800305e20114340831d019e00ac0178009008a00a400284e10122142c00985fb007213f2029c9370c9200f2009c00901220114285812b026610c4340802b1ff202144288029000a3fc427082f1063a033c2548297011a066c6b38d4b027e05141338b1b05da2f3c27e822f048a111c19a87d507620edc009809508c21b6c378827b008a021400180928027002402284310d0200ac7fc80851fe2095c178829d042e004c01b813907b60a8405c8c0500a619543df4095830624ba049c9370c7e2522048c04505e20c7406780031472099c004804505e20c740018029000a40b46ae802b09c2024414b85d30bf63d02048c009008a0bc418e802b043e3784279800900060114178831d005200146ae802b205a13842e98f408057002402282f1063a00a400284e10d02000c0488a3920e240b401585030bf6116c14b8901035603da048c14700120114014800509c200e4004804500060244340807d09fd024600480450052))) (q (q (ReplayFast.packedGroup 6 0x2402c808d188a030c04c8383014a236c006832e8043005c010802f002203540628246805f024407080170006025401d831f0096032c032806113ba33aa010c091007d005e0708016803f0c7c18383150022331c1d78b58802f005c00ec0510c962aba00bc0170066000c04a80210002070c00e80570091007600e8003012a00842e380b2803b005c0198003004200bc05783ab03c20d541c2809301ad005e010802f015e026c00180950b46011405381e1003e15cc008804700562c2400b826b1cbe0072010c02f049a02bc0048053000602546628ccf039e06440108ed101220ba41c28ffb20aa02e2029c02f049a02bc00481cf004206440058c35049e3b440018095002e01dc17482b101220e147fd8055006601746fd801100a633fc6748c111a1e018e23f80b880a705bc2eb88e300a60b2c4ca405d9ff630d4017824d049e000c16c820100860c040b780b900e211e43e84055801602bc04d8003012a168c01c8061034e0b3416c801f018e0042017c0e30006025400081c3005e015c0228033009300244ac889f129208d402a40458006025400081c3008a0b4c0488009126a01dc07f824b1992012403140458386168c001809500ba380c2b98011013a0ce4043857b0122000c04a8383001201dc664402f8b8e0f640f08003012a00040e180b301ca2d640178033074e0e941aa8011198e039c022838481cf106c20a8cd1199614cc1fc402f805e011c207872481cb002403b40b3800202ec059857b1831038e00481d081c3023402c40df87b230d416c40bf806605ba053c3d91c060b4a04fc1cf03a2008481c408981fe33ea043cd0f007633d2025c09f010e02240258cfa813f027c01d830516d1027e678831316e1021e18f831716e100ae0158b6b062233aa015c307062a2da200fc03b060a0c7c5b4872516d5003e6d985410a2201fc004800f003b024405f400f803a073c00780e2803b008400e807f06fe3eb400c8038803b01fc004801d001600ac00f80df1daa0d943af80fc805f00441828b58805702d400580df1daa0184043802f06ca15cc01580e4805f039c0708305063e2dda015cc450b66027c017830d188a063c0748b3716aa2d8c103802b014d03a618b8cd903c631ca017c30d005e2e3a072ced50ae60392073cb791a260c5468b40e5816a002c03080e280e3229403840e380220b6c182831f006e2daa070cb7b062e345206fc0b50016018410e40b5800600e40b98636803315040a380b4800f006400383851ab2113c23940798386042c02a4005800a01e203bc00500ed0376002810081b7001413c40d9800a06c206bc005196d005e002801681ab001411f40d3800a3ac2066c0051c5d031600280d28187001429540c1800a1c5a05fc00508b100266c38008817b001421340b9800a0cda05ac005216d02ae002885e815300143f440a7800a213204fc00505c902660028ff4812b001435f40939e020022048ced30011023e2718008811b186c004408b800a23e2043c005061d0216002817e80fb00144d9407b800a09a2039c005115101c600288ac80bf0014481405b800a099202ccd8500110156002890680a700144e14051800a26ea027c4df001100ce2ce8008805f31dc0f18cda805b0014017402b800a0714109402782a22fe4004862b0ace065a008c00300ea009c0028009000601d40198b6f002200ac01680071e02041c65b82e30b3633347ad8ea7039a0b44632402d8ee200ae0028009000601d40198b6f1816045c68384e309c232dc1718f5b199a166c0e681da802300140088cb705c6333402b81db03c61764632401180120044271800300ea009e6d9805b16dd00460048f01000601d46838d871fe2302c08b803316dd0036013801100190056010828303ee0ba2008c02b002a0014283844d08e60d340ae817d0022000c0b08050802b001400a817c801b0014004802d0b3a099400b80371b660032016c027000600140158507089a40440d281b51abe00cc00b8265169a014a015c009000a137c0be4027801211342838007006e03bc07480270056013c270846f00be18ac5c881990b46378c0798d4f0b1e00b406f8164809f113428384731c8a0664027834d027e0142027c0090a0e113423987d3213500ae004850709be066409f8122804f001400480f1089a001c01c84df00223a340198771047a0cec013802b115a013c12d8d02804f002426f844d1d1a0cec01b884b00aa166c2ce888b004e221a02ac00710fa00dc181805b16e100ae00484df06760964015804f8012001400380370f4e067414986950cfe07ac0f4805b037e16740da8a6b04ca013c029c005036a069400b826518b1012e1828b6a8093006400380ec807f0c0c0708a6280730014403402f8c82225a015c005182500a6002811e8027166c0044011800a01ec3c74005800a000c01480f8800b004c31e80090056004c0ba801102ae00e40018029000a00bc7648f5f053601d401f402f8c92004a015c0130c920024024824900220f2c0ba802f14c600ac4a040498c7a004a020c5fb0a01004e01481751d92000c03a800902ea0014009801102ae12a4020863f1432098402d8bfe808300240ba80130022055c01c800500062a4c1188a2f059200fe6b58cee8027002400883cb02ea055c017859d002600ac48f82291289004e004859b0492) (ReplayFast.packedGroup 5 0x3401981b5000e0eec1d38009001e03840488013006e037c00581e118c23fec23f8300802727440c9400d801a00e2007c00100b5003600385390002016c070800f0026003407f80dc802700dc00f8cce801b00340488028801f0004003805b006e0384048900b001e0364664400f806e001c0708091201633f467d80590be6002423e8c070a7a044c27e400781c200e40088007006e000c0008015001e380c1738d951ce200d405a8022801f001c2d1800100b600dc0048091001e333c16980d901ba027c044400f8022001c01b80590be217cc048831f0076004c675890f06da003a009c007002200dc7de8014800f0004006800300b6002401981b5006e0014003835118aa0374320805f05be01ca005c003000206d402d80910102036462a40078c8201f2002c63d00190006004800300ea02447f88017002603840058005017a358c09b800101220f6400d8385016601ac19481dd20a9001600280e10b8d001607080910006001400c80071d060e1200dc00303c200cc1aa4019800a00e420d840f0031001600b800b00020384048800d003600740028d0d004201aa002c02b015a027400e800b01c2001400b8417005a0214012812d0a160102016c0590bea0ba4050800b04360782015c00b01c200147a68003007201642fa82e905d607d40ac80b1005613c4012816101f100ae28290088043003405d81dd00d9007600580e1000a030406180cf100a008200bc0e10016005c06080c30132032c06988051b1e0074002802185d217d402c401d8756004a002c001001a001400dc09118063f6c66f804d19c9005e01c8083007214c400983bb00220ed41d580331b9e08146d380b7174208947fe854101920f5c00e801b1b1e005a00dc0110026002c000800d004239b468f83d30656006c366402180160004070800d000607d4054802d015606843ca401d817a05aa00dc06705f20bf404540058152070c002401799ca337c5dd8cdd1852300a009c0e1002601642d185f10b6a025a009c0e1002a004401c801301060352009c0e1002a0044048900b002600e42d182cd018e15cc84d822c802b0244025400b81c2005c004801b00de02440068003039e42cc61a809f1fde3fec0058015006e008400e8d0f01be319c67285af0062068401980aa804300340018cff1992318466f85af03c606845b580ab006600c200ec091001a000c00e85af0042317402181a1017e00c2010c0a90172036c2df85c108ee00cc01e87d112a100760488ce900c6304200dc2410199005e00480e10561004e015801a801b003400b8013000602540048c45000201e400e400d8122000c04a8021002e)) (q (ReplayFast.packedGroup 1 0x40018075009e024c0478e83000a03441c0837d011a01fc2c780a3015e027403d858303c2065c03481b4800b0004001808f004d000600280030002) (ReplayFast.packedGroup 0 0x180390002013c07c8001011e36cc000853f0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22972 : (runProg 6 (evenMask 217) (s22972,get4 s22972 0) p22972).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h74 h76 h80 h84 h92 h94 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u16 := (R u80 Z758 80)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s22972 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4707 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1074 u117 117),(R Z5705 u120 120),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1990 7),(R Z7238 u92 92),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z289,Z5298,Z289,Z289⟩,⟨(R u121 Z1277 121),Z5841,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2207,(R Z7568 u92 92),Z2207,Z2207⟩,Z3524⟩,⟨⟨(R u12 Z496 12),Z5438,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1580,Z6719,Z1580,Z1580⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z7754 u92 92),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3801⟩,⟨⟨(R u80 (R Z809 u76 76) 80),Z5566,(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1815,Z6858,Z1815,Z1815⟩,(R u116 Z2640 116),Z4396⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4731 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1118,(R Z5739 u117 117),Z1118,Z1118⟩,⟨Z2030,Z7268,Z2030,Z2030⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z325 71),Z5327,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1358,(R Z5860 u120 120),Z1358,Z1358⟩,⟨Z2238,Z7599,Z2238,Z2238⟩,Z3579⟩,⟨⟨(R (R u12 (R Z572 u10 10) 12) u16 16),Z5462,(R (R u12 (R Z572 u10 10) 12) u16 16),(R (R u12 (R Z572 u10 10) 12) u16 16)⟩,⟨(R u1 Z1663 1),Z6761,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2426,Z7823,Z2426,Z2426⟩,Z3868⟩,⟨⟨(R u20 Z879 20),(R Z5614 u120 120),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1845,Z6909,Z1845,Z1845⟩,(R (R u116 (R Z2714 u84 84) 116) u120 120),Z4478⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z5193,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u71 Z1161 71),(R Z5771 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2080 u120 120),(R Z7491 u92 92),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R u71 Z361 71),Z5380,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u12 Z1397 12),Z5978,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2254,(R Z7649 u92 92),Z2254,Z2254⟩,Z3661⟩,⟨⟨(R u80 Z680 80),(R Z5493 u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1726,Z6809,Z1726,Z1726⟩,(R Z2501 u128 128),Z4248⟩,⟨⟨(R u20 Z919 20),(R Z5650 u120 120),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1871,(R Z6996 u92 92),Z1871,Z1871⟩,Z2836,(R Z4540 u117 117)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5238,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1222,Z5800,Z1222,Z1222⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),(R Z7524 u92 92),(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,Z3382⟩,⟨⟨(R u65 Z424 65),(R Z5415 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6410 u92 92),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2282,(R Z7735 u92 92),Z2282,Z2282⟩,Z3716⟩,⟨⟨(R u71 Z742 71),Z5512,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1758,Z6834,Z1758,Z1758⟩,(R (R Z2585 u54 54) u58 58),Z4330⟩,⟨⟨(R u20 Z981 20),Z5678,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1961,Z7211,Z1961,Z1961⟩,(R u57 Z2945 57),(R Z4663 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4712 u117 117) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1079,(R Z5713 u117 117),Z1079,Z1079⟩,⟨(R u7 Z1996 7),(R Z7251 u92 92),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3020 57)⟩,⟨⟨Z294,(R Z5304 u120 120),Z294,Z294⟩,⟨Z1288,(R Z5846 u127 127),Z1288,Z1288⟩,⟨Z2220,Z7582,Z2220,Z2220⟩,Z3531⟩,⟨⟨Z538,Z5443,Z538,Z538⟩,⟨Z1585,Z6725,Z1585,Z1585⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z7760 u92 92),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3808⟩,⟨⟨(R u65 Z843 65),Z5575,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1819,Z6865,Z1819,Z1819⟩,(R u116 Z2646 116),Z4416⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4964,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1126 u94 94),(R Z5748 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2047,Z7278,Z2047,Z2047⟩,(R (R Z3095 u52 52) u58 58)⟩,⟨⟨(R u71 Z329 71),(R Z5349 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1378,(R Z5864 u117 117),Z1378,Z1378⟩,⟨Z2242,Z7605,Z2242,Z2242⟩,Z3610⟩,⟨⟨Z628,(R Z5469 u117 117),Z628,Z628⟩,⟨(R u65 Z1692 65),Z6794,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2434,Z4063⟩,⟨⟨Z899,Z5632,Z899,Z899⟩,⟨(R u116 Z1852 116),(R Z6949 u92 92),(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z2735,Z4492⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5206,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5778 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2086 57),Z7496,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5387 u120 120),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u12 Z1404 12),Z5998,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u12 Z2258 12),(R Z7690 u92 92),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3674⟩,⟨⟨(R u74 Z696 74),(R Z5498 u127 127),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1735,Z6813,Z1735,Z1735⟩,(R u57 Z2521 57),Z4266⟩,⟨⟨Z961,(R Z5660 u120 120),Z961,Z961⟩,⟨(R u109 Z1899 109),Z7035,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),Z4562⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5246 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5805,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u74 Z2171 74),(R Z7528 u92 92),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3390⟩,⟨⟨(R u74 Z473 74),Z5421,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6514,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2292 u76 76),(R Z7740 u92 92),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3763⟩,⟨⟨(R u71 Z749 71),Z5521,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1762,(R Z6840 u92 92),Z1762,Z1762⟩,(R u116 Z2590 116),Z4343⟩,⟨⟨(R (R u20 Z992 20) u52 52),(R Z5690 u120 120),(R (R u20 Z992 20) u52 52),(R (R u20 Z992 20) u52 52)⟩,⟨Z1969,Z7218,Z1969,Z1969⟩,(R u121 Z2949 121),(R Z4679 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4720 u117 117) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5721 u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),(R Z7256 u92 92),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3030 57)⟩,⟨⟨Z298,(R Z5310 u120 120),Z298,Z298⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),(R Z5850 u120 120),(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,⟨Z2224,(R Z7589 u92 92),Z2224,Z2224⟩,Z3564⟩,⟨⟨(R Z544 u76 76),(R Z5453 u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1602 u127 127),Z6751,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u126 Z2390 126),(R Z7767 u92 92),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3830⟩,⟨⟨(R u65 Z851 65),(R Z5580 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1825,Z6875,Z1825,Z1825⟩,Z2655,(R Z4459 u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5027,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1132 7),(R Z5752 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2057,Z7289,Z2057,Z2057⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z333 71),Z5358,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1387,(R Z5868 u127 127),Z1387,Z1387⟩,⟨(R u12 Z2246 12),Z7615,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3633⟩,⟨⟨Z646,(R Z5478 u120 120),Z646,Z646⟩,⟨(R u65 Z1700 65),Z6799,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2454,Z4095⟩,⟨⟨Z910,(R Z5637 u127 127),Z910,Z910⟩,⟨(R u116 Z1858 116),Z6967,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R (R Z2744 u54 54) u61 61),(R Z4503 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5212,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5783 u117 117) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),Z7508,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3319⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5402 u127 127),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u20 Z1409 20),Z6026,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2269,(R Z7694 u92 92),Z2269,Z2269⟩,Z3691⟩,⟨⟨(R u7 Z720 7),(R (R Z5503 u117 117) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1743,Z6818,Z1743,Z1743⟩,(R u121 Z2542 121),Z4292⟩,⟨⟨(R Z968 u84 84),Z5665,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1928,Z7185,Z1928,Z1928⟩,(R (R Z2877 u117 117) u127 127),Z4602⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5266,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1242 57),(R Z5810 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u74 Z2180 74),Z7547,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3443⟩,⟨⟨(R u74 Z485 74),(R Z5428 u120 120),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨Z1553,(R Z6542 u92 92),Z1553,Z1553⟩,⟨(R u109 Z2325 109),(R Z7744 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3780⟩,⟨⟨(R u80 Z798 80),(R Z5539 u120 120),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1787,(R Z6844 u92 92),Z1787,Z1787⟩,(R u116 Z2599 116),(R Z4359 u120 120)⟩,⟨⟨Z1032,(R Z5695 u120 120),Z1032,Z1032⟩,⟨Z1974,Z7222,Z1974,Z1974⟩,(R u121 Z2955 121),(R Z4690 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4726 u120 120) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1106,(R Z5735 u120 120),Z1106,Z1106⟩,⟨(R u71 Z2019 71),Z7264,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z320 71),Z5315,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1341,(R Z5854 u120 120),Z1341,Z1341⟩,⟨Z2233,(R Z7593 u92 92),Z2233,Z2233⟩,Z3570⟩,⟨⟨(R u12 Z556 12),Z5458,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1606,Z6756,Z1606,Z1606⟩,⟨Z2401,Z7798,Z2401,Z2401⟩,Z3859⟩,⟨⟨Z859,Z5592,Z859,Z859⟩,⟨Z1833,Z6904,Z1833,Z1833⟩,(R u116 Z2695 116),Z4470⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z5050 u127 127),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u7 Z1146 7),(R Z5758 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2074,(R Z7357 u92 92),Z2074,Z2074⟩,Z3231⟩,⟨⟨(R u7 Z338 7),Z5371,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1391 u92 92),(R (R Z5872 u120 120) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2250,(R Z7633 u92 92),Z2250,Z2250⟩,Z3644⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z5489,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1706,Z6805,Z1706,Z1706⟩,(R u80 Z2489 80),Z4206⟩,⟨⟨(R Z914 u84 84),(R Z5644 u120 120),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1862,Z6991,Z1862,Z1862⟩,(R (R Z2821 u117 117) u120 120),Z4516⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R Z5221 u127 127),(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨(R u20 Z1193 20),(R Z5788 u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7518,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3375⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z5409 u120 120),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u12 Z1413 12),Z6350,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2274,Z7714,Z2274,Z2274⟩,Z3710⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5507 u120 120) u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1752,(R Z6829 u92 92),Z1752,Z1752⟩,Z2560,Z4308⟩,⟨⟨(R u20 Z973 20),(R Z5671 u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7205 u92 92),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u64 Z2898 64),(R Z4620 u127 127)⟩⟩,⟨⟨⟨Z267,(R Z5282 u120 120),Z267,Z267⟩,⟨(R u121 Z1270 121),(R Z5814 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2193,Z7560,Z2193,Z2193⟩,Z3454⟩,⟨⟨(R (R u74 Z489 74) u76 76),Z5432,(R (R u74 Z489 74) u76 76),(R (R u74 Z489 74) u76 76)⟩,⟨Z1563,(R Z6566 u92 92),Z1563,Z1563⟩,⟨(R u109 Z2336 109),(R Z7749 u92 92),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3786⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z5550 u127 127),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1805,Z6851,Z1805,Z1805⟩,Z2613,(R Z4367 u127 127)⟩,⟨⟨Z1060,(R Z5701 u127 127),Z1060,Z1060⟩,⟨(R u7 Z1981 7),Z7227,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2962 121),(R Z4699 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4708 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1075 u117 117),(R (R Z5706 u120 120) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1992 7),(R Z7248 u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z291,(R Z5300 u120 120),Z291,Z291⟩,⟨(R u121 Z1279 121),(R Z5842 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2212,Z7577,Z2212,Z2212⟩,Z3527⟩,⟨⟨(R u12 Z500 12),(R Z5440 u120 120),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1581,Z6720,Z1581,Z1581⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z7756 u92 92),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3803⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z5569 u120 120),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1816,Z6859,Z1816,Z1816⟩,(R u116 Z2642 116),Z4404⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4732 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1121,(R Z5742 u127 127),Z1121,Z1121⟩,⟨Z2041,Z7273,Z2041,Z2041⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z326 71),Z5328,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1363,(R (R Z5861 u120 120) u127 127),Z1363,Z1363⟩,⟨Z2239,Z7601,Z2239,Z2239⟩,Z3593⟩,⟨⟨Z599,(R Z5463 u127 127),Z599,Z599⟩,⟨(R u1 Z1666 1),Z6763,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u109 Z2428 109),Z7824,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3875⟩,⟨⟨Z882,(R Z5616 u127 127),Z882,Z882⟩,⟨Z1846,Z6911,Z1846,Z1846⟩,(R (R u116 (R Z2715 u84 84) 116) u120 120),Z4486⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5196,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1163 71),Z5772,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2081 u120 120),Z7492,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5381 u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1398,Z5986,Z1398,Z1398⟩,⟨(R u12 Z2255 12),(R Z7651 u92 92),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3663⟩,⟨⟨(R u74 Z685 74),Z5494,(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1729,Z6810,Z1729,Z1729⟩,(R u57 Z2509 57),(R Z4251 u127 127)⟩,⟨⟨(R u20 Z926 20),(R (R Z5651 u120 120) u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1893 u45 45),(R Z7000 u92 92),(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z2848,(R Z4543 u120 120)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z5242,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1229 u84 84),(R Z5801 u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R Z7525 u92 92),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,Z3384⟩,⟨⟨(R u65 Z428 65),(R (R Z5416 u120 120) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1484,(R Z6494 u92 92),Z1484,Z1484⟩,⟨Z2285,(R Z7736 u92 92),Z2285,Z2285⟩,Z3754⟩,⟨⟨(R u71 Z745 71),Z5515,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1759,Z6835,Z1759,Z1759⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z4334⟩,⟨⟨(R u20 Z982 20),(R Z5679 u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1962,Z7214,Z1962,Z1962⟩,(R u57 Z2946 57),Z4667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4716 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1082,Z5715,Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R Z7252 u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3021 57)⟩,⟨⟨Z295,(R Z5306 u127 127),Z295,Z295⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5847 u117 117) u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2221,Z7584,Z2221,Z2221⟩,Z3533⟩,⟨⟨(R Z540 u76 76),Z5447,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1590,Z6726,Z1590,Z1590⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z7762 u92 92),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3809⟩,⟨⟨(R u65 Z845 65),(R Z5576 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1820,Z6866,Z1820,Z1820⟩,(R u116 Z2647 116),(R Z4420 u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4965 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1127 u94 94),(R (R Z5749 u117 117) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2052,Z7283,Z2052,Z2052⟩,(R u116 Z3105 116)⟩,⟨⟨(R u71 Z330 71),Z5350,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1379,(R (R Z5865 u117 117) u127 127),Z1379,Z1379⟩,⟨Z2243,Z7607,Z2243,Z2243⟩,Z3613⟩,⟨⟨(R u109 Z632 109),(R Z5470 u120 120),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u65 Z1694 65),Z6795,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u109 Z2438 109),Z4075⟩,⟨⟨Z907,(R Z5634 u117 117),Z907,Z907⟩,⟨(R u116 Z1854 116),Z6955,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R (R Z2740 u54 54) u61 61),Z4494⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5207 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5779 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2112 121),Z7500,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R u71 Z366 71),Z5388,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u20 Z1405 20),Z6002,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u12 Z2260 12),(R Z7691 u92 92),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3677⟩,⟨⟨Z705,(R Z5499 u117 117),Z705,Z705⟩,⟨Z1736,Z6814,Z1736,Z1736⟩,(R u57 Z2522 57),Z4267⟩,⟨⟨(R Z964 u84 84),Z5661,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1920 u117 117),Z7175,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R Z2874 u117 117) u120 120),(R Z4579 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5255 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5806 u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2173,(R Z7530 u92 92),Z2173,Z2173⟩,Z3433⟩,⟨⟨(R u74 Z476 74),Z5422,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6518,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2293 u76 76),(R Z7741 u92 92),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3775⟩,⟨⟨(R u71 Z751 71),Z5525,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1763,(R Z6841 u92 92),Z1763,Z1763⟩,Z2593,Z4346⟩,⟨⟨(R (R u20 Z996 20) u52 52),Z5691,(R (R u20 Z996 20) u52 52),(R (R u20 Z996 20) u52 52)⟩,⟨Z1971,Z7219,Z1971,Z1971⟩,(R u121 Z2951 121),(R Z4683 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4722 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5723,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),Z7259,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z317 7),(R (R Z5311 u120 120) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R Z5851 u120 120) u127 127),(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R (R Z1314 u10 10) u30 30) u58 58)⟩,⟨Z2225,(R Z7590 u92 92),Z2225,Z2225⟩,Z3566⟩,⟨⟨Z545,Z5454,Z545,Z545⟩,⟨(R Z1603 u127 127),Z6753,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 Z2391 126),Z7777,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3833⟩,⟨⟨(R u65 Z853 65),(R Z5584 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1827,Z6878,Z1827,Z1827⟩,Z2659,Z4464⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z5042,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u7 Z1137 7),Z5754,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2061,(R Z7322 u92 92),Z2061,Z2061⟩,(R u126 Z3207 126)⟩,⟨⟨Z334,(R Z5360 u120 120),Z334,Z334⟩,⟨(R Z1388 u92 92),(R (R Z5869 u117 117) u120 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2247,Z7623,Z2247,Z2247⟩,Z3635⟩,⟨⟨Z652,Z5479,Z652,Z652⟩,⟨(R u65 Z1701 65),Z6800,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2459,(R Z4111 u120 120)⟩,⟨⟨(R Z911 u84 84),(R Z5640 u120 120),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1859,Z6978,Z1859,Z1859⟩,(R u126 Z2815 126),(R Z4504 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5216,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1182,(R Z5784 u117 117),Z1182,Z1182⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7511,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,Z3339⟩,⟨⟨(R u71 Z370 71),(R Z5405 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u12 Z1410 12),Z6058,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2270,(R Z7696 u92 92),Z2270,Z2270⟩,Z3696⟩,⟨⟨(R u7 Z722 7),(R Z5504 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,(R Z6819 u92 92),Z1746,Z1746⟩,(R u121 Z2547 121),(R Z4300 u117 117)⟩,⟨⟨Z969,(R Z5668 u117 117),Z969,Z969⟩,⟨Z1931,Z7202,Z1931,Z1931⟩,(R u64 Z2886 64),(R Z4608 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5268,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1248 57),(R (R Z5811 u117 117) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2183,Z7548,Z2183,Z2183⟩,Z3446⟩,⟨⟨(R u74 Z486 74),Z5429,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1554,(R Z6550 u92 92),Z1554,Z1554⟩,⟨(R u109 Z2326 109),(R Z7745 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3782⟩,⟨⟨(R u80 Z799 80),Z5540,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1788,(R Z6845 u92 92),Z1788,Z1788⟩,(R u116 Z2602 116),(R Z4360 u120 120)⟩,⟨⟨Z1044,(R Z5697 u127 127),Z1044,Z1044⟩,⟨Z1975,Z7223,Z1975,Z1975⟩,(R u121 Z2956 121),(R Z4691 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4727 u120 120) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1109,Z5736,Z1109,Z1109⟩,⟨(R u71 Z2021 71),Z7265,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z321 71),Z5321,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1346,(R Z5856 u127 127),Z1346,Z1346⟩,⟨Z2234,(R Z7594 u92 92),Z2234,Z2234⟩,Z3572⟩,⟨⟨(R u12 Z566 12),Z5459,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u80 Z1640 80),Z6757,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2407,Z7799,Z2407,Z2407⟩,Z3861⟩,⟨⟨Z864,(R Z5595 u120 120),Z864,Z864⟩,⟨Z1836,Z6905,Z1836,Z1836⟩,(R u116 Z2700 116),Z4472⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5054 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1148 7),Z5759,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2077 u120 120),Z7367,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u7 Z340 7),Z5373,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1392 u92 92),Z5954,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u12 Z2251 12),Z7639,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3645⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R Z5490 u117 117),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1712,Z6806,Z1712,Z1712⟩,(R u80 Z2493 80),Z4211⟩,⟨⟨Z915,(R Z5646 u127 127),Z915,Z915⟩,⟨(R u116 Z1863 116),(R Z6992 u92 92),(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z2826,Z4531⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z5222,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u20 Z1195 20),Z5796,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7521,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3376⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z5411 u127 127),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u20 (R u12 Z1414 12) 20),Z6358,(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨Z2276,Z7723,Z2276,Z2276⟩,Z3712⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5508 u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1754,Z6831,Z1754,Z1754⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4311 u127 127)⟩,⟨⟨(R u20 Z975 20),Z5673,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1953,Z7206,Z1953,Z1953⟩,(R u57 Z2939 57),Z4650⟩⟩,⟨⟨⟨Z268,Z5283,Z268,Z268⟩,⟨(R u121 Z1271 121),(R (R Z5815 u120 120) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2194,Z7563,Z2194,Z2194⟩,Z3456⟩,⟨⟨(R (R u74 Z490 74) u76 76),Z5433,(R (R u74 Z490 74) u76 76),(R (R u74 Z490 74) u76 76)⟩,⟨Z1566,Z6614,Z1566,Z1566⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z7750 u92 92),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3787⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z5556 u120 120),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1808,Z6852,Z1808,Z1808⟩,Z2632,(R Z4368 u127 127)⟩,⟨⟨Z1070,(R (R Z5702 u117 117) u120 120),Z1070,Z1070⟩,⟨(R u7 Z1984 7),(R Z7228 u92 92),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2963 121),(R Z4700 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4710 u117 117) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1076,(R Z5707 u127 127),Z1076,Z1076⟩,⟨(R u7 Z1993 7),(R Z7249 u92 92),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z292,Z5301,Z292,Z292⟩,⟨(R u121 Z1280 121),(R Z5843 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2217,(R Z7578 u92 92),Z2217,Z2217⟩,Z3528⟩,⟨⟨(R u12 Z503 12),Z5441,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1582,(R Z6721 u92 92),Z1582,Z1582⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z7758 u92 92),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3805⟩,⟨⟨(R u1 Z817 1),(R Z5571 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1817,Z6860,Z1817,Z1817⟩,(R u116 Z2643 116),(R Z4408 u117 117)⟩⟩,⟨⟨⟨Z35,(R Z4949 u120 120),Z35,Z35⟩,⟨(R Z1123 u94 94),(R Z5744 u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2042,Z7274,Z2042,Z2042⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z327 71),(R Z5339 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1364,(R Z5862 u127 127),Z1364,Z1364⟩,⟨Z2240,Z7602,Z2240,Z2240⟩,Z3594⟩,⟨⟨Z620,Z5467,Z620,Z620⟩,⟨(R u1 Z1672 1),(R Z6769 u92 92),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u109 Z2429 109),Z7826,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3881⟩,⟨⟨Z895,(R Z5622 u120 120),Z895,Z895⟩,⟨(R u116 Z1847 116),Z6912,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R (R u116 (R Z2717 u84 84) 116) u120 120),Z4488⟩⟩,⟨⟨⟨Z88,Z5199,Z88,Z88⟩,⟨(R u71 Z1165 71),(R Z5773 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2082 u120 120),Z7494,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u71 Z363 71),Z5383,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u20 (R u12 Z1402 12) 20),(R Z5990 u92 92),(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨Z2256,(R Z7688 u92 92),Z2256,Z2256⟩,Z3670⟩,⟨⟨(R u80 (R u74 Z689 74) 80),(R Z5496 u120 120),(R u80 (R u74 Z689 74) 80),(R u80 (R u74 Z689 74) 80)⟩,⟨Z1732,Z6811,Z1732,Z1732⟩,(R u57 Z2512 57),Z4254⟩,⟨⟨Z954,(R Z5652 u127 127),Z954,Z954⟩,⟨Z1894,Z7015,Z1894,Z1894⟩,Z2850,(R Z4544 u120 120)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z5244 u120 120),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5803 u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),(R Z7526 u92 92),(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,Z3385⟩,⟨⟨(R u65 Z430 65),(R Z5417 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1485,Z6502,Z1485,Z1485⟩,⟨(R Z2290 u76 76),(R Z7737 u92 92),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3756⟩,⟨⟨(R u71 Z746 71),Z5516,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1760,Z6838,Z1760,Z1760⟩,(R u116 Z2587 116),Z4335⟩,⟨⟨(R u20 Z984 20),Z5688,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1963,Z7216,Z1963,Z1963⟩,(R u57 Z2947 57),Z4668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4718 u117 117) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1088,Z5718,Z1088,Z1088⟩,⟨(R u71 Z2007 71),(R Z7253 u92 92),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3022 57)⟩,⟨⟨Z296,(R (R Z5307 u117 117) u120 120),Z296,Z296⟩,⟨(R (R (R Z1311 u10 10) u30 30) u58 58),(R Z5848 u117 117),(R (R (R Z1311 u10 10) u30 30) u58 58),(R (R (R Z1311 u10 10) u30 30) u58 58)⟩,⟨Z2222,Z7587,Z2222,Z2222⟩,Z3534⟩,⟨⟨(R Z541 u76 76),(R Z5451 u120 120),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1591,Z6730,Z1591,Z1591⟩,⟨(R u126 Z2386 126),(R Z7763 u92 92),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3823⟩,⟨⟨(R u65 Z847 65),(R Z5578 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1822,Z6869,Z1822,Z1822⟩,(R u116 Z2648 116),Z4448⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4977,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1128 u94 94),(R Z5750 u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2053,Z7284,Z2053,Z2053⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨(R u71 Z331 71),(R Z5351 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1384,(R Z5866 u120 120),Z1384,Z1384⟩,⟨Z2244,Z7608,Z2244,Z2244⟩,Z3620⟩,⟨⟨(R u109 Z635 109),Z5471,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u65 Z1695 65),(R Z6796 u92 92),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u109 Z2440 109),Z4079⟩,⟨⟨Z908,(R Z5635 u120 120),Z908,Z908⟩,⟨(R u116 Z1856 116),Z6958,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R (R Z2741 u54 54) u61 61),(R Z4500 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5208,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5780 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z7502 u92 92),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u71 Z367 71),(R Z5400 u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u12 Z1406 12),Z6014,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u12 Z2261 12),(R Z7692 u92 92),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3689⟩,⟨⟨(R u7 Z716 7),(R Z5500 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1740,Z6815,Z1740,Z1740⟩,(R u121 Z2535 121),Z4271⟩,⟨⟨(R Z966 u84 84),(R Z5662 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1924,(R Z7178 u92 92),Z1924,Z1924⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z4580 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5256,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1235,(R Z5807 u117 117),Z1235,Z1235⟩,⟨(R u74 Z2175 74),Z7539,(R u74 Z2175 74),(R u74 Z2175 74)⟩,Z3439⟩,⟨⟨(R u74 Z483 74),Z5425,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6534 u92 92),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2294 u76 76),(R Z7742 u92 92),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3776⟩,⟨⟨(R u80 Z787 80),(R Z5529 u120 120),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1764,(R Z6842 u92 92),Z1764,Z1764⟩,Z2596,(R Z4356 u117 117)⟩,⟨⟨Z1023,(R Z5692 u127 127),Z1023,Z1023⟩,⟨Z1972,Z7220,Z1972,Z1972⟩,(R u121 Z2952 121),(R Z4684 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4723 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5724 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),Z7261,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z318 71),(R Z5312 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u74 Z1322 74),(R Z5852 u127 127),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2228,(R Z7591 u92 92),Z2228,Z2228⟩,Z3568⟩,⟨⟨(R u12 Z554 12),Z5455,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R Z1604 u127 127),(R Z6754 u92 92),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2393 126),Z7778,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3835⟩,⟨⟨(R u65 Z854 65),(R (R Z5585 u120 120) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1829,Z6880,Z1829,Z1829⟩,Z2665,(R Z4466 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5046 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1139 7),Z5755,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2067,Z7325,Z2067,Z2067⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z335 7),(R Z5362 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1389 u92 92),(R (R (R Z5870 u117 117) u120 120) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2248,Z7627,Z2248,Z2248⟩,Z3641⟩,⟨⟨(R (R (R Z674 u10 10) u16 16) u46 46),(R Z5480 u127 127),(R (R (R Z674 u10 10) u16 16) u46 46),(R (R (R Z674 u10 10) u16 16) u46 46)⟩,⟨(R u65 Z1703 65),Z6801,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u80 Z2484 80),(R Z4118 u127 127)⟩,⟨⟨(R Z912 u84 84),Z5641,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u116 Z1860 116),(R Z6982 u92 92),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u126 Z2816 126),Z4508⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5219 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z1183 20),(R Z5786 u120 120),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u121 Z2123 121),(R Z7512 u92 92),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3372⟩,⟨⟨Z387,Z5406,Z387,Z387⟩,⟨(R u20 (R u12 Z1411 12) 20),(R Z6062 u92 92),(R u20 (R u12 Z1411 12) 20),(R u20 (R u12 Z1411 12) 20)⟩,⟨Z2271,Z7707,Z2271,Z2271⟩,Z3707⟩,⟨⟨(R u7 Z723 7),(R (R Z5505 u117 117) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1749,Z6825,Z1749,Z1749⟩,(R u121 Z2548 121),(R Z4303 u120 120)⟩,⟨⟨(R u20 Z971 20),(R Z5669 u120 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1937,Z7203,Z1937,Z1937⟩,(R u64 Z2887 64),(R Z4610 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5275,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1265 121),(R Z5812 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2189,Z7551,Z2189,Z2189⟩,Z3449⟩,⟨⟨(R (R u74 Z487 74) u76 76),(R Z5430 u127 127),(R (R u74 Z487 74) u76 76),(R (R u74 Z487 74) u76 76)⟩,⟨Z1557,(R Z6554 u92 92),Z1557,Z1557⟩,⟨(R u109 Z2332 109),(R Z7747 u92 92),(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3783⟩,⟨⟨(R u80 Z800 80),Z5542,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1790,(R Z6847 u92 92),Z1790,Z1790⟩,Z2605,Z4364⟩,⟨⟨Z1051,(R Z5698 u117 117),Z1051,Z1051⟩,⟨Z1976,Z7224,Z1976,Z1976⟩,(R u121 Z2957 121),(R Z4696 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4728 u120 120) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,(R Z5737 u127 127),Z1114,Z1114⟩,⟨(R u71 Z2022 71),Z7266,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z322 71),(R Z5324 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1347,(R (R Z5857 u117 117) u120 120),Z1347,Z1347⟩,⟨Z2236,(R Z7596 u92 92),Z2236,Z2236⟩,Z3574⟩,⟨⟨(R (R u12 (R Z569 u10 10) 12) u16 16),(R Z5460 u117 117),(R (R u12 (R Z569 u10 10) 12) u16 16),(R (R u12 (R Z569 u10 10) 12) u16 16)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6759,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2408,Z7808,Z2408,Z2408⟩,Z3864⟩,⟨⟨(R u20 Z875 20),(R Z5597 u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1839 u52 52),Z6906,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u116 Z2706 116),Z4474⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5055 u120 120) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1149 7),(R Z5760 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2078,Z7489,Z2078,Z2078⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R u7 Z341 7),Z5375,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1393,Z5962,Z1393,Z1393⟩,⟨(R u12 Z2252 12),(R Z7645 u92 92),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3647⟩,⟨⟨(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46),(R Z5491 u120 120),(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46)⟩,⟨Z1723,Z6807,Z1723,Z1723⟩,(R u80 Z2495 80),Z4231⟩,⟨⟨(R Z916 u84 84),(R (R Z5647 u117 117) u120 120),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u116 Z1864 116),(R Z6993 u92 92),(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z2827,Z4532⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z5233,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u20 Z1200 20),(R Z5798 u117 117),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2136,(R Z7522 u92 92),Z2136,Z2136⟩,Z3378⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z5412 u117 117) u120 120),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1461,(R Z6362 u92 92),Z1461,Z1461⟩,⟨Z2279,(R Z7733 u92 92),Z2279,Z2279⟩,Z3713⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5509,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1755,Z6832,Z1755,Z1755⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z4316⟩,⟨⟨(R u20 Z976 20),(R Z5676 u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1954,Z7207,Z1954,Z1954⟩,(R u57 Z2940 57),Z4654⟩⟩,⟨⟨⟨Z269,(R Z5284 u127 127),Z269,Z269⟩,⟨(R u121 Z1274 121),(R Z5816 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2196,Z7565,Z2196,Z2196⟩,Z3509⟩,⟨⟨(R u74 Z491 74),Z5434,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1572,Z6717,Z1572,Z1572⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z7751 u92 92),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3789⟩,⟨⟨(R u80 (R Z807 u76 76) 80),Z5557,(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1813,Z6856,Z1813,Z1813⟩,(R Z2634 u52 52),Z4380⟩,⟨⟨(R Z1072 u117 117),(R Z5703 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1986 7),Z7234,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R u121 Z2964 121) u125 125),Z4704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4711 u117 117) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1077,Z5708,Z1077,Z1077⟩,⟨(R u7 Z1995 7),(R Z7250 u92 92),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3019 57)⟩,⟨⟨Z293,(R Z5302 u127 127),Z293,Z293⟩,⟨Z1282,(R Z5844 u120 120),Z1282,Z1282⟩,⟨Z2219,Z7581,Z2219,Z2219⟩,Z3530⟩,⟨⟨Z535,(R Z5442 u127 127),Z535,Z535⟩,⟨Z1584,Z6723,Z1584,Z1584⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z7759 u92 92),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3806⟩,⟨⟨(R u65 Z840 65),(R Z5574 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,Z6864,Z1818,Z1818⟩,(R u116 Z2645 116),(R Z4412 u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4963 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1124 u94 94),(R Z5746 u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2044,Z7275,Z2044,Z2044⟩,Z3071⟩,⟨⟨(R u71 Z328 71),Z5345,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1365,(R (R Z5863 u117 117) u120 120),Z1365,Z1365⟩,⟨Z2241,Z7604,Z2241,Z2241⟩,Z3595⟩,⟨⟨(R Z621 u45 45),Z5468,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u65 Z1689 65),Z6793,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2432,Z7831,Z2432,Z2432⟩,Z3927⟩,⟨⟨Z897,(R Z5624 u127 127),Z897,Z897⟩,⟨(R u116 Z1850 116),Z6916,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R (R u116 (R Z2718 u84 84) 116) u120 120),Z4490⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5205 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1167 71),Z5777,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,Z7495,Z2083,Z2083⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u71 Z364 71),Z5384,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u20 Z1403 20),Z5994,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u12 Z2257 12),(R Z7689 u92 92),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3671⟩,⟨⟨(R u80 (R u74 Z691 74) 80),Z5497,(R u80 (R u74 Z691 74) 80),(R u80 (R u74 Z691 74) 80)⟩,⟨Z1734,Z6812,Z1734,Z1734⟩,(R u57 Z2518 57),Z4264⟩,⟨⟨Z958,(R Z5659 u117 117),Z958,Z958⟩,⟨(R Z1895 u45 45),Z7021,(R Z1895 u45 45),(R Z1895 u45 45)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z4551 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5245,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5804 u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u74 Z2166 74),(R Z7527 u92 92),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3388⟩,⟨⟨(R u74 Z472 74),Z5419,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1487,Z6506,Z1487,Z1487⟩,⟨(R Z2291 u76 76),(R Z7738 u92 92),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3757⟩,⟨⟨(R u71 Z748 71),Z5519,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1761,(R Z6839 u92 92),Z1761,Z1761⟩,(R u116 Z2589 116),Z4342⟩,⟨⟨(R u20 Z987 20),(R Z5689 u117 117),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1968,(R Z7217 u92 92),Z1968,Z1968⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4670 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4719 u117 117) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5720,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),(R Z7254 u92 92),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3029 57)⟩,⟨⟨Z297,(R Z5308 u117 117),Z297,Z297⟩,⟨(R (R Z1312 u10 10) u58 58),(R (R Z5849 u117 117) u127 127),(R (R Z1312 u10 10) u58 58),(R (R Z1312 u10 10) u58 58)⟩,⟨Z2223,(R Z7588 u92 92),Z2223,Z2223⟩,Z3563⟩,⟨⟨(R Z543 u76 76),Z5452,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1601 u127 127),Z6750,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u126 Z2388 126),(R Z7765 u92 92),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3824⟩,⟨⟨(R u65 Z849 65),Z5579,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1823,Z6874,Z1823,Z1823⟩,(R u116 Z2649 116),(R Z4458 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5019,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1129,(R (R Z5751 u120 120) u127 127),Z1129,Z1129⟩,⟨Z2055,Z7287,Z2055,Z2055⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z332 71),Z5352,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1386,(R (R Z5867 u120 120) u127 127),Z1386,Z1386⟩,⟨Z2245,Z7613,Z2245,Z2245⟩,Z3632⟩,⟨⟨(R u109 Z644 109),(R Z5472 u127 127),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u65 Z1698 65),Z6798,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2452 u127 127),Z4087⟩,⟨⟨Z909,Z5636,Z909,Z909⟩,⟨Z1857,(R Z6961 u92 92),Z1857,Z1857⟩,(R (R Z2743 u54 54) u61 61),(R Z4502 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5209,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5782 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),Z7507,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3317⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z5401,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u20 (R u12 Z1408 12) 20),Z6018,(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨(R u12 Z2262 12),(R Z7693 u92 92),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3690⟩,⟨⟨(R u7 Z719 7),(R Z5502 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1741,Z6817,Z1741,Z1741⟩,(R u121 Z2541 121),Z4279⟩,⟨⟨(R Z967 u84 84),Z5663,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1925,Z7179,Z1925,Z1925⟩,(R (R Z2876 u120 120) u127 127),Z4594⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5257 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1239 57),(R Z5808 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u74 Z2177 74),Z7545,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3441⟩,⟨⟨(R u74 Z484 74),Z5426,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6538 u92 92),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u109 Z2323 109),(R Z7743 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3778⟩,⟨⟨(R u80 Z794 80),(R Z5531 u127 127),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1773,(R Z6843 u92 92),Z1773,Z1773⟩,(R u116 Z2598 116),(R Z4358 u120 120)⟩,⟨⟨Z1030,(R Z5694 u117 117),Z1030,Z1030⟩,⟨Z1973,Z7221,Z1973,Z1973⟩,(R u121 Z2953 121),Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4724 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1103,(R Z5734 u117 117),Z1103,Z1103⟩,⟨(R u71 Z2018 71),Z7262,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z319 71),Z5314,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5853 u117 117),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2230,(R Z7592 u92 92),Z2230,Z2230⟩,Z3569⟩,⟨⟨(R u12 Z555 12),Z5457,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1605 u127 127),Z6755,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 Z2394 126),Z7787,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3854⟩,⟨⟨(R u65 Z856 65),(R Z5586 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1831,Z6903,Z1831,Z1831⟩,(R u116 Z2694 116),(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5048 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1143 7),(R Z5757 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2069,(R Z7353 u92 92),Z2069,Z2069⟩,(R u64 Z3221 64)⟩,⟨⟨(R u7 Z337 7),(R Z5370 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1390 u92 92),(R (R Z5871 u117 117) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u12 Z2249 12),Z7631,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3642⟩,⟨⟨(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46),Z5488,(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z6802,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u80 Z2487 80),(R Z4119 u127 127)⟩,⟨⟨(R Z913 u84 84),(R Z5642 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 Z1861 116),Z6988,(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R u126 Z2818 126),(R Z4510 u127 127)⟩⟩,⟨⟨⟨Z141,Z5220,Z141,Z141⟩,⟨(R u20 Z1189 20),(R (R Z5787 u120 120) u127 127),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u121 Z2125 121),Z7515,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3373⟩,⟨⟨(R u1 Z398 1),(R Z5407 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u20 Z1412 20),(R Z6194 u92 92),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2273,Z7713,Z2273,Z2273⟩,Z3708⟩,⟨⟨(R u7 Z725 7),(R Z5506 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1751,Z6828,Z1751,Z1751⟩,(R Z2556 u117 117),(R Z4304 u120 120)⟩,⟨⟨(R u20 Z972 20),Z5670,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7204,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2888,(R Z4618 u127 127)⟩⟩,⟨⟨⟨Z247,Z5279,Z247,Z247⟩,⟨(R u121 Z1268 121),(R (R Z5813 u117 117) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2191,Z7557,Z2191,Z2191⟩,Z3452⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z5431,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1560,(R Z6558 u92 92),Z1560,Z1560⟩,⟨(R u109 Z2334 109),(R Z7748 u92 92),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3784⟩,⟨⟨(R u80 Z804 80),Z5549,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1799,Z6849,Z1799,Z1799⟩,Z2611,(R Z4366 u127 127)⟩,⟨⟨Z1054,(R Z5699 u120 120),Z1054,Z1054⟩,⟨Z1977,Z7226,Z1977,Z1977⟩,(R u121 Z2961 121),(R Z4698 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4730 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1115,Z5738,Z1115,Z1115⟩,⟨(R u71 Z2023 71),Z7267,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z324 71),(R Z5326 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1349,(R (R Z5859 u117 117) u127 127),Z1349,Z1349⟩,⟨Z2237,Z7598,Z2237,Z2237⟩,Z3575⟩,⟨⟨(R u12 (R Z570 u10 10) 12),(R Z5461 u120 120),(R u12 (R Z570 u10 10) 12),(R u12 (R Z570 u10 10) 12)⟩,⟨Z1659,Z6760,Z1659,Z1659⟩,⟨(R Z2423 u45 45),Z7822,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3866⟩,⟨⟨(R u20 Z877 20),Z5611,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1844 u52 52),(R Z6907 u92 92),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R (R u116 Z2713 116) u120 120),Z4476⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z5056 u127 127),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u71 Z1158 71),Z5768,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2079 u120 120),Z7490,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u7 Z344 7),(R Z5379 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u20 Z1396 20),Z5966,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2253,(R Z7647 u92 92),Z2253,Z2253⟩,Z3653⟩,⟨⟨(R u80 (R u74 Z679 74) 80),Z5492,(R u80 (R u74 Z679 74) 80),(R u80 (R u74 Z679 74) 80)⟩,⟨Z1724,(R Z6808 u92 92),Z1724,Z1724⟩,(R u80 Z2498 80),(R Z4239 u117 117)⟩,⟨⟨Z917,(R (R Z5649 u117 117) u127 127),Z917,Z917⟩,⟨Z1866,(R Z6995 u92 92),Z1866,Z1866⟩,Z2830,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5234 u127 127),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1210,(R Z5799 u120 120),Z1210,Z1210⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7523 u92 92),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3380⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z5414 u117 117) u127 127),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6406,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2280,(R Z7734 u92 92),Z2280,Z2280⟩,Z3715⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5511,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1757,Z6833,Z1757,Z1757⟩,(R (R Z2584 u52 52) u58 58),Z4322⟩,⟨⟨(R u20 Z978 20),(R Z5677 u120 120),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1959,Z7210,Z1959,Z1959⟩,(R u57 Z2941 57),(R Z4662 u120 120)⟩⟩,⟨⟨⟨Z270,Z5296,Z270,Z270⟩,⟨(R u121 Z1276 121),(R Z5840 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,Z7567,Z2198,Z2198⟩,Z3512⟩,⟨⟨(R (R u74 Z492 74) u76 76),Z5437,(R (R u74 Z492 74) u76 76),(R (R u74 Z492 74) u76 76)⟩,⟨Z1578,Z6718,Z1578,Z1578⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z7753 u92 92),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3792⟩,⟨⟨(R u80 Z808 80),(R Z5558 u127 127),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1814,Z6857,Z1814,Z1814⟩,(R Z2635 u52 52),Z4388⟩,⟨⟨(R Z1073 u117 117),(R (R Z5704 u117 117) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1987 7),Z7237,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4706 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22972 ok22972)
