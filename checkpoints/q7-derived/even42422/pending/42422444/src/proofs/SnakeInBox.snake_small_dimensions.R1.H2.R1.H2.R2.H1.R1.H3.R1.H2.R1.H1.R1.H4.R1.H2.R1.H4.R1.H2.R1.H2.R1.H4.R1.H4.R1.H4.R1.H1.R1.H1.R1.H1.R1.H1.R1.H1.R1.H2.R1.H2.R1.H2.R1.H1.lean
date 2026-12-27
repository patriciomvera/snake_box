import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s28055 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126458870415456) (lf 155653) (lf 155653)) (node (lf 3154468903) (lf 6125039689778361270292) (lf 3154468903) (lf 3154468903)) (lf 114912858317001) (lf 2023603)) (node (node (lf 401425) (lf 123156845821996) (lf 401425) (lf 401425)) (node (lf 16644571321) (lf 6125057710773940551712) (lf 16644571321) (lf 16644571321)) (lf 122610245066955) (lf 3260681)) (node (node (lf 10805813403) (lf 8634031101774372962380) (lf 10805813403) (lf 10805813403)) (node (lf 15235342531) (lf 1071957877524906022) (lf 15235342531) (lf 15235342531)) (lf 15504007331) (lf 3162439)) (node (node (lf 303109) (lf 136354877866086) (lf 303109) (lf 303109)) (node (lf 1663051) (lf 8560289157077627813956) (lf 1663051) (lf 1663051)) (lf 136904835899593) (lf 3408249))) (node (node (node (lf 303109) (lf 94568469331996) (lf 303109) (lf 303109)) (node (lf 1450033) (lf 972868788909555732) (lf 1450033) (lf 1450033)) (lf 14698586323) (lf 2089207)) (node (node (lf 10134659219) (lf 8412670162993851039802) (lf 10134659219) (lf 10134659219)) (node (lf 35738356244527) (lf 7674737335355692335136) (lf 35738356244527) (lf 35738356244527)) (lf 1826911) (lf 3162391)) (node (node (lf 6375596055) (lf 9150639015030982262860) (lf 6375596055) (lf 6375596055)) (node (lf 125908377215173) (lf 118759605272624) (lf 125908377215173) (lf 125908377215173)) (lf 128108474179749) (lf 3244369)) (node (node (lf 3288653861) (lf 6051198665889813790732) (lf 3288653861) (lf 3288653861)) (node (lf 44535388921925) (lf 8560289163674697580624) (lf 44535388921925) (lf 44535388921925)) (lf 131407411765419) (lf 3383707))) (node (node (node (lf 42334217805837) (lf 9371927859933582409756) (lf 42334217805837) (lf 42334217805837)) (node (lf 417827) (lf 999917874464931860) (lf 417827) (lf 417827)) (lf 117112149942421) (lf 1007707)) (node (node (lf 85771907383428) (lf 8633995066380284166208) (lf 85771907383428) (lf 85771907383428)) (node (lf 17114325179) (lf 828759099465662500) (lf 17114325179) (lf 17114325179)) (lf 1144037465621479582) (lf 3211559)) (node (node (lf 53330676293661) (lf 9371999948313946046548) (lf 53330676293661) (lf 53330676293661)) (node (lf 127007486189767) (lf 118760410644548) (lf 127007486189767) (lf 127007486189767)) (lf 128108608643271) (lf 3162463)) (node (node (lf 102815948431523) (lf 828747003226963980) (lf 102815948431523) (lf 102815948431523)) (lf 14027432133) (lf 69826438291503) (lf 105564659515436))) (node (node (node (lf 647185) (lf 7822338316140471222316) (lf 647185) (lf 647185)) (node (lf 12416508055) (lf 828750302701420570) (lf 12416508055) (lf 12416508055)) (lf 136354006204616) (lf 140203706269886)) (node (node (lf 102814874558611) (lf 9371864833728054919240) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115624272048) (lf 1044953871812460580) (lf 106115624272048) (lf 106115624272048)) (lf 15101272225) (lf 3359035)) (node (node (lf 2885984291) (lf 9372063002007264231514) (lf 2885984291) (lf 2885984291)) (node (lf 7047094345) (lf 1071978769453793374) (lf 7047094345) (lf 7047094345)) (lf 9076870068535266394278) (lf 3457383)) (node (node (lf 11068262641749675245580) (lf 7674638245168773726220) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 14027448523) (lf 1144045712696787118) (lf 136352864600136)))) (node (node (node (node (lf 548883) (lf 139653010145376) (lf 548883) (lf 548883)) (node (lf 7449468967) (lf 7305631310497920057364) (lf 7449468967) (lf 7449468967)) (lf 123709085556881) (lf 135255098540210)) (node (node (lf 5436219409) (lf 126455380754476) (lf 5436219409) (lf 5436219409)) (node (lf 11585104751532957909018) (lf 8191093047033168429088) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 999919527894007962) (lf 3244301)) (node (node (lf 10805813389) (lf 9150566957436944203852) (lf 10805813389) (lf 10805813389)) (node (lf 1613893) (lf 8560181054193896308774) (lf 1613893) (lf 1613893)) (lf 1876069) (lf 3342663)) (node (node (lf 125905692565637) (lf 9372063010803357253738) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175328519692063703115) (lf 8781587036667273412678) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 136355080093896) (lf 3506553))) (node (node (node (lf 4630618117) (lf 8412580074508629049372) (lf 4630618117) (lf 4630618117)) (node (lf 4362477613) (lf 8560081965106489327636) (lf 4362477613) (lf 4362477613)) (lf 14698569875) (lf 206716307161192)) (node (node (lf 10403111059) (lf 8634058113476532584506) (lf 10403111059) (lf 10403111059)) (node (lf 69823350956063) (lf 972888580924456992) (lf 69823350956063) (lf 69823350956063)) (lf 6510338079) (lf 3162395)) (node (node (lf 12819112095) (lf 9372062994310682837068) (lf 12819112095) (lf 12819112095)) (node (lf 125907840311429) (lf 972886382974910512) (lf 125907840311429) (lf 125907840311429)) (lf 125909249589412) (lf 3375445)) (node (node (lf 7046832167) (lf 828743704692031500) (lf 7046832167) (lf 7046832167)) (lf 42336231399437) (lf 129207784521898) (lf 3539327))) (node (node (node (lf 95118293082253) (lf 9371972895929856196636) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466515) (lf 6125039690877872898070) (lf 1466515) (lf 1466515)) (lf 14295802005) (lf 2089087)) (node (node (lf 954848892909928580) (lf 116561118134336) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 17114325151) (lf 891813892295540772) (lf 17114325151) (lf 17114325151)) (lf 1843297) (lf 3195179)) (node (node (lf 10625756967207516225552) (lf 8486511200076538052698) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 126457260597442) (lf 118760544862278) (lf 126457260597442) (lf 126457260597442)) (lf 131407277777063) (lf 3375457)) (node (node (lf 129205167022243) (lf 6051252709085342334988) (lf 129205167022243) (lf 129205167022243)) (lf 936861435992506508) (lf 13503584176538181550126) (lf 125355869110316))) (node (node (node (lf 1433745) (lf 112161729380396) (lf 1433745) (lf 1433745)) (node (lf 12819259543) (lf 972867689800564762) (lf 12819259543) (lf 12819259543)) (lf 52232909840411) (lf 3195139)) (node (node (lf 837756402579759250) (lf 9371900862525073948744) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115221553312) (lf 828759099599880230) (lf 106115221553312) (lf 106115221553312)) (lf 1859683) (lf 3162431)) (node (node (lf 12013838499) (lf 9371981940512506298464) (lf 12013838499) (lf 12013838499)) (node (lf 128106595147973) (lf 7674737355146901635140) (lf 128106595147973) (lf 128106595147973)) (lf 9076870067985174806694) (lf 3162479)) (node (node (lf 95119232770189) (lf 936849886958714892) (lf 95119232770189) (lf 95119232770189)) (lf 13893198023) (lf 974947) (lf 139651667968076)))) (node (node (node (node (lf 1597573) (lf 1917034) (lf 1597573) (lf 1597573)) (node (lf 12819243183) (lf 8560009907512451268628) (lf 12819243183) (lf 12819243183)) (lf 941365585509941392) (lf 991351)) (node (node (lf 11879587985) (lf 136350985551916) (lf 11879587985) (lf 11879587985)) (node (lf 105015911211163) (lf 7674593220167616217120) (lf 105015911211163) (lf 105015911211163)) (lf 1794205) (lf 3162383)) (node (node (lf 2214846491) (lf 8634103159368411021388) (lf 2214846491) (lf 2214846491)) (node (lf 55531042054213) (lf 8560289140584953397286) (lf 55531042054213) (lf 55531042054213)) (lf 59930162274341) (lf 3244363)) (node (node (lf 125355399856260) (lf 720657312494387220) (lf 125355399856260) (lf 125355399856260)) (node (lf 129206509461699) (lf 8560289158177139441734) (lf 129206509461699) (lf 129206509461699)) (lf 61030076801067) (lf 3375485))) (node (node (node (lf 11074117765) (lf 109961632350236) (lf 11074117765) (lf 11074117765)) (node (lf 106114751766673) (lf 118759605043220) (lf 106114751766673) (lf 106114751766673)) (lf 186922681647172) (lf 136905775325369)) (node (node (lf 14161240211) (lf 8634103149472806371386) (lf 14161240211) (lf 14161240211)) (node (lf 12953575611) (lf 999917875270238240) (lf 12953575611) (lf 12953575611)) (lf 105785658228184424664121374) (lf 3293467)) (node (node (lf 14966579355) (lf 8634103163766457532500) (lf 14966579355) (lf 14966579355)) (node (lf 8412634141899923931268) (lf 1044953872617766960) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 61029942616103) (lf 3539285)) (node (node (lf 860197) (lf 7453151215494289850380) (lf 860197) (lf 860197)) (lf 12248998395249496195084) (lf 7315693645) (lf 116558702215196))) (node (node (node (lf 112711552835717) (lf 136349911810076) (lf 112711552835717) (lf 112711552835717)) (node (lf 20669939732) (lf 8560036930209727168534) (lf 20669939732) (lf 20669939732)) (lf 1540295950055653398) (lf 14093884496544902398014)) (node (node (lf 10604437650) (lf 125357211287616) (lf 10604437650) (lf 10604437650)) (node (lf 175926223028272) (lf 1044936279626416164) (lf 175926223028272) (lf 175926223028272)) (lf 193520556703776) (lf 3522861)) (node (node (lf 123708011454621) (lf 9371972930014716657754) (lf 123708011454621) (lf 123708011454621)) (node (lf 44535120453701) (lf 118760813297738) (lf 44535120453701) (lf 44535120453701)) (lf 131407143526599) (lf 3514795)) (node (node (lf 1053944578930204834) (lf 7674566187574735667212) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 6376005711) (lf 131407411994799) (lf 125357211287616))) (node (node (node (lf 1695919) (lf 8634031084182186917932) (lf 1695919) (lf 1695919)) (node (lf 16577257623) (lf 118759605092378) (lf 16577257623) (lf 16577257623)) (lf 12765696389844702937114) (lf 3350935)) (node (node (lf 981886983952621714) (lf 123158724870216) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 5033746499) (lf 855785095410728998) (lf 5033746499) (lf 5033746499)) (lf 6913024035) (lf 3375425)) (node (node (lf 15235080355) (lf 139653010145376) (lf 15235080355) (lf 15235080355)) (node (lf 119311039013061) (lf 7674755369545411149892) (lf 119311039013061) (lf 119311039013061)) (lf 8121032807) (lf 3309935)) (node (node (lf 96768634470540) (lf 1044953870201847820) (lf 96768634470540) (lf 96768634470540)) (lf 16040714439) (lf 1007699) (lf 128657088397396)))) (node (node (node (node (lf 106663500726404) (lf 139654620758136) (lf 106663500726404) (lf 106663500726404)) (node (lf 16040452267) (lf 972867689397911572) (lf 16040452267) (lf 16040452267)) (lf 1728595) (lf 17114800375)) (node (node (lf 1204243) (lf 105565599039546) (lf 1204243) (lf 1204243)) (node (lf 104466155389082) (lf 936849888300892192) (lf 104466155389082) (lf 104466155389082)) (lf 1745101) (lf 3293455)) (node (node (lf 2080595991) (lf 8634112166567665778764) (lf 2080595991) (lf 2080595991)) (node (lf 125907571876035) (lf 1044953872215113770) (lf 125907571876035) (lf 125907571876035)) (lf 13134568224772871192612) (lf 3457357)) (node (node (lf 11745419427) (lf 14497022075) (lf 11745419427) (lf 11745419427)) (node (lf 1053962173398221003) (lf 999917878088810570) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 109412288176133265261412394) (lf 3473789))) (node (node (node (lf 13221798021) (lf 8412670146501176623132) (lf 13221798021) (lf 13221798021)) (node (lf 105564995960976) (lf 7674737328758622568468) (lf 105564995960976) (lf 105564995960976)) (lf 14564368595) (lf 136905708208312)) (node (node (lf 5704425491) (lf 9371999934020294885434) (lf 5704425491) (lf 5704425491)) (node (lf 140200686117039) (lf 828753601907441700) (lf 140200686117039) (lf 140200686117039)) (lf 140202699612367) (lf 3211553)) (node (node (lf 8191210140627843104918) (lf 126458065109076) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630279) (lf 999903583229689918) (lf 1630279) (lf 1630279)) (lf 108203214782563847118798918) (lf 3391835)) (node (node (lf 10994736874783114616866) (lf 8559955859918876213260) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 114912724082829) (lf 69826438324327) (lf 126454307012636))) (node (node (node (lf 918828891648401540) (lf 7527136367765052981292) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416606375) (lf 999917874599149590) (lf 12416606375) (lf 12416606375)) (lf 136904298930377) (lf 140203773386943)) (node (node (lf 10404368998033204142098) (lf 136352327729216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106115691389105) (lf 972886382169604132) (lf 106115691389105) (lf 106115691389105)) (lf 123710025179345) (lf 3424565)) (node (node (lf 8265006124671624773776) (lf 9150639022727563657306) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7047028807) (lf 1044949475108126800) (lf 7047028807) (lf 7047028807)) (lf 135805726941351) (lf 3424613)) (node (node (lf 26941055131661) (lf 828753600296828940) (lf 26941055131661) (lf 26941055131661)) (lf 7449731147) (lf 140203773452463) (lf 116561655005256))) (node (node (node (lf 2214731789) (lf 119858310889516) (lf 2214731789) (lf 2214731789)) (node (lf 1107986675349635222) (lf 8560172040397571784730) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 14967070923) (lf 3383707)) (node (node (lf 15944730714125) (lf 128656283091016) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 936849888703545382) (lf 14161584323) (lf 14161584323)) (lf 15369789635) (lf 3547567)) (node (node (lf 1351717) (lf 9371999957110039068772) (lf 1351717) (lf 1351717)) (node (lf 972891882211819716) (lf 8560226106682844512324) (lf 972891882211819716) (lf 972891882211819716)) (lf 8121032777) (lf 3391859)) (node (node (lf 3288719403) (lf 7305604288900155785236) (lf 3288719403) (lf 3288719403)) (lf 101553310987325458780586000) (lf 679987) (lf 1785946))))) (node (node (node (node (node (lf 286725) (lf 128657893703776) (lf 286725) (lf 286725)) (node (lf 4228243499) (lf 6493974571253223391252) (lf 4228243499) (lf 4228243499)) (lf 123709085573325) (lf 1859795)) (node (node (lf 663569) (lf 8634103141776224976940) (lf 663569) (lf 663569)) (node (lf 1531963) (lf 6493992592248802672672) (lf 1531963) (lf 1531963)) (lf 122610245066907) (lf 3326217)) (node (node (lf 86322065875085) (lf 116561923440716) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 7674728331454972461094) (lf 14161633475) (lf 14161633475)) (lf 15772442819) (lf 3211591)) (node (node (lf 827429) (lf 9372063008604333998182) (lf 827429) (lf 827429)) (node (lf 58829979623499) (lf 972891882009526342) (lf 58829979623499) (lf 58829979623499)) (lf 1117020816129425608) (lf 3424633))) (node (node (node (lf 565253) (lf 8412553052910864777244) (lf 565253) (lf 565253)) (node (lf 3288719405) (lf 8560036929110215540756) (lf 3288719405) (lf 3288719405)) (lf 14295916739) (lf 2023655)) (node (node (lf 10403094675) (lf 8634031091878768312378) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244511) (lf 972886381901168672) (lf 35738356244511) (lf 35738356244511)) (lf 6510338139) (lf 3227927)) (node (node (lf 6375858207) (lf 9371999943915899535436) (lf 6375858207) (lf 6375858207)) (node (lf 117111478853765) (lf 1044936280431722544) (lf 117111478853765) (lf 117111478853765)) (lf 127558718603460) (lf 3260753)) (node (node (lf 319525) (lf 6124985642184786214924) (lf 319525) (lf 319525)) (node (lf 59928820162635) (lf 8781695128555888640080) (lf 59928820162635) (lf 59928820162635)) (lf 130857656139978) (lf 3408255))) (node (node (node (lf 9887652997286160605188) (lf 8412724189696705167388) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 417811) (lf 1044953870738718740) (lf 417811) (lf 417811)) (lf 14564368581) (lf 1007675)) (node (node (lf 954848892909928580) (lf 112163071557696) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140200551866543) (lf 972874287541518372) (lf 140200551866543) (lf 140200551866543)) (lf 9371954918371161129118) (lf 3227943)) (node (node (lf 10625612834976808796176) (lf 136353669906516) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 127007486173379) (lf 999906881764573252) (lf 127007486173379) (lf 127007486173379)) (lf 128108608643239) (lf 3244383)) (node (node (lf 129204227498147) (lf 7305604284502109274124) (lf 129204227498147) (lf 129204227498147)) (lf 114912724033677) (lf 13503584176538450182222) (lf 112161729380396))) (node (node (node (lf 647215) (lf 8265060173910305767468) (lf 647215) (lf 647215)) (node (lf 16577405095) (lf 7305631313796454940698) (lf 16577405095) (lf 16577405095)) (lf 136354476007624) (lf 1148553160883421374)) (node (node (lf 120407060603027) (lf 8043735289215570313288) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115624272032) (lf 8781695104366632828964) (lf 106115624272032) (lf 106115624272032)) (lf 15101206689) (lf 3391803)) (node (node (lf 2886000675) (lf 125359358771296) (lf 2886000675) (lf 2886000675)) (node (lf 12101532530700077023300) (lf 972885284402790462) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 8781695141208057757862) (lf 3359083)) (node (node (lf 11068532859376786292772) (lf 8560081960708442816524) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 14027448519) (lf 1144045712428351662) (lf 116561923440716)))) (node (node (node (node (lf 1161964990027153412) (lf 128658162139236) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 7449600047) (lf 7453205263087864905748) (lf 7449600047) (lf 7449600047)) (lf 123709085524113) (lf 2023543)) (node (node (lf 10805715085) (lf 128654404042796) (lf 10805715085) (lf 10805715085)) (node (lf 11585104749883086422042) (lf 8560027928508030550048) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1843419) (lf 3260685)) (node (node (lf 10537312397) (lf 8634085144969901506636) (lf 10537312397) (lf 10537312397)) (node (lf 46734412128323) (lf 972891879862042662) (lf 46734412128323) (lf 46734412128323)) (lf 59930430971973) (lf 3408201)) (node (node (lf 94569074278532) (lf 139654620758136) (lf 94569074278532) (lf 94569074278532)) (node (lf 12175328519692063694914) (lf 999917877820375110) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 136355080077512) (lf 3539321))) (node (node (node (lf 4630683653) (lf 105563585773596) (lf 4630683653) (lf 4630683653)) (node (lf 4362477585) (lf 882806691967041556) (lf 4362477585) (lf 4362477585)) (lf 981901281160872082) (lf 25233924214)) (node (node (lf 12013723795) (lf 119859250413626) (lf 12013723795) (lf 12013723795)) (node (lf 11732417495893935505438) (lf 972891879459389472) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 69825498701855) (lf 3195163)) (node (node (lf 14966595743) (lf 119860995244116) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182341) (lf 8560181059691454447664) (lf 125908377182341) (lf 125908377182341)) (lf 127558718357668) (lf 3391829)) (node (node (lf 860199) (lf 7010429357724455305228) (lf 860199) (lf 860199)) (lf 59928820162629) (lf 7315742821) (lf 94568469331996))) (node (node (node (lf 112710479126669) (lf 126454307012636) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550824099) (lf 828752501456273430) (lf 12550824099) (lf 12550824099)) (lf 972894631594852500) (lf 69826438225983)) (node (node (lf 116558702747780) (lf 119859653066816) (lf 116558702747780) (lf 116558702747780)) (node (lf 9371810785588751483038) (lf 936849888569327652) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 53332689952801) (lf 3260715)) (node (node (lf 106113677910173) (lf 123159932829786) (lf 106113677910173) (lf 106113677910173)) (node (lf 126457663258823) (lf 1044943977549987910) (lf 126457663258823) (lf 126457663258823)) (lf 135805324288199) (lf 3408225)) (node (node (lf 837765199746654370) (lf 6125039685380314759180) (lf 837765199746654370) (lf 837765199746654370)) (lf 1695823) (lf 110621361574202983892762670) (lf 1409068))) (node (node (node (lf 1695889) (lf 9150503889449974857772) (lf 1695889) (lf 1695889)) (node (lf 12013854871) (lf 828753601236353050) (lf 12013854871) (lf 12013854871)) (lf 50033349713947) (lf 3227907)) (node (node (lf 981871590655615122) (lf 8265123239698251857992) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1597507) (lf 7305703377987562766374) (lf 1597507) (lf 1597507)) (lf 6913040483) (lf 3277119)) (node (node (lf 15235063971) (lf 128657893703776) (lf 15235063971) (lf 15235063971)) (node (lf 119311039013063) (lf 972886384317087812) (lf 119311039013063) (lf 119311039013063)) (lf 1908841) (lf 3244399)) (node (node (lf 97318390243469) (lf 118759604977676) (lf 97318390243469) (lf 97318390243469)) (lf 14966972619) (lf 974931) (lf 119860995244116)))) (node (node (node (node (lf 1335443) (lf 139653681234026) (lf 1335443) (lf 1335443)) (node (lf 16040468655) (lf 6125057704176870785044) (lf 16040468655) (lf 16040468655)) (lf 1008921229322190992) (lf 8523800679)) (node (node (lf 14027071633) (lf 139649520484396) (lf 14027071633) (lf 14027071633)) (node (lf 102816351084699) (lf 8560036935707285307424) (lf 102816351084699) (lf 102816351084699)) (lf 1843413) (lf 3211535)) (node (node (lf 2214846487) (lf 125358016593996) (lf 2214846487) (lf 2214846487)) (node (lf 55531042086981) (lf 8781650069469870669862) (lf 55531042086981) (lf 55531042086981)) (lf 13134568226422340206660) (lf 3260747)) (node (node (lf 1026915284114751620) (lf 792714906532446228) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129207314768067) (lf 8781650087062056714310) (lf 129207314768067) (lf 129207314768067)) (lf 61030076604459) (lf 3391869))) (node (node (node (lf 13221601413) (lf 9371846795140289593372) (lf 13221601413) (lf 13221601413)) (node (lf 864788446912544912) (lf 1044936278552674324) (lf 864788446912544912) (lf 864788446912544912)) (lf 186922681647124) (lf 136904835801273)) (node (node (lf 7748434236364146507923) (lf 125356808634426) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200686117051) (lf 1044953871544025120) (lf 140200686117051) (lf 140200686117051)) (lf 140202833862875) (lf 3326235)) (node (node (lf 12819095703) (lf 125358553464916) (lf 12819095703) (lf 12819095703)) (node (lf 8412670170696942895236) (lf 882809992917844030) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 57731273252903) (lf 3408215)) (node (node (lf 860209) (lf 7674512144379207122956) (lf 860209) (lf 860209)) (lf 12249124496039062568972) (lf 7315693613) (lf 119857237147676))) (node (node (node (lf 112711552966797) (lf 139648446742556) (lf 112711552966797) (lf 112711552966797)) (node (lf 169328146415636) (lf 8560081966206000955414) (lf 169328146415636) (lf 169328146415636)) (lf 123709622493385) (lf 14093884496544365527102)) (node (node (lf 1269787) (lf 126456722931776) (lf 1269787) (lf 1269787)) (node (lf 175926223028256) (lf 1071957877390688292) (lf 175926223028256) (lf 175926223028256)) (lf 15101321433) (lf 3309873)) (node (node (lf 123708011454609) (lf 126458467762266) (lf 123708011454609) (lf 123708011454609)) (node (lf 4899528773) (lf 1044946176573243466) (lf 4899528773) (lf 4899528773)) (lf 131407143526567) (lf 3342691)) (node (node (lf 1053944579064422562) (lf 972865489837752332) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 7449747535) (lf 140203773485263) (lf 128655746220096))) (node (node (node (lf 113261375897744) (lf 116559775957036) (lf 113261375897744) (lf 113261375897744)) (node (lf 855785096216887446) (lf 999900282681540634) (lf 855785096216887446) (lf 855785096216887446)) (lf 12765696388194831515674) (lf 3416479)) (node (node (lf 1286173) (lf 9371954905720602493000) (lf 1286173) (lf 1286173)) (node (lf 5570617411) (lf 882806693175001126) (lf 5570617411) (lf 5570617411)) (lf 106993846205060452603936802) (lf 3408193)) (node (node (lf 12013887651) (lf 126459138850916) (lf 12013887651) (lf 12013887651)) (node (lf 128107132035269) (lf 8560199085085080240196) (lf 128107132035269) (lf 128107132035269)) (lf 7047274569) (lf 3342703)) (node (node (lf 95119165653132) (lf 6051225691885624573972) (lf 95119165653132) (lf 95119165653132)) (lf 16040845519) (lf 1007667) (lf 1736788)))) (node (node (node (node (lf 1089541) (lf 7379472334386467536924) (lf 1089541) (lf 1089541)) (node (lf 12819226791) (lf 8560027921910960783380) (lf 12819226791) (lf 12819226791)) (lf 696403) (lf 16712130791)) (node (node (lf 1543675923) (lf 8633995063081749282874) (lf 1543675923) (lf 1543675923)) (node (lf 102816283967642) (lf 118759605141536) (lf 102816283967642) (lf 102816283967642)) (lf 1745053) (lf 3326223)) (node (node (lf 4228112411) (lf 126457528238156) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 882806693846089776) (lf 125907840311491) (lf 125907840311491)) (lf 128108474425541) (lf 3490125)) (node (node (lf 15503515811) (lf 5534689831825006821388) (lf 15503515811) (lf 15503515811)) (node (lf 1053962173263995074) (lf 1044953874362597450) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 109412288167125515646877738) (lf 3506557))) (node (node (node (lf 882795696851353733) (lf 116558702215196) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 105564995944592) (lf 8560181044298291658772) (lf 105564995944592) (lf 105564995944592)) (lf 119311307530437) (lf 136904768684216)) (node (node (lf 1946329093) (lf 136351925076026) (lf 1946329093) (lf 1946329093)) (node (lf 140200686117023) (lf 972868789983297572) (lf 140200686117023) (lf 140200686117023)) (lf 140202699612319) (lf 3244321)) (node (node (lf 1318945) (lf 9150621005030519259220) (lf 1318945) (lf 1318945)) (node (lf 6912811079) (lf 891820490707484740) (lf 6912811079) (lf 6912811079)) (lf 108203214782563847118798886) (lf 3440987)) (node (node (lf 10994736881380318601250) (lf 8781316788803793485836) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 13758980293) (lf 61030076833871) (lf 128653330300956))) (node (node (node (lf 918828892453732493) (lf 8633941012189639344172) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416606359) (lf 1044953870872936470) (lf 12416606359) (lf 12416606359)) (lf 1117015867454554312) (lf 140204243271902)) (node (node (lf 10404369013426501156891) (lf 139650862661696) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106115691389089) (lf 8560181053094384680996) (lf 106115691389089) (lf 106115691389089)) (lf 123710025179297) (lf 3473717)) (node (node (lf 1008911880453079184) (lf 9371999951612480929882) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 57729796874309) (lf 122060287705182) (lf 57729796874309) (lf 57729796874309)) (lf 131407143297191) (lf 3457381)) (node (node (lf 59926672416811) (lf 7674593209172499939340) (lf 59926672416811) (lf 59926672416811)) (lf 6375989319) (lf 1144045712696983758) (lf 119860189937736))) (node (node (node (lf 3288473613) (lf 9150566939844758159404) (lf 3288473613) (lf 3288473613)) (node (lf 1107989974287171734) (lf 8560226083593100328986) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 14698569931) (lf 3178761)) (node (node (lf 18143888187405) (lf 136352864600136) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 118759605190694) (lf 15235326147) (lf 15235326147)) (lf 15369789603) (lf 3195205)) (node (node (lf 303139) (lf 136354743648356) (lf 303139) (lf 303139)) (node (lf 1044949476249747652) (lf 999917877686157380) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 136904835916005) (lf 3424627)) (node (node (lf 3288719399) (lf 7674539170375017906196) (lf 3288719399) (lf 3288719399)) (lf 12396576851988690042896) (lf 13651140118577370775602) (lf 136354072559706))))) (node (node (node (node (node (lf 548869) (lf 1835104) (lf 548869) (lf 548869)) (node (lf 7449468971) (lf 828750302298767380) (lf 7449468971) (lf 7449468971)) (lf 123709085573321) (lf 1859763)) (node (node (lf 3288604689) (lf 125355869110316) (lf 3288604689) (lf 3288604689)) (node (lf 34638576050203) (lf 828752502127362080) (lf 34638576050203) (lf 34638576050203)) (lf 122610245001371) (lf 3178765)) (node (node (lf 10537361549) (lf 9150539935839179931724) (lf 10537361549) (lf 10537361549)) (node (lf 15235375299) (lf 7674737338654227218470) (lf 15235375299) (lf 15235375299)) (lf 15772442787) (lf 3227975)) (node (node (lf 6778363941) (lf 136355146301546) (lf 6778363941) (lf 6778363941)) (node (lf 12175256455500821782594) (lf 8191291226307494019142) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 136355080093924) (lf 3449251))) (node (node (node (lf 1409392645) (lf 8633913981795782049820) (lf 1409392645) (lf 1409392645)) (node (lf 35737416622125) (lf 828759098391920660) (lf 35737416622125) (lf 35737416622125)) (lf 14295916691) (lf 2039929)) (node (node (lf 12013707411) (lf 116560715481146) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956091) (lf 8560181050895361425440) (lf 69823350956091) (lf 69823350956091)) (lf 69825498701915) (lf 3277079)) (node (node (lf 10805829787) (lf 136353133035596) (lf 10805829787) (lf 10805829787)) (node (lf 125907571875973) (lf 7674728336952530599984) (lf 125907571875973) (lf 125907571875973)) (lf 127558718603428) (lf 3293521)) (node (node (lf 7046750245) (lf 6272559594774731063308) (lf 7046750245) (lf 7046750245)) (node (lf 44535388921869) (lf 1071984269159415912) (lf 44535388921869) (lf 44535388921869)) (lf 130857656139946) (lf 3441023))) (node (node (node (lf 9887797112474236461060) (lf 9371954881531346681884) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1532083) (lf 1071975468502990868) (lf 1532083) (lf 1532083)) (lf 14564368533) (lf 1007725)) (node (node (lf 116558702747794) (lf 9371864829330008408128) (lf 116558702747794) (lf 116558702747794)) (node (lf 140200551866527) (lf 8560081973902582349860) (lf 140200551866527) (lf 140200551866527)) (lf 1144037465621381278) (lf 3309863)) (node (node (lf 10625756950164884652048) (lf 139652204838996) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 113263121064130) (lf 1044942878038360132) (lf 113263121064130) (lf 113263121064130)) (lf 135805726957799) (lf 3277151)) (node (node (lf 129205167038635) (lf 7674539165976971395084) (lf 129205167038635) (lf 129205167038635)) (lf 14027432077) (lf 13503516619794991923246) (lf 116559775957036))) (node (node (node (lf 1216014783430770704) (lf 8412634126500250615852) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 16577405079) (lf 7674566195271317061658) (lf 16577405079) (lf 16577405079)) (lf 1117015867454554312) (lf 3162371)) (node (node (lf 120409073885339) (lf 116561655005256) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115624206496) (lf 828755801064947750) (lf 106115624206496) (lf 106115624206496)) (lf 123709622460577) (lf 3440955)) (node (node (lf 11208532131) (lf 9371972933313251541088) (lf 11208532131) (lf 11208532131)) (node (lf 114912455614661) (lf 972886383914434622) (lf 114912455614661) (lf 114912455614661)) (lf 9076843046387410583718) (lf 3391851)) (node (node (lf 97318390292645) (lf 882806691430170636) (lf 97318390292645) (lf 97318390292645)) (lf 14966989007) (lf 9372022478413690945710) (lf 125358016593996)))) (node (node (node (node (lf 1204357) (lf 1867876) (lf 1204357) (lf 1204357)) (node (lf 11879702699) (lf 7674566191972782178324) (lf 11879702699) (lf 11879702699)) (lf 1008921229322191048) (lf 8523817079)) (node (node (lf 11879456909) (lf 9150638997438796218412) (lf 11879456909) (lf 11879456909)) (node (lf 105015911276715) (lf 6494001599448057430048) (lf 105015911276715) (lf 105015911276715)) (lf 1794261) (lf 3293453)) (node (node (lf 720662262378037388) (lf 123158993305676) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 46734412161093) (lf 8560226090190170095654) (lf 46734412161093) (lf 46734412161093)) (lf 59930430971941) (lf 3162443)) (node (node (lf 125355869642914) (lf 666609718919331852) (lf 125355869642914) (lf 125355869642914)) (node (lf 129206375243971) (lf 1044953874094161990) (lf 129206375243971) (lf 129206375243971)) (lf 1925227) (lf 3187075))) (node (node (node (lf 4630814725) (lf 8043681221830785957916) (lf 4630814725) (lf 4630814725)) (node (lf 11215908654132681342992) (lf 891813891221798932) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1744981) (lf 25233924200)) (node (node (lf 14161207443) (lf 9371927876426256826426) (lf 14161207443) (lf 14161207443)) (node (lf 11732696719620923834398) (lf 8191291205416773091360) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 8523604059) (lf 3244315)) (node (node (lf 10671579287) (lf 123159530176596) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172896167502018) (lf 8560226095687728234544) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1892455) (lf 3424597)) (node (node (lf 401445) (lf 7231790286609372577804) (lf 401445) (lf 401445)) (lf 44535388872717) (lf 7315742797) (lf 109961632350236))) (node (node (node (lf 112711552868493) (lf 128653330300956) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550824083) (lf 6494001593950499291158) (lf 12550824083) (lf 12550824083)) (lf 6375923735) (lf 14093884496544902529118)) (node (node (lf 152834129715218) (lf 9371927879724791709760) (lf 152834129715218) (lf 152834129715218)) (node (lf 1581121) (lf 118759605174308) (lf 1581121) (lf 1581121)) (lf 193520556818512) (lf 3309867)) (node (node (lf 123708011454623) (lf 8634103167064992415834) (lf 123708011454623) (lf 123708011454623)) (node (lf 126457663250626) (lf 1071965575314260038) (lf 126457663250626) (lf 126457663250626)) (lf 135805324288167) (lf 3440993)) (node (node (lf 1053937981860438178) (lf 828750301761896460) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5436465227) (lf 140203773485287) (lf 126456320278586))) (node (node (node (lf 1433759) (lf 8043735273822407524396) (lf 1433759) (lf 1433759)) (node (lf 12819161239) (lf 882806692369694746) (lf 12819161239) (lf 12819161239)) (lf 12765696389844703002698) (lf 3318163)) (node (node (lf 981886983952629915) (lf 119860189937736) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4765294659) (lf 972874287675736102) (lf 4765294659) (lf 4765294659)) (lf 7181475939) (lf 3309887)) (node (node (lf 11476983971) (lf 9371999954911015813216) (lf 11476983971) (lf 11476983971)) (node (lf 128107132035271) (lf 8191246189211708604484) (lf 128107132035271) (lf 128107132035271)) (lf 66527500755045) (lf 3260783)) (node (node (lf 96768634470564) (lf 1044936278015803404) (lf 96768634470564) (lf 96768634470564)) (lf 16040714443) (lf 974899) (lf 125358553464916)))) (node (node (node (node (lf 1597587) (lf 2031736) (lf 1597587) (lf 1597587)) (node (lf 11745452199) (lf 6493992585651732906004) (lf 11745452199) (lf 11745452199)) (lf 1008921229322158224) (lf 1040503)) (node (node (lf 14027202705) (lf 9372062976718496792620) (lf 14027202705) (lf 14027202705)) (node (lf 104466155454634) (lf 8560081971703559094304) (lf 104466155454634) (lf 104466155454634)) (lf 1843405) (lf 3244303)) (node (node (lf 4228128799) (lf 9150611993433217990732) (lf 4228128799) (lf 4228128799)) (node (lf 97926681079912863791333380) (lf 8781695105466144456742) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 13134568226422340206628) (lf 3293515)) (node (node (lf 125355869642884) (lf 1044916485665652756) (lf 125355869642884) (lf 125355869642884)) (node (lf 981897982156300482) (lf 972891882277961802) (lf 981897982156300482) (lf 981897982156300482)) (lf 109412288176133265261609034) (lf 3416479))) (node (node (node (lf 11074183301) (lf 8633995046589074866204) (lf 11074183301) (lf 11074183301)) (node (lf 105564995961004) (lf 7674728321559367811092) (lf 105564995961004) (lf 105564995961004)) (lf 1531270608053633044) (lf 136905708339416)) (node (node (lf 1220629) (lf 9371972912422530613306) (lf 1220629) (lf 1220629)) (node (lf 12953575599) (lf 8560289137286418513952) (lf 12953575599) (lf 12953575599)) (lf 140202833862863) (lf 3522845)) (node (node (lf 14966579351) (lf 9150611997831264501844) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172895966150788) (lf 936853188446388286) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 61029808365639) (lf 3490135)) (node (node (lf 1400875) (lf 972858892767887372) (lf 1400875) (lf 1400875)) (lf 114912724082885) (lf 7315497005) (lf 123155772080156))) (node (node (node (lf 774704907479523460) (lf 8633913990591875072044) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 20669825044) (lf 936849887629803542) (lf 20669825044) (lf 20669825044)) (lf 136904298930389) (lf 140204310388959)) (node (node (lf 50031738724379) (lf 128655746220096) (lf 50031738724379) (lf 50031738724379)) (node (lf 1441187619047604256) (lf 7674728330355460833316) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 15101321425) (lf 3375413)) (node (node (lf 1008894837821505680) (lf 9371981937213971415130) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 57729796874311) (lf 118761215950928) (lf 57729796874311) (lf 57729796874311)) (lf 127008828350631) (lf 3375461)) (node (node (lf 1417261) (lf 828752500785184780) (lf 1417261) (lf 1417261)) (lf 5302214727) (lf 140203773485231) (lf 1572928))) (node (node (node (lf 1187857) (lf 9371900847131911159852) (lf 1187857) (lf 1187857)) (node (lf 1107989974287270054) (lf 1044936278955327514) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 104576584825607806998102042) (lf 3449251)) (node (node (lf 18143888236565) (lf 9150611991234194735176) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 891813892429758502) (lf 13356277955) (lf 13356277955)) (lf 15504023779) (lf 3440961)) (node (node (lf 15235113123) (lf 128658162139236) (lf 15235113123) (lf 15235113123)) (node (lf 128107668906181) (lf 972891881875308612) (lf 128107668906181) (lf 128107668906181)) (lf 8121032805) (lf 3482023)) (node (node (lf 96768634421388) (lf 6125012668180596998164) (lf 96768634421388) (lf 96768634421388)) (lf 1712209) (lf 811091) (lf 139652204838996)))) (node (node (node (node (lf 106501) (lf 7527046286976412385308) (lf 106501) (lf 106501)) (node (lf 16040452263) (lf 6494001592850987663380) (lf 16040452263) (lf 16040452263)) (lf 6107603027) (lf 2040055)) (node (node (lf 1812111379) (lf 112162668904506) (lf 1812111379) (lf 1812111379)) (node (lf 855786745484361882) (lf 999900283084193824) (lf 855786745484361882) (lf 855786745484361882)) (lf 1679517) (lf 3195157)) (node (node (lf 6375596059) (lf 9150621000632472748108) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182403) (lf 891813893100847152) (lf 125908377182403) (lf 125908377182403)) (lf 128108474425509) (lf 3178833)) (node (node (lf 15503581351) (lf 5682263784414951669772) (lf 15503581351) (lf 15503581351)) (node (lf 1053962173398212802) (lf 999917878491463760) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 131407411962059) (lf 3539325))) (node (node (node (lf 145140366835716) (lf 9371900838335818137628) (lf 145140366835716) (lf 145140366835716)) (node (lf 1466419) (lf 7674755343157132083220) (lf 1466419) (lf 1466419)) (lf 14295916741) (lf 1040507)) (node (node (lf 5704491029) (lf 139650460008506) (lf 5704491029) (lf 5704491029)) (node (lf 12819325103) (lf 8560036937906308562980) (lf 12819325103) (lf 12819325103)) (lf 1144037465621479630) (lf 3277089)) (node (node (lf 35736342732817) (lf 128657088397396) (lf 35736342732817) (lf 35736342732817)) (node (lf 12027736546106405347394) (lf 909834889216999492) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 108203214755541699262988326) (lf 3473755)) (node (node (lf 102816082665643) (lf 6051225687487578062860) (lf 102816082665643) (lf 102816082665643)) (lf 112713566560397) (lf 61030076833839) (lf 1277980))) (node (node (node (lf 918828892453707908) (lf 105564659515436) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12819308711) (lf 6051252716781923729434) (lf 12819308711) (lf 12819308711)) (lf 123159866671304) (lf 140204243271870)) (node (node (lf 10404369013426501148690) (lf 112163608428616) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 106115691323553) (lf 972891879727824932) (lf 106115691323553) (lf 106115691323553)) (lf 123710025113761) (lf 3506485)) (node (node (lf 1008911880453062800) (lf 136354072559706) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5436416069) (lf 127557845844072) (lf 5436416069) (lf 5436416069)) (lf 135805189808295) (lf 3506533)) (node (node (lf 24741897609229) (lf 972868788372684812) (lf 24741897609229) (lf 24741897609229)) (lf 7449731143) (lf 1144045712696983726) (lf 125357748158536))) (node (node (node (lf 5435957261) (lf 9371927868729675431980) (lf 5435957261) (lf 5435957261)) (node (lf 1107989973884518550) (lf 999917874867585050) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 14698569883) (lf 3211529)) (node (node (lf 1279039888305635340) (lf 139651399532616) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13624729795) (lf 999900283486847014) (lf 13624729795) (lf 13624729795)) (lf 15772475619) (lf 3227973)) (node (node (lf 368677) (lf 139653278580836) (lf 368677) (lf 368677)) (node (lf 1044953874766045382) (lf 1044953873959944260) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 128108608659657) (lf 3252619)) (node (node (lf 4228259887) (lf 972862191839690772) (lf 4228259887) (lf 4228259887)) (lf 12396644407632502292496) (lf 2023651) (lf 139652607492186))))) (node (node (node (node (node (lf 286739) (lf 136354475212896) (lf 286739) (lf 286739)) (node (lf 4228243495) (lf 7231844334202947633172) (lf 4228243495) (lf 4228243495)) (lf 114912724066449) (lf 1728691)) (node (node (lf 5436088337) (lf 9150611975841031946284) (lf 5436088337) (lf 5436088337)) (node (lf 11585104751532957909034) (lf 7453223284083444187168) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 120410684874907) (lf 3195149)) (node (node (lf 88521223348365) (lf 119860458373196) (lf 88521223348365) (lf 88521223348365)) (node (lf 8338874188302428700867) (lf 8191246172719034187814) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 8634112179769926238370) (lf 3260743)) (node (node (lf 125905692565667) (lf 139653681234026) (lf 125905692565667) (lf 125905692565667)) (node (lf 12175328513094859710530) (lf 8560226107782356140102) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 128108541542600) (lf 3473785))) (node (node (node (lf 2483134469) (lf 102265050841116) (lf 2483134469) (lf 2483134469)) (node (lf 4362477615) (lf 972874286467776532) (lf 4362477615) (lf 4362477615)) (lf 14698569923) (lf 206716307161192)) (node (node (lf 14161191059) (lf 8412697184591615311930) (lf 14161191059) (lf 14161191059)) (node (lf 69823350956079) (lf 7674755349754201849888) (lf 69823350956079) (lf 69823350956079)) (lf 8523620447) (lf 3326231)) (node (node (lf 10805829783) (lf 139651667968076) (lf 10805829783) (lf 10805829783)) (node (lf 125908377247941) (lf 972885283463266352) (lf 125908377247941) (lf 125908377247941)) (lf 1044961022799544484) (lf 3342673)) (node (node (lf 401447) (lf 6493920523659648335884) (lf 401447) (lf 401447)) (node (lf 59928551710789) (lf 8781695136252470034526) (lf 59928551710789) (lf 59928551710789)) (lf 130857655943338) (lf 3506559))) (node (node (node (lf 9887797121270329483268) (lf 125354795368476) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1466531) (lf 6125012669280108625942) (lf 1466531) (lf 1466531)) (lf 119311307415701) (lf 25502367852)) (node (node (lf 116558232961156) (lf 8412670166292385923136) (lf 116558232961156) (lf 116558232961156)) (node (lf 17114325167) (lf 882806693040783396) (lf 17114325167) (lf 17114325167)) (lf 1144036915530023070) (lf 3162411)) (node (node (lf 87046201075363972919820304) (lf 8412724223781565628506) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1035941177416278210) (lf 936857586492899398) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 131407277777095) (lf 3318163)) (node (node (lf 129205167055019) (lf 972862191302819852) (lf 129205167055019) (lf 129205167055019)) (lf 13758931085) (lf 13503584176538449985582) (lf 123156845821996))) (node (node (node (lf 1302673) (lf 8633995055385167888428) (lf 1302673) (lf 1302673)) (node (lf 12819259559) (lf 972865490777276442) (lf 12819259559) (lf 12819259559)) (lf 1794139) (lf 3187075)) (node (node (lf 120409073868947) (lf 9150539933640156676168) (lf 120409073868947) (lf 120409073868947)) (node (lf 869299194036617376) (lf 972870989140803622) (lf 869299194036617376) (lf 869299194036617376)) (lf 1013431976446263456) (lf 3522875)) (node (node (lf 11476967587) (lf 126458870415456) (lf 11476967587) (lf 11476967587)) (node (lf 119310502125765) (lf 1044953873557291070) (lf 119310502125765) (lf 119310502125765)) (lf 9076870068535266164902) (lf 3457387)) (node (node (lf 97318390292621) (lf 909828289194442764) (lf 97318390292621) (lf 97318390292621)) (lf 16040730831) (lf 1007735) (lf 1671244)))) (node (node (node (node (lf 1335429) (lf 1884262) (lf 1335429) (lf 1335429)) (node (lf 11879702695) (lf 972865490374623252) (lf 11879702695) (lf 11879702695)) (lf 8265082710607389065360) (lf 8121147495)) (node (node (lf 14026940557) (lf 9371999926323713490988) (lf 14026940557) (lf 14026940557)) (node (lf 105015911276699) (lf 828753601639006240) (lf 105015911276699) (lf 105015911276699)) (lf 1794253) (lf 3326221)) (node (node (lf 1302559) (lf 9371954907919625748556) (lf 1302559) (lf 1302559)) (node (lf 55530505183301) (lf 8781587019075087368230) (lf 55530505183301) (lf 55530505183301)) (lf 57731139018789) (lf 3195211)) (node (node (lf 1026915284114751620) (lf 1044912087619141644) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129207314784459) (lf 1071975471858434118) (lf 129207314784459) (lf 129207314784459)) (lf 61030211084331) (lf 3219847))) (node (node (node (lf 10000375941) (lf 8265042150715703230492) (lf 10000375941) (lf 10000375941)) (node (lf 106114751783085) (lf 936849887495585812) (lf 106114751783085) (lf 106114751783085)) (lf 46734814781461) (lf 136905775456441)) (node (node (lf 12013756563) (lf 123157785346106) (lf 12013756563) (lf 12013756563)) (node (lf 11732696719070832476190) (lf 8560226086891635212320) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 69825364451407) (lf 3277083)) (node (node (lf 12819095707) (lf 9150593983432754987092) (lf 12819095707) (lf 12819095707)) (node (lf 7822338331541218279556) (lf 999917876343980080) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 61029942616135) (lf 3490133)) (node (node (lf 7046832165) (lf 7305577262904345001996) (lf 7046832165) (lf 7046832165)) (lf 59928820162573) (lf 7315742765) (lf 112160655638556))) (node (node (node (lf 95118293049477) (lf 9150638988642703196188) (lf 95118293049477) (lf 95118293049477)) (node (lf 20669939748) (lf 828753600967917590) (lf 20669939748) (lf 20669939748)) (lf 1540295950055653446) (lf 14093884496544902529086)) (node (node (lf 10671546515) (lf 123158187999296) (lf 10671546515) (lf 10671546515)) (node (lf 35738356162593) (lf 999900283352629284) (lf 35738356162593) (lf 35738356162593)) (lf 193520556818464) (lf 3391789)) (node (node (lf 106113677893777) (lf 125358956118106) (lf 106113677893777) (lf 106113677893777)) (node (lf 1646665) (lf 936859785516154954) (lf 1646665) (lf 1646665)) (lf 128108608413863) (lf 3490145)) (node (node (lf 1053944579064430763) (lf 7305631306099873546252) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5436465223) (lf 131407411994831) (lf 1523770))) (node (node (node (lf 1695903) (lf 8486457131592242069548) (lf 1695903) (lf 1695903)) (node (lf 16577454231) (lf 936849887898239002) (lf 16577454231) (lf 16577454231)) (lf 12765696389844703002650) (lf 3326211)) (node (node (lf 981886983818403986) (lf 9371927884122838220872) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 5033730115) (lf 8560081975002093977638) (lf 5033730115) (lf 5033730115)) (lf 7181492323) (lf 3350935)) (node (node (lf 12013854883) (lf 136354475212896) (lf 12013854883) (lf 12013854883)) (node (lf 128107668906183) (lf 8560181070686570725444) (lf 128107668906183) (lf 128107668906183)) (lf 7047274597) (lf 3285391)) (node (node (lf 792728653582860428) (lf 999917873928060940) (lf 792728653582860428) (lf 792728653582860428)) (lf 14966972615) (lf 1007715) (lf 126458065109076)))) (node (node (node (node (lf 1597603) (lf 2080894) (lf 1597603) (lf 1597603)) (node (lf 12819226795) (lf 828752501322055700) (lf 12819226795) (lf 12819226795)) (lf 1008921229187940496) (lf 974951)) (node (node (lf 936845490254913676) (lf 8412580091001303466042) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 104466155454618) (lf 891813892027105312) (lf 104466155454618) (lf 104466155454618)) (lf 1843357) (lf 3260687)) (node (node (lf 6375612447) (lf 9371972922318135263308) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853827) (lf 999900283755282474) (lf 117111478853827) (lf 117111478853827)) (lf 13134550210374361710628) (lf 3342667)) (node (node (lf 1324114368627269666) (lf 101166210834470) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 1053955576194228418) (lf 8560226109981379395658) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 109412288176133265261609002) (lf 3441021))) (node (node (node (lf 13221666949) (lf 112160655638556) (lf 13221666949) (lf 13221666949)) (node (lf 97318457409680) (lf 8560172037099036901396) (lf 97318457409680) (lf 97318457409680)) (lf 186922681532436) (lf 136905708339384)) (node (node (lf 1946329107) (lf 128655343566906) (lf 1946329107) (lf 1946329107)) (node (lf 17114341567) (lf 6494001601647080685604) (lf 17114341567) (lf 17114341567)) (lf 140202833862815) (lf 3178785)) (node (node (lf 14966841503) (lf 9371972926716181774420) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172896167501956) (lf 118760007991358) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 61029808136231) (lf 3359067)) (node (node (lf 10994520702001000833058) (lf 8191020978444014092300) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14027432139) (lf 1957999) (lf 125354795368476))) (node (node (node (lf 918820095555379332) (lf 102266124582956) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12819308723) (lf 1044936278686892054) (lf 12819308723) (lf 12819308723)) (lf 136903762026697) (lf 140204310388927)) (node (node (lf 10404224882845128286226) (lf 9371999937318829768768) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 175926222913568) (lf 8560172045895129923620) (lf 175926222913568) (lf 175926222913568)) (lf 15101321377) (lf 3391797)) (node (node (lf 1008911880453079196) (lf 128657491050586) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5436416071) (lf 999913478834339920) (lf 5436416071) (lf 5436416071)) (lf 135805726941383) (lf 3391845)) (node (node (lf 26941055131685) (lf 6494001588452941152268) (lf 26941055131685) (lf 26941055131685)) (lf 6375989323) (lf 140203773452495) (lf 112163608428616))) (node (node (node (lf 139277) (lf 8634058105779951190060) (lf 139277) (lf 139277)) (node (lf 1107989974287270038) (lf 7674728324857902694426) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 14967070931) (lf 3514795)) (node (node (lf 18143888236557) (lf 126457259802696) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 909828290939273254) (lf 13624713411) (lf 13624713411)) (lf 15772459235) (lf 3522881)) (node (node (lf 8338730055520019054755) (lf 9150639028225121796196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107668971721) (lf 8191291225207982391364) (lf 128107668971721) (lf 128107668971721)) (lf 7047258185) (lf 3359091)) (node (node (lf 1433647) (lf 828747003763834900) (lf 1433647) (lf 1433647)) (lf 53331750395977) (lf 811059) (lf 123159932829786)))) (node (node (node (node (lf 172037) (lf 8633850931400998748188) (lf 172037) (lf 172037)) (node (lf 16040583343) (lf 828753600833699860) (lf 16040583343) (lf 16040583343)) (lf 745555) (lf 17114783975)) (node (node (lf 1812127763) (lf 9371864826031473524794) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 8191237162221244547104) (lf 1564735) (lf 1564735)) (lf 1008926177527169180) (lf 3227925)) (node (node (lf 4228112407) (lf 128656551526476) (lf 4228112407) (lf 4228112407)) (node (lf 125907840344261) (lf 936849889374634032) (lf 125907840344261) (lf 125907840344261)) (lf 125909316706469) (lf 3211601)) (node (node (lf 126455515504802) (lf 5903624713299868942348) (lf 126455515504802) (lf 126455515504802)) (node (lf 1679437) (lf 1044953874765250640) (lf 1679437) (lf 1679437)) (lf 131407411962027) (lf 3359103))) (node (node (node (lf 1155085) (lf 8265123215508996046876) (lf 1155085) (lf 1155085)) (node (lf 483379) (lf 8560226080294565445652) (lf 483379) (lf 483379)) (lf 14295916693) (lf 1007723)) (node (node (lf 10182981046450943836164) (lf 109964048269376) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12819325087) (lf 8781397866791225835556) (lf 12819325087) (lf 12819325087)) (lf 1008928926708908190) (lf 3326241)) (node (node (lf 53328528777233) (lf 9150639019429028773972) (lf 53328528777233) (lf 53328528777233)) (node (lf 127007083520195) (lf 936856486981271620) (lf 127007083520195) (lf 127007083520195)) (lf 131407277777123) (lf 3490139)) (node (node (lf 129204361732267) (lf 6125012663782550487052) (lf 129204361732267) (lf 129204361732267)) (lf 13758980237) (lf 69826438291535) (lf 139648446742556))) (node (node (node (lf 385041) (lf 109962706092076) (lf 385041) (lf 385041)) (node (lf 12819308695) (lf 6125039693076896153626) (lf 12819308695) (lf 12819308695)) (lf 136354476007636) (lf 140204243140798)) (node (node (lf 102815008792731) (lf 9150503904843137646664) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115288670369) (lf 999917875538673700) (lf 106115288670369) (lf 106115288670369)) (lf 15101272273) (lf 3522869)) (node (node (lf 2617548835) (lf 139652607492186) (lf 2617548835) (lf 2617548835)) (node (lf 7047028805) (lf 130856380727406) (lf 7047028805) (lf 7047028805)) (lf 9076870068535266394310) (lf 3539301)) (node (node (lf 26941055082509) (lf 8560036924712169029644) (lf 26941055082509) (lf 26941055082509)) (lf 7449862223) (lf 1076488969238724782) (lf 1638472))) (node (node (node (lf 270353) (lf 8634085127377715462188) (lf 270353) (lf 270353)) (node (lf 16711688377) (lf 1044953871141371930) (lf 16711688377) (lf 16711688377)) (lf 14698504347) (lf 3227913)) (node (node (lf 88521223397525) (lf 9372062992111659581512) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161600707) (lf 1044936279760633894) (lf 14161600707) (lf 14161600707)) (lf 15504007363) (lf 3342661)) (node (node (lf 6778363941) (lf 128658296356966) (lf 6778363941) (lf 6778363941)) (node (lf 1044953874766045380) (lf 1071975471724216388) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 136904835915977) (lf 3375481)) (node (node (lf 7449485359) (lf 6051252713483388846100) (lf 7449485359) (lf 7449485359)) (lf 12396644407632502259728) (lf 2023635) (lf 125359358771296))))))
set_option maxRecDepth 524288 in
private def p28055 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e7432347938f36191a3bbc7930c8d1d4e3cc86468cdf1e5c32345fb8eee17ea279c75309e5002e337800a8cd719ac00546698cd2002a332c66500153476142811b04060aaa68dc09f18a1345e0888d169943190465046518c7a1942617c61b185d2fde26d8bf6979f024c5e74bdf85fa2f7a68cc21f18f1345e04e80f501ad3456281801897af13745eb4d138256136c0aa4d1189b6055a687c4db192b04ac26246af992a1aba686c09308211bb63a386ec9a1717fc32f47178dde1c5a354c78d0d51342603d81df004e010a683c09b019934160f98d03811a08e2680c015066933fe0988cf099fb060c5dc4cfb824e01ca364c6c9037533e610c85e488d711ac5df4cc387de15a234bc06f1985019634b806499ef025467ac3e300e533ce20f8bc099e30254677c3e500e5317e62f804699db084c11c469186ae0fea333c0650cce1a42675c7010cf5317662e8cd08d33019434c87470ee2192c2e44c97992e0522664c2f1199133a604a8ce68e1f1e3c3874ce7841a01ca672c09102a9338e107807299c30d741fc4cdf80d63376038823699b713241ff4cd9803a011a66bc0650d3233563a387710b91334e035823899a30f341788ccf86ae0cf22f0c21f0bc1333627284148d371a6c0324ccb80ce01b411b4cc98b260e2a663c67f0e4133163488064998701b42f047798f2a1de42fd4cc186d6105265fc02306be00f265ec4cb07fd1bae3b786ea988f01946238148989b002c0328c4d0cd11b363a386cc9977028465b4cb980e210525e4c4cb07a22f2265bc13501a11bf63be86fc996b059c0f84cb3824e0342384c6ef0e11317e62f8064996300c40f48caf82ce062a349c69300c92f2603283ff17921a42656c2d904f932ae12e82e4994f01dc6534ca98c4a0a02653c043007a329633f868899470a140db4ca1883e128c2374c9f89462592649c06d1925327611482d699370a9416846e38f2a1b8a64cc07f0226050c0668c978d461aea64ac76f0d95324e0338238990f02346434c91812208e2647c7270dde1a3a646c3e319170bd41a2468d8d9a1d1c3464c65811a07ac6324c898f061bd2338c6710e4d1fc63f880bd0f75321e0f582368c5318a4642c6470f021e543c946778cee1cba20bc417099d320e30686288f0b1e8c39cc7950e711e0e3c2878299031a640324c7f8e6a1d443d3472b8f2a1caa63ec23f04a1194630a84a70ca131ee11f824e8ce719cc323479f8f421e7c6154c7987ce01ca63bc3f3098531d603585e098db08fc6364c7383721b260328c4d0d911b1e3c686c698e3058c29b81968d871df43614c6f8d7619fe3be867e98db093c60c82888dc31e843704c6b812613940ad4c69849e30a431446878f1e1a1a5dfc5fb0c8e2efc3bb4c678cf21942632c03100a9318e3c786c898c3044407b8065008a317e348878d0d093176384867180ca19c434d46958d2a019262dc2ed00ca0cf434a87058efa1c1262cc80f102e315e2dc88108da70f84039466d8cda0192351c77d0d4519b634b86a5019908b60328699045a19b43694c55800a0cf2350c78d0d4131060328c410cf5314e3b786ae98a3046406646ab8f1e1aaa627c16703a51c063c68700989b1e3c3494c4b85ba0b2a624c6b70289311e62086b6988b1a843c6867a8d3b1e3c34e46c58cda1b123b2c7950ec9065636280650cda1a620c6c18d001e0652621c0a901e131063c68690987f086c61ec165033d30ee306864f18732ed43134c3785ea0d2261ac011002e062a619c6131863193c33cc79f0cf21e463c8864698333064370416f82de05c43044c2f88ae30b62bf86348cef19dc3c44c2b8c1a1b62609cc130dc130a63c086d78f2a1b5a613c22105a1199e3338c258e3a0fea611c0710989308630e827f0c71307e5f08018983b133439587950e95306e0a082d28db318f432846758db20b4c33a86f498331e8436a4be38c8e2f8c36c472d8f0a1cb260bc6190cb9305604982e88e531ca439bc7a10e6d304e3d0877e8ef717ec39d87850ef5304614b829904960732607cc0b0c1130363c286d89817004c00a8506981305d410c81cc980f085c0e54c05842a0732601c6270e9b133420bc7830f0a1d32206c40d00d6105a600c41b08612ffe0068015065d2ff60b4816705352fee14b829b02ce2fe610b81cc97ef0fbc5ea4bf585660a5a5f9c49302ae055409482e0978b0bf45e24bf187d20bf41ce4bef924a15b448d4bed8182004c0c84beb80ce01ac25f4be9826a12fa374c78d0dd12f9e035806f02a91a963b786a497cb15042a586088eb3191c3ac8be38f0a1e5a5f0c16902d618225efc3e906892f761f5839c97b718d430d834c97b30fcc0394bd787ca2f5609584be97a70f341fe47418f1a1d020aec0a10185055e0ae806702ad2f4630c8638979f13745e6c3e508292f2e16f823897931e3438e4bc78426178a5e2c3e90729130617b8bc4897b130403784bc978b0ed41f083949787191c16887930f2a1bca339c7970cea1b643c986730f022eb25e0c641070616b423686470e6e2efe3d08790977b08640e74bbb82da072a2ccc6410b5a0e0c2cc4bb98c5214543c087578f2a1d5a257c641095e11d41ec864c976f19041c18472976b1dfc5d9c7a10f3d2ec6308862a975f02c407544258846109400c4bad8c562eae2f6824e97531904251841f08d9) (q (ReplayFast.packedGroup 6 0x188415b865e9cfb04a47004e7189ea39c26f1c5250a4600e46f14e7b894a11b2029c05303e139e618c8325003134060068d009cef00cc02e4e7595e60d4c57a4e738c3618da738c57d0a4539be1788c4c9c07380c2674e6d8e5e10c2735c383175139a625f86609ccf16dc32749f7940a27dc07b89a89ccb1e0436b8c7c9cc71454730c75b0db5397e4ff80f71341397624581549cb72f8c63d4e598f021b5c63d4e5789da145272ac3830b29394e20e84329ca310cc1288e4f8dbe1cc2726c53f0c11392e3a9875b0a25392632187669c8f12942374e45803a00f46528cd8938b03ec07a89c49c87378421849d381f2274a720ca3114e203e44f54e3f842a05b40cf4e3d997e311662280cc9c77083c61e4c338c7a16bc2dc8c329c7305cc0ba86089c6f1d2c2674e3583f23202719c067082538c604a84129adb0bd46b6423381220b7c1194e2f87ae1d42716c1b315fd38ae10381230d292aa65cc84cb155138a604681e700b1389e097829101d13896309864e9c47024409480729c43024470fc12b00e538765a0835d16a9386e1f8834a9c33083411b4e1787c6104270ac20d03ca384e0b381ca9c230b4c37ac6f30dea1b5c3c18bac8f3f1e7c3bf4e0f89da1462706c3a5074226b23c2c78508dd382e049808b1365382600e83a5008906de0ec81b68d1b00d406341b780861a340db4e078232027c06b4e05998e0fea701c74f0f25380610b80729bff13044d84dfd8136027c4ce46698cd219f26fdc0391bf314840c84df7807200626fac4ff03af188c304416183f205840eb81b8866f0fa419b4df38b2e0a7c0da82949be317a4326423b811a016211ac23b00d208d26f7cc0d0de937b61588245052937ae27585149bd3106c21940cb8836032a6f3c4a70ca2133c3d3c74f0f4d032e32884330e5a1e92062c0cb001a03126f2c3f30bc50cde17e8346865b0cb400883369bc70bdc1974de18e5e1e4a6efc72b0eae144c2fa84309bbb1d4c3b1859a9bb7180c292852300720be41974dd9864e14a2372c6e5181a31f26ebc1c50535373e6e784329bab13dc2d14dd38642148a6e8c4a508e1373e3978dcd8f1218aa6e5c41d0e761cb42194dc98c1a18aa6e3c2170595371618a86fb0e3d370e3c0862a9b8313ec27c80189b7f32241694dbd838a16926ddc6470bce18aa6dcc791047e1b841454db7838a0a526dac23f051536ce0b381cc9b63321431540fd828203f26d7c7830c5536b620e84729b57022c0394da9801a062a6d3c2f506ce0d126d2c03300ad368e14282ae9b4300d40c847038d0e1c0a677c12b012633ba6cfc02500f236743bbc7770d421a126cec0fb0085366e0fe82cf0555366627e85a29b2f07f41678c810dda0aaa6cac07b075200a462f4ceb80460d4c19e8ceb0079364e5948353164d3646245849501d6003402b4d8f84260f9c2ef4d8d825a02a40744d8b89062eba6c4c521091a0cd26c3c07d00520eb40234d85846e01c42084d838266034268ac5051a29360623384be9aff005405280a7069a15462a885570c1135f61a6837a9af7188432d42ff86020bfc30446c984060a143644d37805e34da670c2df19c135e610882d91add35de17d832e9aeb0f8c1a34d738422024416e82329ae310742364d6f812a08e26acc0911ab135b61b483469ad703dc0a14d6987a21d426b3c01d06ba0eb401e8d65994a01126b1c72707fd358627b85229abf084c11b4d5d842232426adc2050d29356616e82389aaf0a1408d80d69aab0b64108823897b304dc5ec4d19826634626a9c145008a1a1c35c4d4987e635226a8c3ef06992f6610f8bd89a9f0fbc1a54d4d89ee16a26a5c3ef0689352632c8d329a8f08fc1434d45875a01123a4c7370e9213326a1c495065d350600b81909a7f0f8c1a24d3d86d20d1269dc547069934e629086330b1534de047810b078a015a69ac017066131263a88c489a67087c2f14d3197fa062a697c659098e122c2624d2d81e60322695c7470b8d34a617a834c9a4f14b41a64d258cb2131a357c0d70d5e06ea691c28301ad34865f081929a3f0fc417a83469a0f0bb419e4ce189c6056a667c2f506d20cca662c71d07f132f63ac851898db004c0c94c678926055a630c6f705a50bee17d82f90c11317608e875098770f4c1fd46798cf219325f9c79317db1d3c26647a18126103a3cec0a101a109ee319858884e709cc300827a8f3718f4633479980f23182348c0890d211e5e1ea8c5c8f2b020c670478f87a232f23c6c49b17e51df601a8bec8eef044c6834775879e333a3b9c64318d91dc601a818a8ed318f461d459b8c7e166a2cbc63f0b2d165631f859488eb190423a44718c8211c2236c64108d9193631e864c850f190c14344738c8211ca237c64108dd0a2e321828a8513190c144464f8c7a193a329c63d0ca51d9e3ca87768d9f1e54367466b8efa19aa34fc77d0d3d1d463c68cc48ccb1e34332470d8f1a1da237cc78d0e191bde37c86f68dcf1be437346df8df21b7a368c6f90da11ad637c86b48e9f1d443a7473f8ea21cfa39ac7510e691cbe3a8872e8e371d4438d47638eea1d9a3b0c7750ec11c663ba87188eb71dd43ad45fb8f4217ea377c7a10ec513ce37784f28edf1bbc3b947278dde1c9a37fc6ef0dfd1d1e3a387708e8b1dbc3a246bd8ede1af2334c78f0cd11bee3c786fa8c8f) (ReplayFast.packedGroup 6 0x18743044fb1848a0a72736c7930e7e2ea23aece6d0eb919ce4ad888f131219042d981850ce52eae36f8baa964b2c940d38b029f5f16e4309864c9f5b10747214fab81a60a627d4c1851f213e9e4d78fa5889a26da7d1c2451bda0ac430e827f180a09d27d0c29f184d3dd624386089dc7301479048838c32196a437c63f10c221bc2d688829d230c0c74849119dc6191a441c7530ec6220a38dc5ab0e35220e27785b90b29219e12282b1052d219643285b30b62219a432c8830b6a244238dc5af0b5a21921d9c7930e360eca35ac03100ad0b567408f7481fb1ad437b814105360a54069829f01fa0b5401f822103e13e7e047805697eb18045fa4f9d85823e6e310865e9e673ccc21a4e37894e38dc6f44f99848a37d27cbc4a71c053c8e791865e9f2b0afc14a4f9385360a5409780ea9f2318fc27685ab1f1f1d6428a47ff82821ffa7c6c4ad08d93e2e2f586d88f7705043dd4daf8c1a36ba768ced10a553e2610681d29f0f005400880c6880f101c0394f8585823e1276bc63f09de183c76b4f858c42198a60ccc191a8d304e1528c831826351a614cc7d1852320a7c1c73d08e53e0630f85689eff0c1417b85229efb05d40b385249ef70c7c7384f7984ee3dde09680a901d53dd63158f358f021b5c3958f348e532ea43948de89ee7024c20a4f718f0218b27b7c29f01a60a5a7b6c57b1dcd3dae11e82969ed316e44b34f67817a1efa7b2c5670f013d8e20e8e7a9ec302243334cfd8aea33f27afc2d71912189a6e7c41b1b9d3d76606873a9eb700440c84f59824a0b927abc23103e93d56036815a8f3f1e7c3154f53817a37a26e7c0bd1b9d3d4618f85289b9f18446e74f4f86523d360c485289e97214405e89429e9304940394ddd8c7e37727a3c63d0ece1e046414f45841a08e27a1c7810c4d3d0605e84371c9e095279fc16d042a074a79ec6190cbd3cee05180c89e73050446c4f379e6e21320acc12502b13cde2d588469e6b10cc799c5f904a136e63218db89e6318f43068db0990b32143164f2f8c2236c275dc63f1b61000e0fe80029b1300e46c446c982361b225b7c08516dd354e03c8d52952b3aec54a4da38406368a6bfc3f11afd1a461e986908f2f020c3cb4f0f8c0a0a5a4e9c5ab13a53ba61fa8f0e9cbb049472e4027804e3ba274ac11d1d29351603e8d449c4708447114d91892e36426cec0251b39359e03e8d669947080c651478f810e1e3a664c3d5199131c61028c70994f00746534f07879a3c1a77fc1311dfd3cb60988ef280ab023402a4eeb804a3baa756c0a91d59336603b8cd8836f04c40db4efb8a863bea6c5c1311b1530262cf8c08977708545dd4f2b87e63ca610c80729e4f0fbc6d34f2585220b92791c60105293c8612282749e3f115431c4f1d8566197278dc2b71d2d3c66009800d03213c5e1ca8d4c9e2b13dc2924f13811e016a746c3ed043216842ef4e0f82c63a32533c0350191274e1898e0e9227244c4ba85b1123d244e2d685ab1225271e4e389d314cd260e30b86110c2a260a788c80d0fce0c4c3f94f0f86ae2da2786c62309ea157a76fc29b03ca2fea5c6cedf171906de05881b69e17059c0c74f098a02006261cc60d18721932783c2ef07420e12782c5471d4930160b68c049e07137c780c3c108193bfe1f58485098539760808e5d01d51776138826b02de182418280188bb7176c03885dc9dfb07140f64efb8bfa180c0b78ef9841e067a02ac1e700660152289c5b10a252dbe07d8b6e9def10742184bb58c9a2ed43154d53804a354a77ac4d91b013bce24280ea9de310ac30449c781f603d44e34eef8bfe181c13e4eed89be10525b7c1df00852da65b4835d06be2e1a5b4cb6906c22dba6e6c611089e1cd46e64eeb81f601e40224d5381f6354a774c1df008d3b9e27a85229dcb125420a46718ce20ff233bc6770c593b8e36f82549dc3189c61482509dbf0d5c1ac8b9e9dbb186431a4edb95320d5c54b4b8d97060d845c64ed9892e03aa76bc6270bf61dfa76ac4ed0b561452769c4f50a493b462c5858909ea14a2767c70f0d81159e36b82548ac7159c2fe856294c7044c52f49cf86a62cfa4e1c9c314c603e44e749c381f603d44e14ecd8cee3002765c60d0c993b261c785a29d8f0a946154ec58876116a761c2f107093b0636b824e9d7f060c63d4e659cca18b2334c669007938de3958e3699d7186431b46fb804600f418a86fb0cf92cee1ab835d16751c0e38180449727187413f863696270bb46754b119cc2093a583cb9316222c1c2978b1297273afc5c8853117253afe2998537174d3af630e86369d7706ac0d98a8c9d73124425f4a29945206ac50e4eb7891a12fa75ac1a703462b02759c4f50ac9366e08a8d9a9d63074c757c245052d3ab609680d09d57004400b8ea9884a112a753c6fd0e213a961f883469d47153c61e4a95952a069c5494ea180de01ac0ad4e9f8b9e13f42af4e9d80d601a432c85e49d370ef474cc2f707293a5e310865c8d6307fc03d8694836f120c0784003850a076400180d70002001c0db40038d62314c366868b1946000c0214e9588d203720dbc1f9036d3a4e0908c809d230c143044e8f890a2f12746c201032d36fe6df862c8e7b1d8c39e4e8b81a209f2744c7b7017a1fb2743c61f0cb53a1630e85870c693a0e2fb82529d0317ac2f68e509cff))) (q (q (ReplayFast.packedGroup 6 0x61465080d3048a0a6c0da822903c5235e3f4895b11ad11ae3c887370ece1e8c30a865119423dac235465392b6194c5df8fab1fee216a7d5c7670c8e1e443d186df0e6e06143288ca1053e034c7f68296977f129446084ed0c2a107c3cd9007177e3dae14f80d31ed537c639f849d1f8a12444ad895f11af1c6c462c7670f462312466c4a5052a0a6c14f80d30f3617ac23748c58ec61942329c8c5119a219446b4597894a1d9c2cb87a31be1165e25287670f221e8c39b86ef0ca621fc2cb829f1f553f567ea85af0b562212801cca112bd395e276859696232c4472b50018c8218fc4ab4ff58c8218fc4a64ff18432305a7f0cc1707e63cf2203c3eb097d100620084069cc7093c2b58e6290cb107c800471b8e3621927edc4a3099d39a617f834c93a718fc3ac89d29bbb3d741284c33805e031a60ec5230072062a5e0c5811db9252e03882191cd121ae39b846e90c7003c80a4861861a0fdc39dcc1d1ded1cb639d872d1ded1cfe4358fc509222184619894b10c621ac24e873e92a739e4291473f92b63f6424d87910dde1e4c39f87670f4609145e080d31942257c4908952986721ac27a849b1f6612745e080e11bba13d47d9849b1bb521be602886d84ba0a52430c491093612747f0886b0af6218c1228fdb0c7e3f643c9873f10c221b4493902712bd21b67f8887490c318fc3c9873f10c230cc7fa48619fe221bc430838310d93fd643f8878986718fc3c886ef0f261cfc619887f12a53fc64a2863f0f221bbc61989389fc312444a5c49d1fb2218c24d893d12963f6e069901910d6126c1228bf91f66374600980170855252e4ad87930e7e261c43f895690c721ac4a58863182203946e8486392961274431896b0c7e191c3688fda9f8b0b047e24fdb919e22040be82291fc2078a4a5c971093a25ac248849b129624b25e0c2450c3a2fe400b8ff49297252c486841d095a2f024b3cfaf12cd37767b683190855342e03584c498230acc6084bfb8c7a18fc4c4495587d60e5a497c30d180121ae248886a920318fc3b3486b893a2404435895c925322341228297053e1b642f68fe890d721ac685892e90d724bc801886b0f263eb4184873f12de24a4069824517f524be24d900310d61e4c39f892f127e39ac4824901893a24046ee8ff112aa0b047ef81b512ae18fc3c88db10dde17a42cb85b71d2d25567f8895b12aa17ac6d849559fe2256c3378783181a390c1849005204217b4307895509ea3f6a810c95b1b6140167f88f309cdb059c7ff4ddd893624aa480c49d120239b46ee4fdb8c5a3f6c1274f8589ea149a685c6411fc6034c7ec87930e7e40a42508d0b1f0939b67ec82450c821e4c7d6873f061240bc5fd4ddd9bba25ac431841d0c821e4c39f890d176e034c7f14df38942197a6eec2450c82218c3c9873f1cda10746f98383176e034c14d81b51bba17a433787830c4e15ac8104df39e62243a619cc330b7213bc6f94e6d92da218c79849019cda40ac24d89010c823f8c06990049cdb40b4815849b1202190481883831cd940c612286411282183425287930f361cfc14f8297205f034c650502d8936240a815c49b12593f6e0bc8fda8e9b1d343154901920216d42d68870920324042d7886097f740645fd8528a0531074237492990fe36b449483831311409e20e8bb6a04b003c00b832ea04717ac7215021a0322fec29241d789ea075a4adc63f12b5407e6dd86df1c8f093c2f985ed1b6121fe20e8e4690c721fc2d685af10c521fe48585b510fd407649e85af10e5406e2188bad8e621cbc36f87891759406630284fb17f1405e11482d0a02b004c0634ff5802610ac7fa501384960a526e8c61905663fe460b83f31ba212fa808c399201f0fac1f68882a01b092c14b500b87e62f527e0cfe301c23f8c7e080df01a1092e125824d0031402627d817698230a5c3008c1097eb2fd47fc50078c8240163c887371941400e320863f12b140062518bc09b771e2c6dd4fff841a07326e8c1311ba130461598c1105323ff610c865c9f83091416086211f8209f27fdc071097d3e161228f8505821884604c29518121822685c2c11a153fe6159865e9fef0e0c2cd4ff5849613ec3044ff3930e16bc449474989461d245d44fd99fb216b42d7886890bf0fdc42f492189de16e46f98e2490d724842d685af10d5248644685b512413eae0da8faa9fe33f642d689069fdf053c1724fed847a093a7f5c5ff087618d2745c2b1048a3a2a7f4c17d049d3f9e2b285611f730fc41a24dd180da04dc6084763853e3f122cdc63f0f221cdc3a98763094a374473d80d30bea17ac2cd879b036a3ee27f2cbe103153e3620f8f8c9f8b18741228fc492b718f4320895a9fc7091416082969fc306d47efc24505820a527d6c6411f593f763b386f305ad3f6e2b585269f8b0a5c14a80df01c23f12771cded05623b8a7ecc91f0b6a222a7ebc2f707353f564ba85b311153b065dc87810bee3b027e9c5ed16213f465bb835317093f3e7b2862c9f9b060c12a4fcb9cc237aa7e4c41f08d93a0e6068e829f8f12947d74fc5980a3a2a7e1c6230a0218227e0cc0505293eee30185ff1f752fe614d8bf9052d3efe1fb84cc9f7b069c57c4fbb833615a27dcc29f05313ede03780ea9ebf05047af4fb5848a0af414a4f6f894a1cec3d28dd118573dbc6154fb3848a) (ReplayFast.packedGroup 6 0xe52820c4f70b491c2e395870a9c9f393c6f44df3853e37ca81fc3810b4540f62d08396a07703546504289847e0a22637c07f028631bc01e4b7986a62de23acc7590a2540e6321823f0bf540de3958c00a06b0c847385033843238e475850318ab624225b7c02516dd368e08d8da29caf16ac72b402780f6009a6cec0791b3922b631e88ac917318f445c4f0386e63c0a6cbc1151b2d1e9e1ae80230079133626687a70db140be118822f00e540b601b8bff018540ae30c865b043e3cf2814c4970189409e30f85d90cb9408605e8c7ca033197410c8403053202bc075501584263882803c2bb057201ca267c141099d40164c285ad12493ff60fa81f3045e074a7abc0491ead3fde0198037021931d60348c749feb16945dd85689fa7398c11b4675847e0a9433a4fc58bfe18040594fc189f20c74291400380f6000a7d5c52b0a4a13e41974fa98d5619f27d1c5590c113e3631185649efb13ec0c385249ee33df40e94f6b80d23d527b4c01901c240327b1c4a717e51cb63968f629ebb09943044b7f847e2dfa784c131021906060c08c7a9173190c31f88b8915b190432188ac918316d42d788c0928304a44a0815a9d6b0a9480b4b7b96f62d8a5bfc2a505112dee5bd864b16fd39ae10681ce9cc7083410985a4925313dc29289291c4b00e42914d45805235126d7c60502d230726d4c12f01e1360e0098da898ff0bdc00c439b873613e417b85289863085c0e941b98b2606e2615c30307292fee13c8d8304e904e627b81388ceb19d41274bb58436067a59bc21f0bc92cce15282d293a72cdc5ad864b16bd26263118979924218224aec01f007921f643e8eb51571256613c894d815a18224a0c06900ce0b2a498cb9106ae2e82494c4f70b5232bc2924921848e248243ec1ad10f904e609c85a49243092400c491d87ca103a484c21d033d23f658c8b67050a29fa478c60d1769233e57d81a31599232e59181a715fd22f615282868fef129c25687f6912b128c3fe487d9d6a2ba2063c037018d21de30e871890c3029405386088e33092413a464d82520b2a1d8c1b303562ba212dcc7b054a3062129ce59190504e627b81390a4616a424882f707da21da09cc8950ad6125c27b85a907da14841d88f6d0ba215247388545092212f443d849d09ee16a424883950606182424d81390596095c03382390c9904e643d849d09ee16a42488395002a0c0c3048381047a12440bc813903d608e4033809101e2043405a82530daa1b7c39b878b0c5a262c7c6895c8273126c0f88049020a0424039813904b6193622d888c876313dc2d483ed0bc6125c27b85a907da16dc0348213043e1244029841309ee16a41ca830309ee16a402981f1007e14840bc856b070221ec326861d0b02182411e849b10fa22f41d88907120622747b18f5d18f50ec6430824f0db61b5438c8bb30e6e232c1fb83b1061a229449c82a51c49232e4728f6311d9218645f88c910c2232a45ec8f1119e243449688af117a0c34152863316c521f64b888fd128a249c43e830d07ee237e3198b3e8d93058c36448bd91e2233c486892d115e0c341528b3290fb25c447e8945124e0fdc43e4861894a2182326c179117a262c4b7895d117626042528c7b0c261932466c6110c4d22f630886270f021b5c63d88ab117a12b461c489583e607b40248cec8c9b1b5436f8bb30f161934313898a90f7124443d488d9642069c57d487b89ee07142d285a907da12741ca830310f521f61868b7490f707141228fdf1bea34cc14a4877893a0e5239fc6230ac11cf631e863f1281102618984088c57061444845958c361164616450f8c2a30c2162c2c501be0a5a204c31111bd100e1618ffd0529078e204840300e505d62878e630e7e078c287817512ee18442ca848d1fea3f546d845958e7e078c287817512ee3f044bc860d1262106c2538245092218ac4a641758e7e3f540ba863f1e5d11c62ca873d08e121d67e9851489ff13fc78447a581ca0a5a3c8c4ad0f211e8e63f84508a1f143c0ba873f0c823f54797462b8f2218aa3cfc41d0f231e043bf8739176630ac23746738c1a1e7a2cdc6511b5e1e92287c1750a1e183431e84910b3621dc2d58db08b3716cc6d8450f8a1e12347e0895e82eb126c0ba459780723482287c1751f82078c248895b0b2e19cc2d5850f11ae21f22cbc875128215d47d4417583c61cfc4bd81e302ea25ba235c6231d1505d60f18f691f822fec2488175112a223443d84ed08d6166a0bac24503c63da47e08bfb1cd61e4439b86470dbe1d9c3d1849102ea26244ac84a510fe034c494417583c63f045fd8f691cd61e4437787370ece1e8c248898b1242274c24e8909123a165c43f88cd1f52188c2db80d3180a15ac2b0817517f1274e0c289d29ed316cc2d5888c8ff712943fd4e6b83c6250a731c73f12c5235e2d988d69be3323c1fc450fa03e1d9c7d6850f1ee12efe04483fa91af061480f48c58df21a12435c0e51fc5219643586d48f0b3fbc03947639cc63b7238dc615083e12b43c286d883c7078c40246d19e7a3f8425f46539ed225c20f1cfa309221cfc24e81e30e363f143688763094e1c6c3294763922e21944bc46d192a2129c329c6150ec61e6a0f1c73f093a3f142488df10e36256c32988d7118a256c3c8873703c639ac44741e392b61e4439b86470da2)) (q (ReplayFast.packedGroup 6 0x269c10e89bb03ee01c4036808907a61a6c349876f0d5617142e485930c92192c4d889b7098e119c242899d1bfa441e14280dca20b0b3c3a886b719021bb41308d9b1a3a266c141899d0cda434c04c90eea207044c881494d81562532881c99b022a09b44d551019b4e26d287fc095136643f40d189a300d244044d790ff033d4406048899f022602544d9807506ae113484789b70cf619fc3a890eb040a26ac6a489baa1ff005c035834ca1fb0f341e790fb9362418c4d750f993660dac4da4d2f826e34ba87bc1e5046943d61ab89b321e713644da50f1850643be07980e8a1db04540fe8750a1d7080c34a4ce983f608044d38ce9134943a61f3865909b21312873c1a321cb26a413089a29bef0bec6fb50e381520342870cead1339437e16c89a8a1bb324486cc2df135138d624d845c8e1b02241ff43b3834e268c044870d0e3a1dac382874707ba0d5c1ff83b30a5a38fc61e89a5043638d44d5811f133612a613089a887670d5c3ba8cd1076626c425485c7136d41ee1f58302977f09744d4466784be26a22e3c3cf0cce1dac38687050e3a0cf45df82eb05da0e7c2e389ac8ccf07fc04483cf0b8a17242c686490cce0cf4382872107fe132477f899d023604644d5826d1335199e1758955091e2f722e3c1b3137241ec242899d1b12046c08c89a11356266c13681a113450ece17889b105da26b417581b3137207fc04483cf0d363204333876f0d9a0e7c1d985c50b8e14b429b89a321b226dc83d8d891342058486dce3f1349436632589ab0436393661e898d835a26821d9c2f105da26342d683b28dcb1b9414445458a8a393286bc3691e0927de1a9835716e922a631f88a88f931f242da87e48f8716c43e149c1938227da86ac1b3035a2b82463c8c7054a2282869c07f02851fd67b387f4a1a3127406247c58f8a02f43d548a98c82190c4544a3da1a228f41d489b2a1a30eb41d089b0a0630fc4818855b002e0d3282dc09b0cd9391601c83349bd301dc7224d9f805e0322568c3a114a2164c38f870f070d294e01b80c894a30e8482d48e18c962382526c3f10699278e64783fa93bf38fc71d81f29197232c56881a315fd232e0d581b115710ec61d888ca93af288c54a89d713be069c4f149df94a2277a4ebc1ab036629346cf89d6945306c40d58a80944728a46f481a71445278e4f18d9f14a529466cf8a50957b02bc0744ab7956e2af2867c3bb08f241ea0c9c333002e064a866c359170927e61b28522938f271c4fc50cb850209da51ac36106be28d2864c2030cd937a60d581b3143937866f08de8a18f186c31a4e5f8c0218142af4b698ad60d645b449f39cbe27ca4e4c9c914ba03e44ff4e6f8ad62e4a55bc1ab036606c455b49f587aa39ba4e5c0f91395270e4e189f4a18b03dc0a250c3888e0cca69ac61f09fa34d2860c63f0b5a1d9a84fc575213d42fe80681c12025403600c80e720193c9679281f0a17b13dc00a81c5049a36f46a6829b07da039c1ca4f4d86563d3285dc1c51dfa42e60f9808d00ad02de12180b704a134ce1f68d32a16f12145ea50b5807a358e6b186829a8300e46a08332a16717dc12750b181ca219a3c2d02f0f0906162d98184a15f07146f64f838786369244ac0830f4d1fde3fb889510111666311827c88e311c41c185990bea3e0a238c5ad070611c2856c4fd0b4942ae0e281c9031d42a60c182529eff39fc80a8f1a9b173dfc1cb4ce5824a33925fac12b024a2fd2604c2931b163022853c4fd0b9a1692852c6431785428e16480d086070c0c240839ca14309d413c813312b203427a1c2b305c106160c2887491bf237c5ba4ddf9bbe3d0a69ac5cd0abd003e0078d34a13f060c43a509d8b9a3c6a80ac3f32029426e2e68882a1330fcc1f58d9895df187c2e68560957b2af40d381a315892af655e81ad15dd051e2658146a12f12947654c038c22128c60147a38836185432884a70f45425607d802500f2010c2da8eea9db3122c76c4ea785de0e1c75383149eeb3dd414d4a61838a0a6414a8605015e3cb42d449c1a12a29844e0509581f627024dfc0fb01ea26fa849c5db0bbe0fcc32f50078432074a507c3e306952826803865e93fb115431a49f593ea26ba4e6c9cd134527e64da89fd01ee283a4faca0901ee27e24e6c9f501ee28024e0c9cd01ea2702530c0f914c1424684885710aea25ca848c97b0ade2602847c021007942360cf826302dd422e00e8042a1132184060508797c23682842c09f01b1420e71c81caa1030fac2428e98a0ff119c83d507d947e0d5c51d507b87d63a6283cc11318dd41de23380eaa0eb38e460350738c4a162a623c1fd188d32361b28c8ca0e30bc41ea833ca0df007401e506d80ce01bc2084c97801a325a835cce71bd941a609880e8a0cf147c0c94c97802a0cc237fc113192e0332347c6ff0d1d20be419882f094a20b2832c4f50af61492831c3e905fa0d32830c21319a62f1a82fcefb1c7614a282ec37504f53b061ef85ca90eb3b042f488749d833b04313505b879a0fea0c9c039032541660cd818aa0af0fac1ca5055807231fa829c4590c6941467668dc8a09f11a4535504d838e06f40ba4c4b8252312a825c54f1ad93ea600f809d01ea01fc06c8fa90079412612c82631cd1411e04e811101b141160548f2c8eef1ddc7755043811e0f841dc80570022) (ReplayFast.packedGroup 6 0x67c165c5531f4509be00a800d0496018c0fb8013024a02b421480b1133609bc2ad89af052e113469289b684df17941608eb11f61018e00a800d1346081c0fd82011356269c4d282cb04960a440318edf03462682031c9a3040e26ac13782091376018c69789b680c7268c10089a5041226ec2d089b10b1a081c4d582cb05222674141826f19d226cc031809908d23a54359871707160e241788e0d0cd744044d742cb934607ec4d3812503ee09bc10389ab00e608044d282091376005400981d3180e08c46e382490cb244ac2e689b7015a2934892899a84df268c67489b3040226940fd89a7040e26ac10489bb00be07dc04c8013024a0fcc4db912d0cd6312c16581d30492267c16682d90b3e132c4ac826f0dfe266a335c20913760fb44d883f1135e0bc41f989b7040226940fd89a7040e26ac0318099002a0034141824b052226742348e950d5a1acc38b838b0b1a3b7c4d0815f0cd544b610489bb07da26c41f889af05e20fcc4db8201134a07ec4d38207135607dc04c80130ba607340e981e505060a444d0899d02be3a54356866b804219aa674c209137604941f38ce8a257195c2cf8608a253048c12f89aaa24f03444cd510d802e0d2487389a321c205944d090ff836226e2873d0e11a712f2608b8bc8a1c30dbc4da4fc386da34fa7ddc2471f763f0a86ec3d307ba26cc86dccf7135d4126109807304720fcc73f4d49934e08740d989b90a923932353c2031349002608f80830d4e412433d867f0e021a8406680091a9226ec81889af079e1dd4875852d21b5412604187a7135a0bec01e834f06ae0d844d789b90a9e0d22353c11f010600140008021019a268435386a31c761c242968775135e156c4dd8d4987a6082c34a45dd9356047c4cd811b21c10c0e09280d080770fac6a489bb135e26b41fa812506f641242968537134638ec1078ce31df6268401d8e3f033e269400990ff060617744cd5049879e020c5894d49935e26b41098d491ebb43744cf4d49879e020c6a4852d162535261e780831d1a35244d289ab022a080c34a867f0f4d37fe12480ad1eb931e61098c7899c302540928ce1135135766ff8123022e26ac4cf90df1ab937fe10283dd1bfe020c64086c5089a266c8868c71134537fe092844d1336034412480ad21ce075c78c89a098b70d4462d41b9840a06e262ac52d18aa268c69ec20f13be08da62ac1250a6e26ec1f9827b842601ca092cdff1366020c62a89af024a268c13d83d307a20f344dd89b7136204d409882fd1336267468d81ab0d4a26e434090d70f4e26b213dc125134634e462a89af1a7a26ec2a389a9136a0dbc13d4d3d9bfe26cc0418c55135e04944d1810f00de082434a867f0f4e26b417a8d3c9a7306ac4dc4c559bfe26cc09289a3021e01bc03683cf224e266c099812d026a049c4d5899d136e267c10384cb010e1a5403287510e0a1bac38e835707f234e44da8c55137644a429685330bc626e43248375135a28f47469048a2530cf40d582ed13720dd44d64c559bfe26cc1ab81251346449c4cd8127133e021c1e7810f026626ac10386950cfe1c1429b8c55007934e609289a3224e266c09989ab040e043c6ff89b3024e267c0438357079e1a5438289b51a7214dc89489ba9a730cf40d181ab05da26844d489b91a7226b2894d127133604944d18133026a01bc036852d0a66178c4dc8f3d0b11449e6ff89b3079e04944d1810f224e267c043844d136e04dc09889ab1bfa081c336512782563e9288fc3db135e0f7c1eb89bb13620bf4782511b86ee26d26ffcdff137226d41bb806f00ce3bb287ece3903a537fe09281ab1345335e1b58a0e86cb153c0cf4125821e01b41b28c3d1c7e268488f89a5035a439c4dd8205134e266c4d4912904ba35bc6ff89b3133e43f4041812522350d961b289b9021e14b42a4854f137626bc1ee9127133604cc09a8127135626dc4cf820b0c9601fc66b512786ca26e42a79125136e04dc0959126a25326a40d689a705be0b64893cdff133d449622689ae9797082c889436580ce01b40d989a9134e09844cd83651796267a891c44d1335447e4d081b1035a26e488f89a6a24326d41ee83d307b226bc4d989b1223b0dac5ef50499b4626926ffc365137201fc4d5806f1bfe26840d689a71352447c4dd911d135e153c824511f80ce15246af8e3f03e54476087820b07ba11344db8131223737f43364dff86ca26e403f806d02ca3a8c61e89af0a5a15244dd83dd162637ec4d6436580fe043c1b289bb222e06c44d089a902ca38ec88d826304b214b42a989af0c120d6422689b7026226746fe8d1b1c7a1a9c35289ad0e121a046fb803d085200143ba833d13660f546ff436586ca445e0d989a686cb01fc1b2899d026226dc1ef9117021e06c44d089a902ca113471d826304b226bc2aa8609016237dc4d68c41197d446e036855b187944660f2823686cb445c1b289af07ba44621b2c09f222e44641e983d9136626c417e810f00de38f44d683650689446604f810f0cd9445e102820b03fe26944d589a7222e06c44d05117857e3852181c5a5060544562ad8a4ca2272efc4d5511183fa082c4d389bb012a0f9c671510f87d626da886ce3b21ce2682885c09119f544261e682ef070d43ce10e83f10bbd1316038806d0c92192c4db90f309891dbe10a89a5041e)))) (q (q (q (ReplayFast.packedGroup 6 0xec13240dd81ba269c04082aa81bb08b4038813f135e00ec4d180611336046404c8125041a08444d289ab050a113463882ab136e26d436080830d5626cc77a80dc855f33444d842ab827e26bc1ee8061133604642f2422d827e26bc1ee80611336046403180990cda04fc4d780611336049403a808300e626cc1f28fa48077004c01d822d01023be44d3422d845a0aac10a821b041e26944d58355134d0aae01d86a684df0f9426c84be845b04fc4d7812507ba0f6c1e789bb136e26cc10e8cf11a9100ee5df806101a63f1401d8083010226cc4d3820f1ade092413b82df00fe267a01dc52d135609bc4dc85430a9204fc4d789bb07ba01840698fc5133604640318015001a004c0928c810d361bb4384844d136e26d4157822d134e33c44d98249131209dc212863319a211844d88375007508b6030899b0a5a26ac13789b90a9226ec09f89af07ba04640318c810dda0abc3a3801306aa2694155828303963cfc0ea858d0b9604fc4d783dd00c2266c08c8063054a08b2155c13f135e01844cd81190132018c4da844d136e320437686930d56365c15580d7133e0b340798d1086ab04fc4d780611336046404c8063136a11344db8c810dda1a4c3558d57050a34740798d97059a34444cf42af823208543b789a5136613146d1426f9356034c09f89af00c204942b5855f043a0abc1e583cf04de01ca157c061027e034c2b5855f043a05fc2a9852d133604644d78063002a00340928c810d361bb4384844d136e0fcc039826f06aa0cf417889b1055e1924263842913110abe6d182af134a0a0c2d08f3e8abf3f1472f855f0c0602ca333c0af016209c209fc13f07de26dc030899b079604841f189b30106179604c80630cd904fe00a834521ce268c09f89a7136a0dbc254413f8026049409f820f0bc9155687089b8827f01844cd8063002a199c1078211041a268c4d589a5023e155434a8083027d199e030899b00c60264092807300ea02444cf81130cd9179686e89bb0ab6067a2aac6c31a4e383a254c1b313710e2689089ba827f43e41a2406180c204fc4dd81bb843a268c109855c827f0e2403080ad0156018c25489a7041e268c0dd8555035626e409f8be5135d04fe1ee8693010601fc09f89b28aab018425489a7041e268c054899d042226ac10689a5050a02ac14e8555135e14dc3e6455580c201c400a834c837702a44ce80610952269c10889ab041a2694142820f1346058c1c4807100c6026400a8c630d5606ec06e858d0b26119c1ce89b08953069c872438980c201c4054899d0222046c4cf89ab1c46086c4d38265834e268a09fcce1133d0186030866713550186054899d0156018c04c8013053e046c030817f04ca314c1c483cb07e20fcc1f6869b135e26dc4d8871708d23a541788285027e0e2a1c4c0610952268c05680ab0712151469c438984ca314c030817f0152267408d829f0952268c05680ab0132005400985550d6617944d886c907122f744d28467220d179600a80610d6629344d7817f01522674031811b0952268c05580ad0aaa1a6c38b82650dd60a7c00982f10d8a0e242f289a50c92368a362c1250b1a0e2c23386cb0c12167c36246cb8caa131a359c06102fe02a44ce8063023612a44d18015015602b42aa869b0e2e0994629829f0132004c4db86cb136211a474a8285134a0e242c6838b05e21aca365c99d0d920e7424783968d9316342d086c58d9226922aac555136e0f6c359ca4d135d155652689af0aaa0f544d8426580c205fc054899d023602b4055806300ca09941e783cd135e26c42a8906284cb005405580ad00c202a44ce811b00c612a44d1817f00ca049413289b7136633c42aec1a7134d15562ef85e30b3a1954304426587a20f6c4d7855121f23a920bfc12500ea020c03983e713650186054899d02360a7c25489a30156018c04c8013024a26ec0bf8075010601cc4d983e307ca0f844d789b7136214dc325846900c21db43898ec1199204fe2c683891349018604189b307ca26dc1f089b108d20184629874501b212c407984c9027e2f9c4cf417f937605fc054899d00c6046c25489a30aaa1a6c38b8c810e8e1b1400a8265136e157429b8531135e26e483183491f8626c41b489b308d23c1c4d6455d8c960a7c25489a3015602a403180131d8216341c48e0f134909962aa80151aa226bc4d484a9134614dc054899d00c6046c64086c5053e02b4055800d0026099470781970c1226940af81a71d6226844d384f7215638522aac3dd07b243ea0bfc623137602a44ce811b053e12a44d180ad0156018c04c8015001a004c30484fd09ea0e244d2829d02c60a142aa8ca3037607542c989b10aba019462980dd031e119c4d08bdd02fe26dc331864b1169157600a812507960f4c1ee8397136626bc2008d3e8aab018c04c86cb18c6314c34980dd07ba0f6423389af17e226c21c4c29703a509c62aa855d0c1109be4d98095222d018e13889bb071226bc1378063024a092435985cd0b9e0b2c05684291336131c7d246b380c607dc353c013033d09c6105827113550e26031911300c600541059115137509c65df806284df018c1378bcb137509be13783f107e626bc4db912300c602a4056827104da26ac81986a684df018c0fb801304de074c4d28203222509be0fb8063002a0034009824b04de) (ReplayFast.packedGroup 6 0x840d989b9001213144d44195801204fc4d98061042a269410e89bb00e20654825854f135a0cdc1a389b0832b12a40104009804206cc4dc90e1135e06544d48061043a08544d2821b135604fc038833906f200241308263133e266c22689b70cba343a09fc021027e06cc88d89b8827f008409f84a8832b06b44d081651bf504fe0308215134a086c4d58009133e26a44da863309ca118a030c0210102049409f89b30da626c40ca89af07aa0bc40d981ad137201844d089a9137630f412e826104b2098c0ff852d0a8626ac4cd8609023e1a54382833d089a0d3c1a989b7136a26b487a86331d89065609f89b3024a33d20b1c39f070d04fe01084a90042049409f89af079e058c2968549137607fc0d689a113520ecc12e82610b9226ac4cd864b023e26dc3cb89b107d601ca0b1ce4d004104fe2a783648043269c01089b904d604fc4d1820f0a9e172a09fc2ad1366269c0928163027e0f4c13d413f83720abc4d28201055a26cc04189a7027e06520dcc9a9134e35542ee4163855e26940b1820113520ab44d98083134e09ac03883cb07de0fa41f889b7136226ec0dc91290242266a0dccc810d9a06e2157c1a30d810ab64d38021137209ac1f1836d045909ae01089b904d60c0c4d789b3079e020c135812519c6268c157839d134a08e46768211137626ac2ee82ac873b049467342af84d6049467189a3135e0abc13dc27b13750abe1e78083034626844d482df05b2267c4d581150d662694156d0eb0d8631c2135c9af00e208e466e83cb027e008413589a321b2267c03f82af13660e744dd83f3055a26dc3828e2b21be26aa1cec209034626844d481e505b226942ee8d5d0f2e1a6a157c07100760494678839d136d0ab603083ed055e26ca135ccdd004204fc1e580711372277c2a4855f1366154c7ae807f007604940cd8b13135a0dcc1e0840d1db2124c433832d0a423ff209fc13f134609ac67689bb0a6e26bc156855513660f8c116455584d63d1401089b904d633b44dd813f134614dc4d7852d055a0cdc4d889a5068e30dc4d643478b260fd41ec802306ba28f475385090b0d09ae09f89a30a5a00844dc826b1abe08dc4dd8071041a14dc4d289af1ada26b41568347066e0bac4d88555045a26ca2aac3d901060d7456842ad80421552135c021137209ac15690e1135d0ab662a89b7007604941ce426b804204fc4d1822f0a5a26e42c4858704d626bc29b8c551376068c4d081e521be3cf45e385db07da3532135c0210a5a04fc4d1826b1366049419b807307de0ab41f889ba855b26dc4d883cd01060b3410490df1356192c0918c810dda0ab2135c12500c226ec29b90da827f14b469e4021804214b413540218076049401081ab036209ac4d189a11352338c0b2826304ba0f2c12c813f1bee26b41af86c5162626ba362c9ad135626ec1f783e907c60d044db8663079228f4470455982de067a010c125042601cc010826b835606c44d18e3b1341008609280dd13660fb44d883f1135e3344384868307e626dc1b080830356268c2ac803d0076008c01089ad134205946fb826b22451b064d389a10d67083488c46a783fe1a520dcc23703aa06e234dd10f136117961e783511a0d172e71d89a121fe0d9688683648b3b26d41f78d4f06de26e488b81250b3a338a004c9a90b96269c107910300fe04941308009133626cc2f290c91bfa33fc67b8fa68bcb025409283cb19c5172e101910300fe00ec09281b3035a26a44dc89a1220a05941e585cb0d4e00f42f289ad00721a6a353c3cb0076006c01189ad0d3731fc82589b107aa26ba2e5c2cf0cf6172c37482831b3517961a78353223e26bc4db854f1a9d172e01d81250cf61a0437486bd1a3a434c877899c8b3b02542c1c9b30abf26a4004c26104ba098c12c899b001226aa2a9c3e11b310c0627b85288377151c6b68f050b060c04294406183760182262c5890c6626d21cec44d224d0d5617a90d68607446c11641bb812a26e40dd89b4845b3b9420841bb87ce0ddc776415980760c0a09fc07f133e02044d3808319c226ca071c1171c5d037604a8c7880c70494030821319e101864d381a71a92268a01dc125002a04fc4d7803b133a02bc058806107960f741ed83d5079e26ec4db89b1136612141ce83950b3a182432a8eff0376078a030c063134603744db813f135e04944da80610106020411689b3134e01c426c8213041a12fc4dd89a50a6e383c767855280c301844cd89b500c6268c06e89b7007626741aa8113023e267c4d584db01c6069c4d38e2105ba3a82071c4db00d201c46878bd50572038c0ac435580c217944cd4195832a383a031c0dd136e0d5410a89a5043a26ec031820f134e0204030899b043626ac08f869b0e2e154c64086ed00e20494262899f059e047c26386490559154e01d899d027e26bc2338485199226c2262c355042a2694031820f134e0204030899b043626ac08f869b0e2e08744dd807101ba26dc01d899d027e26bc4da84db05562f544d8846719910d56030899b01ba26dc1168063013219b408f911285570fac85b422d824a01d4041807307ca26ca0bfc5a1200d0376030899b027e449201dc03b01ba26ec030899b023204fc4d7806301320494109817f045a01cc04a89b3079e19b2116c0dd137601844cd813f135e0fcc7d2403b934e)) (q (ReplayFast.packedGroup 6 0x34a255ec4cb157934f611488909a730f341d283f9191f323c0234bc9810e2f22694cf3f03e1109e3048429084e0062333c33f0cce0062693c65d098d349642685ad106d34761e983fe98ab35bc0388ca29707160462a4a6789ee2e0c3a24a5394ce294c2944d1b832e0fb46de4d1180620642531c963094e25f2524c98b1b9e2512523ca47022204645244a4794c6291a683c5050386169267fc1c503e133e605e891099ef194c4b54cf587da40f2662c42901652af61e6808701c63312147c12f051e2af2116c09507ce08b2679c06700de10524b2c4ad12c933c665b827c99d302f43de4ce187a63d82667cccf0219337608684911b51334611a8b1e999f12444d34cc983f21a52651c09508291e5e3cb898a9913180430285608f8716cc3e1470b83063afc2b78fca86c730043858362990305e463d4c7f87da3a6263cc6210966197a638c2c7204d317e2ee856898b73c5418f858898ab0c7c6b04c4b8cbe1d3c2fbc4a1099d14e62fb8538988715f47694bcb854a2f2a60fc93d0b5a240a5f8c4e90ef12f7618f8300979b0fb41ca4bcb85a632246414bbf833e38fc10781ee977322dc2d6889c8193005400880c8973322742d888b2970717446cc49539efa254a4fcc36d13f1219606a886518f92dae01c8521199d000e07c80028fd702f43f54b47874a0f3462f4b37942206cc501421b8c0a086a4a5c23f0306252a599c6050492254a463c8c7126d1f363e68dc8962b2294588c0bd104d2bbe29483690a49200e46885ab11a9081e40685ab1021080e103820315c91eee3dd880295c720143ea81410f7921464b78f3910a12b4607a8b32957f211c4998dcf12f52a36300860721f92a0e30286010ac2099c32e4a8197322e744f783a51bd1113e20f84ad089d2676088899c879309241e44a3d82223ea24fbc13721d126ee2ba90a891df01b447740038236000a4dcc1a71c5926de1ea8ec2936b0e8488449b38ab643ca4d8c3ef1a1d26be0938c6a935b13f4577416b82d6419a4d5c07720dd26a607a9046930718944c149a7825a310a4d2c08f1f050b0e161901892b309244ac494b8b562c42477c2b9129523ae47784a711d5268e2d185a907e23ca24d0c08b1b4909ee242827a933f00d460f499d80f243124cdc1d92115263610c85a11b651a6609186988f4f27dc3d38b6a929f2cec5a347d38bfa18142b247bb8f761f4a4a4c3131bbd133625384cc882f105c5d848e186fe34a41be47ef8afe39ca0bbc19b02ed1f366448b328f4f0d745c147a182d614746d04797930216e44c2479187ce10523b7c5cd1b311db63108275214609e23a3c4fd0a02074a3a2c5a90b4608642f1471789ca1e82389c03721851c26048815a8e0707240bb421b84ee09e410d85588dff115431d469b8d36197a376c2b30d363fe2375c1830d951ba61e783fa8d971d4c323875b0dbe42cc28a46c989d217a473385a48d8b39646e446c38f521b62360c1590ac11ace1bb840c8d4f044c0a244b58c3e12d42eb865a8d470c7c295456d8ada183c634469b85c60b8480a865c8cd700dc7c383328bcb01f400e870319a1177617f83448b971ee405e87ee8b93187c32f45c780de38ca2e2c1c5217a21ec7c9459d99f22cdc14a4593805e3e7a2c1c02f00ad159617f83488abf261c246849309321fa43fb8cf30ff915762b485650b6e15ac61c45558b5207cc1f68e9a8713060c1c482548aa72c7c1ae8b1a8a2f145c0d681a31519145e54181a715011316009800d031d12a60e281f2880f101c58a81a315c5101e0d581b1157d0f264338ded056202a471f827c87670c4c289439d8bde2ee21c4ce610a2d0d962f38c84868f30142cc4303802a004406042af87d6387a156c9070b62253a155c4a7129109ee098840684d717fc303827684cb24242d242638c3a08567568276840317f46e941fb883e1e420dcc1c91cf235820cbc1c50b5106561c785a882b318142fe8274827f0f440918750824b02143534063810e35a201dc3c9091e2fc2004c5db0bc60fb42d44007811a079c70c40018002001c4d181fb040e08040d189a7135626944d089a905b243da003c001024a2efc4d581fd2222160c4d340018002001c4d7800900d600ec4d1806307a60f344dd89b105fa06ac69d89b880c700244d980950ab900ee004803b1342018c4d98095035a269a031c007135e0f441e989b71376156c2ce403b801201a400389af02ca067c2ad8388800f0f3c1ee83db136626ec03189b6800300044d18bbf000d00060ac899b001201d40d389a7012a02444d9899f02261d4433d803b000219b201dc00900ea01ac3d3803d135a0d5c33540079356001c01d89a28103136c155403b82b2266c08f800900ea01a43a886950d6e1c14351803b0abe02044d389ad036606b44dc89a11d4630f44d7852d0bc900ee0ac899b023e002403a803b024a26cc7058095133e269c68d82cf1b2e267487890d2810300ec2af89a713520964131898d00c305946fb400782b2266c4d5811f001201d403581ab034e26e44d3809513661d4434a866d0cf61b0c00080070f4e00f40cb89ad06ae14b46b689ae804313645e6400980420994010808100c207dc10e8215043626ec4d289ab027e26cc1e98195135e0d5c0d981ad137226840b283b3001214b42e485c50c96164c4db89b11bf6171c62d89ac8013) (ReplayFast.packedGroup 6 0xf045c689c70f5935fe76284f5195715ac7124c15a03e2eb4351cc01183d06be60a8cab1d8a178434b856b1e2a1a8c14f82b711a63b4c80f8dbb0dee06bc1684cab982a17843108ec50c4a15ac29284fb19560a046bf815899573b1460a856b0bc23c543108f1b0eaa08741098ab686fb117c655837c9d6713d475982f51fcd3e0e09a827c98c331846dd47b98ae21ee2780c6210eaa197410e827c91a715c44694ed38ae225fa6bfc9090cb925fe4bf85ad123527e618e89f8917f0c9c29145798af222fa6bec8c30b6a2172362c8110b5e1f2a2f0c5e109261b12694c00920811b164178ec50ad63b4c27a8523007205e42bc85e10c4a1f7c7bd83191e0225145d886c50f0222944c48f83050235f473c8d291afd3e0e43380b11aad3c062b585230612414440b4d7f9206430449e4d7d9ce20c6401c892109ea188c2b589f32141307605380c691ef15ac0b288f7183a067a694d0bd1b0517862f0882e983b01c439f8d7c94b315ac29548f7802a00445ad48e980d23692470c19f041e07b2444c45f11c120be2b8880e900325fc2d788888e7f01a403884128d2f15e42b888f68bc33b1441790351d8a13d439f882f11d20c9418c89210c4a117c2b5837d0682200431185610bc242844c48281059a1a5c7be8953084e02646bf80ad016209f416d8a588d2f3b1427a862508be0c9418c856b06fa0d044c48f7b125211ec1ca45e18c461a5c2f088f1929a1662400cec5105e23a419284f506321cfc312845f131215ac1be89211ef6188c0cd90310032109c333809910c202b45e288f110020a04166886714b20b7c6948a7d82122682478cec5105e15ac27a88e9064a0c640cd80191b061492474c73f105e18942b5845f06fd20be76284f50ad630747be8523105e3f044fc482f9d8a15ac27a85230e7e189422d882f05ea2e343ef482f8c4a116c2b58ec5183a13d429281890a463df439f86231fce00641978921131202644308427015a02c425e880105020b344338a59093a0b7c5f383bb078e17746948b8d0b6e20bc4788a411ece23a252cc4bd0fee2ac453e8a4114b203d464c4c779fce066c4fc8522983b3b1427a86230ad6305461a8fe70336307260acec509ea15ac2924b2f8ad6148a4fcc4f506563be239fcec509ea188c2b58c150e7e3df4292852303123c047bd89f916660dc471884131e1a109c0338c770fee06cc5974f018ad613d478085228e7f1cfc7624cab8826024c7188cab0f2130561f183e71e191e467188c1508251cfe39f84f50c4615ac769852313f20c9482c8eb28e7f15ac2068ed309ea148c01c83b5031624a439f8c750f21099671f826496b715ac73c8dc10a45200625e87f716b51ee63dc814110013de621d86089ec31ad40f844cf894e133a417ce61105e3d766e788e8853b18847ef8c0505393d1660588609e73188416484b70cbd306e2678df318353ca62d88766831f005c008818e92cb38fc61e81ec9163190c458494792ca251a261c06700d6130a685c0671a150d1e12282b1068d3bfe3128462868f219c6f68f77068d108621086089df310944c44ef5858e01ca15ec2bd057e01ca776c2f51f7108561228215052d34460f68d1103e11d3630684a50e993ba61f185dc9dcb04dc0394ecf9cfe0fcc78d4ec58aea2032758c24505623de4433429d848a0b047ce827d096e3ab4068829d00263ac2761c2b105c51b06311821104261b026f7cc7b1bde326a760c49d12253a8e1228fe305823a7e756827c9d2b066c7c64e678bb2175c03946f58dea0b42458c63f11612afe3128abe9cc312b44754e5f82a20b9272cc5cf0ba201ca72bc5cf1d3e0fa46cc45eb8bd6366272ac1f117c23442728ce3903a139361228131052d38ee7bb827c9c670acc3108e7f1e3630246f64e2f8c3209fc15b869a8eab424c32e46ef8eaa1bbc72b46ed8c3e1bb259fc94d04e5279e07c8ca693cb2cfc4f383a5074227924f3cb3d075a279a59fc9e9169e0ea459f47a5896e177c33046d18cbe402c32e42c5848a0b0416287a50da138b612282c11fc63ab48654d059a0a07b262fc6030c0e317a5b9c0bd0f592526046805a8faf07147ef475d86261f5a20bc4a3082d17ae5ef85688bd320c46424513862625242f485eb0eba144a10bc1d3200e085c32e4a7989fa3fd247acd35178a1dba476c08f082123965c08b7308d229e202ec05d1cee00c418048319c5a239447684910be617c441880bd1ca1239e2c485248813239c20488f49c5b123447644b38966196a476c64111d938ae2e68e868cd3008c03f86689c3f0a440764e1999fe07140cb85a70c0a3e5406e4e0f81223d1239fc19b0e7d338e04a8ce2929b25340684a938b5a395250eca1d03462852545c459184128a65148a8b03462a4a706c4670729382e1ba85289bfb19043374ddf89d60e224a4c5b112911d662d884eb0eb1374e08b81449b93111c0634dc789fa17347c04da388422eba6cdcd8d015204b474542938c120a4c8414b799dd22de45c34a8d842e2a326cbce3f1e4135a656086331585357e18f85229abb160422b863493e713ec0b2852493a30e9466c49bd937a27ca422c84501f203dc5064845800203d44e8483f907e12b442249c981aa36e24dec9c901f603d44de4d578916124c2154c8f9da60cca1fecc8f07f935563048d4989020fac6154d298b46))) (q (q (ReplayFast.packedGroup 6 0x349e13582f71a99301e0e58c0700da01c42ea8d270cc519866d480f102621982801c5a50b4e140c1ca4ffb81da04bc098865e9ff33bdc4814ff592c616c448643f787ee1f7a778c2fb1de13e267c482969fa716c432349618c7a19044b04fcb80da07347ca4b65891a1fda3aec7d90eba1f725b1cb6516c52d9e2328b669f7f400c4b843078c0e0c1a7d8c06900d6178a33cc63d0cf12df61b090cc8ca7194c4b649358b622492482d0b903d90c3e1878905126924562d48b7d0b452416186831112290c3e18783111209327e3f385b110192d961a98b64914f190432188a692a3327c4a84fa980de1d127d3c1cb00110e361c685a88f93190c45a47c38f861f222d9c7cb0b66203268fcd1f17193e961c68d4c80072cc453f8b1916ce290c00189f09f473a643a24333802a0cca573cae706ba0d7c5cf4f9f893a0cb27c9c25f016523864de81a311c13e2675682729ef312f41fb87f717390fde1fb88049ec300e419843f787ee1f9a5a6cf610a6214cc5a64f6195ea14bc5804f0995ea0d5c57c400980121692769cbdf0a8e3752762c0911fa52df610c81ca95db34542d24ae796fa0d845ba4abb9576068c0d38ac295772bb40d68aba95b32b741ab8ad893bb068c55d89dd03ba2b9a58ecac906ae2b2a0c9c52103252c6e58e835316353ace23e86089cdb152c2ee4e6180d201b40aa4d8583ca39b25bcc3450f4d23ce17f801891d7398447584a311e52da600f801d0001052603f814896772da45bc49cf812a36124a7c94f1676273a739c3270819396e20687a6860f18141834e4d9a9e386c4414ad195a22d0270fc57b1ce538461fb89249b77066c8504b498426177a568c35316910d8e186836289ff37d427f898890e32dfc5688c7c903f207c05e88709b5f17d421a4831861a20c269ac601200e2a3432e4d2f8c4a162268ecdcf106d33862538fbe983b07cc7c481f490bb16bc42e48598b5a21623ffcce90fe51f462d687e68d831edc3ff87d0841f083c36042bf857e3932044c0891a39113e30a844e933701dc4cd439d8bce0e720a3c087028d11062208c1c995704bc70f42018b0208021bec4f906f92a361468a8c98130a4460445558aaa1692131c27f04c506ee1f881ba98ef0fcc6974c6183fe3382161c06d05850e76322839c8bcb0e942f24c15810a43b2031c11700c5051e08b8146981b190c72d4bad8bfe317a5adc1af165f22a46424a5f8d2e321252cc03706691f8e188830f0fc5204e31f8812931f22e4642457988be2d72020c6430c7e15e44c788250082226a526c2b30ea9272e30f89ca847707ac11d49cd920e16b44ab49cb8bb215824dfc2b30b91251e2538946935b04d4099865e91eb3c2425f48e1939a26fc4e58a5e855712b4155469987be1a62469c48d12b521567b081ec905f13d445f47b9811e07c234bc6430c7e22da2f0c5f1086106be2b58ec50bc218840d787b91ac20c8434b47b9835e1784762856b105e0c8442a8f7d206a124c2958523166606246e088e1053e0adc46984991da61ee2470c621091a3c043aa865f019e3fea42acec50bc206bc41783210c4a215447088f5056e0b1c61e89ac8f73126c3dc8c60935b360c140876d0c0a2cba47bc06d1ff523d642a8d83064218842b584931b5e126432f88f719e1238676281af206a20ba42ac32114b120be76285e10c4206bc34bc69709ea15ac7e08c768ccf147c7bc45798c8618fc42a4571949a354432d437d8636148a135d0411a9a174c1ca42679c7e23820d7c5e10c423b14312856b035e09ac15b837d0ae2099c34b848b19563df45da8b5b0af213dc14089588af3099c2f0826b0ae20b040d78179092a3b4c2458497115220ba133c56b1d8a18942f081af04d60adc1be857109ea15e4310866704ce3dec291830902f23052417c66f1cb6303437acb1504a9099e2b584f50a463acc13384951aed15e63108c35031624840b28281214115c64178ec50bc206bc135837d0ae215e4333c56b09ea148c7be86210ede34d44d6905517be199c136826710c23dec66288f48af315ac76285711efa178413582c70582074c27a8523061206bc0bc8bad0af23dec5998c1f03ae106480d45799d8a15ac2b884f50a46178413582b706fa0a7c0d781790c423acc2bc82671c221bd46bb822100a62b8a5d6c1af100305e480f45718bc20df40d781790c423b142b58d83031637045f0841910022eb42918309086215c449c4801835e0df40c581651d8a360c6e08c350bc205e4310856b135a3f9c7bd8fd9203d0df60d781791d8a15ac0c480391ac20df44004d7f89ae0b92655cd83186a062c2158be084d709ac4174bd58862271c41d48dd8c4233c473f4801a03e15c4400426b835e05e42f086211d8a15ac27a826b0cba17342918309092a30521e0d02f02a60b921becec509ea32ac0d7426b9d8a13d40d785e10c4218942b58d7f04d6148c1be828107823df446e81d71bee02b413b48dd8c4a117c14081af02f23b142b582491666248482a840d05ea2d4480f8b55171a0e8c46e43c1831636bc0cd827486fb15ac27a85230c423b3c73f8f1b07823df434d8bd516b62ccc6ff859920620df25eacd7704b23aca1e0cd83031636bc0cd8cf084d7117c27a86210ad63dec2918eb30636066c4c489210032109c60e80b1015a09ac1408ecf1cfe12741a28bd5078e) (ReplayFast.packedGroup 6 0xa2e2ae805d060213dc1198f1518860154248855503ce06d4861826510f60dd418481af1306189c3c0872b119e0b7c14580b51cca22aa145c7810dc60a2c086455d80ba0c041198f1518860dd40f684eb9c7e2aea02ac055093e0c0411983250632248427b805d120a070c73c8c431c7e06d42548f1506ea06bc213860b0c4e1e0437188cf09ee37fc0628cc50517034c6da87ce80bb08cc621805509ee01747318237051613ac2ae405d860208cc02e831918860a2c2ae82b71e3639fc13582e51fde04ac795455d860213dc78a86251f4601c40048e3f1e690a2e248805d860208cc19283191e2a310c1ba805509ee0a2c7318ec519be08dc03380c500ba3e8c275cbeb1cfd017602e892109ee17442ae801309d515762f584268517015424f830104663c54621837509ee0a2c009826515750a2e1808233064a0c642e8828b12423c5462183751cf2157415b8da88ba30ac46f681c920190a2e1808233064a0c644908c4300aa13dc06285d11cc63b1416c8237093e019c1458013084e40342f5c6211f4d0a2e02e83011e2a0dd4312828b09d703a427545d180aa127c1808233064a0c644908f1518860dd427b86250ba239e4145855d0c4239fc23b86088abb13dc2ae45d189ee310c78a801304ca35522aecabb177611e60cc800885170c0419283191242310c27b886d0e0508ce78a83010466015431290d9081a437a119c30117fe015478a862508ca031c1198589051621ec311840d03aa0c045ff84f70922155423c82d905be079c87780f100de04c474c8e7f0fee3de45404479860207d402781090d350a2e11983010952015478a86250b12188c5ff80c708ca0c2427b81af093e1e94316888105be08c46d281f3036a15740eb823d04b217ac2d0847901a618b43c086e305161f3a23cc489138e11e43df455d8f021cac24f841908fa2f52119cd2f1e2a0c045ff80c700aa0c240d786250466124443c82b110ce04041728cdf1d321dbc31687810e561d32119c6231e2a0c04232902509ee017424f82dd209629e42e88549039616a423f84eb04662aea275c9c70f790b761228eb310cd08b62da889280ab124c27584e709ee0c0424590c31e2a1894116805506ea310c566826703462bea02ac301092e157411884f70916155402a84e709523c54816858917fe03bc41e82dd21c120f6171814d09c2135c72c8a311c82274c7b3883c8abb07d44d082e889cf0adc78d8ecf1e720f04837422d892e031427584f70602122c86184a9045a310c19283191cf2099c7d189211bfe01ac0378da501da07d47e28cac845b125c275830109ee122c2aa84a91e2a18942c486231c66015416f830117fe03bc78a86250b12435418484f7035e18b43c0872b045a09640eb841908621fca116c623018a18942b488e1045a1efc2ae84a109cd38ce24b888183ea2684019869b85ca095c6bb44eb89d613dc2458e3311020adc310869a9c670ac47618ec505c113ae27b83011e2a189424584eb10f20c9418c8881124209ac15b86211e7225345dd827c9103189478a830110f2310c27b8fa300e200245dd8f3490f313dc2c49025219a173c2e88e99039616a2275c48b0602125c27b8f150c4a09144338e3309d6310c4368f3489d70c0478a858917fe188c27544e788c2139a434c32506323da23a6c74d1ff2434c876485f980222923a6c88110d221e442f874d112543c64e68b5a9ff33fe448349cd983e3bdc4e650ef821a079c17250ed92be3bdc4a248ab91563bdc4524f858b5a261a79ac5891f460dd4787ccdf15753a061908be69b2302f45face811e6a189a2f8c5f1190912ce25a85cd0c3e1dbc2598e9897cf15f47c24b21959a06b459042db85660b945f38bf51b55054e4d0814d02a60b6c2948d911e1d24064808780a1d31d9c7a390e78c7e248a872c6290ffb3d1c32087fca1c327043de50df87ee2d521fec07d07f943760e28554a17712dc03944a9a17600cc2544d2f9a5e3c5286dc43120ce3d1c4a250d986ea116a2f0c5e10ecd406678a83010c4a406286bce3f0332341286ac547178a375223cc4a108f230e42db8dd4a06738ec14b48e99ffa23a40e947039e2a1c0c819486d9c7e21b2694c4f71e2a0dd411a8abb1c7e09940cc8d289663118486a8b308a4f162429350d38b6a3d1a866d0411baa072c0388e98a0ab415442b50cb8a8a154486440cf8c42033a864cb3b218b0dec3ef50c383861552860c643114913ae27b84ea980f370421341d1980e074285cc62100da0b243aa50b7a1161492855c1af14bd42a62e690409deb0b2477a40cf8592033c13e4b7996f21f7a851c73f1add40de3168781206e1fca40ec4fd0bd5206e40e892f103534f669e88d8a1173d442c446ef8dde3b5218dc31b1da141be2ea85d300e508ee018823aa0cf240c2da8872a0ab16d444e50279c72085a15cc2b9204d414648d85b112e51e9630f85cd0f4a1dba825ced30b15411e2d8890298b7316c180475986261d6281ec5b1113940ce73c8588882f050420b501b9e2a0c0480cc3210b11402e1ca8dd49aab0c0482e8aba8f4b11e432d42bb80da01bc15d87a492f71f2c2da87e6927723bc70947538c3e13f47158d550edd14664c285ab12f513ae7788528881340ac2ef430f861e102221ac7930ea61cbc3ad85190bea13ac21a893a9b53188413b8cb70cbd)) (q (ReplayFast.packedGroup 6 0xa2c3c086270bce408a145c72b0bc108ce321863f1145054e3f98153051606bc11984e103ba32146c886430c7e2092270c62105823f7c0de8754846706bc18083091d9a18b20a9c983035e189c3c0872b0466054c1808309180108ce0d784e10e7a08ca270c041130606bc31387810e561b8c145830109520c244a288c910be20ec3e68b7f01ea30a2217c41b20710a2e14581af1fb232142f385f30c7e189c3c08ee10dae3fa440f42e7990a179c31387810c5243a4418873c851701043128f15060234bc1ba822f846a0a04590405d8b46352433140559a5201060208c4300aa126c02e405580ba015411782b709220ac40d78158845f0a2c02a84e1045e0b9c02a805d09f206bc24881598c5a1e0439588b9190a307c4bf8159139a2ee411f842f1dae204227cc28b00ba01046f6886701be070471f80e110d214a42fe8e8a89c30a2c02e81f502120b92170c4f90a510a2e14582b70562015438c428b80aa0a2c29387028517017472f828b1cfe3b3c172812b1d710a2e02e8e5f05150b667ec87be856b260c31387810e56260c45c86a30c510a2e02a81750e3101760208c4300820b84190805d05620ad402a828b05b217ac294852b20be180c30285fd21fa13822f5c05500ba0ac415b87188517015402082e10642017415882b7035e0a2c34d42e180ba0adc4c18055056206bc170428b851607b210dc603043517a673f8ecf217212fa02ec0410bd20c845f3805d00aa17ac73f8ecf21723ada2f5c055008217a40d7805d06422f9c24689830abe4394316877f176625fc3fb8faf102115a66f688671c7e15a22f4c0411886017402a85e91e363b3c5a485df1cc20b922f4c055035e054e0a98c1f1b9e1ef202ec49300b913865fd800d120901760208c4300aa06bc02e82b1056e22e4170860f12fe3212170c8b903ba18a216ec0bd1a49017602082dd18860174117805505ce015424581af0aa90b7e77b87f285bb010402e8055035e1c0c78d8ecf0426177c5f38309206d0176020805505ba0b7c02e81ed05c20ad46188f7109f6382a170c4e105c90b7e16e8703056e39fc26d82e485bb0b7415b8d7f1cfd0b7602a870300ba07b479f8aba851714a427d8c3082a732147a3881280bb07d415882e102a60b92020c05d1cfe128402081af092e18b43c4880507ee2fb20e9cecf10ce037c83541bb9e36084c24b8e7f046e12445f5405d8082126c312870300823b44812805500ba3ff4027832f05f20a2c24b84651bea10341fb8add03462d5412c8b0a82b32fd460f405d8c4a010402a805d0e063b4424b8309035e09141588ded10ce42c400380d31fae05640eb84190c5a1e043958739086224f44818bb7125505662068ed1204a07542ed82670b1214947d5815900360b7c2328b6713e22e945598b9b173e082c0418115168d010602e8055008213d40dd8231045e14a46d281f30bd2409416e81d31e3639fc15f90488bd307cc27a85290c463d3418e874d1ffa10f471c42dd8376010427a852900ba08c46d281f3045e188c02a81af204a074c2f482dd093d17a6245855592b608ce64281dd983e36443de41bb808201742aa8e7f1d9e0ae411b80670376123424984be83770174020855500aa25240dd8f1b046639ac0d78625018a11940ee85490ffe28640d18a208abb218452941bb80aa0104119855509163ce40768f1b00ba39ac4a481af0c4a273c7bf80c508c215740ee89c7037615243d689dd15b1155602a85550083017402a8625008217a4118822f1da216246d2832b0a4a3df40f985fd03a60f246e045e980ba015429380551fb206bc2f4883d131d17a631287a5081a01547ec8041035e1a6c2f485890bd6182a41ec245056237b46028f888f4b124c02045699eee09ca020c05d00aa1894020822f051616240f989df0a4a3dc430285fd0562219c6cd827c83bb031458c8ae113e2290c0ee87c48a4f0adc3108f1b0426424a173c6210ea9010602a8fd900ba0b9c4a481af0c4a16240208c8485cf017402a86251bda3ffc81284fb0a4d017602a805d09ea0b9c3d281ed03ea14a4027849b0c46409419782f905ea3e6479f90070ad1073e27a89f9039e05da3dfc175131d1e9602a82e7092e17460ba8fd909222d6a173c05d0c4613d402a82e703da07d42948da50066174418e892108421d3479f87a51cfe124c5f547a58c4601ac63a83450ad11d360e08ef88ba3409419788e905f23e622aac2330e310b9e02a805d04663f648554177848e05da0e7c623180a073c5de8e5100e2317a119c623048a0ac46f68867180a366c2cc405d80ba126c2aa405d80aa189417381ed046601740fa42e780aa17443818e7f056e0b9c0958f1b0c421d5410e8159167d1c660d7869a8e0701547ec81af1e8e205a2e8c0550c4a16242e882b70c423c6c3aa821d156d1746312858900aa3f642aa81af0ba210342f485eb0c161a6e7ec898e8c170914158886710da123471d45eb8bfa149c2318c371719174624985548abb271c3d54555835e18942c48b308517162476880331f550176145805c864b1c6465b8272851717f447342338b123b447be88e880bb37b40e083c9056209141339033180e00cc76840558602015418e832b09ee017421e898880bb406402ac4f7060208cc62183250632248402e80551eae12448618e7904ca0a2c78d80cf20dd) (ReplayFast.packedGroup 6 0xd5c1ae8b6c9063180c7a68424904b0c0c75546a397c21a8a40fc61d1e3d204e27b80088ba302f46e585d08fdb2df449847e58fa630dc29147e387d2268a3eec16504c91f3642e88d48f931f240cf47a98f5221223e4cdd10ab11ea605e89368ca31ea432847bf909e02f449f4669856215a62b486231d6117d672185f51c9518ae5fd8c3f187a09dc03680d0886b004c1238da885130354144430f88ca0c3c1968719081a2dd2189c62b126a19a421a894306262fba3d6c94d18160342131c2450562098c43347a59d9e12fc73f479988aa30823c2c61d0ebb180c30390a08e9b18f47b14747848a36da39ec2450fae100c16087548ce71884339471992de384447d46a39c72241234cc0f5194113fe12284fe8cef1d1c79f8f8c8b9f42b42d485cf185519ce1608f2086e70dc41b98b5c8cd319bc7418f8e8cc7028c06345f1802e3d6a2f5c18d0375174606a887e8a2305e428845799e6e373c49e456da12e17ac73d455f802a03aa293c03518da03020acc04102b2203220bc7810f161b5c37186f710e10ab631e87c882b3427c27d8527106e13ec0dd8041118605647fa84170559056624681588a4f124c0acd09f035e0562288cdb71f423bf2281c0bd04aa144479944fb8b62427a275c4fd131113862338bc4899f1f943f6830d0fb913363f1875c896705cc69a40cf8492033a0bbc50102ed0e36281838c840308046ae439b84161a621b2c2b711b90b9e3108ea2851701c453342098c2a13320e9c247166506ee0d7828b093608247678365035e0a2c17381bb04623c6c109862503a639fc15b8491092e104c2e680f3059a1e147bf8131026a117c31687810e560e6c02086250b16151c1bc830921e10b9e1048f1b06ca3b3c02081af051618942c28b4905ce3dfc24d8f1b04260adc7678e7f01e60b343c284e7026204d422f839b94b629fc559809f19310b9e10483651e36084c0d7828b1cfe08dc173849717d50d9610481af05160adc7f78e7f1e360b940a58f2b20de07b415b8e5f0ba10b9e0d7849105150b66165869a8517082478d828b00820b6417382db213e244c5cc85cd030608fc2b6905085cf0b64104828b00820b9c84f42d984120a2c02082d905b6327c1b286290c8622ca16dcecf1cfe37b415f902f037a0b6c0fa42d99cfe3b3c78d82b71e7231e416c82e7114e3212173c4e712250b666f683c11e550ad60e28a611e450a2e020828b0f86427a145c209042a01043e188b3181a05f444242159cfe3c6c3108ded1812219a104c1af042a082484f822f8b62249a10ac209008225f2104c041193e3d1a0e7c1971a360e520acc5b102a720dc6c8890280ab087c1724041808200b402a84f50a5218940a98f4d063a248431184f5050236ec4fc4153808218940168c430502054c24b8625081a119486f4153805a310c3128461005a1894020828109ea14a46218bff018e1ffc5184055805a13d4294802d00aa3a040a980410c4605643128281039e0b0410a41599d023c5418085cd13f23b4c7dd4153805a015431280410502054c7ec81af02b2256c6424159891a01520a9c62309ea0c044fc82471b7501560168c43005a01540d7862500820a040a98fd908c226646424153860212cc232822e80ab00b462181af02b20c0418481af00aa0c240a941599fb20b9c02a41538cee133a02ac62d0f021cac2f890da805b054c24d815300aa0104312802d02b2188414583010a52099c30284fb0502082413a428b8c4a010435181af00aa157c339828a84130b1c61881f303da012411c4159805a054c0d7849104120c040ac420982a6010401681af06120ad424888ad0c5a1e043958527190900b60208625005a057e14084f8805b01540a9887b0c4a0104351855f069e176c248839b05b214a413385fd05023c8422f852916822b345a88afb16be0bbc0af83d9041200b402781091b822a6c04c8668805b2b3401681f303ea27ac1488e0f075229c43cc8a9a85b3054c02a830910f612444ad81af0cc50a2e1408578846705f456040558abe015419083011fb21a8c0a98175035e123459740558d46015418085d102a501560d781530d4601547ec81750612198c270823280ab01542af8041046a3c541ba828b09d6349a145c055035e18b43c0872b0612054c43584cf190a0a2c86040558d46054c0d782d900aa157e0a9849b0abd1c0e5f58f2a8d47125c0a9469b848a3a7c14b467386ea0a0456681a315f6099e86b82668cc718b43c0872b0d463212305c07d1a71157e02081af0c4a11842af45eb8b6e40fa293c4cf10f604e40da852718022512293c85f1802304c46444cf9802419a0a9c1af0c5a133c2938153091a1e0c4808dfd12ad133e29384cf0c4201040d7862d0bd6182c2d688108c171e2c37b87890e9e34944618c1b1219157e2c4828116b9133e2938153035e18b43c085eb0c16133c8748321008218947ec85290c0a17f427d8281091a099c2af8275053e1fdc33944cf82a617ac0208527035e18b43c4874f1306133c4698db0899f16b47c288d51a4a133c4b5460b8bd6149c0d7862d0f02054c30590e9124e25fc316877f1766123448f85b9121a425c483460b8bd6149c0d7862d0f121d3c4c1860b1e623aec4c3460b8b5a3e1447c8ce112d517ae24981528bc3230442c885a8a4f40640a944f98c420b046cb8fde89c3))))) (q (q (q (ReplayFast.packedGroup 6 0x2ba404789d900f626e400e8075007a0d3c23c407b831e2c040498a8f011e276404a8ae907ea01d403580690cf619f433f86f90d0e078c1a786b115f6089450f871315fa01ec6468af306be2bfc2a38f05066e177c1758af70b1a0ea41eb838680f70d3c00e8af51cea0f6c1ac8447006e305403d8aff15e22b9438a8ab9004e34241cf80f301ee2ffc7138a6a8e2b1f84290839f1e160754023471395f6007426c871315ea39d41ac803715fe1acc1cf8027008e2ae40ea81d90a423c2c572471395f60d3c7938af308f20d7c57f46b184de2bea0f1c1e315f50f7607980f714d6028c77943d9931a2b920f1c093151e063c580826f00ea0fd404a8ae9011e27641128a1f03c60dac3ef42258d021af433e86870cf6265c07d8b6f1b3a42540a2814313362ae40ea822515ca26345f980e315ed09be08b811515fa27dc57841e395ea1a0435e818f1602024c547808f13b20254574807500ce078c1ea83db15ee13644fb827b15e229ac1678d6a83c719ec60a8af113ee2bf4226879d149d063e04789d9003a01d40c7826f1cea00f41378af507ba1ac457e809515d207fc0498a8f00ea19ec0f18751022229aa137cafb0d622bf426c818f15e6025457481ff011e2764035806706d6353c1a2826f17be342c29682eb08ce2bdc32483d907520e1466a87148d63024c5478117011e27641ef809515d207fc57d818f15e61ac433f81b315fe0ddc4d58e7510fa3f0c5ef8af71b2a075461a41e38cfa1a1c33d818f15e6025457481ff011e276400e8093151e01d40f18c150ea22bc40898a4f01521c4c1d48af7090a41144d380f3133626561488ae48e27011c02281d901e6389c57241e380ce01a41ee83d915ea2bdc747848503c62faa0c7cafb191a2bd41ee809515d207fc04789d901262a3c03a8371132a1a4c343887d007200744dc85210e26063c0ea80471b3a0e7c50f84470fc126560498a8f0222044c4b0ca6b1d5a293a389c3310e260e7c7758a1e928730d46c1842a91c718846788f3c911318cc59448878c662aea434c18d046a2b123eccb730fb1101e20389cf156d20b643d89d290331cbc6d7480780fe31223fdcf7b1b151f86290832c8ad330d4180455b9a3e2b9a275c549043a30f223ec8e3017a20b2235c48520ad11961f28ee48167180c30280b287932a8c1ab8aaa8627119c25e430f81ce05d2116c22d124d04060c1888681cf219c122810108fa039c31184fd0c11039e07390af020242c4246848f04c61614848818d018a05647a58a1b132a0c4c44340e7a15e0404858821510ce11fc073847d0562091427b81d71baa1d147d88cdf1cba0b92080c2b110ce42bc4e18ded038e072413183c9093a125c24d810105ca08dc66f8e31061e11ac0dd8c3503160e5401c89291baa1e947d88e7121aa1194261c7a70fbd11ae27b849d048a11ac61a818b072a00e449484c310ba0b9c3a244c39ce2435423287a70fc111ae78a830110d23a642c4871908ca1dbc2618b9d100e1fec40c430f8562219c1e4810105ca42bc24b8cdf093a38c424d826301c2270c122818d0f8606ec18784eb0c4613f484e860912c210646158d9908d61524745446b84c60ac443389c308d6156c1bd83091c86250a275c867056204041728cdf04c6161444443c98562219c85789c31bda071c131821501d62ebc006801509d60f242fe8569046e337c04a8745069a0e5424c84950776117c4f5c7a706f21f7a2b4c2b110ce42bc4e180eb048a2ebc006801509d637b40e4885d1b06098c2b48585156d15a643390af0562270c075800d175e005427583c91b06098c78a83012036162418f8569093d270e6658f588ad3188c6f681c9048a217431090af10ce0ac427b8497091612542b489c31e2a0c0482e8f0f1f45270e27b8d8313863ea476c488782fa221a18dc6250636010223ac5b70c9637541c084748c53191c5d5862893bb306463e49d389ee3d3c24781c51b7a065c7d29013049634cc6eb8f95175e13aa0cac4f710f6071418090dd032a12a24e7c8e71691140e39586d70a061d9a417c62313f209146bb437d8c4613d41be882f0a460ca47f39059191d263e1ab898e90f321e446849cd8936319a4e2c1831019270e61a8d831f6e0e524d0c189030e00624ccc61d0501263e5b4803c835706ac0d981a7161106ae59581ab15d5260e1d08a5105de3712165c21d211a0964165496f87aa1a524a8c51d1e31252639386e8801f003c6fd456d8f021dfc39c8bb30ad911e62a38e1a80f701ec66442659c7e11e41324947818a281249fc3cd07421e52374c3510dd124d637c8f069263008c01e889500fe2a42495cdd117c124064a3895091f323e448087c0825304a40958f3c8bc73a847d88f550bc5240611487ca91f721cc11488c891f308a43ea48e985fe15c20dfc1bf03e5239e0388cd291bb1c240368c908667003419948d39d220e52467cea11ee523067e580eb17f122b61088c16908b21141ab89c29157187431c48a79a9e386c32d48a387ce178a449c249181d14ae31082b7064a39fa016c02d064f0c9c295478d8f1a0ba23aec5ff0eb922061f98cc287b72bd41ed8afc8ed306bc3b44879845222120bbc1c102ed10262048882908b21145328845138a27ea42fcbb51212305a42ece3f176a0a5241ec83d1fa1216e2c08b9290b306241958ed0907b) (q (ReplayFast.packedGroup 6 0x3c9c57a80db011a2ba403d8af9079e078c60a867b031e07e20b0c04d015632da013c4ab15e601ac0348e2115d2019c6d589d9009a180430381e300f62be44d5867b0d8e009c1cf83a515ee0bdc235895514d616340ef8ca701f2287c05280370032267c0b98ab902c22b920efc04d00d207540ef81d915722b940b480390496072a013c1e3135619f4343801d009a1804303807500d237a4013804503aa07641ee8ab901e62b945358169007234840e580f904960c740648a1e895701ac0348e2115d2019c6d589d9009a180430381e300f62be403a83ad095629ac6b38de901f207540ef8a1f1572029401a899f1a420bac28486fa8957019c034806b1b56276403d8af9075a388457483dd19b21a1457d86f909b62fac13d83fb88ce0fea1eec04d0c0a1804303806903aa07641ee43fb9e0e2bda1eec29315c907e60f189ab03f101360268afa87b335442a3837e870f0f3457b413f87ba287a026c3d913b204fc57a804d00d601a406d8a8f1c420e1c43e8a8f00f62be41e781e300ea278c03580691c422ba426d801d00ea336402281d503b203cc57281571c263d0c6874387809a0f644ec807b15f20eb4579806b00d204fc57a80db151e38841c340db93b2007403d8af9079e078c03a813b05fa025c34486ad0d761c443908221135619ec1fd8af301b60fe44ce839f074a0896535908115ed036e03d8af9079e01d42648beb08ce08941d283af15ee121453580f70222050c06d875105424292112c07500ce3bac02289b704490fee1e783ad07f50f66026813f02fe2bcc04683878762078c0c7c3750fbd05fe57a81e300ea008c0bf803d0cf61a0c33f872700f62be40458a8f011a2ba41e781e300ea29441ff8af7099209ec5358111182a04946648af11602063c572417f861201ec0f190c4827f0134035813f02fe07e64ec808d076105fe035804d1e4e2bcc0f1807b15f201d41d6817f15d20e1c61d8b0103f239a432a8bc683f32bcc03d8af9075a01340f180750aa2155c0fc8af7079a0fe42648d0b0cb209d21c3c2fd0e4107e62408d49092a2faa0bfc04d00d626e409fc36f1cda353a026c07b15f201ac57e804d09962a3c57d809115d204fc57a89b906de11e41a58bad17c904fe033806900d601ec57c8afd09962a3c6d589d901222ba457d813f15ee05fc1cf83ad15e60bdc4dc887d0a420dd47b0417f827e2bdc033806900d601ec57c84cb151e36ac4ec809115d20f440f1817f03aa077c0ec8ab915ca26346d98b010b1a07fc6308691095634ac392417f80ce01a4035807b15f2132c5478dab13b20f440f1807513c6336209fc07b15f2132c547809115d2019c034806b1b5627641e882f1074a04fc4e886850df2128c1c2413f80f62be41d281e300ea01a40ea81df03b22ae45728db30b1a0e1c37c8c24809b01ec57c8afd03c601344ec850f151e0244574801d02fe2bdc09f82230c1505fe0488ae902fe01ec57c83d103c601d40fc83f90e3e21f43438cd903aa07641ec41f981222ba403d8af907a201d40358067073e0eb42ce8af315ca0bdc74c81f9072e163432b8c630d9a1a4c749811d149e438c535465785ee058455c8d891371143e03d8af903c6143c5e4459d873e0eb467a82f715e5143e08b817f0b6e01ec57c83d103c601d4035899705fa1c843a183f9073e0e941d783ad15ee2bcc17b8e9919ea119c101850f09610bf60f1879c82ff2c040bf8ae9012206ce54781e300f62be43c7879d0e4105fe03d8af907a2078c03a81ff01121c743a88c5d02422582026c2fd15ea2bf40f1807b15f202340458ae9151e01340bf8b0103fe2f220bfcaf705e2022c547808d15d201ec57c8afd03c616dc0d9817f15e506ce011893f07421c8438f8abd036606b437e870f03f20c5437789b482ff022c547808d15d201ec57c81e302fe2b94223c1f9179105fe019808d00d221f40f48db31e161484494404d811a2ba403d8af907a2078c386808b151e01ec57c87210e0a018c0468ae900f62be403581fd03fe07e45788b0115ca16840268397002e0bac748817f0eea195c296859c809b023457481f915ca07fc0268b0085fb2bf422386b115ee0bf438989d9011a2ba40ff81f916022b9467a804d809a263443e479d8cfe26aa389cafd00f62be41e881e300ea358c0f189aa8d6301ec57c83d103c61ac4390871f0cfe1bf4387871315d202344d589d88e2707fc0fc822107622c040f1807b15f215ac1aa8af300460e8417789b5062a06b437746b183c601ec57c807507f20e944ec808d0e1a2ba2223c07b15f22bf41e8844713b202340458ae90d622a3c03d8af900c7018c38e46b183c601ec3868af8888f01ec57c8afd07a2078c03a806b0d62293c0908751088d1ac603d8af915fa0f4403a806b00d21ac4547910b15d21c4c38acc5d1d5a29aa389c1e300f62be403a871d07f202244dc83ad16020d54579413f803a2ba403d8af907a2078c03a8069074a182c1fc81d503b21c7443e8ae518ba04fc7098a6b05222bc2358c07b15f22bf41e8806303c601ec57c807500d6111e38e83f9075a2bcc1edcda715f5078e0f18afa844b287c1ee8af683c7078c03582251b4e2bca112c07b06ba2be20f1c07b1e11063e2d08a8d20f6151474e407b80ea02540478ae913b2007403d803d137222340c78f031ce9063e0c78b01012a) (ReplayFast.packedGroup 6 0x1a9a0aec4c915f2011450f8af315f60574087889501061a0435e816307a22bf426d8131151e29ac07a814482c72be444a86830e4e13240a38af70f2a0e7c2458bc482bb2bec57984c915f2009c0a38af707d22f7c831807306de052610783b0828f2254663893e808b01140bf412387d6415c74d839f13b201f41fc40c3873e0ef41c383f8808b125c022401d80ee26ac00e868115fa1af46e9407b95ca266c574404580f601141db80c2820726ac03b8d64818701ec091804580f605a40a3810301422bec1bb8045018600d44654045808a2bcc0118af702d20d3c079814913b226ac03b83a91ac9052669b807a820701ec0b4810306ee2bea081ca4f15ee2bec03d816906d62bd41ea8aff008a2bcc1a78147089a2bf41f2810301e6041c5478c9519d6117a083c3e500462bd4013807f022641e465f8b130cf62d34354875113ee07dc5788073054204c47038a6a820701ec1f2816906d62bd41ea804515e62bfc177834f004e03fc33d87010df241c42968b4d13ee2bc46898a8f182a2ba46c7858d02c6104a07fc9ab0762232c63289d8808b01ec0b4837115f50076043801d135619f434086870d7a0114704899d073e0892031c78f022e021c390872300c619fc35e89ab211e05244ec822715723194574407b80f62bea002caff06721c1433f89ab007a276400283b111961dd45a68213190d01ee57c80ff02fe01ec57988950d061c9c34086bd0cf61aa4547808702d20d3c0a380b501e6359c4ec810314d604440a284cb15fa32ec52790850fe62944394407b951e0574083807b149d041e0b4836715ea0f3c1ba8087069e051c089844d08be2bf46758107097a119c08980f3028e314c842866314d505760b4836715ea0f3c1ba8037151e021c1a78147004e030c79d8099014229ac5238a4f089a117c57e8ceb097a119c0838c5301b203dc4ec848f1b49041e340806503ee26ac4ec83b1190e232a07fcaf902d20d3c0a3802702e62bcc01b836715ea03fc689815d15fa113452740ff95f2020c57a80f3020e03fc4ec8a6b003a26ac33d867d0d521a1c0228e09073e2bdc6e4807b0132293c08c844d01b241fc57e4173828e0314079810702e505fe0a380c482e7359c4ec416995f6051c22e416187ee2be20a3c44515f5048e0138122827f12f43fb8afc82470f8420940db87ca104a052c4990819027e24e840c8117323457a408986ce2bea03dc0a11b9101d61b087de809b32cc527404b87a60f44580901515f9009e04489d9011a2ba40138afd00962a3c03d8af903c6111c572804d03d221f2026c08913b20234574802715fa012c547811700f62be426583d1009a01d4034817303960a3457882cf188d02260138afd0366012e0138afd009a01ac03380691b5602444ec8ae90112287c04586ad009607540ec83dd15ca29ac08e8173039603e404e8d228097022c344806700d201ac6d589d9003a012c03d8af900ea361c4e8804715e62bdc1cf8e988117019c034806b1b560bf44ec408980ce01a40358dab13b20074048804d0c02181c0f1807b15f20294044808b02d2267c17583b10322062c284852103aa2bcc1d68d870d1e0c52045c09110f9022604880da8097119c025808914d6022c4ec80f701f22a3c50f8091013e036e01a887c813f0134233804b011229ac04589d901f2287c052848d1a59022e026846701121234535804b01e6022c54780f5143e02946cf4089809603cc0268067015e0914074404b80f62be40138afd07a2013403a804b13b20224547809115d2027c0608a4f0246421406d8a6a82470074629868b00ca088c02140db81222ba40f183dd194d03060558cb2813f009c57e804d0242048c0c740898096276403d8af9004e2bf41e8804d03c601d4265808915e209a4527809f15e6009c57e806b089a0f6c57a409f875a37c46a24089804e2bf408b807b15f2132c02589d900ea05140138afd022e01ec57c84cb07a2078c03a86b70d7e1d0439384b107f2192432583a5160231d457b85a104061d42025c07b15f2009c57e83d1009a01d4046808b15d22a3c025826915e20b3c0fe81470e2a1ada025c07b15f2009c57e808b151e132c0468ae903c601d40358a4f0d4e1aec35f867f089a1c9c49881f915ea02245798d6d0a8e2c02013c04d03c601ec57c8075004e2a3c0ef80db15e624c4011867b0cfa1a0435486870d7a05fc535804b1a8a31bc0a289d9099202345f58ae908ce0b3c06c8af1013e0582025c13f13b2009c547817f14d603d450f802f009a029402580c082ff036c57981e300f6009c498867b0df2012c0268af900ce02bc0758f2d07f504fe06d8af303c601ec01389310cf61be40258a8f009a2be403380f7027e29ac57b80af01d6119c783404b809629ac07980db15e601340138a8f03be078c03d8af900ea24c40118d670cf61a0463789d90d521af4046814515d213241678beb15e2119c13480d9013e293a025c0f301b62bcc0268027151e077c30286010c0e078c03d8af900ea01a44988d670cfe2764046817f0092012c57482931d1e2b9457b83cd1991077e08a8113031f2bc40b0c269149d036e06d8afa827f03ec09f4125947a29aa06dc027151e3c9c57a80db011a2ba40b08a4f022601ec57c83cf0066077c33f818f15e2049463b8b0083bf013443e81f902d237e20c7c027151e))) (q (q (ReplayFast.packedGroup 6 0x2ba2040c063010229ac04e812d00962bdc01083d7022e011450f8027003e01fc01e867b0d021c0437c80e30d7a07dc0a2807307ce0f8c5808af505e241c425185bd07150276010808b949e113404540818042012c57b8045143e11a451e4063808a287c07980fb134a276202cc0f301863692010cafb15fa01640408f0915fa018c01380208103020457e401d808a287c07d801c81031f7c031c063069e012c57b805915ea0bc41ea8045143e009c1b8837515f22bfc043801f007a001433d87010d420cf45a68bd915e204548758ae51e5604c409a8a6b149e02740664063869e012c57b805915ea0f540228a1f004e2bcc03183e506ee2bfc03f8b13197e2d3433d826f0ea207dc0398131026a29ac52780f5020d018e579804b15ee016457a8af9010e0e8444a89490d0501660258af7004e3c9c579805915f2021c031834f112a01ee341872714a1018e013805900c6124c0ae406380c6009c02c816080c7009c02c849903f101661f784d91981012e0228a1f15f6012c547805913b203ec00e911d00b227640258a8f008a287c07d801d00f62bcc0158afb02d20e7c73a810280b30efc0258a8f00f62bcc0408af9010e01641f483eb15ea2bf407f8351022e132c0a280f300c50166087808115f2012c5478045143e02fc02c8af5178a3a3c233812480b3020457c83cf00f62bcc176810f0942012c5478087008a287c0158381132e2254589867b0d52185c02c84c904f629ac04e811101ea036468b86651f92107c11f84f10ef501660408af900f62bcc44a86810d7a0f3c087804b151e021c0228a1f004e04ac03981f7023229ac242846b098e0e6400a8011060a41bc3308dbd00b1046608880f5100d043e0258a8f01022be4043807b15e62bf408b84cb01fe0514079835d00c503fe03d8af30d7619fc44a40bf80f62bcc1a7835117be2bd2040c04b151e2bec88e816880972bec013808113b2012c1f083b90315012e03d8af315f6009c57c8083009a02fc57a83e920c62f7c1b78aff01fe293c0258073021e38f2025c02715f62be405f8af507d2418c5ef836f01fe293c03d8af3112a19fc0368af90106009c08c8af1023e0ec40258ce721d62b9208cce23076103fe0a48cfa817f01ec57988950d061c9c33f80830102276457d8027017e293c65980d7024e003453580ff023a046c57e8af107d60abc1638d0e81ff0f3c03d8af3004e1a540fb807307da2c046ad81ff15ca1ba4574839f1c5102fe1e78afb00f62bcc44a867f0106009c2268afd09b609ec1578a6b03ee046434a404d808a287c04c809b0099020603d8081069e2f7c73a4081808a01ec50f808114d603e4579802b02060e7c0c7408195f6035c527808115fa02fc07f844d15e903fe88e8afa817f2bec06b8a4f01022bf4090802715f2007403e80f3089a0f4457a83e917be3d241a7836f03ee310407f407b95f6011450f807b13b2077c57a80bf003a03ec07c8a8f14d6035c527844d01022bf206bc0a9196502fe57d81df07c20dc40ec407b8066009c1de805700f6124474d407b817e2bec03d8375069e0dc457c81df15ea020c002876b079e2bfc0198027077a015c1f583ed15fa12445808b4d0ac63f5c155858d0b8502fe57d807b06ea0d3c1b88af903be2bd404180050e420f3c66d407b8066009c1de805705ee126c197403f89ba104a012c045143e049c0968125151d00760228a1f03c62bec1018af900fa011450f8025003a2bdc1d28e0902061a241a78f0906c21a7c17a8f2715fe02fc57e8355085a05745b5834908b62ae4441857b03062404247832c803b080c57c807d008a287c012803f03be2bd4784898f0206329c33d867d0d060e7c0ea86a90d3a1c9c05f842d003a2a3c0bf807b15fa11345278cb31d5a004c6808a6b02e6047406b848b0506072c7eb407b808a01f401f81df15ea263c3418727079e0bdc26d812304f601ea0bfc3af03be2bd44cb817f1c05007657c8045143e009408183af04060c240d9801d15fa132413d8fad135229aa101caf91ace2bca0fcc15d08b9078e04d809d12c101ee233807b14d505fe03e83cf07fe1e3c2268a8f02fe293a0efc36717bd07661da81690e2e2a3a0e5cc7f219906ce0228a1f01f6132c00e407b808a287c07c809d0cf619f4354868700f603620c7c045143e29ac07c802715e6359c57c8afb07c2062e272841280f7011450f80f9004e047408d8afd15e20fac73e8e2300f505fe2648173824e009c0aa815b027f14ac248813e82d305a457a83e1008a287c013807f02e61a0435e817f01e603ec4ec805720863c4c0088485072e2bf42268a4f025a363436981c51f6905fe1f080270826132426c8145022e2bf20b9c07f008a287c00f83e1004e00f41a7841082d3011450f8a6b013a03d4088801f00fe05cc35d86b90cfe1aac01e80d902d239d20b9c07f008a287c535811101ea0f841fa8381004e0514264840f069e1d2451e416988ce13020aec15d05ea132457c8045143e007c0418089068a0f2c0b48aff06c242d20b4caf902ba0bd40448bdf15ee058c1a283ef15fa3ee458083cb186e14b40418045143e007c2648b6b07362f4c578871f0d0e21f40b9816913b105ce0228a1f07fa3bac0ea8d73151d05a617a80331a85058e1cf83a5065e00cc4ec412b808a287c09a812b0262293c5478a6b01ea) (ReplayFast.packedGroup 6 0x30dc75542eb89fa151c5e285a2859f2e3461b8ae6855f3c6434642ab83462b3a150c99913f90a463108fe305823f7c7ce81310e061972146cc7d0f9d09ee251884084df1ffc12542698b3e177a125ca1d035a069c50942338a8e352c441422796363ba42a94225842622b2111c12918d5086e3d587c102821f1a107c6df2165082e63d88ae8407186c61641ff8c6a266431d41f98d323f6a0fbd00f072d07660ec863f0ece16b43f3849d03c712640efc7bd1b9e1fca0ecc60d1b85072e05e81b3830609541c488190db9064e3eb882c831f0cac2c3418b88b22f020c2c179093201020bfc5fd0435024e0738ee2803b024c00e41738a023a5202ec5ff00b905a612c886c82c700e40c9416180ce0f020aec0e7068d035605e841d01aa21946f986e482b70c343ef415591fe3d7441941499e3203aa0a3cd91125905162778a928287186439e409d8b9a187c78e809c827f0c64738412d8566187c32e85cd0dda0914095c86f0d3502a60548194824b21440928fdd11b1049631e86430c7e262c45d87d71309048e51f835d146d048659d87de8237253c3ef41198c4238b2088c11108ae2052088c111035e045430886270f021ce4320849918062ea43f383a31909045e6ec8040822b12343fc411188a62012087c0e7050219ca083c9f310bd040e7d982c1048a3bbc05688e2820315ec86340ff9cc6340a07dc7d90676172a071ce250a49037629083071341036e122903281b316d433740d7986a32bc78b40cd986a0e52061c615094e106c31e8f971bc21d343c986790f360454043873507a6082c82d8450813b173415c8e2b0c3e0272060c62518b6010205fcbdd008102a627b8197030e062485e83930031027e0a08dbf0c5a0a7c6258788813b13d48548a7921322eec8418e1315de2eb2045c0390662115c722408996c62dec1a98b8b0c962e3a040c58f00f70a943b440799bd61d7c36f805f849e17cc365405986d230da026c18d009a22141408058809b1f2c026805f0309019624a849702b1017e0d7804c80b308d443c8232809b08d469e818d02020a04560404b8be61d8a01fcab7110e21f2013ca17035a2892012cb0d174614dc5c34021961e14cc5c4401f92ae128c4b5400595f600141a7801f00962bdc1b5836715f20094579400580422be401f8005151e009c6668afa80430084579804586ba1f7a01fc02115e6007c0258af707c60fbc57c8afd112a051c33d84a31269008600f82f5068a0fbc57e8c8d15f23ee461b8005151e012c57b804d00420304756875d14d62f94244846915fe0d843ed4021803e0fbc57e8c8d15f2020c58083cb149e04840108ae903fe19b2010cb01003e0fbc57e80830a5a0014547802107362bc2010c0711ab1007e57d801f000a2a3c003812700962bdc0228a1f004e32cc06b80ad1a2605545358afd091213942348f090fb61ecc22987ea803f125c09f8497000a2a3c0038127004e056a003c03f000e293c57a8005151e113457e8afb003e0d3c5e78f08803f011450f801f00962bdc57a83d500422be40418e050079008657a8005151e012c57b8bd70042119c1e189b713b21e74388403f808a287c00f8007149e012c57b8af505e200145478af31cea113457e8afb007e2be45eb8467136e1c4438286fd20e20c542b78aff06ee1f7a01fc04b15ee009644a808300f500860028a8f09b6009c06d4007949e2bd40028a8f004e0e7c0038af9089a2bf41f2803e803b137448e4007873e012c57b8005151e0e941d089d914fa2bca002c0270042045c0038af9003a021c26589d9004a2bcc02c839f1b4a03cc0a286bb00ca001c57c801d13b20094579802700b20e7c6d2800500962bdc17a849b02c50166010800715f2132c043804b15ee0f5c08b8671004a2bcc002805f00ca3bb458081ff00b22ba2032c0071e1219fc0038af9010e01144ae8a1e80bf001c0108af90996021c0258af70e422f4a02cc007003a27640128af30066081457283c71c510016010800715f2132c0258af7000a051c5794005800a022457a4005804a2bcc0028afa804b012c57b8021000e2be42658146800b0d3c003801d13b2008457c84cb010e045c0138375000a1aec39080590289001e010811700962bdc0228a1f000e2bcc015802515f6017c1a7836b00ca2bd202fc025000e2bcc010804b15ee011450f805f13b201e41d48eeb01c61a1202fc00700be2bd473a8025008a287c0038af30056008408b804b15ee019603f896f0cfe00f202fc02700bd018e462838480bf0f1470b402580be001c579804b15ee00841eb8081069e019457a8b13089a2bec527837700c6009457f8ae901ba2d32040c00715e6012c3ef835f1cea2bfc1f1834b0a8e152c5808d990bba082c1028af1151a2b92012c04b15ee04b4827802480cb0dac57d4063804e07f40ff8af11a322c02003c021011602041a7806300962bdc01083d7022e0194535812d000e119c7bb89a7013a201c264809e813b009c0fb807307ce2c041058205132a2bc2003cc8d15ea0194535813b000e012c57b808100fe0d3c031802107ae045c403869309921c3c4db839f0819001e054812d008a009c0fb807307ce2c040ff820b040a2ba45788ae50522389c0038cce80cb01fc0228a1f00c6012c57b802107ae045c23489a918a61aa403286b703ee050c16682271ade)) (q (ReplayFast.packedGroup 6 0x4152116c5af109904fe248848d0916189422f848d018a08b40bc827b035e2ec43108e7f14861e0423b851d0dae04fa13dc48d0ffd08b62478040844f189402e83b8837328e41b08a3a833b185c2174021804214c42978b04828b257c4b68969028a243a0cdc62105923e0c32f4177983e3cc20aec1af0ae626020aac65f0da223d20a9c31d05c1024e0718cae8107057402e81af1faa2cba02ec62309ea06e412286090256075402e80830082250c2488bb10f021b5c0208179049e17cc3c181af01b2054a041c22700bb13d402e88bf02560754041819c80bb06e427a8623048a1824211811702f2108409581d501262ec40d7805d09361e0436b82550f161bdc3c4874f0e721b3c19481d50b6a3f646be822d06d220dc4838229202e32740da81f90552354c0f0412b837213d431182450c1205dc0958147828e20c2095c19b09ea05dc08b8179035e05540cd80830c4606e404984f502ee045c31282450c12108c2108369195e04ac071419b810606e427a862302ee066c45f417782ee089e044808306fa067631181b90337024c312812b850204aa0bbc0890106188c0dc84f5048a18245d887810e5606bc0208179203e419c6c88c351b0610ac248881a82ab3f64194405d848a01740ce8db31fbd04ae312819b044d024e09580928113188c27a8341037209140a3842701060eec24a8088828f061c0bb40898c4a116c24e855d048a2ec41488155097a12742ae81af0112257c0a387f51481051e2518146811312f424e81af0112129c0a3c14704f5022630882450c1210645d8877f1766373436c8ecb06720a7c2db829701623bc40444155897a189422d88eb02aa29040fd847c8777020c1dd87de829b219c0588ed9029a3c921ddc62309ea0d040dc82450082061c0418d770c1218941dd886708c202c447987a707ae41b476c43bb8c4613d41a081b9048a020c6bb86091bb618941dd854f07ae0a041ea43d788b6396a1ddc62303723a8c020862309ea0d040dc8245030e109c04183bb035e18942aa8623048a35dc24b845b081a0a0470e43d5929e137c56843bb838a346c0cb81931eea234a0dcc1b9093a0eea1e9c8570b5e22da0dccbb10f021b5c0dc804102f20f4663d889c83732ec43c086d7008205e463d81b901061cac452892f0fbd0eee0dc83bb114a06e45d887810dae0f263ff8c7c877713d41d781790a520c247668bb0875f06e41cbcbb10f020e5636b8c7b0de906e627a8117037212645d88781059b1b5c0bc8c7b035e415419441b997621e0436b84f5022e05e43118187106204fe7f68608810740d409f82cd09ea0ebc0bc80830afa3dec3118bb10f021b5c1ca824503ae04ac61a8d83085606e412785f3072d06e649481b91ee90e5e5d887810bc21d9a095c24501ce0ac4095439597621e0436b817906e731ec3e7413f8afa13d409f83af06822ec43c086d702f231ec041898912a602c4312828110ce1f3a166c2cd1952020a02ec5cd09ea0914160805d03ad0dae5d88781035e1ff43b3436781b2249a1a0c1891e9e010219fc18d02b10ca631485e70be631a2130c1d50b6a09842d781af1f9e18b43c086d7049e08f42f68329017a23ec4968f5f11910ca60ea804d0c422134180848f02e7360c0b942619a3a419a0b9c4f70c123bc42b4842a8133098456840838afa188c31b8083035e2052041c57d01060dcc77340838afa020c1948b4b02e60dac04c837a8653020c2be83291e2902662be809916a60fb43fd40998afa0d3c29690710e0e1a940e9857d03ae39e404c80ad0162295c6288a74865315f427a81731ef60d3c3118d611cae038c09f81d3131239e421380b110c20e541b48a75146624a465881d513ce27b2041c57d1ef60d0419f832916b20d3c2848b5d06ce35845a283970046020c4c18b5286d713d42be8f0d16ba0d9c291432986d62d72113c62309ea0914850419b8c46024c122854f046a1f7c0cd83d10791066e2c5822700823b4419485430636091431186090a92066c00c80b10082066c1228bf9077637521e8c623012623e2113c7df112209143118093044d0f266c180611635089e69e823502fa0f2456089811b0605943118df7044d0f2629685730b122c8a084c1e702110e661cc8d46878f3b6c31983c8826304bc0988f3c878b18cc4a743c391122caa025c64500950f063128118853b125402041498292219a10ac29d061e08521dfc2b7172609fc2bf83258c32197c21a885f06490ef60c189768773422c2c243b79c9e09521d7cf5100810a7679c8f1b056e39fc76786211bda039c12284031e56058414e429981da03ac006829881fb36dc0e2829f01fa1b0a1d6ce6119dd0e963c08bb0832b06540bc824f047a1264054c0a90b89067627a862100e217640ce89cb1f0215f42ee43a38bee3cf21cdc257182d0e6637386508717122c80843878a92242203ec50900c71894026404780fa0e940318046870b39540f64299a026157c14c4371996a07d20e1c0170a0a070c1b4c5a5179a16a21aec18311090d560cf8ab686a3068c56a43478c1e189c3c087870dae1d8429c824e82130424174433d892212f2197c80f0ade2032167c2cf0fbd0c5620684c284f720fc253827a861b0de45bc42fd85fa352a183c8e10f790c1630c88e885fb0fbc6a8857f17b50bd60348cb885e327743e742ed8692) (ReplayFast.packedGroup 6 0x146402f86450a123cdc401896b0a060504379874b05a60a7c1d1405f816e060c02f40b78db61b7c3ad86470bde060c28a409d829e027428481cd17621e040f2818303cd02760d781c3025636440e68bb10f161bdc312809d00062324095892d02820b4c16b81fd0f0e1d843c086d70efe06bc0e880b7127a24e4277822b0c1e057c4528c7b03020a8c81c817b034214ec29e85bb05e63132095c14f1076053c3108bb10efe1e040e8812b09f205a4751412b8dae08540bc812b09d2209c0ce884a842b31ec41341cd839a053c5d887810dae13dc0e88621018205e463d901f04aa093c11e8609042a2c543eb9067091e250a10ac1d1018205e45d887810dae053c12a8c7b162a2ec43c086d703a203040bc8003029e095405e824f0bf20274312901f0e561f5c218830904c22082049c4f70c4a03042c4809283a301740e841e78c8a407a0e8c14f039a2ec43c086d703a2053c0e68bb10f02070c0f2c7670b5615e20e8c5f30c7e1fc412841c3835e053c0e141cd97621e0436b814f157e235c0a487d703063afc58a856682e722bc7fa8e4882c31274801414f829e000c31281610fae01340a78fdf013a413443587d71fc6188427b8293093a250c0204161893a07340b0817917621e0436b83d082c305cc5d887810dae02740e681790416053c39581af0c42144c0b084f7100209ec0c48187049e17e411e8431084e0eac1d387490ff105865d881610f0107360b98041039a327c3218f2e839b010444e81af0a2622ca0b9d0c117621e0436b88a518f605e402089031e5224ca0aac8b10ecd053e04e814f02ea06bc3628a5e829f000c312814f02aa02240af4155829e21ac80081af040e32120a7c155215619140a7415597621e0436b81af093a01040bc80cf0651053e5d887811d821d9a04ec4970139052e5d887810dae06bc0208179029505264398dcf1041027624a8159013a122c0a48f39029e13140758fe2829f02740ac81790c420524122848b203e05cc7ec414b84f60ca20a4c09d074a0b340ac409d97621e0404e87d7092a05640bc8394827f27044f287ae819f31ec5dc409d813a122c4548bb10f0606bc24a81dd0cdd027600183c080cb05e40324055848a0b62012c3c5167500864c08719081a16240108024800704fc0a48003013a033c2498621056e3c6c04480550ea9052606784d71cfd04fe04e84e7019d04b60bc82548257189485b8040819f000c04e81d5027e033c09585e8819f000c84e84f7019e01043ee817917621e0436b813f039a1e92067ce7f056e1884001809d027e189424c80890f4a1b4447b90b905ca1f2462d81e5019e0e344d0409d800605240a5809d044e149204ec003029613d414e809d0259052e0bc8149092a085404e80030292127409f83af0bd1027600181490c4a02745d88f1b0f02175462d86d702f2360c61e8fed06c90526001814b008205e40d78ecf056e3c6c02e814f02922d2472f87ff1f9d052610a813f0c42000c020814f125607440a4414f8926052e09f82150006010449d8c3504d622a47ec8f2e829330d413541358cbe0fcc32e40539226392445940038006125c0a480031cfe05540a58f1b029e3cac09a8ecf027e189480a8e6700a616140dd841305b617c4722837f17ee43220aac13500060adc7678621027e0b9424e81bb1e321a3411d815482930b8400141358936000e001909d0c4a161414c849517621e0c0a4813f0ff204d42d98dfc826b39fc09f87a5026a188415b86d1073e3fec0d7862509320b94062845f061a296c5218ab303ce1ddc4f8429997621e040a4813f0ff219040ac81790dae084c3b38c7b2079084e0ac817902c31b5c041cc7b1165000e0018083025b04fc2f44003810606bc0a4813f0c4a0aec07686211d9e0adc73f8f1b0eaa2d242c28495043201a40ac86b50efa000c689805481070adc0d7862d0f021b5c041815909322afc3ff8fcc8107172404184b70572187c0a48c4f02f206bc31687810dae19740a4813f1ff604b40b084eb039b3fb40cd41618c4a0c34088845e8107187c32e80831cce187c32e85d70b9204fc0b084be810704fc041414982920acc09f80e7182217ac109829901d6004c0e6849511dd084e0a480e718220acc4e14149827e084c0a4829084270acc15a813f0c420b0c52641c3908e3644499412d9e3604b483981c30426056416482db8be23a947b090c885930f9c68642138386084c1f384951ee5084e0e1812d20e61f7c3128e7f0ab6136c23141c3825a01540e18ecf0bbd070e2e98361038640bc15b82e48387084c1b08055025a41cc3ef813f0c4a01bc2ef8e1b1e72070c24c845b1719070e0ac81c306820642109c2c900ab084c02a42c987ce0d841648ca305b50d8683981af06c23bfc0c689c515c10b6e73f82b7075a0b92096c12d05b60d8624a85ea85b704b425a82b905930adc79c816100e5052625a82b9056626fc0b090ba825b187c839813f0c4a0adc78d909d059204b47fd8149136616642598360829304fc839812d213a0adc15c837c825b39fc09682bf02920b6a1bec61f0c4a3fec33b836188c60c360d788fd0f9d0b2673f8ecf17d204fe2478f1b056e0b242488e7f097612e409f848b0c4a05642f8902f05ca0eb42468e4508be2de41ec830c868300e486442e1893a17aa164c491027e123c19f427b98f6)))) (q (q (q (ReplayFast.packedGroup 6 0x11ba051c2c11fc618840a18c171e7a0a44241805480430084406402d80060462010c8110fe618fc010802d09261234122809901d6217401f87df048a0264075885d106212f43fb80a30c3a3ecc24c85650a3e103441e40a38fee12f42ed87df0b1205743f28ba709322c1c3cb897f1e5d00b6122809901d621741008493005a123401f84bd0fee126c1408ae3047500fe31082c10936036a016c49304021264122809901d6008442e8ded10ce06d4069802d002a0d9424687f90fee00fc492879708e100fe3fb87f9048a2ec43c0877f0f061ce45d98fbf007e3ebc1c1891a807f1fe43fb8fbf1ede259a016c8670642026407581891342028c0888ea88043026401f8ded056238fc01083210a5217f434d4021813237b471f849304c60ac40a9834910b2162485f8327005a089c010403f813203ac122885d01f600fc140887c81f703ec0de81530132383c6b788e7069a048c0a182010fbe126c2468493097a1fdc57183c70fd9048e110849900824014249849b024903ee7da8d0481d709140c381c1201237b413340b39eca2ec204cc245028e075a04ac48d1bfa1fe2048c5430a9a1822039cb43167a11a4536400780e6134c003402581663702003c8830c32197c048807308b21f7c04c802500e6116422a809500e603ac30c865f056e0974319800701f605ac44186050c0616dc0eb84f7080d03ae07d902b110601cc22a848b0c3233ac091813f0a3603aa09fc0fb0c0a01cc22a84590eda0ccc07540fb80e6116430c865f11060adc8158455000e122c07580fb19d6058c11a887d024715243e440fb8c66095c3048ef11286149419940eb80e6116404887df0c32197c4418099004903265dd878520e9026630c84791f7233ac12b82fe8123137c039c0071842032411a8f3d01323ce4048849701d6125426a8e771dba025c0398aba81d7032426b8f3c80e7305c7f0854900e503260038c2117a2097404880b681332f4476e8619013203ac06488a681d702640038c21046a2f440488203060a096455d4099800e308411a8f39012227ac04c87df0406102c20280731575032625a85470736177205bc235157501ce42f819900e502665e88edd069e2aec04c825d04b20a542c383011e01024676e8007031a148404880c913d502460038edd031a062c3ef8c21046a14840808c351aea23e46c94007816e0a5c05b800709aa220a003c0b709aa02dc1f386190cbe001c2058ef4800f024405b8edd17a2186432f8d79000e03ac2f88f1903e2161c84d8a8d1aae1512075c09101d6125405b8edd17a2186432f8d7903e209ec24b848b195606d40038493053e0f9c1fa856b0202062c28e84090fbe15744e38e1905e21ebc3d880fb06c503ae27180b7816e02440038edd019217c417e816911050326080818b1c9902de04889eb000e00e476e85210be2125424983348123137c22c80911c9a12d46458f6d000e11640488e4d096a057a048c49708aa11643ef8091004a025624a832c81231154062800708b21f7c0128521016d001e24a80c908aa11641378239011a0254048806b00ce001c6458bdf068a00547c3849708b21f7c22a848b01d6048c319813e82471ffc0914007819211643ef826f04721154046809500ce0094196902517fe37248328497177e034400380b78ffe02da003c7df0c662c740d18006819309bc11c808d012a024403580670c323b7424b8495092607cc14985810406277c064857106f2340452c829c8193124c00a80c9053b3b641834293892a0a747268c8b05250a763ef8493092a1e9c5ff902d1db221143de423984de089414e8c2104710a7613784d311060a740379048853b089430c8a09192601ca137c26f03e90a5630c8c170a7e1524478427b8b420e2a137c495092e124c0f6827b052a031471f826e853301cc7008ff0852f186404784d50cbe220c1f38ef4852b165425a8101065a23b4149c5950fbe12d476e848b0c321e9c2a382eb0a82153c60b8bad151a182213dc493092a134c26f902b04f611643ef848b0c32229c3e4802500660cb47d5863310f909ee26f8459092a124c25a9065065a09ea091ca35024509ee3ef80251c9a31c43ef80251c9a18642ee827b150618cc2a7887c84f7186413d854720622ada13dc27b0602177a13dc7df0b0e229c59d426b89ea15ec7b68f7d01c620ba130c48b0ff108ee0ab8a9c84572a2452e8469150d089e2f485da8153091405442158c8207f2107c48f0ff108166fe81fd89221fe20f3c31d065624820a7c4591155047624d814e810b320c3c586f70efe2ecc3c086e316fe304c5e58ec7193601ec08e8205010a0f7c63941c78b6218f465e820f1fa5035e27b8d4d06d20bdc1c8801101ae0c0206fc245057a0a5414b81c701be01ca0f2c3110fbd07462c081cd8c3a414a0e5c1671b0623020e1c179037312640ac419d8932027207ac7810f161b5c37b825501ea32720b4c3f11a75057e2f8834481ef03dc02140fd92ea16e44be40e1848a03f2027c2a10dfd0126024804f0e8e091415e8dd71a36038468a414197be268c27e87d2816f41f41ac81b880bf017c49e80b70fbe05047378311039621320a0c5090fbe0c4404e884f077a3d0205bc0b7127a02743df812b83060eda05bc3bf00bf24f402f8157109a02f43dd80c513223784286850b1e81017e02f8509013a) (ReplayFast.packedGroup 6 0x6bc03283671e8e036483380bd106d019600187cb02fa2ec43c086d700ba093c2fc85f30f0613dc249848d0ff20d9c06c856d1219017600184f7001603043ee8625021d00b60738002801700b4005823d17621e0436b8065049d013603e89371192025441c402d805a0174026800b048a2ec43c086d700ba01f403d81bb02f2020a03dc00b048a017403e8bb10f0201ec1098003047a1b8c36b84fd1166126c24887f918f605e407f81b5050e231c20e809880f7002c1228bb10f02017403e809d0936084a005c05d001601ec026c6250bd6013203dc49500ba126404e807d17621dfc5d9800309fa01ec76485b712fa298c765407b89320274001800b09fa188c304841917621e0439c805d00fa18943fc8dd1120211b4237838101a62454433804c801701ec24a800309fa188c05c8089001502e63048d1b032e033c6154089892601ea005c05d00f6000c27e86230c1210645d887810016122c2e781b5035e01f44598253182605e40dd88d080f7000c27e86230c1210645d8878100ba00b403d809d0132022406780b902e5033e0cb81c51ee902e600184fd0c46182420c8bb10f02129c005c09d00ba01f4156872b0dae14b4001858d126e245c45a8433086208fc0c08611017231ec185877902f613cc0054089800600b402e8bb109fa188c304841900f6027404c847b0efe2ecc03e808881331dfc5d987810e7201f43fc890108da0e04044cd990b6e3b2c4be407b89fa188c3048bb10f0201f421084230936073c109402d80ba126424e809e804330d418d401f93b6069c4f04003805a126c001848d0059000e00f800312b62ec43c086d7005a02040d7807b1909007e016842d00fa008400f407b8932033a00fc02d003e02041228ded10ce0ac4334886f1eee09f42fe81cb022d00b6040805d003e01ec6f682450562219c01680811c7e02640ac80890bfa09f42478f7681331ffc5d887810dae04b2044c625216e056203dc07b17621e0401686d70792229203dc003005a06bc6c88853005a0b540ec87f0805b02040018099003e01ec45c802c80f72ec43c087650e7205d48588867093a02243fc80d300f63284075407b848a07ec5d8402d97621e0436b849d008205e40a3401f8006020400f8153091e0daa00fc07b17621e0436b8003013202040a288d5003e16b444c88c3027e127401688c8828b01ec5d887810dae02640408003003e051424e80cf808205e406741458006020404c807b003e2ec43c586f70f021b8c36b802d029a0514438813f128905160018081013201ec00f8144805b000c040809900f6007c312842d02be00b458882d4803f18945d8877f176601f40448021048a10b400f815d02aa057e524885282ab16b45d8877f176606bc0aa8cf7121a30e424787f682ab10b40d78dcf03ba212c247815482bb16b424e849112fe249c48681559f8e1fe200fc9871b9e213424887f9003e1e7a03dc09902aa05743e6815f203a373c03d83d302ea08b4410407b97621e2c37b81af1d6a01ec609858f1115057e0ae84991fb105760d78f4702ab2ec43c086d700063fcc3b385f30c7e3fa44474099892a02040018099124e3e140a9c8010081026624b81af19061e0436b8081092a01040bc849302ee02647a3402d835e320c3c086e30dae408411f884d005a20aa0a2c14517710536413813f1075026616e82548113026404441198926027e03e8abe812b105c450408180fa2032029c07d12f900fe03e88b2805b020445e4003813a00b4312800317621e0408c849900fa014a016c09d023a06e40bc819d007e122c016403f813a025402e811d037205e404f8bb10f021b5c01f820a805b1fe43208bb10f021b5c312802d028f033c3b3409f813a025404f805d093201040bc803f17621e0436b80cf1c8d00fe0c38245091a217401f409f812a027c04e8bb10f0210b403e80211d82055204fc07d108e18840d7809f000601f4468409597621e0c04e819d1fb2025209fc18518f501f627d807c81ff07b407f81f280fb051c249815d027e22745d887810e7205342ba813f0a1201f43eb8fe301a624344898ca110ea1fe40bc886b02b1053609f89271376053409f889c829b183409f8509029a244c48f84ed19f9053609f814700fa1d1c14f84930b3624320a3c1af02a6144c0a3815d02a604fc0a6889d0c7a01f45d887810e7204fc1228747038a375c14f80d30ed216dc2d383811b5a1fe42488503106d05360a3809d029a05745d8878b0dee1e040d7813f045e227c0af82450ece01f4288839c828f02740a9813f028e058c31e90e682c704fc28489131e5d051e5d887810eae06bc1d985ef028d05360a981af0a2604fc0dd813f013a06bc5d887810eae054c0b185091226057439c807d02f20e7476a85151bd6226c49184e9123209144338ded0c46182406981e91b0a0534485887f0ff242c467c883482c7054c09f815d01ce06bc289889c82bf027446d415d97621e0436b8ebe82a704fc481813f208e2ec43c18205027e05640bc81af073a051e5d88f290f01051624c88a4827f127424c87ff17621e040c1856680fb235c03e8bb10f021b5c3ab81af03063b5444580e718f6215a00ec7df136200744a7412589320cfa091c1e70ccd03ee5548b9481d7194c0a240db848a12446eb80490ff2034c67f8c270de61bc439c8bb31f16)) (q (ReplayFast.packedGroup 6 0x167c04c8f930cb900de24c800d005e04542498037000630841898c9f02ae190430d82030c6a0cc464b840d07ee15ac17b84ff01261bac3608118806f000c24c8c9f001a00bc08a8641065e187474286a3062e064400c8905112606d425487cf0dd627243db402f8006124c24c844b0936308401785930066428c1b88da103e900ce0018201081900be225849b005e00cc0a58036829b01ac47388548297000c100877c806f000c01b86388067000c017844b0936003401981490c5e1e8484440338006112c100837f0c5e421a017c003005e18d430d837f059d00be001802f0896126c01980378c3627ac1818348806700bc4f5803317ca1592019c44b001a126c3029088805f000c24c849b0896080c019858300d600ba019c0030406126c2258c2103ea239c017c9eb06060d32006c0031842004400682030646112c01a802f03ea07cc1068d6f11ce0d344f5400d8006124c24c8011184200342258035005e00dc0fa81f3068a0834669400d892612642068003007200cc0f981f5041a112419581150936124c0068499002230840a4856b029614b464988e7192241dc1a28d811c1a271c0a9814d10a5054e0018f3d21363a1c546854481f703ec56f846914d10536320814d1fea1bac421414d894a03ec5ce8b8b0bca27ba0a5c18f0293000c31a861b059d00de01b8314828f0c4c5ab4145859e14844f5413f80da308a09ec63d083618542fd413587021cb404440e984b6076c6f740e38c06014c4a98dda8103020400c40739b0204d4189401d98421e6400e84990d6500762bf8c210c661e64074813d01c6046c5ef84991c5e0074039849b022a1e3467280e680e704f42bf8c2101c612643198e2f003a046c5ef80e90f32126c08a878d19ca01ca09ecc210886126c61086330c3615fc3cc811b05c612645ef85410a9e045421c8be5051e0fdc0738881026f04dc6c040e984c615fc3cc8c210c66110c0358067023611e45ef83451e36005424d8d0b01d20454096c0e700e7011403940ed81da28aa023c80d1f222042014ca071416283401482ef008d049600180070145047653d8ba108d22e5a07cc9e914de03e45174119955a2a9c2348a64822f060c3e186ca821f055c360851681ff18844bc40fd99da215207ac01903922bb4078c5a907da3832073c0e7169d03be037806b0fc500fe01f84ce81db035c51640b381662b6a075c0eb1542033455740eb819e01d455240e796ae11a453740e59e7a3f843aa806d1b01038e2218c2081b30c84739405d80ba0a6a027c799009d00f61a7803c81af0d4c3ef40cf86ae1f7a066c3590fbd03062b987de817f15dc3ef40bb86b61f7a05cc35f0fbd02ce19d87de813f119c24f409d88ce10aa04cc46701d9025623380f08127119c0774089871e1fe2042c4870ff1020e24087f881030e4c3fc407d88fe1fe203dc4bb0ff1019623b87f880c7120c3fc405d81ca1fe2029c4290ff1003e290800e808f0f34023404d8afe08ca024c21904d1010600382c4807f1424266402d9c9a11744f5402b952e18cc5514021a04e0e12001c0031029007e07e897280170914304400397621e0436b8081005a1274020817906e600b408e802d092e002c00187f880171244016400388ce2ec43c0872b0016394c0168003007e21ec24e849b20ce0daa005c0530016000c01f8bb10f021cac0248021017e13dc3ee834f0b1a01f40268ef7070200ac6a68dd505161d1465888a307963a9c1d483a1003d014e01680030c8200fc43d849d0936419c797404d816a119c0168003007e21ec01080bf001606bc46687810e7236b4069804d093a035c0298cb10219014e43d849d186a178c750900a809b00b4001803f10f60c3a024c003004200fc05f802d10f6337c27b849d0922002c0668744807f00b4005800301ce012401f4021805a002c00180e70042012624881c5009233fc83088e702c10086010803f8006039c0314021805a002c001862509ee21ec01080930b12204c82080e3043e404a016c02d0926077a016c03f000600b40ef8bb10f021b5c0ca81e302b205e45d887810dae31ec3c4874f0e72077c216803f091a1fe412a814d03f222ba01fc003005a013401f8bb10f0201f408c87d711661ce44b188472076083a01fcbb10f021b5c001804d005a1f5c0ac8c81007d0136026800300fa2ec40738781013e1264109404d80fa06bc029804d00ba21246c88936809b2ec43c0872b00fa01340328f53104501965d8804d0f021b5c03e8c7d20421ea403d882880a72ec43c086d700fa01940298083112e070c63d4083976201f403d8417116501ee5d887810dae06bc01681d50006163403e882318f605ec042406580fa25f402ec003005a1d1c14f81c517621e2c37b807d0ed216dc6838d1104420b44468402d805a0174032817d00fa3a24059406582920176092802d805a017424c814a80bb00b43e5817d072d00b63e5817d17621e0436b8255049e090412185ed0bf21e2c37b877f17661ce436781af005a0a0c00184f70b1a0174032839f0932123c3fc807b10a620ac2b68229202e327415382a91aa6201c0f086af095d01ee0be87810dae093c12082430bf209543c586f70e72002c00180bd017624e44648945202e327407a82a7055204f4239847513ea0d1a032c7cb02fa2ec43c086d704aa017412785f30f06) (ReplayFast.packedGroup 6 0x19320bbc201000505ce5c1800282d335a40014167801226ba0b2c00920c1058e832800282c327f4001415fa0a6000a09cc0090271057643b800282b33f8400141579782000a0aacfeb0005054e675800282a33b74001414f80123a820a6ce850005052e0048d6e829330bc001414788b2000a09dc635000504de3188002825f1874001412d8c36000a08fc009119104660048156821315ec00141058afe000a07cc009046903de2c08002813718cc001407f8c6e000a03bc09d03f9014e0048ae280870734001403d8a423502011c00921ed006e001810500362b2c0118581138900d60b8826480472d6400d81b11595006e02980231d5a000c082803516b2160452a80030c3a17c478c81790046034c082862b0c0e091449090870f9e006c0188a2f0ee627a403b809b023e311401e4035800615ac75e40238006041403f810903aa008c2c0880d03062b2c5fe8191003600c401a89e901f201dc0218ca50079008e011805301ee2d6403f8dd7053638fc00281a9034a2c7c76f8aca81ef2d6408286050212254c197405380061fbc0824023800604143f7800300fe093400a801314de008c082861d026e046408480531bae182428385811d7901fe537812f0047000c004810519d62f44084812d03aa008c09d8a9900fe00f433e8687028e2c7c1128d0301ee27a20a3c003020a33ac2bf8fbd035a217c0b28aca8277000c004810519d615fc0038f6b11ba2c7c7de81ad187a2b2a097c105026e04640048105026e04bc54c81fd15c504be0048105026e25040978b34826f053c001412f8f9e205c152810f80121f52082cb55025e043c082412f88ba043e097810f0886046a097c4430006115408a811919d6046c08ec0030c3611e4026865b0cba0d0c09b4119808e051a087c00308aa353c7268b6516ad04160019029145e04144554109801223e466841058006116422e80e7892e1ffa049c00308ae003200ec0090ffe024a004c00304fe002400e87ff0006039c20d84330e621b7c131828c80b3016466b8a2b008a28ba073c01d0fe503260f281b28013000c71780030192205c5c9800902a204ec24e80030ad6039c2c0808d993e0232073c7e7003a1fcc1fb815b09a21d2c3958118819300240a88804811b18f4375880c803f0fbc6c0400980060474001800901921fbc545849d05c60ba410880f3003a30846658cdf046e1e44046810d03fa3e1c0878d811c1a1dc45da80e7000a232c0d1837513aa359c563400980060efc00181fd05d22e4c2c080c90fde2a2c082810d001207ac2ed8313008e2b3c5b08183003d04160018a8b03fa2e4c2c087ef05c600740878bb5000a0abc082400980062a2c0fe82e9172603243f782e30422043408481eb00123bec00281058626011c15540c98006098c00183bf00060b8c17482111d5a04bc3f7817f019208dc001861d03fa041404a89df12b1032600182e305d208443f78ead02fe216c30e812f0462032400480030c3a07f404a80b1112504b6001837506ee237a08ec01d1842125c22e4119803a10dc77b81fd0ffd045e0678a2c821f00744314101817e2032019c0391fc900760018c210886000c08a8101003a3084319849b08ae1e640198313021e046c5ef834b069201bc00a90770259043e0018c2108ae1e6405240338006308422b8101003a18cc3cc8e4d0b0e046c24c803282032e4c00140ef808e026205cc0ef01f601d405c8b7108d229da07dc07501722dda077c8e5008a047204ccb7701722e82049c15715c6251a048c861018d016e70f8002808f12b42518808805f2c340678b08801f0fdc47c8b2c801b000c61081ff000622ac001800f0402126424d802f087e00343e180b5022a19044e28910805f000c02d8c210936124c0078201040615ac08a84991d56112c301802f09c20d3417e806f01de368c4898047138a055c320822b0d961b02023c00300b63aac0078203005e0d34100844b0c0603bc2b58179008d00be001805b1842124c0078201040615ac08a8641093227ac851873f193e00bc4b28abb02f21b2c406402f80063084249805b0932003c4f590a3040223e40c6802f0005016e001862f0936003c100843d001a165c0018c21046a23e4017c9c51ad1003e001849b092612640178101006600dc317805b087a146c007800d016e182202dc825069227aa017c003012200bc24d8493022a126441280fb0896024c2708fc3068a0bf4035806f00b6368c04c40fb800600bc24d852709323084048856b022a1904249840d046a161c4f5854f022e043a049c09101250266001818d1842055c4e289bd013102460178499006e003c04880b784b2028a048c43d0932003c01785870122028e0018c21016d026607d87b4806f22ac001402f806e000c610849b0926055c0178423087e026404982ed068a153c4738ae30a2d02660178493093205e404c8031062a000c2ff843f0846308424d849302ae15ac08a864109320bb47dc83450a9e207403789131b46271c36587b68133000c017842309361264610842502ce024c0a683448127124c24c8314806f000c455843d09360036001802f1842124c006820101b205244cc851b03ce1822006c037000600340178449022a124c24c86191dba1a8c0518191120a085c049909b219e1dba049c0030c32085c42f8587062e248400c80ff0336))) (q (q (ReplayFast.packedGroup 6 0x1404d8009000203e400d837b004a2ada000c12f0002050c1608f9d057e3abc74b803d00c60152000c007003a014c00280090036026c00080218a46181427a81c9004d000600280210012044400e80c5000e04640ea801b013604bc2f8808f03ba0694011837b0ae2429c01d81c1013e1ffc0148000811f00140048111018a001c08c80aa80430014004801d0036026c003811906f600940298a28803b001400d80090222026c1bd801d004a2adc0028007035207740c7849d025e07f401e81e104ae008409788631f0e085c3a98570804b001412e90311d2d00860028007025e06640c781dd034a00f46c0810d04ae33746bd80b12196072200ec0050036002404d811106f6001c01081a9031e07740d2802503fa0abc78c801c8043001400d8009013604441bd849d025e07f427080250be23c642b8809d0ede0082012c1d31ce2072200dc0050012044404d8007025e009400d80c50082023c24e85c7015a2adc34682af014e35848138d3703e102b6002812f04ba01dc7cd803d00c9023e0028863016a00941fa809b0ee22adc12e8f9b0942023c5f686dd0519023e00388048037001401280090396001c00d825d00ee05647cd80ad008206dc047810c815b0024088800700a6001401281cb0157026c3ff8b36804b07740a5401b800a072c04d8007156e2a540bc801b00a6001404d8ab7039604bc020802502b202ac0868131007a07f2055c007011f023c24e8412804b00140978be102f20a7c12b825f0c121f3c3b980d3021a00c4012819080372a54003812f0c06181c081819b129a3bbc3e7829f058e1dcc06980a1021a1004047841308ca006a050c00700a50026003845d014a0014003845d0136001402d818101420d1400b812f0bba096464484231f322f7c12b876f200e001c08a8499007a063c7e0838502020022050c5d707de35ea01ec007007901fe002809b025e35840918f1480ef001412e82cb1d2d002e08787ff03aa0314114800b023203e40298a028017043c114817d0ffe0754062800b031a03e450a400b800a001c0ea87ff02fa095436e872f021e08a406281b301f2264c3de87f302fa075467c88170d8a03a427b87cf00161064219406d818a03e40cb87ff000a288c04d8a2680bb03143e7824b1d12252c3f8405b800a27ac04d8120806f03dc6af4027800a27ac04d837a800b00dc0028007004e0444036800502a6009c082803703b20b0407b81110f9e1fcc3218c9f0ad63c4402e405983322d2201ec0731f35009e01b8005004e001c22e4027804e110c01b4027800a009c0038059000a00f40c04059814a046a01ec005004e001c0528005004e054c003811b023a0452013c005000e03b200ec0950219006e1f38d7a800b007424b801d000a062c3ff4005803a062c02c9029006e051c0c38587031600f450b8187006e051c01381a30332063c002854f19c6045c00d4059803a062c0c38037028e016c24b80c500b2045c26f801a80bb17d4406401d83e6007402e807f03ed01760978037028214240fd811100ba05e478c862b048a1f3c6068c9f00db127400e405d80ba05040368183150901b60a0806d00ee060c5254077806e07ec0a08203030e0ddc00d808706de044c0c18ac9158e0f3c44a8b13089a19ec40b8acf0ea204fc2e08ad280bb04bc0e7806d02f607ec08c8037022205fc0cf8e3f0026005c12382770c1206bc04e805c80db080c09781fb006e01b40e7814f02ce32cc0938013002a25340c2834d06f625440cf887c80db3ab4100812f03f6050428480a101a204cc0c7806d0eba21f40559087021901b605080d100da07ec01b8111040204bc2ac819f002e01da055c12f03d221f413a8031124102860fd8ead0402061c09780ab015a0284304810d0416037c77d821102b9037e756820103f604bc050810d041601a40a08509015a224c03880df040a07f40f5826d1c7e07fa105c013033e06940f54205867a0802101c1fb006e0dd40c3420183f600dc088801c83ff011c3e78a7316720a1458b41fb828214242c38186828300dc0a081f308b9050640680f7030d01ae1a5806b00de050202fc05f101507e665187b9082907de71a803680ff04b4082807e83e7126401b8111081a0fdc00d40ed88ba00da01ec5f1007a03b45158d3f008a006a0f6c17d06b907ae43e83b101ee3c620f4c3b110fa03dc2f841e78be200e419884991a8100d62ed8035121104fe09f8de482f709e4139824502f502be05880af0c11075e59380d703ad00ae067802a83c7027410740fd84b209c2048c66b0a360242007c35116050026004800e81cb002407e400381ca000a015c02b000507860048d04805b00b400141df8532000a003c00700050776112800283a3074400141db84d6000a027c04f000504c609880028097012c00141d9864a000a0ebc3c30005073e0048f6a839b0bf4001404d809a000a0e5c0090446000a0e4c3050005070e1018002838307dc00141438286000a0dec0090435041e08380028207040c001408b8116000a0ddc8e3000506e600489cc836700244cc41af801225020d6c009119d06a600488dc834b0024681419d801221a20ccc00911cd065e00488f8832b102400141298252000a0c7c0091925062e40f80028313002462a41879d7a000a0c2c0090e110606726800280830104001417b8012) (ReplayFast.packedGroup 6 0x1f3c152801b208206d41788399100a125c24987fe80371f3c40681830e16327c24a801a803309143a38dd7038a0a7c06985a70e3601f200bc0030019004e00c80130182005c01080230ffe3e7c40687f30306079456b40238182008c1848ddf1019008e29680c10046218c012834b00e206641aa40258182009429a80d707122032012c9c515b5008600c80130182005c1578d410042008e51b880d03ca1fca010c0190026005c06087ff003b127404640198026005c2dc8811018214b42db90411baa13dc78a8d611c7e008c19b8de303560ed429b802e8027004c00b87f28027043c00c81d10b7e170429686490b6e316440280c3208205cc009897b038a0a943e74019901a15bc021880518ae043c31e86130b6e060c37585b3193e006c0e280190b4e1294044401b8f9e1274029867480331d1c070829f01b61ef200bc017025e044409d4017802e16e429685b70182006400d8c5700d620340c180b2803714b400d8d071021006e2f883491e32075402781911b4200c401c805b035a0bd46798189187a03444eb4019809e14b43f28c5700fe3c546b080d90289005e31e8017001a00642dc807f1021006606081ed032e067200bc177093220343e1856f0dd5004e10487a31bce032c043811320b5003e24d8118800b075c002400981fa0012003c1370009000e04d80048003001c001800f0002070c0a88c71002606a40a5800900a600ac555400f800a00040018151025e01342a382ff04ae3a5a004c00318e2004c0a5818f000e00040e181510212008400d80090936127400e803f07ee0cb40fe800f1e320252009c0010006070c0a881090012001c00980170936127401f840d07ee2c9200bc01300421f3c00380030002070c0a88109001215ac08c80530a2e17c40268dc700b6103440684991296017a009c00100122aec0008151000604240e181e68007005c01087cf0006006c0008151025e03e40c781dd034a007424e80d303fa025400980af12a2078460e81b509ee327c6dc401780421f3c012817918f6001c00b80030002054424e801901ee1484206802c804b00040048aba8023289c0d38a20800700140018257039200843e7823f053e00040a8801102f2093c36a86e10f7a0a241078019004a03dc0a2402580020544003801901ee1032008c003058e0a7c0048001014607840108001036a0bc400687fe800700240008e97000608640088cb1034a2aea008c0211f36056474b80030092009c65b8001000e046400d8e8d025e086400481bb1dde420c834801100f6077c107815100523854012809706da11e2014c119060d009611e800102a205e406e8019049d004600b8021025e1fcc3e780d50f79000e00b800102a2000c07b8e9702b2001c004812f069601b400881f9007a051410781e100d20392008c0f7031e33cc0a28aba8007001c0978011004a000c08a402580223a5c02c800102a2008400380090ad61f3c34b820700be01744a581791d122442008c009004a009c0dd823d0042004408a85a901120064146824f03063a2200cc0210f9e190c64f8be2802300640048025004e06ec11e8f9b0942001c0978073031e004424c85a9070200a402881ef02f2093c36a87f30e6e35c2014c00b083e1f146ee846c80230064008802501e23a5a00cc0050012009401381bb048e3e6c0008007025e0644014807300ce063c00c838d00ae07bc05b4029810216a2013c005001204bc1248dff04f9009674b8159000e046400d8009000205440978605033609f40198e69037604544a8800b004a1eb42ea81e101f21f140de8a03140206844ff402580020544003812f01ee146c27b875505ea27aa010c00905cd006e00b80c500820084000801b02ae07b405a85b3181a244445985ef0095008600b80c5093a00847c380010036055c157810b03ea04bc0e18a59037e052c2b889ea8043005c000801b02ae0abc0e18f8710c6002409785071e8a040c0638c33042e00840f7819903ba052c0ca81cd13d50086000801b02ae005c07c8009055e2aea00dc0171f0e001c0008151025e024400d805b21a2103200dc00102a204bc0268570802f0004006400980020034002825d025e00040a88e97070e05bc7cd8549043a1d540b8816d002e004c04e80830b510006002809b0012009c0008f15004a001c0cc818f02c6006a000c0050136000400480270076008401480371f0e127452c403b800a001c09781a902522adc12e803c806f001404d8001001200840138029008204bc01b803d031e04c455b8ff704b20bec24e8334806f001412e82c7156e12740d28d0119b900a60038119018a00a2019c005025e097c4d6803c804f001400080070042002404d8027035200cc03b8a2903fa014a019c007035211040fe80298ffe028450881b113fd009e002809b00122adc12e807700ca3e6a012cab702c6041a010c4430001006e6c08194801300042218001000e117400d860305f2002401b8f1903c5002600280090002001c22e801b05f204940bc83090136022c07187cf18f61b7439782de803b001c0d481dd034a043200dc039025e2f840c8851f063203fa004c17900020c24003812f006605ac0c68d830832181c21d806103761174081829f063e1f3c4bd81970c8631ec36e872f08622f0c08f4001800a026c004801b00020074010818c803b)) (q (ReplayFast.packedGroup 5 0x203a000c005042a2034002800b000215ac3758007001615ac00e4007893a08ba002c80d000e1fcc00387ff0019000e00480030002205c003800500261fcc40287bd093a1f9c1fb81fd02b6003a002c4970f79000e00380f3018a000400387f3017a205c00580030a5a00145228165006a0042004c80d001204ac00080191ece005c24e87e8802f060c2b78016803315bc31e8019093a1d643f3401999d204aa00bc5b100f10056082800a802703dc005400f894a1cea005c0070016043c00b8001102e1fcc30a800f00261f3c11f82a5002a09444ee86d5036a2ecc09e864f0d9216444084015800e039c005400f800e1f2c00a800b800e043c00b8001102e1fcc40280190f9604bc0cb800b02fa37bc3e78245001e05d200cc0070002205c40287f30032204400d849d0fa2030a00dc007100a1fcc000881700a61ffc71b4019802e000440b810f1e2a05e400c80a90f9e19d412d8053036a04e200cc007100a1fcc24e8193041e1ef42e887ce802f001c0008817101a060c00b87e71e22071a00bc49d000200243de80bd102e203431e85030de6001c0878009018a04bc006815f0232014c16b8221166d005624b800a802704bc09d815f092a09140ed84df09a609842b284ad0035003e6b08f1509ee24a418482fb0072360c304813501ea0214698400d817e0322004c7f3000f0054003814900de00341a28009001e3e62006c007025a005c006849b02c205240dc8012802b12640068017000e04b409d84432192045400c80070292005c096813b088600340b080151af60fdc0774019802e001c0968161003d00560038149002e0034096813b088643245ef8115093605847dc83f1002a360483b80b8801b005c003812d02c205240524007800e005c0274007802e002408a8093001a001c00c8565141e2f7c61b8d4f0696093405c806f093641da00cc093022a005c00c80010626011c00d401981260292007c0170bfe10e409d40098002024c24c8009025e005c0b0840c801304540dc8493008e124c1898009002e0062004c4930936014c189800900062ac2004c00f092604bc09d8155008e22bc11f831312e2002400dc01b019a01d45c2401b9742033c5c84009883e1854320812f0672369c61b8009089e0fc42b08bf10e65006604c80fb008a2e02007c4c9001e003400181150626126c00c801b0046014c01040238992011a010caad156a02ec54f401b8992029200cc4430019003e264800e8027014c07540058032004c001800501ee03e40c681ed032e2b0a002c01918ae004c29685b7000615ac07c814d0f96065c6ea817d066e05a429080048033315c2db810f0032) (ReplayFast.packedGroup 0 0x2005400140018002002c08480038006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28055 : (runProg 6 (evenMask 217) (s28055,get4 s28055 0) p28055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h28 h30 h44 h56 h64 h68 h76 h84 h90 h91 h107 h110 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u3 := (R (R (R (R Z4037 u12 12) u56 56) u76 76) u120 120)
  have u67 := (R (R (R (R Z4038 u12 12) u56 56) u76 76) u120 120)
  have u5 := (R (R (R (R Z4039 u12 12) u56 56) u76 76) u120 120)
  have u69 := (R (R (R (R Z4040 u12 12) u56 56) u76 76) u120 120)
  have u20 := (R (R (R (R (R Z4765 u12 12) u56 56) u76 76) u84 84) u120 120)
  have u26 := (R (R (R (R (R Z4796 u12 12) u56 56) u76 76) u90 90) u120 120)
  have u43 := (R (R (R (R (R Z4873 u12 12) u56 56) u76 76) u107 107) u120 120)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s28055 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4884 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1141 7),Z7069,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2057,(R u121 Z2957 121)⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z5295 u56 56) u120 120),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z7398,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2332,Z3355⟩,⟨⟨(R u110 Z682 110),Z5713,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R u65 Z1701 65),(R Z7596 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2548 121),Z3642⟩,⟨⟨(R u26 (R u20 Z878 20) 26),(R (R Z5866 u56 56) u120 120),(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨Z1871,Z7815,Z1871,Z1871⟩,Z2706,Z3859⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4934 u56 56) u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1182,(R Z7103 u44 44),Z1182,Z1182⟩,(R u121 Z2115 121),(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨(R u65 Z415 65),Z5545,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1555,Z7469,Z1555,Z1555⟩,Z2401,Z3422⟩,⟨⟨(R u7 Z723 7),Z5748,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1752,(R (R Z7693 u28 28) u44 44),Z1752,Z1752⟩,Z2602,Z3691⟩,⟨⟨(R u20 Z971 20),Z6887,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1925,Z7846,Z1925,Z1925⟩,Z2761,Z3881⟩⟩,⟨⟨⟨Z267,Z5035,Z267,Z267⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z7167 u44 44),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,Z2171,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5604,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1592 91),(R Z7512 u28 28),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2450 u107 107),Z3500⟩,⟨⟨Z774,Z5785,Z774,Z774⟩,⟨Z1797,(R (R Z7744 u28 28) u44 44),Z1797,Z1797⟩,Z2642,Z3750⟩,⟨⟨Z1054,(R Z6922 u28 28),Z1054,Z1054⟩,(R u110 Z1961 110),Z2843,(R (R Z4771 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5258,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u91 Z1375 91),(R Z7297 u28 28),(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R (R Z2292 u76 76) u107 107),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z631,Z5662,Z631,Z631⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z7562 u44 44),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u110 Z2493 110),Z3589⟩,⟨⟨(R u1 Z817 1),Z5837,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1837 4),(R Z7767 u28 28),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2661,Z3789⟩,⟨⟨(R Z1097 u30 30),Z6987,(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R u71 Z2007 71),(R Z2875 u120 120),(R (R Z4847 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4888 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1148 7),Z7075,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2071,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z344 7),(R (R Z5304 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1470 u30 30),Z7408,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R Z2347 u125 125),Z3375⟩,⟨⟨(R u110 Z693 110),Z5730,(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1712,Z7616,Z1712,Z1712⟩,Z2560,Z3651⟩,⟨⟨Z909,Z5871,Z909,Z909⟩,⟨(R Z1895 u5 5),Z7826,(R Z1895 u5 5),(R Z1895 u5 5)⟩,(R (R Z2717 u84 84) u120 120),Z3863⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4985,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1193 20),Z7126,(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u121 Z2128 121),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u65 Z424 65),Z5562,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1563,(R Z7475 u44 44),Z1563,Z1563⟩,(R u43 Z2408 43),Z3441⟩,⟨⟨(R u71 Z739 71),Z5752,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1757,(R Z7714 u44 44),Z1757,Z1757⟩,(R (R Z2611 u118 118) u122 122),Z3707⟩,⟨⟨(R u20 Z977 20),(R Z6891 u28 28),(R u20 Z977 20),(R u20 Z977 20)⟩,Z1931,(R (R Z2770 u118 118) u125 125),Z3886⟩⟩,⟨⟨⟨Z287,Z5046,Z287,Z287⟩,⟨(R u121 (R u91 Z1277 91) 121),Z7189,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u110 Z2180 110),Z3211⟩,⟨⟨(R Z491 u90 90),(R (R Z5614 u56 56) u120 120),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u91 Z1598 91),(R Z7524 u28 28),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2454,Z3519⟩,⟨⟨(R Z783 u12 12),Z5818,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z7750 u28 28) u44 44),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,Z2646,Z3758⟩,⟨⟨Z1067,Z6932,Z1067,Z1067⟩,(R Z1973 u118 118),(R Z2850 u56 56),(R (R Z4778 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5265 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1379 91),(R Z7316 u44 44),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2310,Z3319⟩,⟨⟨(R Z646 u69 69),Z5671,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z7578 u28 28),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2507,Z3606⟩,⟨⟨(R u65 Z845 65),Z5846,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1847,Z7798,Z1847,Z1847⟩,Z2665,Z3818⟩,⟨⟨Z1108,(R Z6996 u28 28),Z1108,Z1108⟩,(R u71 Z2016 71),(R u57 Z2939 57),(R (R Z4858 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z4898 u12 12) u56 56) u76 76) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1163 71),Z7080,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2079 u120 120),(R u57 (R u43 Z3021 43) 57)⟩,⟨⟨(R u71 Z368 71),(R (R Z5310 u56 56) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1487,Z7418,Z1487,Z1487⟩,(R u126 (R u110 Z2384 110) 126),Z3382⟩,⟨⟨(R u7 Z707 7),Z5739,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1726,Z7630,Z1726,Z1726⟩,Z2579,Z3665⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6111,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1909,Z7830,Z1909,Z1909⟩,Z2732,Z3873⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4999 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1222,(R (R Z7133 u28 28) u44 44),Z1222,Z1222⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3107⟩,⟨⟨(R u65 Z431 65),Z5573,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1580 91),(R Z7483 u44 44),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2425,Z3447⟩,⟨⟨(R u71 Z746 71),Z5775,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1761,(R Z7728 u44 44),Z1761,Z1761⟩,Z2620,Z3715⟩,⟨⟨(R u20 (R u4 Z986 4) 20),Z6895,(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,(R Z1946 u46 46),(R u62 Z2789 62),(R (R Z4741 u12 12) u76 76)⟩⟩,⟨⟨⟨Z292,(R (R Z5054 u56 56) u120 120),Z292,Z292⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z7225,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R (R u43 Z2212 43) u44 44),(R Z3234 u64 64)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R Z5640 u56 56) u120 120),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7529 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3534⟩,⟨⟨Z800,Z5827,Z800,Z800⟩,⟨Z1819,(R (R Z7755 u28 28) u44 44),Z1819,Z1819⟩,Z2651,Z3763⟩,⟨⟨(R Z1074 u69 69),Z6941,(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u7 Z1986 7),Z2864,(R (R Z4832 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5273,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1387 91),(R (R Z7358 u28 28) u44 44),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R Z2319 u46 46),Z3328⟩,⟨⟨(R Z651 u69 69),(R (R Z5690 u56 56) u120 120),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u1 Z1672 1),(R Z7588 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2522 57),Z3614⟩,⟨⟨(R u65 Z853 65),(R (R Z5851 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1855,Z7803,Z1855,Z1855⟩,(R u20 Z2675 20),Z3824⟩,⟨⟨(R (R Z1126 u94 94) u118 118),(R Z7032 u44 44),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R u71 Z2022 71),(R u57 Z2943 57),(R (R Z4864 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4903 u12 12) u76 76),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u71 Z1171 71),(R Z7091 u44 44),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2083,(R u121 Z3045 121)⟩,⟨⟨Z387,(R (R Z5518 u56 56) u120 120),Z387,Z387⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7448 u28 28),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u126 (R u110 Z2391 110) 126),Z3388⟩,⟨⟨(R u7 Z716 7),Z5743,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1741,(R Z7683 u44 44),Z1741,Z1741⟩,(R Z2585 u58 58),Z3675⟩,⟨⟨(R u91 Z954 91),(R (R Z6555 u28 28) u44 44),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1921 u69 69),(R Z7837 u44 44),(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2743,Z3877⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5015,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1233 u84 84) u120 120),Z7153,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u110 Z2163 110),(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R u26 Z450 26),Z5583,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1588,(R Z7491 u28 28),Z1588,Z1588⟩,Z2441,Z3470⟩,⟨⟨Z754,(R (R Z5780 u56 56) u120 120),Z754,Z754⟩,⟨Z1765,(R Z7738 u28 28),Z1765,Z1765⟩,Z2634,Z3735⟩,⟨⟨(R Z1046 u5 5),Z6899,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z1954,Z2836,(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5236,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u91 Z1369 91),(R Z7287 u44 44),(R u91 Z1369 91),(R u91 Z1369 91)⟩,Z2285,Z3257⟩,⟨⟨(R Z621 u5 5),(R (R Z5650 u56 56) u120 120),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1637,(R Z7548 u44 44),Z1637,Z1637⟩,Z2485,Z3566⟩,⟨⟨Z808,Z5833,Z808,Z808⟩,⟨(R u4 Z1828 4),(R Z7761 u28 28),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2657,Z3778⟩,⟨⟨Z1079,(R Z6961 u28 28),Z1079,Z1079⟩,(R u7 Z1993 7),Z2869,(R (R Z4839 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5289 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1391 91),Z7375,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u110 Z2323 110),Z3341⟩,⟨⟨Z657,(R (R Z5702 u56 56) u120 120),Z657,Z657⟩,⟨(R u65 Z1694 65),(R Z7592 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2541 121),Z3620⟩,⟨⟨Z864,Z5859,Z864,Z864⟩,⟨(R Z1866 u68 68),Z7810,(R Z1866 u68 68),(R Z1866 u68 68)⟩,(R u20 Z2686 20),Z3835⟩,⟨⟨(R u7 Z1132 7),Z7061,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2052,(R u57 Z2947 57),(R (R (R (R Z4880 u12 12) u56 56) u76 76) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4885 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1143 7),Z7071,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2058,(R u121 Z2961 121)⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z5299,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1447,Z7400,Z1447,Z1447⟩,Z2334,Z3359⟩,⟨⟨Z683,(R (R Z5714 u56 56) u120 120),Z683,Z683⟩,⟨(R u65 Z1703 65),Z7607,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2550 121),Z3644⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z5868,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1879,(R Z7823 u44 44),Z1879,Z1879⟩,(R Z2713 u120 120),Z3860⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4973,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u20 Z1183 20),Z7105,(R u20 Z1183 20),(R u20 Z1183 20)⟩,(R u121 Z2117 121),(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R u65 Z418 65),Z5547,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1556,(R Z7470 u44 44),Z1556,Z1556⟩,(R u43 Z2402 43),Z3425⟩,⟨⟨(R u7 Z725 7),Z5749,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1753,(R Z7695 u28 28),Z1753,Z1753⟩,(R (R Z2607 u118 118) u122 122),Z3692⟩,⟨⟨(R u20 (R u4 Z973 4) 20),Z6888,(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨Z1927,Z7848,Z1927,Z1927⟩,(R (R Z2766 u118 118) u125 125),Z3882⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5036,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z7168 u44 44),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,(R u110 Z2173 110),(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R Z488 u76 76),(R (R Z5605 u56 56) u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1594,(R Z7518 u44 44),Z1594,Z1594⟩,Z2451,Z3501⟩,⟨⟨(R Z779 u12 12),(R (R Z5786 u56 56) u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1803,(R Z7745 u28 28),Z1803,Z1803⟩,Z2643,Z3753⟩,⟨⟨Z1056,Z6925,Z1056,Z1056⟩,Z1963,(R Z2846 u56 56),(R (R Z4773 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5261,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u91 Z1376 91),Z7300,(R u91 Z1376 91),(R u91 Z1376 91)⟩,(R (R Z2293 u76 76) u107 107),(R Z3263 u125 125)⟩,⟨⟨Z632,Z5664,Z632,Z632⟩,⟨(R (R Z1655 u94 94) u128 128),Z7566,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R u110 Z2495 110),Z3591⟩,⟨⟨(R u1 Z823 1),(R (R Z5840 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1839 u44 44),(R Z7772 u44 44),(R Z1839 u44 44),(R Z1839 u44 44)⟩,Z2662,Z3801⟩,⟨⟨(R Z1098 u30 30),Z6990,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u71 Z2010 71),(R Z2876 u120 120),(R (R Z4849 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4890 u12 12) u76 76),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u7 Z1149 7),Z7076,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2074,Z3018⟩,⟨⟨(R u71 Z362 71),(R (R Z5307 u56 56) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1472 u30 30),Z7409,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u126 (R u110 Z2377 110) 126),Z3376⟩,⟨⟨(R u110 Z696 110),Z5734,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1717,(R Z7623 u44 44),Z1717,Z1717⟩,Z2572,Z3653⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5872 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1897 u5 5),(R Z7827 u44 44),(R Z1897 u5 5),(R Z1897 u5 5)⟩,(R (R Z2718 u84 84) u120 120),Z3864⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4988 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1199 20),(R Z7129 u28 28),(R u20 Z1199 20),(R u20 Z1199 20)⟩,(R Z2131 u107 107),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z427 65),(R (R Z5563 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1574 u27 27),(R Z7479 u44 44),(R Z1574 u27 27),(R Z1574 u27 27)⟩,Z2411,Z3443⟩,⟨⟨(R u71 Z740 71),(R (R Z5765 u56 56) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1758,Z7716,Z1758,Z1758⟩,(R (R Z2612 u118 118) u122 122),Z3708⟩,⟨⟨(R u20 (R u4 Z980 4) 20),Z6892,(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,Z1936,(R u62 Z2777 62),(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨Z288,(R (R Z5048 u56 56) u120 120),Z288,Z288⟩,⟨(R u121 Z1279 121),(R Z7205 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2186 u122 122),Z3231⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5629 u56 56) u120 120),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1603,(R Z7526 u28 28),Z1603,Z1603⟩,Z2463,Z3522⟩,⟨⟨Z787,(R (R Z5820 u56 56) u120 120),Z787,Z787⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z7752 u28 28),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,Z2647,Z3759⟩,⟨⟨(R Z1070 u69 69),Z6933,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z1977,Z2851,(R (R (R (R Z4781 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5266,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1381 91),(R Z7322 u28 28),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2313,Z3321⟩,⟨⟨(R Z647 u69 69),Z5680,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1659,Z7581,Z1659,Z1659⟩,(R u57 Z2509 57),Z3610⟩,⟨⟨(R u65 Z847 65),(R (R Z5847 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1849,(R Z7799 u44 44),Z1849,Z1849⟩,Z2666,Z3821⟩,⟨⟨Z1114,(R (R Z6997 u28 28) u44 44),Z1114,Z1114⟩,(R u71 Z2018 71),(R u57 Z2940 57),(R (R Z4860 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4900 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1165 71),Z7082,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2080 u120 120),(R u57 Z3029 57)⟩,⟨⟨(R u71 Z369 71),(R (R Z5311 u56 56) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1490,Z7421,Z1490,Z1490⟩,(R u126 (R u110 Z2386 110) 126),Z3384⟩,⟨⟨(R u7 Z710 7),(R (R Z5740 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1729,Z7631,Z1729,Z1729⟩,(R Z2581 u58 58),Z3666⟩,⟨⟨(R Z915 u90 90),Z6127,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1914,Z7831,Z1914,Z1914⟩,Z2735,Z3874⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5001,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1229 u84 84),(R Z7135 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3117⟩,⟨⟨Z436,(R (R Z5574 u56 56) u120 120),Z436,Z436⟩,⟨Z1583,(R Z7484 u44 44),Z1583,Z1583⟩,Z2430,Z3449⟩,⟨⟨(R u71 Z748 71),(R (R Z5776 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1762,(R Z7733 u28 28),Z1762,Z1762⟩,Z2623,Z3718⟩,⟨⟨(R u20 (R u4 Z989 4) 20),Z6896,(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,(R Z1949 u46 46),(R u62 Z2790 62),(R (R Z4743 u12 12) u76 76)⟩⟩,⟨⟨⟨Z293,(R (R Z5055 u56 56) u120 120),Z293,Z293⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z7246,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,Z2279,(R Z3235 u64 64)⟩,⟨⟨Z599,(R (R Z5644 u56 56) u120 120),Z599,Z599⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7530 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u110 Z2481 110),Z3550⟩,⟨⟨Z804,(R (R Z5829 u56 56) u120 120),Z804,Z804⟩,⟨(R u4 Z1822 4),(R Z7757 u28 28),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2652,Z3774⟩,⟨⟨(R Z1075 u69 69),(R Z6942 u44 44),(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u7 Z1987 7),Z2865,(R (R Z4834 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5274 u56 56) u120 120),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u91 Z1388 91),(R Z7359 u28 28),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R Z2320 u46 46),Z3331⟩,⟨⟨Z652,Z5692,Z652,Z652⟩,⟨(R u1 Z1674 1),(R Z7589 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2530,Z3615⟩,⟨⟨(R u65 Z854 65),(R (R Z5854 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1856,Z7806,Z1856,Z1856⟩,(R u20 Z2676 20),Z3825⟩,⟨⟨(R (R Z1127 u94 94) u118 118),Z7054,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R u71 Z2023 71),(R u57 Z2944 57),(R (R (R (R Z4865 u12 12) u56 56) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4925,Z35,Z35⟩,⟨(R u71 Z1172 71),Z7093,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u57 (R u43 Z2086 43) 57),(R u121 Z3046 121)⟩,⟨⟨(R u1 Z389 1),Z5538,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z7449 u28 28) u44 44),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u126 (R u110 Z2393 110) 126),Z3390⟩,⟨⟨(R u7 Z719 7),(R (R Z5744 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,(R Z7689 u28 28),Z1744,Z1744⟩,Z2589,Z3677⟩,⟨⟨(R u91 Z958 91),Z6884,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1922 u69 69),(R Z7838 u44 44),(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2744,Z3878⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z5018 u56 56) u120 120),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R (R Z1234 u84 84) u120 120),Z7156,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2164,(R (R Z3123 u122 122) u128 128)⟩,⟨⟨(R u26 Z457 26),(R (R Z5584 u56 56) u120 120),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨Z1589,(R Z7497 u44 44),Z1589,Z1589⟩,Z2443,Z3471⟩,⟨⟨Z758,Z5781,Z758,Z758⟩,⟨(R u43 Z1773 43),(R Z7741 u28 28),(R u43 Z1773 43),(R u43 Z1773 43)⟩,Z2635,Z3737⟩,⟨⟨(R Z1049 u5 5),Z6900,(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R u110 Z1955 110),Z2837,(R (R Z4747 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5243,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u91 Z1370 91),(R Z7288 u44 44),(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R Z2289 u107 107),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R Z623 u5 5),(R (R Z5651 u56 56) u120 120),(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1638,Z7550,Z1638,Z1638⟩,Z2487,Z3568⟩,⟨⟨(R Z809 u76 76),Z5834,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1830,(R (R Z7763 u28 28) u44 44),Z1830,Z1830⟩,Z2658,Z3780⟩,⟨⟨Z1080,Z6966,Z1080,Z1080⟩,(R u7 Z1995 7),(R Z2872 u120 120),(R (R Z4841 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5290,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1392 91),Z7390,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u110 Z2326 110),Z3351⟩,⟨⟨Z663,(R (R Z5705 u56 56) u120 120),Z663,Z663⟩,⟨(R u65 Z1695 65),(R (R Z7593 u28 28) u44 44),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2542 121),Z3633⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R (R Z5860 u56 56) u120 120),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R Z1867 u68 68),(R Z7812 u44 44),(R Z1867 u68 68),(R Z1867 u68 68)⟩,Z2694,Z3837⟩,⟨⟨(R u7 Z1135 7),Z7063,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2053 u56 56),(R (R u57 Z2948 57) u58 58),(R (R Z4881 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z4886 u12 12) u56 56) u76 76) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1145 7),(R Z7072 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2061,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z342 7),(R (R Z5300 u56 56) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1461,(R Z7401 u28 28),Z1461,Z1461⟩,Z2336,Z3372⟩,⟨⟨(R u110 Z687 110),Z5715,(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R u65 Z1704 65),Z7613,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2551 121),Z3645⟩,⟨⟨(R u26 Z882 26),(R (R Z5869 u56 56) u120 120),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1893 u5 5),Z7824,(R Z1893 u5 5),(R Z1893 u5 5)⟩,(R (R Z2714 u84 84) u120 120),Z3861⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4975,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1184,(R Z7118 u28 28),Z1184,Z1184⟩,(R u121 Z2119 121),Z3071⟩,⟨⟨(R u65 Z421 65),(R (R Z5548 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1557,Z7472,Z1557,Z1557⟩,Z2404,Z3427⟩,⟨⟨(R u71 Z733 71),(R (R Z5750 u56 56) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1754,Z7707,Z1754,Z1754⟩,(R (R Z2608 u118 118) u122 122),Z3694⟩,⟨⟨(R u20 Z974 20),Z6889,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1928,(R Z7851 u44 44),Z1928,Z1928⟩,(R (R Z2767 u118 118) u125 125),Z3883⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5041,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z7169 u44 44),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R u110 Z2175 110),(R u62 Z3181 62)⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5607,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1595,Z7520,Z1595,Z1595⟩,(R Z2452 u107 107),Z3505⟩,⟨⟨(R Z780 u12 12),(R (R Z5787 u56 56) u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z7746 u28 28),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,Z2644,Z3754⟩,⟨⟨Z1058,Z6927,Z1058,Z1058⟩,(R u110 Z1965 110),(R Z2848 u56 56),(R (R Z4774 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5262,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u91 Z1377 91),Z7302,(R u91 Z1377 91),(R u91 Z1377 91)⟩,(R Z2294 u76 76),Z3317⟩,⟨⟨Z635,(R (R Z5669 u56 56) u120 120),Z635,Z635⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z7568 u28 28),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2498,Z3593⟩,⟨⟨(R u65 Z840 65),Z5842,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1845,(R Z7778 u44 44),Z1845,Z1845⟩,Z2663,Z3803⟩,⟨⟨Z1103,(R Z6993 u28 28),Z1103,Z1103⟩,(R u71 Z2012 71),Z2877,(R (R Z4853 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z4891 u12 12) u56 56) u76 76) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1158 71),Z7077,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2077 u120 120),(R u57 Z3019 57)⟩,⟨⟨(R u71 Z363 71),Z5308,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1484,Z7412,Z1484,Z1484⟩,(R u126 (R u110 Z2380 110) 126),Z3378⟩,⟨⟨(R Z699 u94 94),(R (R Z5735 u56 56) u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1723,Z7625,Z1723,Z1723⟩,Z2573,Z3661⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6031,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1903,(R Z7828 u44 44),Z1903,Z1903⟩,Z2719,Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4994,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1206 u56 56),(R Z7130 u28 28),(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z2136,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z428 65),Z5565,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1578 u27 27),Z7480,(R Z1578 u27 27),(R Z1578 u27 27)⟩,(R u43 Z2413 43),Z3445⟩,⟨⟨(R u71 Z742 71),(R (R Z5771 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1759,Z7725,Z1759,Z1759⟩,Z2613,Z3710⟩,⟨⟨(R u20 (R u4 Z982 4) 20),Z6893,(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,Z1937,(R u62 Z2780 62),(R (R Z4739 u12 12) u76 76)⟩⟩,⟨⟨⟨Z289,(R (R Z5051 u56 56) u120 120),Z289,Z289⟩,⟨(R u121 Z1280 121),Z7216,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u43 Z2207 43),(R Z3232 u64 64)⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u27 27),Z5631,(R (R (R Z514 u3 3) u12 12) u27 27),(R (R (R Z514 u3 3) u12 12) u27 27)⟩,⟨Z1606,(R (R Z7527 u28 28) u44 44),Z1606,Z1606⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3524⟩,⟨⟨Z794,Z5824,Z794,Z794⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z7753 u28 28),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,Z2648,Z3760⟩,⟨⟨(R Z1072 u69 69),(R Z6936 u28 28),(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u7 Z1981 7),Z2862,(R (R Z4821 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5269,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1384 91),(R Z7354 u28 28),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2316 u46 46),Z3326⟩,⟨⟨(R Z649 u69 69),(R (R Z5684 u56 56) u120 120),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u1 Z1663 1),(R Z7584 u44 44),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2512 57),Z3611⟩,⟨⟨(R u65 Z849 65),Z5849,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1850,Z7800,Z1850,Z1850⟩,Z2668,Z3822⟩,⟨⟨(R (R Z1124 u94 94) u118 118),(R Z6999 u28 28),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R u71 Z2019 71),(R u57 Z2941 57),(R (R Z4862 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z4901 u12 12) u56 56) u76 76) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1167 71),Z7084,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2081 u120 120),(R u57 (R u43 Z3030 43) 57)⟩,⟨⟨(R u71 Z370 71),Z5312,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7442,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u126 (R u110 Z2388 110) 126),Z3385⟩,⟨⟨(R u7 Z713 7),Z5741,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1735,Z7632,Z1735,Z1735⟩,(R Z2582 u58 58),Z3668⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6163,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1919 u69 69),(R Z7833 u44 44),(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2740,Z3875⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5008,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1230 u84 84) u120 120),Z7147,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R (R Z2161 u46 46) u58 58),(R (R Z3118 u122 122) u128 128)⟩,⟨⟨Z440,Z5576,Z440,Z440⟩,⟨(R u91 Z1584 91),Z7486,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2435,Z3458⟩,⟨⟨(R u71 Z749 71),Z5777,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1763,(R Z7736 u28 28),Z1763,Z1763⟩,Z2625,Z3722⟩,⟨⟨Z1023,(R Z6897 u44 44),Z1023,Z1023⟩,Z1951,(R u62 Z2792 62),(R (R Z4744 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5231,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z7252 u28 28),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,Z2280,Z3254⟩,⟨⟨Z609,(R (R Z5647 u56 56) u120 120),Z609,Z609⟩,⟨(R (R Z1630 u30 30) u64 64),Z7541,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u110 Z2482 110),Z3563⟩,⟨⟨(R Z806 u76 76),Z5831,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1824,(R (R Z7759 u28 28) u44 44),Z1824,Z1824⟩,Z2655,Z3775⟩,⟨⟨Z1076,(R Z6949 u28 28),Z1076,Z1076⟩,(R u7 Z1990 7),Z2866,(R (R (R (R Z4835 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨Z334,Z5276,Z334,Z334⟩,⟨(R u91 Z1389 91),(R Z7360 u28 28),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2321,Z3333⟩,⟨⟨Z653,Z5696,Z653,Z653⟩,⟨(R u65 Z1689 65),(R Z7590 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2535 121),Z3616⟩,⟨⟨(R u65 Z856 65),(R (R Z5857 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1858,(R Z7808 u44 44),Z1858,Z1858⟩,(R u20 Z2681 20),Z3830⟩,⟨⟨(R (R Z1128 u94 94) u118 118),Z7055,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2030,(R u57 Z2945 57),(R (R Z4867 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4926,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u71 Z1174 71),Z7096,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u57 Z2089 57),(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z5539 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1499 u125 125),(R Z7450 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u126 (R u110 Z2394 110) 126),Z3413⟩,⟨⟨(R u7 Z720 7),Z5745,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1746,(R Z7690 u28 28),Z1746,Z1746⟩,Z2590,Z3689⟩,⟨⟨(R u91 Z961 91),Z6885,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1923 u69 69),(R Z7843 u44 44),(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2757,Z3879⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),Z5020,(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨Z1235,Z7158,Z1235,Z1235⟩,(R u110 Z2167 110),(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u26 Z459 26),(R (R Z5585 u56 56) u120 120),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u91 Z1590 91),Z7499,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2448 u107 107),Z3472⟩,⟨⟨Z772,(R (R Z5783 u56 56) u120 120),Z772,Z772⟩,⟨(R Z1788 u3 3),(R Z7742 u28 28),(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2637,Z3738⟩,⟨⟨Z1051,Z6918,Z1051,Z1051⟩,Z1957,Z2838,(R (R (R (R Z4748 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5244 u56 56) u120 120),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u91 Z1372 91),Z7293,(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R (R Z2290 u76 76) u107 107),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R Z625 u5 5),(R (R Z5660 u56 56) u120 120),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1640,(R Z7557 u44 44),Z1640,Z1640⟩,Z2489,Z3569⟩,⟨⟨(R Z810 u76 76),(R (R Z5835 u56 56) u120 120),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u4 Z1831 4),(R (R Z7764 u28 28) u44 44),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2659,Z3782⟩,⟨⟨Z1082,(R Z6967 u44 44),Z1082,Z1082⟩,(R u7 Z1996 7),(R Z2873 u120 120),(R (R Z4843 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5291,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1393 91),(R Z7392 u44 44),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u110 Z2328 110),Z3352⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5706 u56 56) u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),(R Z7594 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2544 121),Z3635⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R (R Z5861 u56 56) u120 120),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R Z1869 u68 68),(R Z7813 u44 44),(R Z1869 u68 68),(R Z1869 u68 68)⟩,Z2695,Z3854⟩,⟨⟨(R u7 Z1137 7),(R Z7064 u44 44),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2054 u56 56),(R u121 Z2955 121),(R (R Z4882 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4887 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1146 7),Z7074,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2069,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z343 7),Z5301,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1469 u30 30),Z7405,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2339,Z3373⟩,⟨⟨Z689,(R (R Z5729 u56 56) u120 120),Z689,Z689⟩,⟨Z1706,Z7615,Z1706,Z1706⟩,Z2556,Z3647⟩,⟨⟨Z897,(R (R Z5870 u56 56) u120 120),Z897,Z897⟩,⟨(R Z1894 u5 5),Z7825,(R Z1894 u5 5),(R Z1894 u5 5)⟩,(R (R Z2715 u84 84) u120 120),Z3862⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4976 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z1187 20),(R Z7124 u44 44),(R u20 Z1187 20),(R u20 Z1187 20)⟩,(R u121 Z2126 121),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z422 65),Z5560,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1562,Z7474,Z1562,Z1562⟩,(R u43 Z2407 43),Z3430⟩,⟨⟨(R u71 Z736 71),(R (R Z5751 u56 56) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1755,(R Z7708 u44 44),Z1755,Z1755⟩,(R Z2610 u122 122),Z3696⟩,⟨⟨(R u20 (R u4 Z976 4) 20),Z6890,(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨Z1930,Z7852,Z1930,Z1930⟩,(R (R Z2769 u118 118) u125 125),Z3885⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z5044 u56 56) u120 120),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z7175,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2177,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5611,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u91 Z1597 91),(R Z7523 u28 28),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2453 u107 107),Z3517⟩,⟨⟨Z782,Z5817,Z782,Z782⟩,⟨(R Z1814 u67 67),(R Z7749 u28 28),(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2645,Z3756⟩,⟨⟨Z1064,(R Z6928 u44 44),Z1064,Z1064⟩,(R u110 Z1968 110),(R Z2849 u56 56),(R (R Z4777 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5264,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1378 91),(R Z7303 u44 44),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2295,Z3318⟩,⟨⟨Z644,Z5670,Z644,Z644⟩,⟨(R Z1657 u128 128),(R Z7574 u44 44),(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R Z2505 u128 128),Z3596⟩,⟨⟨(R u65 Z843 65),(R (R Z5844 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1846,(R Z7792 u44 44),Z1846,Z1846⟩,Z2664,Z3806⟩,⟨⟨Z1105,(R Z6995 u28 28),Z1105,Z1105⟩,(R u71 Z2013 71),(R u57 Z2938 57),(R (R (R (R Z4856 u12 12) u56 56) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z4895 u12 12) u56 56) u76 76) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1161 71),(R Z7078 u44 44),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2078,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z364 71),Z5309,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1485,(R Z7413 u28 28),Z1485,Z1485⟩,(R u126 (R u110 Z2382 110) 126),Z3380⟩,⟨⟨Z705,Z5737,Z705,Z705⟩,⟨Z1724,Z7626,Z1724,Z1724⟩,Z2576,Z3663⟩,⟨⟨(R Z913 u84 84),Z6095,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1905,(R Z7829 u44 44),Z1905,Z1905⟩,Z2723,Z3868⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4995,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1210,(R Z7132 u28 28),Z1210,Z1210⟩,Z2145,Z3106⟩,⟨⟨(R u65 Z430 65),(R (R Z5569 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1579 u27 27),Z7481,(R Z1579 u27 27),(R Z1579 u27 27)⟩,Z2415,Z3446⟩,⟨⟨(R u71 Z745 71),Z5772,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1760,(R Z7727 u44 44),Z1760,Z1760⟩,Z2619,Z3713⟩,⟨⟨(R u20 Z983 20),Z6894,(R u20 Z983 20),(R u20 Z983 20)⟩,Z1940,(R u62 Z2781 62),(R (R Z4740 u12 12) u76 76)⟩⟩,⟨⟨⟨Z290,Z5052,Z290,Z290⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z7217 u28 28),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R (R u43 Z2210 43) u44 44),(R Z3233 u64 64)⟩,⟨⟨(R u91 Z531 91),(R (R Z5635 u56 56) u120 120),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1614,(R Z7528 u28 28),Z1614,Z1614⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3528⟩,⟨⟨Z798,(R (R Z5825 u56 56) u120 120),Z798,Z798⟩,⟨Z1818,(R Z7754 u28 28),Z1818,Z1818⟩,Z2649,Z3762⟩,⟨⟨(R Z1073 u69 69),Z6939,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u7 Z1984 7),Z2863,(R (R (R (R Z4823 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5272,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1386 91),(R Z7357 u28 28),(R u91 Z1386 91),(R u91 Z1386 91)⟩,(R Z2318 u46 46),Z3327⟩,⟨⟨(R Z650 u69 69),Z5686,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u1 Z1666 1),Z7586,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2518 57),Z3613⟩,⟨⟨(R u65 Z851 65),(R (R Z5850 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1852,Z7801,Z1852,Z1852⟩,(R u20 Z2670 20),Z3823⟩,⟨⟨(R Z1125 u118 118),(R Z7031 u44 44),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u71 Z2021 71),(R u57 Z2942 57),(R (R Z4863 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z4902 u12 12) u56 56) u76 76) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1169 71),(R Z7085 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2082 u120 120),(R u57 (R u43 Z3032 43) 57)⟩,⟨⟨(R Z386 u68 68),Z5515,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7446 u28 28),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u126 (R u110 Z2390 110) 126),Z3386⟩,⟨⟨(R u7 Z714 7),Z5742,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1740,(R Z7649 u28 28),Z1740,Z1740⟩,(R Z2584 u58 58),Z3670⟩,⟨⟨(R (R Z943 u3 3) u27 27),(R Z6411 u28 28),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨(R Z1920 u69 69),Z7835,(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2741,Z3876⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5009 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z7150,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z3119 u122 122) u128 128)⟩,⟨⟨(R u26 Z446 26),(R (R Z5581 u56 56) u120 120),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u91 Z1586 91),Z7490,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2437,Z3469⟩,⟨⟨(R u71 Z751 71),Z5778,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1764,(R (R Z7737 u28 28) u44 44),Z1764,Z1764⟩,Z2632,Z3733⟩,⟨⟨(R Z1044 u5 5),Z6898,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u110 Z1952 110),Z2825,(R (R Z4745 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5232 u56 56) u120 120),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u91 Z1368 91),(R Z7255 u28 28),(R u91 Z1368 91),(R u91 Z1368 91)⟩,Z2282,Z3255⟩,⟨⟨(R Z620 u5 5),Z5649,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7544,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u110 Z2484 110),Z3564⟩,⟨⟨(R Z807 u76 76),(R (R Z5832 u56 56) u120 120),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u4 Z1825 4),(R Z7760 u28 28),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2656,Z3776⟩,⟨⟨Z1077,Z6960,Z1077,Z1077⟩,(R u7 Z1992 7),Z2868,(R (R Z4838 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u4 Z335 4) 7),Z5288,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u91 Z1390 91),Z7372,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u110 Z2322 110),Z3337⟩,⟨⟨Z654,(R (R Z5699 u56 56) u120 120),Z654,Z654⟩,⟨(R u65 Z1692 65),(R Z7591 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2538 121),Z3619⟩,⟨⟨Z859,Z5858,Z859,Z859⟩,⟨Z1861,Z7809,Z1861,Z1861⟩,(R u20 Z2682 20),Z3833⟩,⟨⟨Z1129,(R Z7058 u28 28),Z1129,Z1129⟩,Z2041,(R u57 Z2946 57),(R (R Z4876 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4933,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u71 Z1175 71),(R Z7097 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u57 (R u43 Z2095 43) 57),(R u121 Z3055 121)⟩,⟨⟨(R u1 Z398 1),Z5541,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1553,Z7465,Z1553,Z1553⟩,(R u110 Z2396 110),Z3415⟩,⟨⟨(R u7 Z722 7),(R (R Z5747 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1750,(R Z7692 u28 28),Z1750,Z1750⟩,Z2596,Z3690⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6886,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1924,(R Z7844 u44 44),Z1924,Z1924⟩,Z2758,Z3880⟩⟩,⟨⟨⟨Z247,Z5029,Z247,Z247⟩,⟨(R u57 (R u26 Z1242 26) 57),Z7165,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,(R u110 Z2169 110),(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R Z462 u12 12),(R (R Z5595 u56 56) u120 120),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u91 Z1591 91),Z7500,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2449 u107 107),Z3475⟩,⟨⟨Z773,Z5784,Z773,Z773⟩,⟨Z1794,(R Z7743 u28 28),Z1794,Z1794⟩,Z2640,Z3739⟩,⟨⟨Z1053,Z6919,Z1053,Z1053⟩,(R u110 Z1959 110),Z2842,(R (R Z4750 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5255 u56 56) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u91 Z1373 91),Z7294,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R (R Z2291 u76 76) u107 107),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z628,Z5661,Z628,Z628⟩,⟨Z1649,(R Z7561 u44 44),Z1649,Z1649⟩,(R u110 Z2491 110),Z3570⟩,⟨⟨(R u1 Z814 1),(R (R Z5836 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1834 4),(R (R Z7765 u28 28) u44 44),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2660,Z3783⟩,⟨⟨Z1088,Z6969,Z1088,Z1088⟩,(R u7 Z1997 7),(R Z2874 u120 120),(R (R (R (R Z4846 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u4 Z339 4) 7),Z5294,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u91 Z1427 91),(R Z7393 u44 44),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u110 Z2330 110),Z3353⟩,⟨⟨Z679,Z5707,Z679,Z679⟩,⟨(R u65 Z1700 65),(R Z7595 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2547 121),Z3641⟩,⟨⟨(R u20 Z877 20),(R (R Z5863 u56 56) u120 120),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1870 u68 68),(R Z7814 u44 44),(R Z1870 u68 68),(R Z1870 u68 68)⟩,Z2700,Z3858⟩,⟨⟨(R u7 Z1139 7),Z7068,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2055 u56 56),(R u121 Z2956 121),(R (R Z4883 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28055 ok28055)
