import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s22937 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 119858310889516) (lf 155653) (lf 155653)) (node (lf 12819316918) (lf 111056043720716) (lf 12819316918) (lf 12819316918)) (node (lf 129757540335786) (lf 8191327257303536304202) (lf 129757540335786) (lf 129757540335786)) (lf 112155286634503)) (node (node (lf 1491095) (lf 1008922871206674496) (lf 1491095) (lf 1491095)) (node (lf 100344827939109294114947084) (lf 693636811356061718) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16712130791) (lf 5771886616)) (node (node (lf 12013854883) (lf 9150611997831264501844) (lf 12013854883) (lf 12013854883)) (node (lf 66526426865689) (lf 855768598575562778) (lf 66526426865689) (lf 66526426865689)) (lf 3522841) (lf 837755298369716252)) (node (node (lf 12550856883) (lf 81367081844748) (lf 12550856883) (lf 12550856883)) (node (lf 123709958095064) (lf 7969849215037097885734) (lf 123709958095064) (lf 123709958095064)) (lf 3211601) (lf 524328))) (node (node (node (lf 4630683653) (lf 1116992771199598646) (lf 4630683653) (lf 4630683653)) (node (lf 15235342531) (lf 675621314945531924) (lf 15235342531) (lf 15235342531)) (lf 15906480301) (lf 12482723851)) (node (node (lf 102814874558611) (lf 1080989262411497536) (lf 102814874558611) (lf 102814874558611)) (node (lf 7449731143) (lf 7969741119849947774998) (lf 7449731143) (lf 7449731143)) (lf 136905708208312) (lf 14227767320)) (node (node (lf 126456052375714) (lf 1117019159478976598) (lf 126456052375714) (lf 126456052375714)) (node (lf 120410684874907) (lf 107756703318048) (lf 120410684874907) (lf 120410684874907)) (lf 3227943) (lf 8855355975473992138780)) (node (node (lf 11437512784544503480342) (lf 882787994900283404) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 59930162520133) (lf 104458973855792) (lf 59930162520133) (lf 59930162520133)) (lf 3277151) (lf 704552))) (node (node (node (lf 1204243) (lf 125356540198966) (lf 1204243) (lf 1204243)) (node (lf 1630279) (lf 747678908983590932) (lf 1630279) (lf 1630279)) (lf 140753663541484) (lf 85764591550488)) (node (node (lf 85837127663781805736280076) (lf 13690912844) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14698569875) (lf 7453340372176197894166) (lf 14698569875) (lf 14698569875)) (lf 17249018081) (lf 1080990361923141656)) (node (node (lf 102266125508770) (lf 136354475212896) (lf 102266125508770) (lf 102266125508770)) (node (lf 6241755165) (lf 909834881834975264) (lf 6241755165) (lf 6241755165)) (lf 3359031) (lf 8486511165991677591580)) (node (node (lf 9076653868811560468630) (lf 104457765650444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 108203214755541699262988326) (lf 999903583229689918) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3244399) (lf 6863008545114027376684))) (node (node (node (lf 10182728842672787832836) (lf 123157785346106) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 120410282221763) (lf 7453376399873705295892) (lf 120410282221763) (lf 120410282221763)) (lf 2023635) (lf 327704)) (node (node (lf 6375596055) (lf 1008922871206690900) (lf 6375596055) (lf 6375596055)) (node (lf 990910679573102740) (lf 972859988790345750) (lf 990910679573102740) (lf 990910679573102740)) (lf 3162383) (lf 7822194192156302082076)) (node (node (lf 4228243495) (lf 7852130336) (lf 4228243495) (lf 4228243495)) (node (lf 15034212570) (lf 130849266532384) (lf 15034212570) (lf 15034212570)) (lf 3522881) (lf 1035927976698888232)) (node (node (lf 4094124061) (lf 111055640854540) (lf 4094124061) (lf 4094124061)) (node (lf 66528037642343) (lf 999903577189777470) (lf 66528037642343) (lf 66528037642343)) (lf 3506553) (lf 11543248940)))) (node (node (node (node (lf 155659) (lf 9150611975841031946284) (lf 155659) (lf 155659)) (node (lf 1441187619047604256) (lf 130849266335756) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7584194605) (lf 999917871512141912) (lf 7584194605) (lf 7584194605)) (lf 327687)) (node (node (lf 48930482233367) (lf 1117009263874179136) (lf 48930482233367) (lf 48930482233367)) (node (lf 120960038027460) (lf 82466593570838) (lf 120960038027460) (lf 120960038027460)) (lf 2039929) (lf 136347495432216)) (node (node (lf 1876131) (lf 126458065109076) (lf 1876131) (lf 1876131)) (node (lf 16711885013) (lf 8191327230915257237530) (lf 16711885013) (lf 16711885013)) (lf 3293467) (lf 918820090991345692)) (node (node (lf 12550824083) (lf 891794094777597964) (lf 12550824083) (lf 12550824083)) (node (lf 1859683) (lf 8191246172719034187814) (lf 1859683) (lf 1859683)) (lf 3375445) (lf 1026932871938015272))) (node (node (node (lf 106507) (lf 8855355989767643299894) (lf 106507) (lf 106507)) (node (lf 1613893) (lf 7969687075554907602964) (lf 1613893) (lf 1613893)) (lf 13503521126143398363182) (lf 14227767307)) (node (node (lf 102265051635858) (lf 16107044928) (lf 102265051635858) (lf 102265051635858)) (node (lf 1513271052884099148) (lf 909809593067372566) (lf 1513271052884099148) (lf 1513271052884099148)) (lf 1007725) (lf 131948912230424)) (node (node (lf 1333122667527872550) (lf 16643981398) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 990912328639266970) (lf 118753161773088) (lf 990912328639266970) (lf 990912328639266970)) (lf 3408169) (lf 8412670146501176623132)) (node (node (lf 105015777091735) (lf 82470351585292) (lf 105015777091735) (lf 105015777091735)) (node (lf 13134604255219359170628) (lf 108857020432432) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3408225) (lf 1117015860944044072))) (node (node (node (lf 10134659219) (lf 136351656640566) (lf 10134659219) (lf 10134659219)) (node (lf 98531217821735768159698950) (lf 81369229557780) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 17181843692) (lf 1026906483658555416)) (node (node (lf 120956816408724) (lf 8486511192379956658252) (lf 120956816408724) (lf 120956816408724)) (node (lf 51133264076869) (lf 855766399552307222) (lf 51133264076869) (lf 51133264076869)) (lf 3350935) (lf 16107044888)) (node (node (lf 11068532865974057410602) (lf 9150666049822886068324) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 14832853149) (lf 108857020432416) (lf 14832853149) (lf 14832853149)) (lf 3359035) (lf 125354795368476)) (node (node (lf 34638576050203) (lf 118753161641996) (lf 34638576050203) (lf 34638576050203)) (node (lf 135805726941383) (lf 118759604551760) (lf 135805726941383) (lf 135805726941383)) (lf 3441009) (lf 837764092986343468))) (node (node (node (lf 14295474325) (lf 131953878499386) (lf 14295474325) (lf 14295474325)) (node (lf 119860459299010) (lf 909808493958610964) (lf 119860459299010) (lf 119860459299010)) (lf 1728691) (lf 94563771711512)) (node (node (lf 53330676293661) (lf 1117009263874195540) (lf 53330676293661) (lf 53330676293661)) (node (lf 52232641372183) (lf 972859989864153110) (lf 52232641372183) (lf 52232641372183)) (lf 3293455) (lf 8855211860285916020764)) (node (node (lf 35737416605737) (lf 12349038640) (lf 35737416605737) (lf 35737416605737)) (node (lf 1827034) (lf 855785095410728998) (lf 1827034) (lf 1827034)) (lf 3162439) (lf 102260353220648)) (node (node (lf 1564735) (lf 130849266073612) (lf 1564735) (lf 1564735)) (node (lf 62129454227497) (lf 1071961172301643838) (lf 62129454227497) (lf 62129454227497)) (lf 3375485) (lf 8412634126500250615852)))) (node (node (node (node (lf 548883) (lf 131952938975276) (lf 548883) (lf 548883)) (node (lf 5033730115) (lf 1071978764487606284) (lf 5033730115) (lf 5033730115)) (lf 1974509) (lf 954857684640038923)) (node (node (lf 1261056276323049494) (lf 704576) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 5436465227) (lf 909809593067241494) (lf 5436465227) (lf 5436465227)) (lf 1693419988130267224) (lf 1117004865827602456)) (node (node (lf 56628540153895) (lf 14630469718) (lf 56628540153895) (lf 56628540153895)) (node (lf 52232909840411) (lf 101166210138144) (lf 52232909840411) (lf 52232909840411)) (lf 3440925) (lf 1008892084880932892)) (node (node (lf 1515669) (lf 999880487445102604) (lf 1515669) (lf 1515669)) (node (lf 15369789635) (lf 93465468338218) (lf 15369789635) (lf 15369789635)) (lf 3539285) (lf 13690830888))) (node (node (node (lf 42334217805837) (lf 116560447045686) (lf 42334217805837) (lf 42334217805837)) (node (lf 14295802051) (lf 891794094777696276) (lf 14295802051) (lf 14295802051)) (lf 1974385) (lf 1117015860944044039)) (node (node (lf 119859250946194) (lf 8412670172889455689804) (lf 119859250946194) (lf 119859250946194)) (node (lf 5839167571) (lf 82470351798294) (lf 5839167571) (lf 5839167571)) (lf 892989) (lf 1026943867054456856)) (node (node (lf 1400875) (lf 126458467762266) (lf 1400875) (lf 1400875)) (node (lf 6241869909) (lf 104465953177632) (lf 6241869909) (lf 6241869909)) (lf 3309867) (lf 981870486714236956)) (node (node (lf 135802102669463) (lf 855768595756695564) (lf 135802102669463) (lf 135802102669463)) (node (lf 15906676933) (lf 118753162035248) (lf 15906676933) (lf 15906676933)) (lf 3391845) (lf 1117018059967332392))) (node (node (node (lf 10403111059) (lf 1026922976333267002) (lf 10403111059) (lf 10403111059)) (node (lf 1630405) (lf 101165002522644) (lf 1630405) (lf 1630405)) (lf 974899) (lf 10469212184)) (node (node (lf 2214846491) (lf 9150611993433217990732) (lf 2214846491) (lf 2214846491)) (node (lf 102762974726246480931749908) (lf 7969876227838769135638) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3547567) (lf 918820090991149084)) (node (node (lf 15906218155) (lf 131956831289446) (lf 15906218155) (lf 15906218155)) (node (lf 14832804045) (lf 972888576092618784) (lf 14832804045) (lf 14832804045)) (lf 3522875) (lf 954857684640038952)) (node (node (lf 94905178115550791936065562) (lf 101166210138124) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1108016365720846534) (lf 7969876249829001691198) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3391859) (lf 9150422824656682041388))) (node (node (node (lf 84022336846697872777953286) (lf 981896874993221696) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 44535388921869) (lf 1071938082557263892) (lf 44535388921869) (lf 44535388921869)) (lf 958549) (lf 1116987273641295896)) (node (node (lf 10625756967207516225564) (lf 119860995244116) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 53332287348821) (lf 84667764310042) (lf 53332287348821) (lf 53332287348821)) (lf 3227925) (lf 819740898383806492)) (node (node (lf 11216124826914795126824) (lf 8255242288) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 53332689952801) (lf 101166210482214) (lf 53332689952801) (lf 53332689952801)) (lf 3293511) (lf 112155286831144)) (node (node (lf 35738356211759) (lf 882809985133166604) (lf 35738356211759) (lf 35738356211759)) (node (lf 15906463915) (lf 909835983359918150) (lf 15906463915) (lf 15906463915)) (lf 3473789) (lf 954857684774584364)))) (node (node (node (node (lf 1597603) (lf 102266795671606) (lf 1597603) (lf 1597603)) (node (lf 14161584323) (lf 675621311187435540) (lf 14161584323) (lf 14161584323)) (lf 16175177957) (lf 1080958476085461003)) (node (node (lf 50031738740763) (lf 1035951066443415616) (lf 50031738740763) (lf 50031738740763)) (node (lf 5302214727) (lf 82470351667222) (lf 5302214727) (lf 5302214727)) (lf 141303956054201) (lf 1026937269984591896)) (node (node (lf 88859811120685952352403462) (lf 1117015860944044118) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 122610379350171) (lf 93463857414176) (lf 122610379350171) (lf 122610379350171)) (lf 3244321) (lf 1116978477548437532)) (node (node (lf 11437260579116744491030) (lf 765694402843820044) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15504007331) (lf 122058139484208) (lf 15504007331) (lf 15504007331)) (lf 3391835) (lf 1117009263874179112))) (node (node (node (lf 9887797121271134789642) (lf 8486511180285328752694) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 14295867589) (lf 81370840039444) (lf 14295867589) (lf 14295867589)) (lf 62129722695761) (lf 15435874315)) (node (node (lf 15944730714125) (lf 1008918473160179788) (lf 15944730714125) (lf 15944730714125)) (node (lf 14698586323) (lf 972878684648833046) (lf 14698586323) (lf 14698586323)) (lf 2105565) (lf 15033171992)) (node (node (lf 102815948431523) (lf 125359358771296) (lf 102815948431523) (lf 102815948431523)) (node (lf 6510321741) (lf 104458973855776) (lf 6510321741) (lf 6510321741)) (lf 3178801) (lf 8412697168098940895260)) (node (node (lf 135801968320663) (lf 999883785980035084) (lf 135801968320663) (lf 135801968320663)) (node (lf 61029942616103) (lf 882809992917844030) (lf 61029942616103) (lf 61029942616103)) (lf 3539301) (lf 15435874344))) (node (node (node (lf 14161240211) (lf 112162668904506) (lf 14161240211) (lf 14161240211)) (node (lf 1663051) (lf 7969849205141493235732) (lf 1663051) (lf 1663051)) (lf 811059) (lf 116553870016536)) (node (node (lf 2080595991) (lf 9150666036628746534988) (lf 2080595991) (lf 2080595991)) (node (lf 990910679573217476) (lf 891795196571336726) (lf 990910679573217476) (lf 990910679573217476)) (lf 3244301) (lf 10469310492)) (node (node (lf 4228259887) (lf 8254783500) (lf 4228259887) (lf 4228259887)) (node (lf 53332690034775) (lf 130849266335776) (lf 53332690034775) (lf 53332690034775)) (lf 3408193) (lf 11543085096)) (node (node (lf 104466155454618) (lf 891806189405683724) (lf 104466155454618) (lf 104466155454618)) (node (lf 1108016365720617126) (lf 8191246185913173721150) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3408249) (lf 1026915279751872556))) (node (node (node (lf 84023517546408279781031942) (lf 1117004865827602496) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 59928820162629) (lf 693636808134836246) (lf 59928820162629) (lf 59928820162629)) (lf 8121147447) (lf 1116992771199516696)) (node (node (lf 1400995) (lf 9150593983432754987092) (lf 1400995) (lf 1400995)) (node (lf 53332287348761) (lf 828755800259641370) (lf 53332287348761) (lf 53332287348761)) (lf 3293463) (lf 100066027552796)) (node (node (lf 1499315) (lf 693635708220506124) (lf 1499315) (lf 1499315)) (node (lf 12986944728738600452128) (lf 1071957877524906022) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3342667) (lf 125351036977192)) (node (node (lf 11732412989545260630046) (lf 104460584468492) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15235375275) (lf 999907975907491910) (lf 15235375275) (lf 15235375275)) (lf 196619) (lf 9150539918246993887276))))) (node (node (node (node (node (lf 286725) (lf 9150593961442522431532) (lf 286725) (lf 286725)) (node (lf 35738356162593) (lf 972888576092618764) (lf 35738356162593) (lf 35738356162593)) (node (lf 1941613) (lf 972888577166475338) (lf 1941613) (lf 1941613)) (lf 116553870016523)) (node (node (lf 12215050386) (lf 1026937269984591936) (lf 12215050386) (lf 12215050386)) (node (lf 100344827939107644646129676) (lf 7969687076654419230742) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16712130743) (lf 125351036977176)) (node (node (lf 15235080355) (lf 125358553464916) (lf 15235080355) (lf 15235080355)) (node (lf 66526963769369) (lf 891797395594592282) (lf 66526963769369) (lf 66526963769369)) (lf 3162395) (lf 8412553052910864777244)) (node (node (lf 12282388643) (lf 101165002031116) (lf 12282388643) (lf 12282388643)) (node (lf 140752589668572) (lf 8191210143922015158310) (lf 140752589668572) (lf 140752589668572)) (lf 3244369) (lf 954875276826345512))) (node (node (node (lf 188423) (lf 12214337590) (lf 188423) (lf 188423)) (node (lf 14161633475) (lf 7010456383720266088468) (lf 14161633475) (lf 14161633475)) (lf 1957999) (lf 524299)) (node (node (lf 120407060603027) (lf 15301640256) (lf 120407060603027) (lf 120407060603027)) (node (lf 7449862223) (lf 101165136478230) (lf 7449862223) (lf 7449862223)) (lf 140754200232120) (lf 123151745466392)) (node (node (lf 15436529831) (lf 15435874390) (lf 15436529831) (lf 15436529831)) (node (lf 999920078253867210) (lf 108856349163552) (lf 999920078253867210) (lf 999920078253867210)) (lf 3260711) (lf 9150503880653881835548)) (node (node (lf 101717107957927) (lf 909809593067159564) (lf 101717107957927) (lf 101717107957927)) (node (lf 59930430971973) (lf 972881979022753840) (lf 59930430971973) (lf 59930430971973)) (lf 3318163) (lf 1008926169741606952))) (node (node (node (lf 1543675923) (lf 8855473083357955145782) (lf 1543675923) (lf 1543675923)) (node (lf 12027664488512300269574) (lf 855765297221992468) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16175186156) (lf 85766202163224)) (node (node (lf 85837127663781805736230924) (lf 8412697194487219961932) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 981901281160872082) (lf 855766397941694486) (lf 981901281160872082) (lf 981901281160872082)) (lf 17248952545) (lf 1117019159478976536)) (node (node (lf 1417261) (lf 8855473108646722584676) (lf 1417261) (lf 1417261)) (node (lf 15101305051) (lf 107757508788256) (lf 15101305051) (lf 15101305051)) (lf 3408183) (lf 8855446047466539712540)) (node (node (lf 16711622839) (lf 108856349032460) (lf 16711622839) (lf 16711622839)) (node (lf 131407143526599) (lf 104465953521726) (lf 131407143526599) (lf 131407143526599)) (lf 3285391) (lf 819749694476828716))) (node (node (node (lf 10537312403) (lf 8855464078357723643962) (lf 10537312403) (lf 10537312403)) (node (lf 13758980291) (lf 891794095449096212) (lf 13758980291) (lf 13758980291)) (lf 2023603) (lf 94562295316504)) (node (node (lf 6375858207) (lf 1026937269984608340) (lf 6375858207) (lf 6375858207)) (node (lf 52232775721031) (lf 82470352060438) (lf 52232775721031) (lf 52232775721031)) (lf 3211535) (lf 8264916049926136627228)) (node (node (lf 7449600047) (lf 8254783520) (lf 7449600047) (lf 7449600047)) (node (lf 15034212570) (lf 828755801064947750) (lf 15034212570) (lf 15034212570)) (lf 3547567) (lf 12214255656)) (node (node (lf 4362575917) (lf 5369102348) (lf 4362575917) (lf 4362575917)) (node (lf 62129454243881) (lf 104460584615998) (lf 62129454243881) (lf 62129454243881)) (lf 3539321) (lf 7822338316140471222316)))) (node (node (node (node (lf 286731) (lf 125355869110316) (lf 286731) (lf 286731)) (node (lf 1441187618913386528) (lf 999917870841004044) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 7315693645) (lf 8781650096957661364312) (lf 7315693645) (lf 7315693645)) (lf 327691)) (node (node (lf 48930482233365) (lf 14227767360) (lf 48930482233365) (lf 48930482233365)) (node (lf 129756131049668) (lf 101165136347158) (lf 129756131049668) (lf 129756131049668)) (lf 13872496543863466164312) (lf 524312)) (node (node (lf 1876141) (lf 9150666041026793046100) (lf 1876141) (lf 1876141)) (node (lf 16711950553) (lf 972862188887408666) (lf 16711950553) (lf 16711950553)) (lf 3326235) (lf 954848888547180572)) (node (node (lf 1515699) (lf 909808493555515404) (lf 1515699) (lf 1515699)) (node (lf 6913040483) (lf 999890383721447462) (lf 6913040483) (lf 6913040483)) (lf 3391829) (lf 1035940071326973992))) (node (node (node (lf 221195) (lf 112162400469046) (lf 221195) (lf 221195)) (node (lf 55531042086981) (lf 747678904554356756) (lf 55531042086981) (lf 55531042086981)) (lf 1648378493358686254) (lf 704523)) (node (node (lf 119857237680274) (lf 16643981376) (lf 119857237680274) (lf 119857237680274)) (node (lf 1513271053890756686) (lf 82468741185558) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1007709) (lf 136347495612440)) (node (node (lf 162734700568614) (lf 123159932829786) (lf 162734700568614) (lf 162734700568614)) (node (lf 999919527894007962) (lf 122052099309600) (lf 999919527894007962) (lf 999919527894007962)) (lf 3457321) (lf 8486457122796149047324)) (node (node (lf 135802505339063) (lf 765696601867108364) (lf 135802505339063) (lf 135802505339063)) (node (lf 13134604257418382426180) (lf 972886377069330480) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3440993) (lf 15033172008))) (node (node (node (lf 10403094675) (lf 918836583665762362) (lf 10403094675) (lf 10403094675)) (node (lf 15503777987) (lf 972858889278455828) (lf 15503777987) (lf 15503777987)) (lf 1007735) (lf 1035913683047514136)) (node (node (lf 14765236378) (lf 9150593979034708475980) (lf 14765236378) (lf 14765236378)) (node (lf 48933972254741) (lf 8781505945485701529622) (lf 48933972254741) (lf 48933972254741)) (lf 3449251) (lf 16643981336)) (node (node (lf 90673421238059478307651596) (lf 131956697071716) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15101305045) (lf 972886377069330464) (lf 15101305045) (lf 15101305045)) (lf 3391803) (lf 126454307012636)) (node (node (lf 94905178124558541550665770) (lf 6979584012) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 135805726941351) (lf 12348883024) (lf 135805726941351) (lf 135805726941351)) (lf 3457393) (lf 7527109346167288709164))) (node (node (node (lf 116558702747794) (lf 136351925076026) (lf 116558702747794) (lf 116558702747794)) (node (lf 1679437) (lf 7969903248337021779988) (lf 1679437) (lf 1679437)) (lf 135255098540210) (lf 1008900880973791256)) (node (node (lf 53330676293657) (lf 14227783764) (lf 53330676293657) (lf 53330676293657)) (node (lf 103367511432038939215151126) (lf 999881587628425238) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326223) (lf 9150359765465805717532)) (node (node (lf 62125695672361) (lf 104461456883760) (lf 62125695672361) (lf 62125695672361)) (node (lf 1843297) (lf 882806693175001126) (lf 1843297) (lf 1843297)) (lf 3211591) (lf 1026922976333217832)) (node (node (lf 35738356244535) (lf 104465953177612) (lf 35738356244535) (lf 35738356244535)) (node (lf 66527500738601) (lf 7969903274725300846660) (lf 66527500738601) (lf 66527500738601)) (lf 3391869) (lf 8855355984270085161004)))) (node (node (node (node (lf 548899) (lf 136350985551916) (lf 548899) (lf 548899)) (node (lf 5033746499) (lf 130849266532364) (lf 5033746499) (lf 5033746499)) (lf 1941733) (lf 981879282806915083)) (node (node (lf 1261056276323049492) (lf 1008926169741606976) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 5436465223) (lf 82468741054486) (lf 5436465223) (lf 5436465223)) (lf 141303956299993) (lf 13690830872)) (node (node (lf 88858040197222780681601030) (lf 1026943867054456918) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 104576584825608357357961290) (lf 855775192826560544) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3490077) (lf 1026906483658850332)) (node (node (lf 12349489300) (lf 81370839941132) (lf 12349489300) (lf 12349489300)) (node (lf 15369789603) (lf 104465953177648) (lf 15369789603) (lf 15369789603)) (lf 3359063) (lf 116554004594728))) (node (node (node (lf 9887652997285959254020) (lf 1116992771199778870) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15369543875) (lf 909808493555613716) (lf 15369543875) (lf 15369543875)) (lf 62129856913489) (lf 15033171979)) (node (node (lf 1286173) (lf 8486457149184428113996) (lf 1286173) (lf 1286173)) (node (lf 6107603027) (lf 1071939182068629526) (lf 6107603027) (lf 6107603027)) (lf 761917) (lf 1035951066443415576)) (node (node (lf 90067113590792198824411146) (lf 131956025983066) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6241869901) (lf 118759604551712) (lf 6241869901) (lf 6241869901)) (lf 3391789) (lf 1008892084881113116)) (node (node (lf 105015642841255) (lf 891797393312530444) (lf 105015642841255) (lf 105015642841255)) (node (lf 129757741859012) (lf 6979977264) (lf 129757741859012) (lf 129757741859012)) (lf 3424613) (lf 15301640232))) (node (node (node (lf 12013723795) (lf 1116994970222854202) (lf 12013723795) (lf 12013723795)) (node (lf 1777863) (lf 101165002719252) (lf 1777863) (lf 1777863)) (lf 1007715) (lf 94560953106456)) (node (node (lf 2214846487) (lf 125358016593996) (lf 2214846487) (lf 2214846487)) (node (lf 102762974726248130400518164) (lf 882787997316579350) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3383707) (lf 954848888546983964)) (node (node (lf 15839109290) (lf 136354877866086) (lf 15839109290) (lf 15839109290)) (node (lf 14832803997) (lf 999910174259494944) (lf 14832803997) (lf 14832803997)) (lf 3309887) (lf 94563771711528)) (node (node (lf 105015911211163) (lf 855775192826560524) (lf 105015911211163) (lf 105015911211163)) (node (lf 1108016365720846502) (lf 882809987549134910) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3506547) (lf 102266124582956))) (node (node (node (lf 84023517438318590189256710) (lf 1026932871938015296) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 59928551710789) (lf 8191327227616722354196) (lf 59928551710789) (lf 59928551710789)) (lf 2023543) (lf 11543085080)) (node (node (lf 10625756967207516225560) (lf 8412724220483030745172) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 66526426882133) (lf 972862187813208090) (lf 66526426882133) (lf 66526426882133)) (lf 3162391) (lf 7527091322972686172188)) (node (node (lf 11216124835161333678120) (lf 104465953628222) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 53332287299617) (lf 972878685722574886) (lf 53332287299617) (lf 53332287299617)) (lf 3342663) (lf 116553870213160)) (node (node (lf 35738356211743) (lf 909831583300042764) (lf 35738356211743) (lf 35738356211743)) (node (lf 16040878283) (lf 8781560015069509140550) (lf 16040878283) (lf 16040878283)) (lf 3506557) (lf 8265096202707324796972)))) (node (node (node (node (lf 13020446866) (lf 918834384642506806) (lf 13020446866) (lf 13020446866)) (node (lf 15235326147) (lf 7010438369321756573716) (lf 15235326147) (lf 15235326147)) (lf 16175177933) (lf 11543085063)) (node (node (lf 85231410240267290920763402) (lf 1080987063388209216) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6375989323) (lf 1071939182068498454) (lf 6375989323) (lf 6375989323)) (lf 140754200477912) (lf 1035944469373550616)) (node (node (lf 127005875298467) (lf 15033172054) (lf 127005875298467) (lf 127005875298467)) (node (lf 122610245066955) (lf 972870983906312224) (lf 122610245066955) (lf 122610245066955)) (lf 3277089) (lf 10469507100)) (node (node (lf 11437512784544503578662) (lf 82466593488908) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1859779) (lf 12348882992) (lf 1859779) (lf 1859779)) (lf 3440987) (lf 14227767336))) (node (node (node (lf 647199) (lf 123157516910646) (lf 647199) (lf 647199)) (node (lf 15369609413) (lf 747678905225494548) (lf 15369609413) (lf 15369609413)) (lf 62129454063665) (lf 16107044875)) (node (node (lf 18143888187405) (lf 1026932871938097228) (lf 18143888187405) (lf 18143888187405)) (node (lf 14295916739) (lf 999900282413105174) (lf 14295916739) (lf 14295916739)) (lf 1941725) (lf 1035953265466703896)) (node (node (lf 11611234467) (lf 126458870415456) (lf 11611234467) (lf 11611234467)) (node (lf 6510321693) (lf 972881979022753824) (lf 6510321693) (lf 6510321693)) (lf 3211569) (lf 8855419025868775440412)) (node (node (lf 9076653869361651925158) (lf 91262015504396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 57731273252903) (lf 891817192172601406) (lf 57731273252903) (lf 57731273252903)) (lf 3457383) (lf 1117024657037197352))) (node (node (node (lf 7748434236364146507923) (lf 116560715481146) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99739700883462732043010058) (lf 8191210134026410508308) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 679987) (lf 123151745089560)) (node (node (lf 4228112411) (lf 131955086458956) (lf 4228112411) (lf 4228112411)) (node (lf 990910679573217428) (lf 909809593470238742) (lf 990910679573217428) (lf 990910679573217428)) (lf 3260685) (lf 6862963500321660567580)) (node (node (lf 7449485359) (lf 81372115107860) (lf 7449485359) (lf 7449485359)) (node (lf 53332690034767) (lf 999917870841004064) (lf 53332690034767) (lf 53332690034767)) (lf 3440961) (lf 100059853537320)) (node (node (lf 102816283967642) (lf 999892582073188364) (lf 102816283967642) (lf 102816283967642)) (node (lf 62129454243941) (lf 891817186803892286) (lf 62129454243941) (lf 62129454243941)) (lf 3424633) (lf 1035922479140831276))) (node (node (node (lf 12215050386) (lf 13690830912) (lf 12215050386) (lf 12215050386)) (node (lf 44535388872717) (lf 693636809208578070) (lf 44535388872717) (lf 44535388872717)) (lf 7986798679) (lf 12214255640)) (node (node (lf 1466531) (lf 123159530176596) (lf 1466531) (lf 1466531)) (node (lf 66526426882073) (lf 7010528444612839030810) (lf 66526426882073) (lf 66526426882073)) (lf 3326231) (lf 837755296893321244)) (node (node (lf 1532083) (lf 81366008102924) (lf 1532083) (lf 1532083)) (node (lf 12986944727638820388896) (lf 7231979452087373643814) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3391821) (lf 126450682822696)) (node (node (lf 12819316918) (lf 909835981346619404) (lf 12819316918) (lf 12819316918)) (node (lf 130857723248842) (lf 8781650087062056714310) (lf 130857723248842) (lf 130857723248842)) (lf 774704900767711243) (lf 116559775957036))))) (node (node (node (node (node (lf 548869) (lf 123156845821996) (lf 548869) (lf 548869)) (node (lf 1441187619047702576) (lf 999910174259494924) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7584194661) (lf 118754235842640) (lf 7584194661) (lf 7584194661)) (lf 131948911853575)) (node (node (lf 18143619768341) (lf 1035944469373550656) (lf 18143619768341) (lf 18143619768341)) (node (lf 121509793849541) (lf 693636812966674454) (lf 121509793849541) (lf 121509793849541)) (lf 16577781943) (lf 126450682822680)) (node (node (lf 1417379) (lf 8855473099850629562452) (lf 1417379) (lf 1417379)) (node (lf 15101272277) (lf 7969903251635556663322) (lf 15101272277) (lf 15101272277)) (lf 3195163) (lf 9150422815860589019164)) (node (node (lf 12282388627) (lf 855765297221763084) (lf 12282388627) (lf 12282388627)) (node (lf 140752589668568) (lf 855775195645329446) (lf 140752589668568) (lf 140752589668568)) (lf 3293521) (lf 112155958018088))) (node (node (node (lf 319495) (lf 8265060179407863906358) (lf 319495) (lf 319495)) (node (lf 15235375299) (lf 7305604288900155785236) (lf 15235375299) (lf 15235375299)) (lf 13503521126143398363182) (lf 13690830855)) (node (node (lf 120409073885339) (lf 15435874368) (lf 120409073885339) (lf 120409073885339)) (node (lf 62128917192781) (lf 855766396733620246) (lf 62128917192781) (lf 62128917192781)) (lf 1007707) (lf 125351037157400)) (node (node (lf 126456052375714) (lf 1117024657037197398) (lf 126456052375714) (lf 126456052375714)) (node (lf 999920078253867162) (lf 111055640854560) (lf 999920078253867162) (lf 999920078253867162)) (lf 3309863) (lf 112160655638556)) (node (node (lf 101717107957911) (lf 82468740972556) (lf 101717107957911) (lf 101717107957911)) (node (lf 107598678076773038304280644) (lf 999903577189630000) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3342687) (lf 14630469672))) (node (node (node (lf 1812111379) (lf 126456051843126) (lf 1812111379) (lf 1812111379)) (node (lf 12027736546106338197510) (lf 882786895388868628) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 140753663541484) (lf 954848888546885656)) (node (node (lf 121506572230805) (lf 119860458373196) (lf 121506572230805) (lf 121506572230805)) (node (lf 1744981) (lf 7969849206241004863510) (lf 1744981) (lf 1744981)) (lf 141303889133792) (lf 15435874328)) (node (node (lf 26941055131661) (lf 9150621013826612281444) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832853205) (lf 972885277557686304) (lf 14832853205) (lf 14832853205)) (lf 3424567) (lf 9150593952646429409308)) (node (node (lf 16644513974) (lf 111055640723468) (lf 16644513974) (lf 16644513974)) (node (lf 131407143526567) (lf 107764488405060) (lf 131407143526567) (lf 131407143526567)) (lf 3309935) (lf 7527091331768779194412))) (node (node (node (lf 117108525670547) (lf 125356808634426) (lf 117108525670547) (lf 117108525670547)) (node (lf 14698520779) (lf 8191246162823429537812) (lf 14698520779) (lf 14698520779)) (lf 1859795) (lf 918828887084204056)) (node (node (lf 35736342732825) (lf 1035944469373567060) (lf 35736342732825) (lf 35736342732825)) (node (lf 52232775720983) (lf 1071939182068891670) (lf 52232775720983) (lf 52232775720983)) (lf 3244303) (lf 8412490002516081475612)) (node (node (lf 35737416622121) (lf 118755510911008) (lf 35737416622121) (lf 35737416622121)) (node (lf 15034212570) (lf 101166210220070) (lf 15034212570) (lf 15034212570)) (lf 3178821) (lf 918836583665713192)) (node (node (lf 4362575901) (lf 118753161773068) (lf 4362575901) (lf 4362575901)) (node (lf 66527500754985) (lf 8191327250706466537534) (lf 66527500754985) (lf 66527500754985)) (lf 3187075) (lf 918828887755554860)))) (node (node (node (node (lf 548875) (lf 126455380754476) (lf 548875) (lf 548875)) (node (lf 1597507) (lf 118754235842572) (lf 1597507) (lf 1597507)) (node (lf 7315693613) (lf 1071975465952804952) (lf 7315693613) (lf 7315693613)) (lf 837764092583575563)) (node (node (lf 10330573015638421454868) (lf 123151745466432) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 129757137707210) (lf 855766396733489174) (lf 129757137707210) (lf 129757137707210)) (lf 1693419988264583272) (lf 1026932871938015256)) (node (node (lf 15302230178) (lf 131955623329876) (lf 15302230178) (lf 15302230178)) (node (lf 136354476007636) (lf 8781623041275036631066) (lf 136354476007636) (lf 136354476007636)) (lf 3375389) (lf 85767678853148)) (node (node (lf 12416606357) (lf 81369229328396) (lf 12416606357) (lf 12416606357)) (node (lf 15504023779) (lf 8781650069469870669862) (lf 15504023779) (lf 15504023779)) (lf 3424597) (lf 1080976068271767592))) (node (node (node (lf 352267) (lf 954863182332723254) (lf 352267) (lf 352267)) (node (lf 11953868503918561476612) (lf 81367081943060) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 16175194343) (lf 14630469639)) (node (node (lf 119859250954395) (lf 954875276960628812) (lf 119859250954395) (lf 119859250954395)) (node (lf 1513271053890756684) (lf 972859988790083606) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 1007677) (lf 704536)) (node (node (lf 1333122667527872550) (lf 8855464095949909688410) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 1810525) (lf 6979715104) (lf 1810525) (lf 1810525)) (lf 3522857) (lf 8855392004271011168284)) (node (node (lf 101717107859607) (lf 84665616777228) (lf 101717107859607) (lf 101717107859607)) (node (lf 13134604257418583777348) (lf 999907975236206640) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3490145) (lf 1035953265466703912))) (node (node (node (lf 12013707411) (lf 954865381221597242) (lf 12013707411) (lf 12013707411)) (node (lf 15436669122) (lf 81370840170516) (lf 15436669122) (lf 15436669122)) (lf 974947) (lf 1080949679992307736)) (node (node (lf 120956816408724) (lf 123158993305676) (lf 120956816408724) (lf 120956816408724)) (node (lf 102762974726248130400632900) (lf 7453367393773962166294) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3482023) (lf 774704900767809564)) (node (node (lf 11068532865973856059404) (lf 136354743648356) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15101305037) (lf 108858631045152) (lf 15101305037) (lf 15101305037)) (lf 3440955) (lf 131951865233436)) (node (node (lf 94905178124558541550665754) (lf 130849265942540) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 131407143297191) (lf 118759604682840) (lf 131407143297191) (lf 131407143297191)) (lf 3482023) (lf 7822257251347178405932))) (node (node (node (lf 1237015) (lf 954875276826345536) (lf 1237015) (lf 1237015)) (node (lf 44535388921925) (lf 972858889278717972) (lf 44535388921925) (lf 44535388921925)) (lf 991349) (lf 1026915279751708696)) (node (node (lf 10625612834976808796184) (lf 8412697198885266473044) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 103367511405016791359471638) (lf 855768595756744730) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3178773) (lf 94568469331996)) (node (node (lf 62126769446957) (lf 8255045680) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332690018385) (lf 891813892429758502) (lf 53332690018385) (lf 53332690018385)) (lf 3227975) (lf 1080966172666970152)) (node (node (lf 35738356244527) (lf 111063023042572) (lf 35738356244527) (lf 35738356244527)) (node (lf 66528037642281) (lf 8191327254005001420868) (lf 66528037642281) (lf 66528037642281)) (lf 3416479) (lf 9150503889449974857772)))) (node (node (node (node (lf 1335443) (lf 837769590544482358) (lf 1335443) (lf 1335443)) (node (lf 13356277955) (lf 5682272796012252938260) (lf 13356277955) (lf 13356277955)) (lf 1941709) (lf 1008900880973791243)) (node (node (lf 1269787) (lf 14630469696) (lf 1269787) (lf 1269787)) (node (lf 6376005711) (lf 972859988789952534) (lf 6376005711) (lf 6376005711)) (lf 141303956299961) (lf 116554004594712)) (node (node (lf 88859811084653856798556166) (lf 1035951066443415638) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 104576584825608357357961242) (lf 972868784883023904) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3178785) (lf 1035913683047809052)) (node (node (lf 1499191) (lf 1071938082556772364) (lf 1499191) (lf 1499191)) (node (lf 1892579) (lf 12348686384) (lf 1892579) (lf 1892579)) (lf 3424599) (lf 1008922871206674472))) (node (node (node (lf 9887797112474035109892) (lf 12214517814) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 117111747289283) (lf 81369229426708) (lf 117111747289283) (lf 117111747289283)) (lf 62129856913457) (lf 15301640199)) (node (node (lf 18143888236565) (lf 8855392030659290234956) (lf 18143888236565) (lf 18143888236565)) (node (lf 6107619411) (lf 855785094336987158) (lf 6107619411) (lf 6107619411)) (lf 14020074998952721350716) (lf 1080987063388209176)) (node (node (lf 10994466657705893576714) (lf 136354072559706) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6241869853) (lf 12348882976) (lf 6241869853) (lf 6241869853)) (lf 3457325) (lf 1080949679992782876)) (node (node (lf 100617327796375) (lf 84667764260876) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892455) (lf 999917870841004080) (lf 1892455) (lf 1892455)) (lf 3457381) (lf 1080990361923141672))) (node (node (node (lf 14161207443) (lf 12482773050) (lf 14161207443) (lf 14161207443)) (node (lf 1777861) (lf 7231979442191768993812) (lf 1777861) (lf 1777861)) (lf 1007699) (lf 4295295000)) (node (node (lf 4228128799) (lf 8855473095452583051340) (lf 4228128799) (lf 4228128799)) (node (lf 117112149942421) (lf 7969885235038023893014) (lf 117112149942421) (lf 117112149942421)) (lf 3178765) (lf 981870486713860124)) (node (node (lf 3288719403) (lf 136355548954736) (lf 3288719403) (lf 3288719403)) (node (lf 14832738461) (lf 118753162035232) (lf 14832738461) (lf 14832738461)) (lf 3350935) (lf 1026915279751708712)) (node (node (lf 102816351084699) (lf 999890383049900044) (lf 102816351084699) (lf 102816351084699)) (node (lf 1071983720075411622) (lf 891817185193279550) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3252619) (lf 918828887084367916))) (node (node (node (lf 84023517546404981246148614) (lf 1035940071326974016) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 42336231399437) (lf 972858890352525332) (lf 42336231399437) (lf 42336231399437)) (lf 8121147495) (lf 954863182198259736)) (node (node (lf 2886000675) (lf 8486511196778003169364) (lf 2886000675) (lf 2886000675)) (node (lf 48934106603545) (lf 84669374922778) (lf 48934106603545) (lf 48934106603545)) (lf 3227927) (lf 8412535038512355262492)) (node (node (lf 1466419) (lf 104461859881022) (lf 1466419) (lf 1466419)) (node (lf 12986944728738600517712) (lf 999900283486847014) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162443) (lf 5771886632)) (node (node (lf 96111964126363120197550110) (lf 104458973855756) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16040878251) (lf 108858631127110) (lf 16040878251) (lf 16040878251)) (lf 3539325) (lf 8412670155297269645356)))) (node (node (node (node (lf 1409392645) (lf 1035927976698970166) (lf 1409392645) (lf 1409392645)) (node (lf 13624729795) (lf 675621313334919188) (lf 13624729795) (lf 13624729795)) (lf 16175177901) (lf 11543085067)) (node (node (lf 85232590831888008332066826) (lf 15033172032) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7449731147) (lf 828753600967917590) (lf 7449731147) (lf 7449731147)) (lf 140754200477880) (lf 1080980466318344216)) (node (node (lf 12215181474) (lf 1117018059967332438) (lf 12215181474) (lf 12215181474)) (node (lf 122610245066907) (lf 12348424224) (lf 122610245066907) (lf 122610245066907)) (lf 3326241) (lf 8412634117704157593628)) (node (node (lf 11437512784544503578646) (lf 101165136265228) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1859747) (lf 882809985133166640) (lf 1859747) (lf 1859747)) (lf 3473755) (lf 123151745466408))) (node (node (node (lf 647215) (lf 8486529194683838267446) (lf 647215) (lf 647215)) (node (lf 15369674949) (lf 828753600833699860) (lf 15369674949) (lf 15369674949)) (lf 13577312605488510992432) (lf 16643981319)) (node (node (lf 51129505521677) (lf 1080976068271849548) (lf 51129505521677) (lf 51129505521677)) (node (lf 14295916691) (lf 101165136936982) (lf 14295916691) (lf 14295916691)) (lf 17181802716) (lf 1080989262411497496)) (node (node (lf 12550774955) (lf 9150666047623862812768) (lf 12550774955) (lf 12550774955)) (node (lf 6241820749) (lf 999903577189629984) (lf 6241820749) (lf 6241820749)) (lf 3244337) (lf 119857237147676)) (node (node (lf 9076653869361651925142) (lf 93461307195404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 61029808136231) (lf 104465953325118) (lf 61029808136231) (lf 61029808136231)) (lf 3228009) (lf 16107044904))) (node (node (node (lf 1220629) (lf 12482953274) (lf 1220629) (lf 1220629)) (node (lf 12175202411205714526218) (lf 855765300040679444) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 111830139851395718072385586) (lf 131948911853592)) (node (node (lf 6375596059) (lf 136353133035596) (lf 6375596059) (lf 6375596059)) (node (lf 972894631594852500) (lf 7969903249436533407766) (lf 972894631594852500) (lf 972894631594852500)) (lf 3293453) (lf 774704902110019612)) (node (node (lf 3154468903) (lf 81372115238932) (lf 3154468903) (lf 3154468903)) (node (lf 53332690034719) (lf 118754235842592) (lf 53332690034719) (lf 53332690034719)) (lf 3473729) (lf 1008906378532012072)) (node (node (lf 4362575931) (lf 104457765781516) (lf 4362575931) (lf 4362575931)) (node (lf 66527500755045) (lf 8781541996272953114686) (lf 66527500755045) (lf 66527500755045)) (lf 3449251) (lf 1080958476085624876))) (node (node (node (lf 1237138) (lf 116554004594752) (lf 1237138) (lf 1237138)) (node (lf 51132458639373) (lf 828747003898052630) (lf 51132458639373) (lf 51132458639373)) (lf 7986798647) (lf 12482723864)) (node (node (lf 1859747) (lf 8486529211176512684116) (lf 1859747) (lf 1859747)) (node (lf 66526963769429) (lf 972862187813339162) (lf 66526963769429) (lf 66526963769429)) (lf 3408153) (lf 7527109337371195686940)) (node (node (lf 1466531) (lf 747678904554258444) (lf 1466531) (lf 1466531)) (node (lf 141302345490649) (lf 7305766428382346068006) (lf 141302345490649) (lf 141302345490649)) (lf 3457357) (lf 131948912050216)) (node (node (lf 1564858) (lf 999907975236206604) (lf 1564858) (lf 1564858)) (node (lf 130857723248810) (lf 972888576092667978) (lf 130857723248810) (lf 130857723248810)) (lf 10469212171) (lf 1080958476085805100))))) (node (node (node (node (node (lf 548871) (lf 8855464070661142249516) (lf 548871) (lf 548871)) (node (lf 1441187619047702560) (lf 6979977228) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7584194637) (lf 1071975465952673872) (lf 7584194637) (lf 7584194637)) (lf 131948911853579)) (node (node (lf 48929945346069) (lf 1080980466318344256) (lf 48929945346069) (lf 48929945346069)) (node (lf 1062970472097464516) (lf 747680004065984534) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 136356019617974) (lf 131948912050200)) (node (node (lf 15369347235) (lf 9150621005030519259220) (lf 15369347235) (lf 15369347235)) (node (lf 136904298930389) (lf 84669375315994) (lf 136904298930389) (lf 136904298930389)) (lf 3277083) (lf 102265050841116)) (node (node (lf 12550824099) (lf 882786895388639244) (lf 12550824099) (lf 12550824099)) (node (lf 140752589652184) (lf 8781505954281794551846) (lf 140752589652184) (lf 140752589652184)) (lf 3342673) (lf 1008918473160097832))) (node (node (node (lf 581639) (lf 8412634131997808754742) (lf 581639) (lf 581639)) (node (lf 8338874188302428700867) (lf 693635711844433940) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1648379043718479918) (lf 13690830859)) (node (node (lf 120409073868947) (lf 1117024657037197376) (lf 120409073868947) (lf 120409073868947)) (node (lf 1513262256791076940) (lf 891795194289455126) (lf 1513262256791076940) (lf 1513262256791076940)) (lf 1007675) (lf 126450683002904)) (node (node (lf 57727649128487) (lf 16107044950) (lf 57727649128487) (lf 57727649128487)) (node (lf 999920078253801626) (lf 5369102368) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326247) (lf 954848888681562140)) (node (node (lf 105015777091751) (lf 972859988789870604) (lf 105015777091751) (lf 105015777091751)) (node (lf 13134604257418583777378) (lf 104460584468528) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3375457) (lf 1035951066443415592))) (node (node (node (lf 1812127763) (lf 131953610063926) (lf 1812127763) (lf 1812127763)) (node (lf 12027736550504854511622) (lf 909808493555744788) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 17181843694) (lf 85767678558232)) (node (node (lf 10537353364) (lf 8412724216084984234060) (lf 10537353364) (lf 10537353364)) (node (lf 46734814781461) (lf 8191210135125922136086) (lf 46734814781461) (lf 46734814781461)) (lf 3318163) (lf 1117024657037197336)) (node (node (lf 11068316686594672508940) (lf 126459138850916) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14832853197) (lf 909835981346619424) (lf 14832853197) (lf 14832853197)) (lf 3522871) (lf 123155772080156)) (node (node (lf 1531963) (lf 5368971276) (lf 1531963) (lf 1531963)) (node (lf 127008828350631) (lf 108864000032838) (lf 127008828350631) (lf 127008828350631)) (lf 3342703) (lf 100067101294636))) (node (node (node (lf 14295408787) (lf 126456320278586) (lf 14295408787) (lf 14295408787)) (node (lf 14698504387) (lf 891794097059708948) (lf 14698504387) (lf 14698504387)) (lf 1859763) (lf 954857684640038936)) (node (node (lf 53328528777241) (lf 1080980466318360660) (lf 53328528777241) (lf 53328528777241)) (node (lf 48934106488855) (lf 8191327228716233981974) (lf 48934106488855) (lf 48934106488855)) (lf 3260687) (lf 8486276978811053899804)) (node (node (lf 62126769446959) (lf 12348989488) (lf 62126769446959) (lf 62126769446959)) (node (lf 1835231) (lf 855775192826642470) (lf 1835231) (lf 1835231)) (lf 3227973) (lf 954865381221548072)) (node (node (lf 4094009373) (lf 6979715084) (lf 4094009373) (lf 4094009373)) (node (lf 66528037642341) (lf 972881980096708670) (lf 66528037642341) (lf 66528037642341)) (lf 3219847) (lf 8265060173910305767468)))) (node (node (node (node (lf 286739) (lf 9150666019036560490540) (lf 286739) (lf 286739)) (node (lf 4765294659) (lf 1071975465952673804) (lf 4765294659) (lf 4765294659)) (node (lf 7315497005) (lf 1071978764487688286) (lf 7315497005) (lf 7315497005)) (lf 918828887084204043)) (node (node (lf 1261056275853262868) (lf 136347495612480) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 129757137707204) (lf 891795194289324054) (lf 129757137707204) (lf 129757137707204)) (lf 1693419988264583256) (lf 1080976068271767576)) (node (node (lf 1368103) (lf 136353669906516) (lf 1368103) (lf 1368103)) (node (lf 1794139) (lf 91262686642208) (lf 1794139) (lf 1794139)) (lf 3391773) (lf 981870486714056732)) (node (node (lf 1466517) (lf 972858889278226444) (lf 1466517) (lf 1466517)) (node (lf 1876195) (lf 891806191687614506) (lf 1876195) (lf 1876195)) (lf 3490133) (lf 1117004865827602472))) (node (node (node (lf 614411) (lf 9150539923744552026166) (lf 614411) (lf 614411)) (node (lf 13758931139) (lf 855765297221861396) (lf 13758931139) (lf 13758931139)) (lf 16108085478) (lf 14630469643)) (node (node (lf 981886983818403986) (lf 8265096220299510841420) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1728595) (lf 999881586956959766) (lf 1728595) (lf 1728595)) (lf 893021) (lf 14630469656)) (node (node (lf 162734700625961) (lf 125358956118106) (lf 162734700625961) (lf 162734700625961)) (node (lf 6510321755) (lf 130849266073632) (lf 6510321755) (lf 6510321755)) (lf 3195179) (lf 116558702215196)) (node (node (lf 135802102669479) (lf 101165404733452) (lf 135802102669479) (lf 135802102669479)) (node (lf 15369789637) (lf 972888576092618800) (lf 15369789637) (lf 15369789637)) (lf 3514795) (lf 1080989262411497512))) (node (node (node (lf 14161191059) (lf 102260353269818) (lf 14161191059) (lf 14161191059)) (node (lf 14564253893) (lf 855785094202769428) (lf 14564253893) (lf 14564253893)) (lf 974931) (lf 1116978477548142616)) (node (node (lf 14765236372) (lf 8855464088253328293964) (lf 14765236372) (lf 14765236372)) (node (lf 102762974726248130400632852) (lf 882787995705966614) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3514795) (lf 85766202261532)) (node (node (lf 11068532865974057410572) (lf 9150666050922397696102) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 15101304989) (lf 111056043720736) (lf 15101304989) (lf 15101304989)) (lf 3473723) (lf 136349911810076)) (node (node (lf 94905178124558541550600218) (lf 91262686642188) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 135805189808295) (lf 122058139566174) (lf 135805189808295) (lf 135805189808295)) (lf 3359091) (lf 8412553061706957799468))) (node (node (node (lf 47832447000599) (lf 112155958018112) (lf 47832447000599) (lf 47832447000599)) (node (lf 59928820162635) (lf 81370840432660) (lf 59928820162635) (lf 59928820162635)) (lf 958565) (lf 1080958476085461016)) (node (node (lf 10625756950164884652056) (lf 8855419056655101018196) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1777753) (lf 891797393312579610) (lf 1777753) (lf 1777753)) (lf 3195157) (lf 6863008536317934354460)) (node (node (lf 62126769446953) (lf 118755510911024) (lf 62126769446953) (lf 62126769446953)) (node (lf 53332690018337) (lf 909828290939273254) (lf 53332690018337) (lf 53332690018337)) (lf 3260743) (lf 12482723880)) (node (node (lf 35738356244511) (lf 12348882956) (lf 35738356244511) (lf 35738356244511)) (node (lf 13282160193960349040680) (lf 7969903275824812474438) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3441021) (lf 112161729380396)))) (node (node (node (node (lf 1597587) (lf 7822257256844736544822) (lf 1597587) (lf 1597587)) (node (lf 13624713411) (lf 675621310113693716) (lf 13624713411) (lf 13624713411)) (lf 1941677) (lf 1080958476085460999)) (node (node (lf 50031738724379) (lf 1026943867054456896) (lf 50031738724379) (lf 50031738724379)) (node (lf 7449747535) (lf 999881586956828694) (lf 7449747535) (lf 7449747535)) (lf 136905775325369) (lf 1008922871206674456)) (node (node (lf 88859811120685952419553286) (lf 1080987063388209238) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 104576584816600607743361050) (lf 91266444738592) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3211553) (lf 1080949679992602652)) (node (node (lf 34638307581975) (lf 82465519747084) (lf 34638307581975) (lf 34638307581975)) (node (lf 15504007363) (lf 118759604551728) (lf 15504007363) (lf 15504007363)) (lf 3359067) (lf 1035944469373550632))) (node (node (node (lf 9887797121270128132100) (lf 119858981978166) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 125907840311491) (lf 972858889278324756) (lf 125907840311491) (lf 125907840311491)) (lf 62129856716849) (lf 15301640203)) (node (node (lf 18143888236557) (lf 116561923440716) (lf 18143888236557) (lf 18143888236557)) (node (lf 5839151123) (lf 101165136740374) (lf 5839151123) (lf 5839151123)) (lf 2105581) (lf 1117015860944044056)) (node (node (lf 10994520702000933650442) (lf 9150612004428334268512) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6510321749) (lf 909831583300042784) (lf 6510321749) (lf 6510321749)) (lf 3522861) (lf 10469687324)) (node (node (lf 135802505322647) (lf 972862187813158924) (lf 135802505322647) (lf 135802505322647)) (node (lf 61029942616135) (lf 118754235842608) (lf 61029942616135) (lf 61029942616135)) (lf 3506533) (lf 1117019159478976552))) (node (node (node (lf 12013756563) (lf 8412634134196832010298) (lf 12013756563) (lf 12013756563)) (node (lf 14497136836) (lf 855765298430066708) (lf 14497136836) (lf 14497136836)) (lf 811091) (lf 112155286634520)) (node (node (lf 6375612447) (lf 126457528238156) (lf 6375612447) (lf 6375612447)) (node (lf 119311307415701) (lf 8191246163922941165590) (lf 119311307415701) (lf 119311307415701)) (lf 3195149) (lf 1008892084880736284)) (node (node (lf 3288719399) (lf 8254652428) (lf 3288719399) (lf 3288719399)) (node (lf 1826911) (lf 6979977248) (lf 1826911) (lf 1826911)) (lf 3375425) (lf 1116987273641295912)) (node (node (lf 104466155454634) (lf 101166478606348) (lf 104466155454634) (lf 104466155454634)) (node (lf 1108012517094375590) (lf 7969885257028256448574) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3375481) (lf 954857684640202796))) (node (node (node (lf 84023517546408279848181766) (lf 1080976068271767616) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 51132727140421) (lf 8781623037976501747732) (lf 51132727140421) (lf 51132727140421)) (lf 8121147479) (lf 100061329932312)) (node (node (lf 1368227) (lf 8855446078252865290324) (lf 1368227) (lf 1368227)) (node (lf 66526963769431) (lf 828753601236353050) (lf 66526963769431) (lf 66526963769431)) (lf 3277079) (lf 8486322014807327686684)) (node (node (lf 3959873587) (lf 675621309442588684) (lf 3959873587) (lf 3959873587)) (node (lf 12986944728738600517664) (lf 101166210678822) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3195211) (lf 123151745286184)) (node (node (lf 11732417495893667069982) (lf 972881979022753804) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 16040681643) (lf 972886378143219782) (lf 16040681643) (lf 16040681643)) (lf 3383707) (lf 8855392013067104190508)))) (node (node (node (node (lf 4630618117) (lf 1080963973643763766) (lf 4630618117) (lf 4630618117)) (node (lf 14161600707) (lf 8191029990041315360788) (lf 14161600707) (lf 14161600707)) (lf 15906676941) (lf 12214255627)) (node (node (lf 85232590957989897410068490) (lf 1035953265466703936) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 6375989319) (lf 7010510428015306260502) (lf 6375989319) (lf 6375989319)) (lf 1153058410315055288) (lf 1117009263874179096)) (node (node (lf 15436406946) (lf 15301640278) (lf 15436406946) (lf 15436406946)) (node (lf 122610245001371) (lf 104457765781536) (lf 122610245001371) (lf 122610245001371)) (lf 3211559) (lf 8486421093999130017820)) (node (node (lf 11437512780695877238806) (lf 855766396733407244) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1876069) (lf 891817184522125360) (lf 1876069) (lf 1876069)) (lf 3490139) (lf 125351037157416))) (node (node (node (lf 9961593105864873558022) (lf 8855464076158700388406) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 1026937276964839618) (lf 7010510426915794632724) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 13577312604388730732592) (lf 16643981323)) (node (node (lf 85837127663781805736280084) (lf 1117004865827684428) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14698569923) (lf 7305766419586253045782) (lf 14698569923) (lf 14698569923)) (lf 17249018097) (lf 15301640216)) (node (node (lf 12550758563) (lf 131956428636256) (lf 12550758563) (lf 12550758563)) (node (lf 6241820701) (lf 104460584468512) (lf 6241820701) (lf 6241820701)) (lf 3309873) (lf 8412724189696705167388)) (node (node (lf 9076626847213796245654) (lf 3221487628) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 108203214782563847118798886) (lf 972881985465417790) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162479) (lf 16643981352))) (node (node (node (lf 46731190542357) (lf 119859250413626) (lf 46731190542357) (lf 46731190542357)) (node (lf 12175256455500754599946) (lf 882786896194338836) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2023651) (lf 136347495235608)) (node (node (lf 4228112407) (lf 981901273039814740) (lf 4228112407) (lf 4228112407)) (node (lf 990909030104334484) (lf 909809595080851478) (lf 990909030104334484) (lf 990909030104334484)) (lf 3326221) (lf 7527046286976412385308)) (node (node (lf 4228243499) (lf 82471626866710) (lf 4228243499) (lf 4228243499)) (node (lf 105784551419033653416149022) (lf 1071975465952673824) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3506497) (lf 1026920777309929512)) (node (node (lf 4094124077) (lf 107756703318028) (lf 4094124077) (lf 4094124077)) (node (lf 57731273498665) (lf 972881979022901310) (lf 57731273498665) (lf 57731273498665)) (lf 3473785) (lf 1116987273641459756))) (node (node (node (lf 12215050386) (lf 981901273039798336) (lf 12215050386) (lf 12215050386)) (node (lf 59928551661581) (lf 7010456384819777716246) (lf 59928551661581) (lf 59928551661581)) (lf 7986667575) (lf 116553870213144)) (node (node (lf 11476983971) (lf 8855464092651374805076) (lf 11476983971) (lf 11476983971)) (node (lf 53332287332377) (lf 7969849208440028119066) (lf 53332287332377) (lf 53332287332377)) (lf 3490073) (lf 7822257242551085383708)) (node (node (lf 1466515) (lf 765693303332175884) (lf 1466515) (lf 1466515)) (node (lf 1153045214564942040) (lf 855775194034716710) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3178833) (lf 136347495432232)) (node (node (lf 1564854) (lf 108858631045132) (lf 1564854) (lf 1564854)) (node (lf 130857723052202) (lf 111057654382666) (lf 130857723052202) (lf 130857723052202)) (lf 102258474024971) (lf 11543429164))))))
set_option maxRecDepth 524288 in
private def p22937 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13b40304ccf84f600d2662c37301dd03f607e810c89db13cc2764c9d85d201e264cc4e1199d109e27485a3084d324e10782448a77158425a413582aa14ec09a4c8f880a16f2609c57f054d17de20a84bc8beb0a4c2f245f383520202278c03309b213c4030421b896a158410342198436086423545ed81ba13822f5c5f10b5a0dd22f2c029193917760128c8e822f009408b4133805a04ca2eac2951925173e0ac8cc48b9b05846684249853609222e3c0d319b517160ae8c988627129418943a988de0ea21d5c46f0755026e015809a806f00a401b4135805a04d204ec02b0139027e015809e848b009c1224033805200ca12ec02f04b9090e0138242848f009c1234119804a046208ac025022901e6011807880e7008c0394075804601d203bc02300ed01c6011807084b700bc12d4035805200d201cc02900710b4e23882d285a311c416842cf88e20b3a09bc02d026d097e017825e891b11b42464317894a0c5a18ac4a50629074625381d0839f129c0e741cd894e0732248c46d09210b3623882cc8b7f078c60943ad88de0eb21d2c46f07490e9e23783a68b2b17742ca45458bba15122d9c5dd0b6516f62f685ea8af717b42bd45338bda14ca287c5ed0a1d16be2ea85bc89e3175427844e18bca13822bac5e50b7d158e2f285748ac3158c2b045518ac6154229bc5630a6d14b62b1852c8a03158c28045ad8b5e16b22cfc5af0b3d163e2d7858e8a2716bc28945bb8b9a16ea2bec5cd0af916d62e685b48b8717dc2e745558aaa171a2d2c5550b49161e2aa85868b47168c2e245a18b86168228dc5c30a3512d62fa84b48be317cc25a45eb8bd612d22f4c5e9096917be2f884b48ba717bc25a445d8ba611722e7c5cf08b9044e01281128ad3011c0118568998312946604c838902320a673c4810aad33961cd801a8a6b173429a4ce38986112203dc04900f53386210828699bf105c0a945538b46154a2bcc5550af1337626a85038bca140a66dc043010a01c266cc017047d335e12983d099ab03dc08645178a2e04da273c197108d00fe273803e993b327401b4cd38a0a15aa2f3ccb501e5045e08b803e8227057408945778bce15da64ac03f192a01ca668c0db0056011c0cb8ca8999f15fc15444eb89d600fa666c1eb01d9332e1b88c40999305ac0b6878089c3138401f4c8f991e04522e8c5ed0ba21172663c1eb0cf93316101817299270dc415541179926045a298c5a30a61159e2ea85668ae715542b94c9d993a00fa271c4e3007d310601f82ab18821382661ccb1041504ce0e4813299830cbc15a8359062932fe1ac8938997b00b40994cbb825232e629585de996f078c0b4820a8a9717b42a54cb589ea1462659c5870aaa137a26ec5310b461372658c58b0ab532be2468cad896a17642f685ea8a571734295448f88da0acc1808331091d133e267858e995716ac1bb45998bda16622edc16f0409162e2ee85da89d313a401f45498bda162a269c20509a61522297c3dd1865145e01f85170a5d14862ea85209953008c01f8c9500f1329e2fb85488a7714bc29d817089af179c26b4ca5991205c264cc02d004a03d464c81350a3e328e2f3852e9927324c2904ca1804a326264fc0d1016e00fc01a8c9d89c2179426a44c98ae600fc26484ea89cb139401f4c9b807e0914272856d8baa15b264cc0f50229092610982e9049114ee2f3853a992f069c643453f8a7e00fa27ac5d509e9325627a8c938baa139229fc4e718ae01c2263c4c70a7d13ce2f284f28a0f170c283456981b201c2282c5e70a09148e2f285688a2f179c27144f789ee170c29144ef81da018428b85e709dd14962638524992306a403d4c8f8a4a00fc26384e8991b0054086411381ea044a645c0510161322601f85390bca1382643c0f7023932160e1849c8b9703dc08f44cd899a172a2a3c23906a20b62268c4d10a8d040e080810308d5320e184849a891f0b3c2c7848f099f133c2f04c818676039c1bb4c7f812e02fa265c5db0996156c1024c7d82f2064a24fc4830386127a2abc4bf0935134e269855698f705bc4034c798aae15062fb854098ef03a41034c7588da123a639c347097931c6037819c98df14442c6c5dd0b19165e2cb85f70a1913fe26784fe98db1624635c5f70b2d31a61a780ca8b2717dc2c94c6788fe0be403782ea98cb12d42f784cb0b660e9a631c3070982126a630c415068e099414345ab8bb617742d54c5f876612ec16c40fb81f6317607c81da98b708741344c598ade315e2e184f698ab12d42d985dd0bdd03f607d80fd08d5314e24d84810499314602782c2989f0d341464c4d89021282625c04900d531261a6828e988f0c2c2514c45884212f2621c2a70ad231062f2857e987f12d410285eb0bda156261ec109003530ee23c8303091d30e61aa84bc986f12d42cb85f70bd130d607f8140986711b424683a7186317642d8c5ed0b6130be2528333081e30b60a48c2b896a14d42e685f098531084613c34d097930960278c2380b20322610c46d08ee0bec2474c1f80b202aa48bc46508c204741eb48f7983e23dc1798916983f0bdc17e88e6983b11b423c848e9837221c0f187f698330aec15e801a982f10240b6843e8397129c0bb81eb03ba072a092c0ff0249305619784a506b20ad41894c1382da10240a44c11822204a2245c46d0915) (q (ReplayFast.packedGroup 6 0x39c34140bf98de02fa6e8c0e9017d1a5617b869494e728dc536837114e5372e1a78dca800305640004dcf8606373a28bc0db0a2d37261ee8dc89a230384688438585420e1263fc1e118fd037606e8dd09a1f00746874e1988361122124c027049136b61a58dac864f0d24193410182023862108c291042137a600e8de89bbf0d546ef4e2380a201f26c6c3db1b1935c619b8d708b8f008c2e34c478982311a61dc46d187535062098d409c43115c18b4327814a0c9a1bac2a506e9387e2678c209c3b162c24641bb830206ea6b6c305057235b270dc3df081a35ca294c12b1ae616c42944e198346048270bc0f70241385621f81a10921384e0bd81d88dff1bfc0ee81e10e1536560ee81e10e1926de4db8d9515e538461a582da9c1f12141c683d09c1b03e40864e0b85720c9263fc33518fd38261cc801a84230844136825a9c0f076c1004e0580b20c840584e03882a0e6c13183fa9c030d3c6ffc4c31bc937f60ac8c418876310247cc2f505f20bec47c4dfb88160e926e4c475071637242464df9881630ca6fbc35105bd37d615782cc9be70cc415982cc8997132c2484d859b0a0dea6f8c31f015526de05d80b5136d15d62ba84289bdf118423481c09bdb05b40f1820a9bd70d1c1464de9817600d2019c0210065379e2ef8490994311dc63a415d82ba32826f2c41d097914260528508993f0cc46d2456f8ade15b462b84e5001201ca577c02b193d0f661c583a487ab0f6422f83d49387034c4bb49b393662bbc05c89c2936702ec05a89b29bc709941fd4de1863e0d926efc421051d3776109825a9bb70cdc1bb4dd988320eca6ebc40d0759303e689803497f710146da4bf985620b325c6c16f041513de08c84f700f117de1a385f697132fe45c58b89076e2e325fccc0f17f20ee45fd4c0f87760ef46074dd5869202940644dd3871a0f5a66ec5930b4d31e61fb83f907a107d606a81f48a6331e4103450983020762019c0dd01720c446678cdd006513761ca83d08267085c1344033808a02e404e400382060472000c1c9028a000c04d8001001e1372001c5090a0e14c426d8133000600ca6e8c311013d13760aa84dc888f08942354443888612dc22344258aaa10926e7c0eb1b9b32c42484dcb8196342402580b09b9317642d883a48b2f165c06042c788ae0b1c1d54dc7871a0eca6e2c42102a5370e119801a9b8310340f18169029d04a62dc852d025136fe211843d074e17262d985c89b7b2a8c5b281971725285602f8a149b770cfc567c05f1b45268656789a504da2682567c27104ea2b3a6dcc481093936de23481929b6b36141bb445d88ba36ce2c782cc9b63106425e4daf86aa0a326d6c30505b136ae25d8152853b0a746d4c4290b4613a268ccd190ba532b62368cad1b4f0fb42464da585660b3a50aca1512ee02dc50b4c7188fe31c26d1c2b105ea0b3a6cbc5ef0b6a0e92511cd971445067623c819c9b2f365c51780b91381288e5118aec833b067463a84d189a2178a6d0c4cf059d367e05d80b5136934ce69985d29b3b355c1664d9b88da122c2ec8d998b6216f422983a69447288c05d89b09b2f02d405b89849b2b02e44e44d9381fe047a600c26d04f627ca5a9cb5318020dc45a84b5386da0dcc5a94d9181f205026c7c0171afe30640354d8d880a35ca618c3e7075a30c42464d8b83c605b461f4d89887a068626685de8333066422881a09b0f09c401a4cbd8622096a26ec1450066137465e4d858b5a17c26c1cc5b082a0ff26c0c057016132560118c949aff0e5c6bec48508d535ee15083b7048905ce21b81729af301440414d7783a605026bac355019d1bfe37f81e5109935ce1c583a69ae30ac417882ce9adf0d2c25e4d6d86960b626b5c4bf093935a602580a89acf0b646b2c4650765151e15c85469ac70ae416c4d61897e357e20884bc9abb12fc25e4d5b883211226acc5ef099a10fa6abc58f0be1355626084bc9aa70cbc1bb4d51868a0ae416d4d4f8a9216c41d284570599353619e822b0505352e1148c609a930ae416f4d47847a0b826a2c4c3070d350e09e81da9a830e3c1fd4d3f83d2076269ec34704ca0c8a69bc3491a6d34ee28985f09a7316a41ba4d37814a0c9262fc23d18bd34d62c785e118e934ce2c682ce9a6303ac1bd4281854a101c140439387260e4400d4d1f8676347a697c2fd059a08a41474d2d85720c8a68bc3311a2d32c665882069a5705b40a54d29827a0ff2693ccad091534962be859c9a4704f4690c17b03ad155e18485569a3f00ac01481e51a3b03a40604d1b9982166c68cc58b18e9345e15983168a4b00942b8856d0a4a139400581149a2b0d1c1944d1389ae15aa688c02305d2092462c807889e700740118d0f0b8e13cc26a4d0f817600ca0fac159040607d2686c39507f5342e0ac820309d2154c0fa4d09869e033a5a0c9c504f62d02683c05101510c7618e8c1e870b10cc1db842487030e1425c83809a0b015c0bd80a89a07007c13d803699d3104c6744ce5873a33921e1c3c3079211aa680c30f06d133fe1a984bc8443088410f846a8a2f00b40af81c90a2d33f614a84e099f710542004cf998f2081267bc38f076533d619785d299e70d4425e4cf1885e0e542004cef86e60a9a676c20f048533ae19e84b499d30e3c2004cdb872a0f5a668c411080113b6024807c80c3) (ReplayFast.packedGroup 6 0x8f46e34f7b879a047a6e8c1e51ba138b61a68e2c82e7056c0b94073810a01ca7a9c3491ea53d762088f5c9df30d3477c4f0b86923c2a77ac3511de9386625f8e18911f0d244474d63868a358a6c7c0191b1d342e0c381d697f711bc5fd429d805e0a7229fc0230a7d15be06a8d0a8517008c2b74289851612ec144407381a601ca735c46f1cd536662378d989ef30ccc2e94f7781ca31ba7bac5b107593dce2aa842a9ee305bc61f4f6f82fe064a658ccb1091931be19a82b300be0b3c6378c7e9edb03a419d837690ff06ac235487188c2118c02d486d90da21c419e887e9cbf0cc472f4f6b879611aa168c2b305a13da624283d69e7b3cf44554f67803602847464f659e42033a6bfc1791afd3d8e0d8846a90db0cc4199886c9ec31294253885e9ebf0af461e4f5d885a0ff27adce2b11f60cf44664f5981423d5e03180cc9eab0cdc1bd4f5380c63d4605180cc911f028c4474f4f83222f327a6c169025d3d2e0ee87d29e93135c667c01f199d3d1e0bd81929e8b085c00d4073808601ca7a1c22304d13d0603e81be9e4f078c7934f3f83c63a6279ec86b03d6212271ac46d1c693cce1c78f329e7709841434f3996b62f941018bb49e6f0d5479ac263050d3cce0848f229e63077c0f188549e5b30f40be8f2c9e5f121478e846a9e5b018c0c94f2b881e053a794c7630ede07ac3c04f2388323c8a793c169028d3b7676d8edc9e4b06fc02a846a9e4705042004f2180c6006a0bec17d02fe006a78ec1831e393c7e402880106b21ffa78ec185003538ae19b8339116d1a260f581dd1c5519fe33f86889e370d4c60c801b00ca0b6a78ccbbf172e080c5994f178d5e3c561ac86ac9e270d3c6aa404d809a013c2354f1186aa3382787c34906453c3676c8d5d069209a2737c84703d621a228bc0f50a2d223e1608324911311dc23a89228fe3398c73746898d12222233fc67f05e619fc18086808d3b0bec34e467f90fa0bec33f46c792161b1c17a89248d13223c17a86888cd31fc417983010cd11fc63f882fb0ccd3ab615983311d593c2e05283289e1311841eb4f0780de2ae2782c48507a51df61f5877c9c6f11bc71b4f0389823212756cead0bd13c06261834f097900e626b80389dff24c477ec4811df71304185849a9df31304185838692271ac417d89129def0bdc18186a49c130e5c7044ef5883608e41434e819d02006a779c2fb0d713bc61f587aa9bcf0f9c6f3451d8b0e14726f3cde7074d3bbe0378a8a9ddb0fac3ba4d1b85ee346a775c5330ab13ba665982a69dcf38f46f94de78b6a379a772c30105e61a8a771c1c503253b862dc852d1821168601f85a106bd3b7e0e18c4c9dbb24ac19888fa9db70cdc19788f09db30d547684ed7897e32162418c849b0b0a946c24ed583c63a7a769c22907553b4620d8d5c9d9f14dc2dc4ebb9d7608122e4c5c9087d3b360b78b2c877f04441df4ecb83c630fa764c221049929ae5358add010a2d42763c05d05de0b3a762c2291bb131b604a8c6c9c9703ac7254ebb899a157268dc4771a3505260b484b5187e14dc0f48ebb02913b0e0b48c109d830fb40b78e149d7f015403f4ebd83d23aee0988d208b2b165460a4e5383c603ac72984b49d73070c2504eb782d610f275ac2a51d670fb40b58e149d63096468b4eaf838631f2756cc6b062936d60758db498cf0ad41ac8c669d5708a46f94ea99b860eca753c1ff03b13a960b7843c9d4705b421e4ea181ee0f5a74fc0eb04153a761c68d7c9a4f10246934e9b82d6052274cc169040931b61988c6c9d2f30145ae837118113a560c481d69a730cbc69c4e9388f211d44224d3999820d6469c4d1988da3462748c4b707653a3e2cc83169d1b06240ec4be19d1a2f841b98b3c9d1b0dbc1b68b389d172cec5ef837117c906260c3818900353a260eb83f508d538ee20f8e3a9d0f025418b4e858b7e14d42ae82049cbf129472f45958b2a166a6e8c33b1ba13a0e15a83129d0312141cc846a9cff39fc1978339118939fe466833312551b5619786d48e1f1c3c19787109a4f11b46934e7d88ce075a73dccab18e939e611482de9cef00c468e4e758832371a739c47511ad231e463833906761c72463c8c706821cfa738ce71119a0d043a34e7186720cec3924d3f812a34fa737c8f1066622da736c423088939ae20685bc9b6736cc2db4e69869e02ac0ed4e6786620cf44614e65881608ac6ce4e6386620cf44624e618b66156a72fc2b31b3939761158d4e9cb7043c1eb4e598f8e1ffc037867286ff0d341bf4e459c8a16da72bc33d0bdd14be1c584750a5d395624281be9ca7158465b4e51864211aa6cec4711b39393e2c88501012539360378e4b8b22140404644478446111a724c86d06821c2a723c0e9043539162c782d29aaf11dc4484a138582029c19249379aae0b4a48ec93705e224724f4ca0913d210ec5094e4381d203943584e259c4a1c4a69cc5991a7138de2028e369c83116c18b4cc3998631d2697c3550bb215246974e3f85a238f62c785b6986f30dc68b4225844a085c1d94e3b8476371a71cc3e7087938de1f38e358b7a2e662ec8490972b2e5458e8371173131b61598d1718da0b32719cd4f0bb1169e63585a6891f017c2474e3189860e0a2d5c5ab092138be2ac8c769c5b0c2c1bf4e2b99623072714c16f1ab1389e2ec848a9c4b))) (q (ReplayFast.packedGroup 6 0x3ffe7fa8015023a058c80089849fd73fd47ff8feb1fea005c0b18995079a0932800c5271fe93ffe7fa8ffd802a047206ec0dd131501e603c8c591f253fee08f8f6b878a3daa7fccd071fef0b041b44ff592fa055c4c04ccb81ae332a18dc573130e0c6c4c48f971f2a10dc4bb899507e601f404089831ec7061402a8f6286370dcc18d8991052a15c44c9431b843a0dcc4c9843b0ae20ab414b826b132a316c18d824d02fa0f0a7ebc98b1fae0a44153428b8516090a7f9c15b13013fc6044898e9fdf161c1534fed805a00bc4bf83f7131525160ee89449fd7149c4c24fbb89f615cc12344f785d2091a08cc1950239003e0da846b0432015460c82c28017084c122400981be008c0cb800909ca32a4290800f02310026004800b09ed35ee21b8c9899970a546654d45852e2632683c3f71f760da232dc9810cb6264c093897d192e260a32dc97b131a26041298993131e10ec04483730cba196c2eec4c3089212ec6a245c18776264a2d7c219003515d62c18d9b0876264a2b8c43b055514e60d689828a4f069c4c14013804a13ac2ee85790026097a0b9c173131910a606b8114884b0a4c4c643ef87de25fc212815c87df074c4bd80d312ee322c6838319019d045621a83b9024e055c1f7800b022a1096212852687df055c0128da8870b0e547974173932605c60ad8293004e14e40b88173024e260c4be8c9712f6261406a83ef1af60034275855507090fbe0ad85710b460e120b8c171024e260c4be8c9712f6080c4c24171876e056c21b829302e209142b885a3085105c621b815b076e0a4c0b885c1085105c6009843702b614e40b88143076e14842d7811507de25f41cf8cd48a730edc0ad8437052615d429c4f778866263242bc68d0e3a230c45888731eee215a7f4c66d1fcf103c3464fe5881a102c3f74fe388161992479c301060623ca7f0c8a510ce07ac4224fdf9082228c0f588649fbb1f843e381eb0fa5331e33d8cc70d153f6e549836d152d3f6660e884087830e2c1e046718cce19c27ebcfd714d209d44c64fd784f609b44c54fd5841e35ea03bc0d305ce01da7cbc29306e60aaa0afc02d02bd366e1368d9a992b10b47cb4011992a0a2c0088242999b1ddc6664fd388ce0fd470347778eee03ac07386ce8eef1ddc07286d6999b196c32a80e90c81146e418885b03d6222a26cc85d106a07ac44844d5881e053205ec0bd1b81026e02384d909aa136c27a85030a3615a4666809a9fa3313c6f583649f9f0cfc1a088b29b0b0ce46c24fcd854a0dea7e5c2b105e60b3a7e4c2b300be0b3a6b7c4c31add1ec64db87b09f8f0c146a24d65847a35946d64fc5860a38427e1c41b0881057e0af853e99e312dc6784fc1868612f27dfc42118713ef6231846707a1362e2048d8a93670a641098c9a8f5b26cc3d64fbb86ce3b4e1a1832899a702dc0774c9b804e326a124c24919a6037222bc2af08ae3b4c7ce441f883e0eca68ac41d1ab9220600b82bf01523452385c88106761c2a449c73d067624aa387c70f06760cd44494e8d8036029c7464fb9814e09a271cc4051c713b3e206814f1d9e0eaa7dbc04300e915962028c308a47148c2b24c0f9f2609c460748bb880a101c45d4cb188f232c27dac8f506061a6a7d9c2fd06021aca352c3010d490b2e01082ca9e2f3c5c35c4fb1882e0e541fe4e89827a04fc08643bf88fa0efa18ecb77157a065c5e141d583aa0c747444faf83d63eb625381dd187d3eae026801a9c4f35a468a4d4f9a9e389a7d4c1e3040917262e483ac864f09941934f8382223e0a7d3c75102de1fda7d2c2b91f353e8e1a98ec89ca339440ed4fa188f2369a7aec3951eb93e7e025804f06493e761a982de924310b4686490797760eec5b446c392421b0c17a890680e70b9c0394a2981aa13aa4a7c47d02223e024a2c1cb03d6134a3dbc35105c11ed6238833f0b791eb63d689888f63263c51480b7146d1eb651880b7144910fe3d689450f621eec1ed87b68343068421f47ad929e1ed43d783e10f591ed61ee83e70f69253e1f283eb07da250a4a2c94f12920f8c4a2494f87be0fa44a74a7f81aa29fa0e6c17703993a2e016802b135532260ad8c8902e5179e06985e700e11d0620b8f128c971d0432580eb0e292f865f08e8a81ff03fc08e470d843a0932292c525048a003400985dc8d031a0407580e90c8d1a0634080e70e191946328889d0d16039c38d46518ca21d1c07286b88ca303ac07486509f1f104c7c743c187ba0f027cdc2651a293e66180833f1a31354e1ac8d529c9f2fe4267c4cf1941366e14882a890070f9c20287f988de366c226844b18c91fce0348c7c8cd7393c16946678fe619ac17e86668ce31fe440182ff0ce11fce18183010fe53e5e1ca83d29d93306416c432384ce0c8a68ec1e10b7904860bb833b03c234740f5850d194e0732080c101049a3b2400c81af02413e5614982e719d9360e10e8d83072a09327c9c2990426090a64ec0e119390b2e10782cb04593e465958b2305d22a227c7c38f07f9382e1a28e0a9f1b2dcc0cb8bbe9f1707b41024d29872a34a27c4c3390b790ade02182b705d50dd619c83749f0f025c6604f85871637e27c1c177033539ee11e8dd898ab31546fd4da1866e0bf473d41a183421232245cda109153e060bb81eb03353dfe2ec854917f134a620b8d289efb) (q (ReplayFast.packedGroup 6 0x3b9434b42a385fa1a5214fc2390f6d0a2e2118f8e84bf104c09f8dc319ed087e1798170843b11840348f9d041b08a41d64171856208ac19e82cc82bb05c40ae891b1de6121441d847318ea17842f184ff0ac208340858805113a1eac0f18e9903d63754430420d80ba1ae4100c06f011d05ce1b38d3682bb246c77984851076307449c815d11f605c448d8ef308e617640b9893f080a08046184173923623ec158817312720806114822b18c223320b9c54911f60b347ad841b04ca24820aec91b00d205742ec85b102e6102c10088cc82e711840348f9d04523bc41d6417192363bcc0b885d90a9205cc2408463032612140e2420188c208e47ce41c983c639aa0b9c92b00ba01a476e8da511f505c648d815d98421ae209bc417027a100208cc26519f5045e25b8286822b12942388eac822710846d7410184aa3c6a079ca7d016e267204cc29504e20c4404e850b0a0e15e426d825b000a00d202bc4b9019d00f620a8d0c807703dc2d7401381320ed402b8989007626540098981131a0a4c01e897d0796260c64380f70346006c7b585af041a088c4c38245131615b42ba403d80ae26244c9898d0526260404c83b512f640240ab803c8133015c4c4899312f6172c4be83bb201226044c68157052600f601e89c30a49015e04c89931302263421d897b0b9625f409380f30b0a131c02b40f38132264c4c0898d0876093410a821d130e366c4c54099813225fc01d89950792004c4c180f90036062c1104099807626544c08993079a25f409383b5131a10ec4bd815d0a4214f402bc5cf00ae0c6c4c2403b932600ec1da83b90b9625f201dc98d0132264c009803b1302049c4be898301ee006c10f818b1fd6040201dc981007625f407b897b0786261406a8203131a0a5c4c984350846263422186070c0a322201dc03b13220a8c4c9897b0852260201dc9931fe625ec079803b01aa03444c289791eee0fba079c9931302351408a40dd852603cc28e857080af25ec00985cf130a32444c140118526034c04482e700ae003400840578112034c173828a80a30a4c649403d80fa004e0898989084a004c4bb8119007a065402b8136807b044c4c48051007a25f202bc1131312004c4bb805112fa065c01ec173132a3fb42e0803d00a225f4683811680a3263402880dd13290146028897900b2015c00a8ffa81bb044c04cc989132605c44c04051822626240098977004600f401580d901ba0ed40288991053e13dc27540518226262421281c9130a004c4bb80d90056008c01e804109c6141402881950402071c680809e80a300ac04c897d002625dc06c898101ba0ed401e8051022d07264c0809912fa004c4bb8197039103760098977013225f412f8197130a065404a80170a2e004c4bb809502e6265412f8195013225f40cb89850a4e264406c803d0056008c28f84e30a0a010410083f7038e0372293c017040206247fc81da8a3f004c4bb809912fa097c0cb8985032a05cc4ca80950226262400b829913160fdc28bc2010312381a12fc113131210940b98995002625dc06c802b0226262401e804119520ba41738991131e10bc208836706fa11220e4c173132a02644be801312ee036401581131312008c01e851709c617340e4857705d225fc4c883f704be262a28bc1131ffd05ce08981728133026480043c38a4e04720e4c01312ee00ac01181c90ade25ea04cc113131210940098113012a0f0c1e2897701b200ac4c48023007a010400b8015007e315c04c8c9d13220da41608f2f02390f0e4388fbd07a2119402d41b780ae01647f54113822606540098977002a0f0c0db89848787004c18dc65b12ed06de0cb811d12f904de0ff89848227044c27d858704a2094c4bd898d130e263c1b98fd706362602089c01312ee044c08cc0d312f5044e0098977008201c41298ff112f5026600a811880a3049c4c9401392f6004c4ca8d4500a225e406881130026265429c897d004a00ac01e80988227004c4ca8539200625f204cc4e90b4610aa009cffd0026261429c897d004a01444bc802b00aa014c01e80170a2e262c1e181b7200a11ac1fa8fd312fe065407a81130a3e1484651857709ca04dc04c9006836f004c4c281b703fd0f0e028805300aa004c4c2851713160ed41e1900b1311145e1f983f70a2e11aa805cffd0a7225f40288979007a0a6480580d112f5402e0158117032a0202803c395200d3ff629c897d1a0f40244c94517836e381a009cffd00a225e406d853912fa00ac02a8053007a145c1da83c31312264c804900b12fe341c1fb899113160a7c1888012a01700f407a81c902ba147c6518136a013049c4c045179ffa01444bc853912fa005c80290090a2e262a804c017201209344c4805112f200ac01e80db0a7225f4012900509d615e412fc2131a02097a804cffd00a225e4015803d01b614e44be8025002e40142758579132240244c58311200f097c1099006a01325e428bc02507ee145c4bf5007849a2622802c24d1fff10944c44ffd932a3ff47ff50038772264a7ffc017049a05ce4c4817313013ff67fe848501013ff602a80531feb0e5423545398a723ff27f5c3c7079e11aa01ec0151fea04747ff89951fd626247fa803d008206540c29003076a3dac02a82c112ee0da44c88c9d09f613de2b984f6a0073fd4800c015023d) (ReplayFast.packedGroup 6 0x57e0088251169901ce1198dc300b23cba008c00d04aa09440698011190e06540af8d93076a3f4c0dc85c709f613d42b9851900e62fdc4c480bb13fd01ce1da83f700e506e653a8a67052601dc0c2c2e71f75057e2e5825104aa00446438fd3090a0ed40ca800d01ee061466a823b02f216bc0208d1302be325c63e415f81a63bc404285c718b2057a0c2cc870b963f4c085804e82bf01cc5c78bdb17e20a440af4073852614fa027c5cb090a03dc0bc815304323dac2108c19047d004607b811d04a22fd412a8c0505ce0034537807309f615cc7c98bff032a281c2e584f3090a31e45c8400d84aa094457a81b9161600440068c0517ea0b9c0258b07140e02dc0318646802302247a7400d9616012c0208af50372034c643819504aa094403884f50a3200345fb8b0306e6334c4ff400d8082034c0ca807109f615cc027804b030a03dc149811f076a091c12282e7001a00447b58c0d02b62eda585cca9190d14fe123800b05ce300a008c0d30526004429f8047161532a607b8ca91fa906e66438fd7009206d40dc803a9faf064455e4ca9890a172a57ac251169a2d5c149825516ba03dc6438b2d032a272c2e58029090a3f5402081850092012c0278a9915ea3dac17380d916c2056c6544fd5831e16ba7e9c251090a13727e6c2e700f13bc652e8a7514de299c526815900213a5e0d68c86927b099c0c44925894e21aa47bc8f7127a2494178890a94ff105c1ce813b07f9036e06d80d901a6037c57640db94fe034406d8a8c94ff29fc53c4e61827a337a1c1ce6107051a76179869c995f11b46574d7b8036047c08e82c11d39344e08f813305823daa5d9c0ff1b26121463c48338582016a417cced105b344c68145ed805617b233ccef10e0d19de13d8bb286db0db474b46758cea20b433c82f30ced20b617a8301106519d633a882d05f620ba5d9c2971af52e465c88a07028a2eca603cc07086a2ec243fcf1d10fd15a602280b909e1018602180610ad1397e7a38c7d03f537461178e5e93b300b401489d89a77374419d8d3a9c8b0cf41158e450ae93f2e17182e5157d1fb63f688d1081e20223f6c40d08161fb2699c265007931be07382ff18dd2466237840512f90dbe0f58cf9129d04561598097094e0454699836f123132f62028cbc9f9308ec67b4fb588ea0f942464fb3880e10144694f7782623d727b8c8a910463e843c045a18d9e0fb438b429b80560c4414d85a09de33bc438d4f5f84e20a442f24e478676391a79dc1eb04353c9602d8e089e1b25543df816f115507360f581cc9e0f1cbc19d88fa9de307ac37c4b2f965e2c9c21a8b58965f10ec2198b2e8e171c2c19f83370e213aa623381851d513b963c484050f193b1610189f509e62b0a75dca4f1662021455a4a0187f211aa35ac6b50d0e03a4326427f84e609e413f8a009d6b02a41944eb388f220d2669c0d119a53a8e2048ea29a8b102c6a2488186623f22151c303054501de044807684c3098444043c188ea0f02000c0db0001377614c8ddc99db0a4c6764c73884231ca716c4c11c5934b61a28d2c99ef104c67b492188222482745c0291d151176238845c9d5b06147924e9b88223c3274cc40f1d6939de0f18e769d0312041e94e6988123aca730c3431cd1397e1a38f3a85030ce41404117869a045c1c34e5d83a602c402580ce9b53038c6d4437f89860dfa6a7c33904560bf46a745eb860616ac640459f8be2397c2cf85eb062538ce15784651d8a0b32713ce330921387e19c8fcc99ff107467f4e0783d6369223ec47d1f0532ae6558ca09bc712046d0cc871ba50ade158847705fa0cdc63a8da10bb2175c2a485931f962fe417582b70042034c04284ee9bb7386c7308cb69b5f03ac17f8dda9b4b05dc6384d9b88e234ca6c4cd890919351619e8e5c89ef11c427b43bf87160efa68ec1e70812174a683c2fb1e0d33160f28f70997b07942e94ca3867e017c70f8fca993b0ae407e4c9388123a6a648c933012e1d32615c1e700620d04615814e99130e3c63fc23b1bb1315e47583010d5930c621783fa833f01bc0cf4c2780de2b12577c0ff159b07fc6904a7d83c234ca4e1c2bb1ebd265604b81cc9327105461c45d1894e05dc2e842a985260aa24c8c11908ca3e6a4c7c0230121263617b8ca0931733946684989811633124c3c467030a060c4c2cdc31bb11bee15c82651c4e0b7a36dc6fb0dba077436d46fb83c6077c37d493788e224da4c1c9a11599260600a806a92ff0a4c577497d894e34722f5c26d04e617aa4bdc29b197925e62e98453074925de0bc8d7f1d0124660f08d3b18fd23e602580aa84eb2d3c13a89c691c305fc03f47b78216200235bc16d02d21ef2355c2c1057e30f234fc4c31abd1a5e3288b328d2b05f4235465b882a378a303c019028118161ce811889933f5415084c88b9f129c0f08d188b9b106c2618c268b8310444908f5d18b631e22d1c3ed1b4e05bc65d4579885a34a2290c3ed0a42369a2bac22b1bf514f62298c328a7310542168fc30a4f12e4147452587d610340b483a70b7214b409745218bbe14ac095451f88ee244228ecebb087913de19f84f68a2f05b47d444f780be34ca263c8f9098e0c0418188e089b73ecc7da44c791f22464214c8f905fe23a2212c359124d0fbe49c8405127d0f0e18d86b70d3e0bc4355431b8546)))) (q (q (ReplayFast.packedGroup 6 0x37612b80dd061903b667184bb1c61037667b8cd5001a337c5d9803911b9026643784770a4101de06386d1142a1e0a039c16f07da2ac202dc5cb190e003c0d1819100e2031c242800b01ee335c02d407188ca3c9202dc44304ae0f1c125801b0d2a20cc60c805b06d20e0202dc36100b619fc47b84c706363c5c32f816f155d016e3288a94809f005c02c8694807326844c180391345003e007803b990e05e464385cb090a06f401d8e090096064a01dcc870b96121400580f708d6064c02c8c191f5601ac12582bf0446031412b83d11cba02c41b4830d070638c4678400f990e172c242800b01ee003c1e683c504ae05e47b58c19032601340358c69061900e613d8ada801f321c2e5848509ba321c2e5848501ee0f1c1258f1d1f56064a006c4211891002e12a800b190e172c24281790076013c0068049009a012c1c683c519aa0644221814300ce313466c826b156e003c1b58a8b154610ec156899d01e600e42c0400f801e2acc556843311ed00366438179001a064a007c43b11ee2ae2006c00b0b96003c006804f190e12140bc82510076095464b805b00e601c403b8ff71ed501de707818519aa33640a88fd080e7172c0078c87090a094412a81b918f20612038cc9700e22b1c50d8a8d157e2b14560899f1f96007405d8c0e80e3325c020819500e23dac02c80db00ee03b403980dd0f622a0c4d38add01322b9a039c99b155e2aa453d8073143103761b9820301de287c56b808b01b903be10181590baa16142a981f681db2a245478a9515222a5c53c8159004e3f6c171829a80e30e04707844319aa33640e181130ca22cbc47b8a9480b7094412a800b0b96321c0078c97001a013c24280f702f208641da829f183204046a88e111ed604cc1b0805b00e21944597899715122a3c54d8a97005205640138da880e3016c5638acb151a2a9455f8ac117c2035c0ad80ee809f172c1ca85cb190e05e4242807100da013c72f81bc809f09540058c8702f2172c24282510076013c03883d1037211ac02c82c1018e00340368041076a065464b80db144606cc0fa843b01da3bf4673836117c21d0a076c5cb192e288c06380ec83eb2e8c5cf82a3148503b6216836907022f843a286d707da1d0a038cc870b96121401d83950099013e0368c8702f2172c24281e9037a0644128800b0b96321c24281790432013c63c803b0082095406f83b5032a0034123838508ca016416083d1018e10b41b4838100e21eb407681f50c9a3c5c21d8bac83eb02140438b4a81db004c5128a6101322992038c0df01da071c61a814303ea004c014807083eb0a8c4db81f51406344450541f589e62bcc5a8809916b503b606380df00da008c0fa802900e20a8c4db80ed087615bc39a82e916b501c606f802300e229cc6fe8a4a80e301c4173808900f228ca0fac0df002607d44e482a3810e01c20fac0df010a171c03884f913ca154c0fa4249803a3d7a123c5cb001a013c64380df032a09541288bb303670a441498a6113f62fbc5a380bb131232d42e3404f990e07a42e5825104aa01b40c2804f037233a20c2c4851f7a383c1e881bd0076335423281911b560b6c0a9842119b103be013802f1882084c0178ab3076e326a076caad15fa2eac5d78249176901c60c2807081b30bcc17e879c80ef10ec53d843b155e2864544899b155201ce05a809880b70a4c14b829117e50036039825504a2321c0ca8485018e01dc007800d00b6036c06c85c7010a367c27a851901da191c0778bdf04062ec2077c2ab05ce080c5d440d981b6010c5788b5516922c9c4e38b3901720b9c0008079163231e45a7405b84a209540398077001e003402180c7190e12140ca8c970366313401d805b08ca0af41e881b901de2bc45aa8b49169e03647e640ef81a6171c04284f50a32367c5e4864f054603ba006ca8115c22aac4d28a9301a2022c00682031586325c55b4077818e289c51a8013016e01dc50e8e9714a101de5318a6d05ce0224323407384aa09440078073143a29b453182e70b960ed46438a35032a01dc27d85731f26091c53482a1037229c2155cac305ce2f52039c073001e09541288c8715262d545a489c7164e06540bc8c7d0046021c1738029192e06bc2e58fb7167200ec27a80df02b201642728f6b05422d620afc7bb0eae05b43bf407380e6335407b8dc300b208cc1d78c871e5e172a039c00f001609440a18c870556172c2428073078a05e40af4073832a050c2218e0f00e610d44f484f315c90aae0ca8aab09e6278a0afc46b00b200ea039c195028631f47578c971d8a0046450877d114d003e07b8e9700e5002e008800b001e2b8a039cc7d0239003e74b8bca801b02d4022801d09dd002e008800d04aa03dc155811f0796321c0058cd5028605e463e85af1ed63a5c02c8a2115d22a144d48a99003a022c2b4400b8556321c07b811f078a0ed41e5853f04a20034008815f052608cc1d88ea91af601cc0078a2115be2a14005856b09ae26a400e80b91b0d14fe0dc82ab855603fc70b8f8f1f623352155c0f71fa6047a0dcc21701ee3d14128811f0796321c78e8d13047631e4027c04f19a9057e56c8e97178d01d614b843705550046643801116ae03dc08f801104aa0ed40af829300ea13ec2b9824705ce2d7203ac1950022003412a8a3916ba010c04382e700e9) (q (ReplayFast.packedGroup 6 0x3f1a058c0a50136350c49e8f0a813711a462e807280f3119c231846900060f5a03bc23b083d01c611e8309093612dc25c8d6680db0f7c608403b86a60b8201cc45f08c20c2462f403783d63e0c2688fb480430d34670400f905a0142005c81102d222a2000c00b0002321c2e5818f03221214007806d037a008466a803702a63a240fe40378016000464385cb031e0644242800f00da06f40108cd5096e054424e803b03b607f2010c4131b8d000607b8001023d00461748078800303b407b800b0316325c0008d2103b203fc03b81c304ae00447078e88802312141e28f6b0132306460f8d0906190006643848501da03dc00580370072095c0e181950022062c1868395016202642358cf719aa0004455401382d205bc407400181da325c007806d01b60dac0058001076a050c010812b1e86004a030c46f08e2240201cc0ed01ee062c01c403781da03dc0e1801104a60f1c1258077022a006c79780c7057a03cc3d8874e802300440d78cd50042094c08a800b1bbe050c24480370511016e23b8eb2806f03dc7bd80010886094c14f80ed192e01dc1e383cf0316003c04c8d8301fe065407987b103460d8c080874d086e0612010c4210016321c0a9848518f20a22008c1af19aa050c0088489000203b407b800b0316325c1da800f00da026c1298c87032a12140da807101b602642358f4318320c341b5812b00270084009805b00c22914523801f006d0186014820302b228c44d98a3280b7031c5118a5d00b6290c21d87208043031c03680db036e008451189f913ba27c421d8c010e41008601181b9005e0a4401089bf1bfa272a010c203010a277c4d68021016a01820dcc9c5040627820dbc023003a13cc01b81b7166d00de1488271054e32cc01b41b7964a2d1c5a081590be906d607b80ed0316321c242839501630264058409b836a06bc66a800b0002095c07b80ed0316325c7f5807318b601dc7bd8143076a003c03680db004606dc04d8aff13ee2cec52c801d010a15a204dc7b103aa06e40c28b5f14ee283c586809b1a1d06e621981b883ab1ec40368a6b160a2fac5a88a030136340a0dcc16300460a720dbca0d181a2f9c53a8c0302c609220dac0ed01ee002c0c582ef04ae3fac60c82ef022a06ce24480f2835f002c67b40d382de05b436640118016004467b8cd48023034c08a8c87090a03b407b800b1a12037c000818b001e01b4087810b001a04ac008839501310046056807108d60abc008412b883a338a008c86d05de12247b0812b002216840d98439035d04ae24885d90bbe1524295812b0caa1dd43b98acf0d9d06ce24483e7002106be23686831106214402f8a7c822b03b407b800b0316095c7bd83cf078e092c0d784bb022906be005825704960f1c1e780f71ef603b40c58387096e0456624809904d2343206fc30506960b82069c0ed01ee062c1ca80d3183211ac0d78c8681a7002c67b8cd501a603fc66f40d380160e54244800101da03dc0c58c97001e01b4011848501320c3433f825706c202c47bd80db018e1ec422181150e2216841b640b998320b7a000c0ed01ee002c0c58c870386000473a844319aa0f347b5841d04ae3064671830c800303b407b800b190e070c242818b192e003c0d982ef04a6000401c830c800312140ca806d004603dc1b58d0901a60f147b58099183e384c06d80df168628d44e38b3916922c9c5788021017200040ac8b1907ee30d413a8b4f02860a642f240df81be010c0da8d9f010a1934320864f0c86102476040df949229bc52b8a270026080c05b85a10e31034e242819500460f447078e0919aa01040a180df01a606d45248a6f14be295c5318a710026056401484c881bf008c5ab8b43138e2d6459c8b49164e00a40ad80df099106d604284f30bce27d410189e28367095c7bd83c7049601dc04c8695018e0da460c838101e630145368b55180e021435a41a393ca2ca42798a4a830b2d7c0428a76822b2f945848c0b176a2fb4505802b02c619da080cf171e72190a079c4c7078503be17382e5175902c602780b081db064c0bc8c8681bb037417482e517ad03765ec82e717c902a60f08114813311ac039c2c1057e006a02dc01314ae09ec52a400f801e321c0da8e97006713b40c9400f990e172c242800b001e05e40e181bd093a07f425b8dc71cc23352007cc87001e068c2e5848501ee00cc01ccc191fe900ce0058c870b96003c0d1803301ee01dc03980390512095c177819100b61e3c04c805900360afc1868d0901550266242846b1ed63a741c484430f123b946f3878c80e703dc2428073044635fa039c01b00b23fd202dc033190e003c0c881a3192e172c00580f700ee095c01c8289090a043c1868d0900b63484054809900e621e4348872302de039454440a98886075407640998d1e22d443b872100be039450b405b890a016c26e407380e6026203bc24b036e006a02dc3cd1ed6095c02c830d1a1202a2019cc87001e06440d18c970b96002c07b8e13018e016c1e68f6b04ae306417780dd00360afc111830d06d20a2401c80ed00ee33dc42b803307d20fac46c40dd8016172c02d83cd04ae0bbc07b8c87001e068c7b58c190322031c64b8e1310660c341b48cf719aa003466f80dd176600e442b807707d600ce5698ae313522a145108aeb00662b7a03bc0770cad) (ReplayFast.packedGroup 6 0x215e03489c31f3911a618284688fb7236c19e890c8e5701fc03d82bd1c211b9603c824b02f91ac637283410d611aa646d83410e991a7634e88e706021aa208ac2290229138e3958fcf09c51a0e34188b506821cb23e4c489038908de73388b1066623b2061c23701851dee42b89890e511cae7e7872a8da3004442083dd1089173e2e786d10e251c563e483dd07d61dea373c7db0dce078c38a47db83ca079c3ed469991e61a624c3cd690325245e03481a3032608c40be48f590560cf441848e590f607ac42c48c991a60cf448148c390760bf441848b99e4222ce0be819290ff3cc47a587e08f8321fc0f181dd0f8121fe40a81df0f8521ce439872f067a1c92439c33f068222da438ce49067e0cf43844857867e0cf438e47cf83ca078c37647b18326323403547959d42245a0d8c22b10f505160d8833f02891e1e43983410e251ce60748cb68e430d4c0348d468e3f10846794711992221a2372c73906661c72368c1e70fb11ac619a88c28d2f07147964683867e0cf4390465988aa0b3220fc33f066e1d1a124c3431d6908de0ee81e30f9d070611b841e83631e0c1a086d2828b0cf43684011828a00440d883ed07ca25420d8c7b907c21ef20a2c48510ae1a9c67b88568023215c20c80111e02215c20c86b1002222246b28249068605140d883e51262242424786c483631e6c330848f0f49051636c83e50e9503662618882813f0bf417988b88023215c0088055847a33da008c857083233dc084823300223c8434140118912215c358838f061a042467b8dc301b2261c00880550cb211ac0d88b33199a0f94325401190ae12247e486b1071e0c34444810919ee370c11980d9013e1a5c00881fd1e8e21fc63a80590bb21ec42a48e330e5d004634b8857021612243588109023e0c3467b8dc301b2261c0ca81c110e205140538d2106c6094422183f70ca22a5451b8b5116b600445a541459b22194458a8b29024e33343ac8b1b13920514594469789121ac418680d903221a5a341c05708911966711868289b71b640f28780813f136c04f833706720f943c144db8dca1e1c19e83e51191036626d83e501b21b9418186588dcb23d41f287948d67129c42d46b190ae3f244c38485071a042404c85c08d4f09440008dd28d4b192c07280e90d651a6e38886a511c5173e0f181e50dc9141628288e505f61a6a282c30105e61a9a271c33d0e3d030e3ec81df10a1027e19b8339116501161818c750bc615842f085ad0bb2143c2c580eb08da0cec0f28c8106f6330c103829501c605646528c9909c6103c0188e770a0a173c0fa80c3008a027a34cc6b105fa1a6244fc2311e3520b62058f88865701cc19547c9913e0f943bc46db8db620b40f081e70f91266e00c810c93130d04458485790ae260e4be87b307ca251a4bec3dd12ef0fac3dc493d8e92202c01888d28f0f0cdc19e8786910710442168440851f0d4411c828e8e030794380486d857211aa42bc0010cee121464a4833991a0b0a0d4ce231c2500ce0bc81a9006520be23283970e460b6a279c18109e60762416c1e50db51eb62618fc2817f079407280be84eb12ec13a478998ae1df617982fb0d411dce3b9891b06061ab23b9c2f71de502be02580ae89cb0cbc27246778cee1d5e1f383eb0f7917d625385f48e8b08bc1434735881e30aa391c067003513de15884f68e230bec17986988d9f0cfc19887388237046c7b4406580ca006a34ac4071b091a4603989768d0701243d8467f809206fa33bc94b07da1eca32fc1e50f69195e13381368c9f07a4691464d84560eb2321c0a50ba305ec75343a187421742320c4c3069a0e1a2fac1df1cd511a603484691c21179e1aa80ca8bcb11a416d45d5898a30e2267c355099d171e2068e528b433b8470d44e585ee13922cbc597062d16160f48dce8ae733e4703456f98320b6a16fc2df0ad30af415d853f820a006a1d7cbc713de2f3c5e58abd075e2f12298c1eb01d614c46d2452d9c460322234c06908d100460708043002111a62348ee28a433234055406d9c3605a42dc852d00d914760748d528a3305c471e82a289f70d3c34f44f981d22e3227ac1e501ca082a279ce23037913be0e28f4689cb0d64655429f8b6e163c14f44dd9b3a113c68c41cd867a08ac0e6844d089e36cc6fd44d18452377a263c301098d133e78880cd04b23a1a264c49f1d8e3aba263cd45173112767cd80a704ca074c4c5448b827a39f409b4463830e10e609f81d6886b0f3c0e98f9a87a308a467b43cf882a099408c83ff072a10ba1e5c0691ba9026e052809b1a6d0f1e1f28ec2864701cc191801a878b339423543c382de14721d8c5751c7a05c2145c131051502b60e980ac875f0ba4417438382363c12116c20f04590db6225845509150d861588d9a8637102c0fa43079eea1762155c41707f90a8e1ef83d8853f0bd45fc429d82de38e214dc3430d3d0a661a28d4884eb12e42224249898636c2123cc63060e1184708423b861e09a210cc3b90431088e5f48b8704330eec5ee403b80d200ea0fbc417097907d62528f7881bb037456341d585d22ab20e6c40b1a9d045617984cf067e04520dcc40b071631520dbc1dd039906d61868b32835f3e3455c41a380d236dc7ce418f898611120c2c33512f904561798bf88203037456240ed87160f6c1d240db8696))) (q (ReplayFast.packedGroup 6 0x1e043b184790db21ef44c186090c161eac0228660930703644c146c388da1b0c226844b1b2d1e8e3d1833d067e1b7a1dfc3df077d01c615c8a0e807300e40384a9b83ca34ea417c34f019113de17a84f68b2f0cd42cb40338066020224ec399105d10d624e84348307060c7544a978816101446d4a9584d204da549c479106123be21488ee952304fc2904a1d9fd228747f14a8f85723cba541ca830fdd2a2e1c784130266100232cc5490cb12a1618283869507103c203881095030ce46ac4a7d84663d9a53dc9331be6243253cc111121129de253876e94e709946184a7188963872537c42f0cb5196632c85bc816b20d44488737016a2172536c85b111624243cd8037106129ae2618fc091df23bc657415f9212240c0af879a94d310b47ae892101fe299e62d83d492871b6419a87a4923b129c42c415f9c361fea009c01302bd229e20c8ce28fbf079472340138026229c00987de8e0b1024382452182f614840ed45e580d20b7c118853e8a8716f42a1894e834707140d185e491ab235420589428fbf05ac3ef46c79ac61b1c6a84901923a2402532c40b116906e611581b8939f04144e349858212214e1c989848e3300c44e745f3991a17ca382c16b1b110786382871903c2214a44bc13d112d298e0428b5c8e0b07940ee870494c3103c20488d8934b0c344d24a499fca2922303cce50c0e006a52fc01b04ce262a4ffc40d0dbd23be2268a1491db107c78348bf91da0cfc45f473b91de0cfc198873a91c70c4c74182b311c526460db8991039506760bb81eb033919b633689fe8fbb1f74204840d11411f763ee84050fb1295642a81e10e352946205840d0fcd2646098809513212926469840f1015291e2528934942f017c38e47d5881610343ea46eb942e1f7c50b86ea948b21540bb8822946b08ac71f857493df12342ec89ef195d27de6bc8ea693df39ac202881091d30cf4732422f845e003245fc3310e79224e45f833d11d11b1e11887228d3b1a74363480f94ba2b240428b3e901319e419a8895112607ac41b43b993ee203c202880883bf077c1dc473186620cfc398466d93de10143364a33872a364420046e9880a10343744a31979a2cd40448abc944308bc20a8f36929324d4198890e83bf077c0f188528fa302941a482bf04ce0ca21dcc7d103ba1f7a1dbc3b9076e2df2468c8d11442252249bc9f917c609ec5e942c78bde24dc6ce85b5058d24b61cd86078c0e24b238bc861113a07ac41d4227872e089a377c7170ddd281e503893a944f0e2c1d44a25921a10243fd46eb83ca1baa511c4a5106d1fd63fa840b081a1f8a510c405081623623fac7f5081e22c2124c0170491287e20a8c48943b10347f34a1783ce078c38c48d1880e1014468499d98322672233c17b02fa181c2334a1588de3192507c017068a099c75a46858d4a1a12233c467125a05f2130c2610035283665f892e94170a9469c43fd82820ff2124c267049124b61318cfa864b0d9c19248ff849600041eb48cf91fe327c4964807894e21923f4c8070812101c20287e8900f282c403840f119d282e205840d0fd5281e4988359124527fe4f7866e93ef1024206894893eb3a4c63a49f1928224d41ac892893df102420686bc93d30d6446048b9820a22e24f2c1e700623caa4f0c41519e50b5e33d81110d89068e16b81a293bf01bc3d049cb9c1a3d724e3c17d138d17ce70689ca87fb10bc1fe41a98be606a24e5cce507f927265e08abb032e2dd2459c17b013102a623880a88f2b1194230879485af0b5c11a88b2884b109449f49c78e46064a212c4251265271666e8c6693870f6c1c58e4491df23bc19a872c91db1cbc19a88f08f471b841a087e28e531c6c19f888a8d9f1b3c47683350e511b5e36b83350f4526de418833f0df11bc60f286f88d131a2437846c3891a17642c585b10d85261e05381da8df70ac437d44cf993e37cc02e84ce92f334144c348af83d6176a456c8af05ee22b20c3c1870272225e47c81da909f070461e40df81be191e08288508c8b191417986468bcb0d4c03485e4909b0d0c6ff484b9bda1d623e5c0e50c911d0e1aa8f591bbe044c0828f448e7f377c7a28112816b02d40db436d80be0cfc1b687b48e2f07740f187ca8ddf1f540ef884a8d1307940ee86ee816b02d434446498e2e03ac3a1453d8c92390c71288968a63077429841cd85fa073201bc475006d10a6225853c87230c0c214438387320e0a076c40501d907061c881c080c311b403046fb866e34ba361c46f12f114f6254853c88530dac2144161868e1bea06bc0d719f900260b080088a0b14143614713852633ba324c7130c9203ac39f481580f63dbc03f47019b2a1c0442747cd8f9a1f5c0ef884c8f9b078c0ee87cc8de320540f086f0909f36544274709936e1c240f387d4936f078c0f286de93671f3c38d81e70fc11bf637e884b03c21c224d6c1dd10b51bf60f281dd0df926a620e8d6e934f1d240f288a2844f3c2411349a581e62f324cfcfdf081a3f724cec8511b59262641583410df1244e38d834110f502e60c880b891e7240c19f874891bf064473c83ac91271c1c19a885e90c7224c19783350e8d1c9e393833511bd2146118872318323f123b6c76d07d6218a267c229099d1c0e479870303ca2142120c3890482396a479c1dd03c21c4a473cef71225) (q (ReplayFast.packedGroup 6 0x1bc3ba465d8cba05a463d465d8eaa05b43d74655965e2d5c5b084371659194e32e865302da195232bcccd0f7e00445ae44278212109a2fbc0e91ea9119e2418466820f041c00d45bb86962a122d3c38f14dd0fd61fa83f71e45151e7558cf68a5b1294497452381ca1cca1cdc39b0cae225a193c485064d148612c898a895311bc41644879982169c6a9447d890a3d7461a8c9488f7129c3e9446782f2119c63e8105084d0b1e23782c688cf05e464685cb1e811176328837a884f047c33f8f40883f13b429643ff84ca313a1ecc2b311d10f3e237833d03710eae158847b08b90b1e163845308aa36cc1d543c991ba08ac48743c586ce34f204fc09f11590df640283370ff50c9e72a80491e8108d6291822c82c304140b089c6835f04e4685416186a208d479a40f5913e3e8a041c40511a9002602280090912020a004c00901ea002420a80451e020e7c0b081a39d122b320b0c489001205842ec85b1073e07ec0e28e0d1eba2f0c7f0899f1ae5002600480450912068a004c7890011020e0e28a21117100260228063008a12240d18009073e12240e28c8d010633540ff81af1e32208a004c3270912071420a8045073e288461c837d191a17cc40a8ce508ce383466a811905860f1424383c9076a2b340fd867717962af45e78b77178e2f0c14a82e900110efe20a8c4e864f105402284890ba90c8e1a4888f0645018e6ba8063032222e400c873e83e730641e241618922123423c816083370d9c193418593de3d9a069c0d311ad0586354883a816b103450a4045873e02d433b8045073e05840c28873083e0e547448118830b06143c680b508de3d840cd81f308f212342ec85e30a9615841e78405077e16f21e7c8690e2206da0f9c78d016a211c37c8837080a0cd4477419b816a208c23c819a830b05841ca80b5008a196c08c84230262016c24685d90bbe152c26681f3079e26443b7818510d10f3e2a5878d11521c6c42a8a451232074439480951f4907ce42388230ec606162028ea482c3122405a8e93008a05840bd8185084e011405a8e9302c206141cf841e830b12342ec85b1079e29bc4d984a90712352c1d24161808a02d4749848d0bc615842eb85410bb216c43c68161030a3d840cd81f3080a32bc1dfc9431012176a0f9c7bd12a2253c434419b91521e0438d8895080a0cd46564185882a244c53941618b6211bc42388450df2206420283d91232061411489b702c220da05ac0b501eb0f044be40b587823a4c24685d90b6202d42588d730f1502d62448e93091a175c2a085df0b76176402281f30b9a050c05a843103360efc29085e30ac2175c2a08e9307fe03d47f08c770e9503d62f185610bae15042ec854b01ea17642a5867903d603a442f84e513290ffe23e893a877f20ec41b86f901d2139441a419b90c616647498045082a22943c088230e36225444e8111077e108c2a3817b1a4604f46a181e907fe02540cd82591c81151e2cc88551f0e224207ac205040e03a407a870688fb1c5c3d5847d10c114860bd8427912e3b8a0f9c1f3078310b422141f3816a0e7c0f982a1883e1b6a0f9c5f71d2612342ef85bb0bb216c405a843110c614843738547100a20343ac86ed0c36187408883bf01d20f0465882a103e6058c21346e7914a1e0470d87e081eb072c7c0847d01e917de2e680448a8f10346cc4521944639ac3e3441f9d1214820afcbdb077a2e1205ac04504ca2484749848d0bb2152c2a485f70a8e3184114815f086a29b40d9841f17f202d4169415f808a10546e88c610452151c749848d0bb2152c2d8839f03fe1bdc37389911366057c20f86c3081a1f4c2318e8c8dcf01142a3870b0f86372437386c28f8710343f046f79d2612342ec85b10f861f1c749848d0bc615842ec85b10ec6386c65b86f701d220e23e1c81d0f86386c3ad45478a8e0c144c1499589b221744ca87368bef130c2fb49ef827e3a52146c415068e099414649cb80be1aba254c4a9095e27ba4c4c40d11dd122e2b18c12886b099409b848b08ca10d24c1c26506ce34b21e7c13d079d244e1c48c610daf08a41d446d58dae0cec36a40ab8452289a022c39f008a02aa439c13d15991e364c18a54815712240558651038a2cd23c5c8a503ca1d2a354c3030cf5034e49d81cd121102ae05580d307ce0f741f5878d01b21e2a069c6a901a602ac082842910f620ac392879111b62a5c23c81e5195a267443940d38d5202ac20b84c3105611e424685df0b76220c73680d28d5310a4055870912261fa4477882b0e4a1e4446d86a908f20cd46d388c50bb216c41d682291ad9244e0558fe50a5e272c46b46f1865a1a7a354c82b0e4a1e4446d88730fde11e40f38cac81a720ac46b83bf0f2102ae055804587ce0fac02240ab81a602ac082899d081621cc477868904560eb42da85df091a3dc423c86f08d131cbc0f2888a81a702ac20589b311de0d043548989122611e40698aaa8157130c20880ab1bca21346b7832d081623bc3448df9152a1232344c4791d2615e43444a958bb20e242d88017075a08ac37f40ab882235bc43989b31551005e0bd8d43152a005c055413584563dd207ac0f502691dae1f6876a94e311b42ac855b14e216f2559c0311b812aae20581a104ee1592554c40b11dd2a8e1a088ee941f102c11586c2930707940ee8706808b) (ReplayFast.packedGroup 6 0x12bc180804700fa17642a482cf089e01d203ec6770921011e202804680eb0c0463a85d90a9210142578c6104520b4c023c05f0e9101061a68d54807f385c00240359efe2632001cf2f0005009e3cd8a791061008e3eb8b3e803f33b400f827b0469001e13d8ee9199d001606b8b73000e2dc44e88b1106e600145b5827b004602cc05d80b7147a2bdc3bb88f916de0c3c148848b0421008e4e88b71000a2dac13d80d716e62c441b98b65199e137c2c3807505590016002825116d900164e8802916222d9406b8b73000e2dc401a8b6b000a09ac1388b6f042e04cc18f830f15ee02dc0688023013a0104023807d1539008e149802706e6142c28385030b0e00fc28a8f9702ce03c2002cb7105262c444e880d716e6001c38985830b0215b42bb84d71bd228f4011800504860b9c35a402393a2008c5884035962227445b8827b003e1c4c2c185810ada159c26b8f95045a0b2c01a8a9d058a28f40598c4a81af001c5b8825316da27445b28b1104aa2dac13d801f16ee10ec15485810aee135c011cd011bd200d46ee87a8800f2dc45ba800706e22c42003cb75000e2db44e88b110052009c5b8802319962d9403ac43b16ed008e03a8b71052a2d940ac815516d22d8c01185830b0215b42bb83f716de084c1388f9312f6096c1748af7061e2a740e98c8a80eb2de403a8b64815b0c3c09940758052009c5b8829502b601d42bf84e10bda03843bc400796ea001c0568b6f16ca056c0aa870516f102b65b8829501ae16042bb84d716ca2dc40ac815516d22d8c4e887bb0422333c1878311016602b457b40d796e20a9c13889d0800f001c4e8402381ae2dc2003cb7116ea0a540148007153a008c07084e109d615fc2d282a704d609ec1388b6b16de316c187835f05ca093c5b94007800e2c4206bc57116ed001e0148b7116ea0a543e5856301ae001c3188b6f04e20972318c70d04a60e040408b77189a004431847cb96e215fc153827b0f7709445b547a9947a1ddc5b7477995ee388c54e4777816602dc57b804b1be11c161fb8b628d6b13b454e437d9eb623b41be819b1db90df67ad837d028623b476e86858cde1a12269c16d03d6134c4c846a5897e36e22d0c16b0b4104a60948e1a8d0b181c07c860486fb3d6c76e88ed06fa3d4c08288ed0e7e0df2337c0a305823e6a32bc26502250e9626883a48c9701cc79746498c921ad22eec64b0d0915ae2048d8b1d7a30b216fc35300d20b7a293cc89151633da24fc96b1f59121e0538a5e88cb029c427444987ea3d72221c2f9090d110679e80091fbd0406240849a81bb037408043f38d261b2415286b8863f0c7c1344365861e0d8a192ccf71c190c6618c8362848b102475b422587da1c12107c65d11421de40b587d882af10641128269088610b42e5820f1ab612e40ab86ab0649083e22183f31ab612fc0ab820f043339ec079420f88860fcc6ec820f02ae378411e8d5b097e0424191830d0cae19445948b5d024e2c52107c443083208946ad84bf02ae37841fb8e95187a223c0e28978835b331c5e141578832130c22083f31bb229ac099405181de2eaa007c20f032209140078bd313f2007c0288219041e1a9440781ad17c624dc5c2802502ae094c7118bdb12fe2c02007c00f048a0144093844900022dec1b28a3f13a602ec1298b7d08ca10ec13d8ccf19660aa2232c00116fd003e00782450432119449b87910f0209140758a1f0f55119600887be848b014410c820f001e095422487cb048a1a940d6843b00220d94093877f0f7603ac2ee87a888930644107424597be022c52b405180a209145d1808b09da290a028c25504a600045d089dd173a2e9c5cf8b6705260eec337805101ce3d242b543d7896e149a122cba301122a9210cc20f001e0712107c219177a27ac12a8bb904f6094c5e18bbb0526083c5c9843b0552160c2b68245076a172c4834219977e022c0448a4f09da2ad2007c00f000208646238367177a2e4c4f58b69178210ec014849e84332f0c007c219076a1204000877708921fdc1298bdb1ba60f5c0078465028603f23fbcbe70116022452e84ed15911dde240825119b5112667b8efd09021ddc673849b0892064402b4777800212041298cda893f00940ab8cca88931ddc32483e90a790d965c0808b147d003e4fc825517c6003c5e942198fee127c12984971df6070c04084990002064440480cf101e12ec1a4844906ca10bc40a8219140d205652d8085158d202651f8085153d1fde0e1849f03221f2c6bc80c6893f1944260830b093e064404087ca8d4b2f9c0458a5c8c97192c35280e711311f2e3e58085011229623e5ca1b01162b12324c64901ce1f2a353c6a71b8d1f2e3e5889a8faf2c7c0938b128f870d4c06747af8986357c25d8ce28f3b004447745c18b8212145344775894a30b23aecd1712051d56506891e87eb383467b80f90eaa29f41fa84428eab106407c8d770eaa1d6e25c84488eab33dc7ab8dc2877f09941df47339b2233a2385c4711cad09f611e8856829f11bc20785b10a6616f46eb827d029d19be13d8c4300a1198e0778bb485c71a1c337866281df03bc55782e3154d19be0b781690cdd1c1e383816f02d61f5a383c7f702d2221a37bc2f905ea23ea343c16b02d21a1a06ecfcb01b91a8e34086a28db7130461446a98eba01bc3ce467f8eb6))))) (q (q (q (ReplayFast.packedGroup 6 0x6bc050873f05030c8414084bf19fe0a0a190c6570692345431983210c76189c0158029054a26d2190c367082e028c1908f0f04ce054c09d801a86430d24017802906422814315841f005e00a44d182e905ca27ec1298a02860f064445c428386fa00ac01780290c5e189c3148d170b3a15f4183828304560bea183c40b05f7042c31b4281850218ca179cce5026d0a06313802b005e00a431d862f0c560a046928cc0857b275450883bd13f90aee260830b069e0e1a136c31f1dd637b20e6c1cd12a60ecc0e689531d5e120c0e18179084d0736452826d0576178c2b085d90a6607340bc87b9101a3cfc0f481d7026220341fa85bf12a10aee00882ba84db004413682bb91121232136c5e30ac2073445287b90e9620340b484f50d8907360e6874b0f16229436280e504da178c2b0864f040d09b63628c21124507363a180110216251c36288d7098e24241a98f59072d057615e82b9057615c400d407d80fa05740e6800910f6087c44541cd80fa0024022848910de090c446887d1dda07320aec15d0089067617d806f033901f6022807d02bb1224121409f83ba072c7c088af0b8901f6004807d07d6057404f8785001200ec3f78873194217642a4800907d60df4236891d04da07742de83a317f21e0a136c00907d61d920aec3e707d60f741be846d08160574136821f11f626342ec82f30d6616f2179c1dd0ecd09b63c9815d08160df4244846d045609b43b481dd096a13742a888c305fa23dc0e58f77122909b6253885c82bb0574115887304d9087e23b821f05e634d2136c37d0076199c727875282bb00ec43987fa80fb09b41be8009007611b402d848d0bb215240ae809f0fde01f42538e35105622dc4608bf905620e8203ec00900f9057620586c3195e08ac0ae426d801200ec0ee805b091a1764183813504d90c1e0ee807d0fdd09b604d87fa82bb1fec43986b2813721cc42d407d90e6216201dc03b056e026a01dc03b0012026c2c0840d028605e436c852f0e96121438d89b30f3a218c43683890a4900ee20681430076011473885768077026c206839f08da160c0ae803b11ae0ce403e85d90b1617d443388a503c607d41e58930831306240ed407d8d8a30ec18186d1092100ee1e0840d073e19dc01d8229060e1dcc248403b873e19dc04d806902ba0d4c206803b05320bbc0648e7f00fa1fe404a85d903c6166444a8cc1112105762c1809b06a610340a1839f119a24ec1e0815d127e0f9c03487ab02d6246c0648c9d08ee025473f892b091a15940d082b50bb209b47474583881a14ba15bc0690f8505ce15c8172813716040a1858303c621fc4d988911116227415b835706b2026c44a45838286165402285870b4a11242c14595802216522d2c3e70b2b0df44c4458786fa103400485870a5e25dc4774587881a078c297839f1132221443a87150399160e1be840d02861ef41f5800911de078c60d889b039a21da2c0c0b302860e7c0f3840d008a0044477833506fa14bc4cd8581091a11cc64e851e8b030cec1be840d0bb2178c2d88561074e0e242c080bd0e1e2a3c44c40bd817a32da2c0c37d0daa2a3c3d345758aea011420580110b02160c0f38aa28b0715d43a3840b008a0ce42bb45818aea1bb4022840b068215de4d9879c8aeb202c3d9893911461d240748169196e3bac4f245718032105c1ce813b04d309a4200456d8a7a0fa4324456787160f7c05a45638ac60f7c1f186bc8ac71aec1f486c080a73afc029846a8a530f7c294454387621a4a16fc64705bd14ee475833d1181145639887268a171d1c39b83590e79141e4b38c3e8a071ef4666865489d705e463e8d8f139d137e1f48ecc89af129c0ee8f3a899f079429d84f4891707745c640bd83c6103429980bd1b31119e2378c8e88cb0d2c4288ec8826b102c09a444f80221232094c3df02d204a221dc1dd0a850fce3c883410db2091e0348246841b083401d43b38386119a1ccc17903ae384c07c8d93014e1a421cbc3530bc90c7e0f1831e84930afc12441a5832a0022029c0530349046e1cc811a85a30cc41684373872e23fa0dcc46f03710db6180836c86bf11c432c40a9866202a218fc4091a550c4619e8a3485cf0bfc2ba822b1dcd0b8e1528a8080eb15242cc807485a712fc44140d188260342167c48d0bb2177c29984cd0b7e0a2c75142cb8466371a156c265082a28cc1a386ab08ca0ca2005c00b0f790aa61718652820f070408342939c2e035a148c389075109c625f8d5a84bb27146a9425b8b2a319a116c3e90759084e10983090d95084e10986c9045a015435f83dd07821b12116c235045a1afa121c1c5122d08b611682ef092217642cc824307821b144448f850d25090e77a825904ca1ab460a86ae846b0e3c73d422d860a1ae2109c05505de0c1418486bf080a1984218868b098a3b044f083f28423017c072866a834b069403f415b8ca22d720aac8ab128203a43a7413384ca106c6f540f1820a2672070c321183d035e088800481a30e341d9824f1bc502de2418eb8813b07a46918fde808f1014204880b080e101446984051206011c05b84af086201f42ec85490b3201d42028657125d01d615984ce808f10142188047013a02dc03e85d90a9201d43a48881125d02de202869a813b10144814047880a01d4023890280eb101435f40478862) (q (ReplayFast.packedGroup 6 0x18b4004801102a21cf43d281750b9a24aa0bac02903ca0bf407484911b9a17842f185ad0ac23db42fb820b052a038c0b28c9882a3010420d81511256002400882fd09221bec488415186aa1a7c02040b380820b14378837c808300a4162862d12661014020893507ce1e940b780b309663b6c19e851f1b4e06846c485e3052e15845c685db02c63fbc51440b392661e940b78041126a0f9c2028151118a02cc39e81e514e205d20a8c9330f4a05bc020893507ce1014115851f0d8637246c481dd03c624c4211885f1a522002059c0b312661e940b78041126a0f9c20286af060212447138ec10bb2177c2f182290a6613342b08ddf053a200414b8ed5000e3702020c151126610143d283e9031212b42298415008224ac0d5873d0d5e03ac0a58b8d100215642d883a4835724ac7b0817b016603a40a586af1002017c44b895a83130544162841503121cf4789837d035607740f1885f100206de09e815283571054789892b12661e940b784670ab23a7c357418992661e940b7840503ca1ed42ac817589ea1aba0a8c933080a11bc4628e6302a21cf40f287a502de0fa40ba82e303723bfc49541758e7a114c22a89cb062105460a8814b1001054649987a507d205bc462822b080a172415287411255052e44a8933029624ac20487a502d21abc0758b1d02a2218c4b089631ca505460f187a502d2052c4958e9f0abe16b42ac85b101d610240a888f106fa11c417f85bd1c3e25bc4628499132505463d2806906120d4c1708721045208b4497414b988e1e940b481c3106e3bf449883e30b42044449784131c2e3c4c020873d0e3223120a3c9690a0d04b60a88e0c824b04f42438d42818315646f6402f814a1f441fa8188805b11c4675402b866215aa012c025025900a606080290bb200ac0a5844e8057182c01485d9018200ac30f8479183a12341f5863b0c6e229c02a81b28057030401485d91f42187a014c147024a00ac01785330a1e188c014802d02ea0a0431186151a3e17ea0bac3cb0375051e092802f0a66188c014802d06961a7c0a3831f0c39051e3118029005a186479387bc824b00ac0178105028e3d1c0bd8c191a4603042d8812508d60e5431c82fb07ba03040828c1908d60e5431c84750712073a092c1ab0249051e0bd806907361c8a015c02f028e18842a580c1021618dc20b85b10c4600ac01681dd036e074430f845902ea114400881cf08c20ea46fc82290c4e37dc0c88160839f030408283a91bf230640f982290c4e019c6fb41478a66188c014802d028e183479385fe828f14cc3118029005a07740a3861c824b1f24060402f8c5204940e78599005600bc68b86270c5e105c08280731a7a0ffc1b341cf8b3200ac01781cf04da345c141860f0c2604cc15685a6850714cc3118029005a0a060f18147857a051a136c5330c4600a4016861103c6051c0b48602839f18dc2998623005218746e0860a824b049417d85330c3a188c014802d03c61352092c57b024a18a20ddc0c1005618bc3198d1b0c55052e23b862a824b00bc014840b1a9904863e88c3c8183188c06081210c390306305812503ca00ac014802d02d206ec0e7814b095e0304289855f196d06ee0dd8124839f14d42ae8cb6824b04942fe4121824a17f431181e5024218bc015802f005218ac15a8597037703942fc41218c7e049409085fd0c42188c0f2826d0c66347c07481cf0a26187c2af84830386081c0f48399037509b631f84c1068607da0e7c195024221cc3104121824a17f431f8121039e0d1431984c103ed073e09086330c5218ac0e7854d0b1a36ec2fc41cf8c7e1304311802b036e321430f41218c46077431f802b005200b419d8d1f01d20484288850d0a261634653855f03a2116c0e786290c3e132430584bf171a18ea0e7c63f024a187c08581c309d60eca0d7c4c11f81049631f82bb024a00a401681cf0386275c24181c309e6074c0d741cf824a073c0bd89f715de188c014802d0c6617e407589bd1376265c0e989c1032e187a0e7c5d1024b073c0e18125005e00a44f641cf8c42049431181fb005e00a430f81eb13e506be01580290741049609281af005200b443f86230c3a073c2ac8533063e0fd431d41cf8c66182c0b48e9f0bf106be0d78de1005600b43118621039e07ec30f81eb15f5073e015802d03862be20d7c02d04da06bc01489da835f09b409281af0c720a040158029005a21fc311861d0c42073c2a78535063e3d7431d428184da0a04014802d05050af60b4860a8507070c4eb41af876a09b40d78029005a1c3431589d905d2388c4cc42818c4618840f5861e84db04941fb8c3507f209b474086390e1a2e22136c12504da050400c8e9a84db09b40928029050218ec21b843313cd0a0601489e30c76188c0b6861c84db18cc1fb802914120dc44e641af9d160fdc0158029137200ac01489b51d160fc4092826d0c6606bc222863a84db12fc319863b035f0dc430e8623005200b4136412586420494140802f00520a0c5024125824a00a4016828113b60c84141412585020c8401483f7035e120c24086390e1a049414182bc835f06bc19081fd074636047028a00874706bc01580291362188c31081eb0c3e0e860e189ae850718ac31983590c5d0a061908362835f00ac014802d035e04f44d541af850206bc0e98dc4835f) (ReplayFast.packedGroup 6 0x73a130c46f0b8d02e6365828f017202bc1b58391098a05540e78c7300262ca205cc28f124a07841ab826106fa02e4079815517f62552130c3bf06d102e61b380af817202bc1c08940815f02bc1c086b8815f02bc1478381034217642a488fb123636ec3a340b9815e0e7c17d40af873e011404081fb017238b438b86b9015e19445468087167502be1cf8045015e00fc1a380b91c5a1c5c0fd828f0ca228bc4c08f9f04c102e60fd86cb038a110414d40af815e07ec1908e2d0e2e0d42057c30f051e07ec05780b91c5a23ec78b850b0e2e017c0078a2e817307ec0e2844101722cc2057c381015e07ec430871706550dc629e820f16550d463288b3c865700fc78b850b012e003c57640dd83f6037426c87171fc20d645c4419f88fe067a190c1fb038a11045e0431f82160c2417dcedf07650a3e20a828e85f303e413442e995261232171c347007d0b7e4d9822c85a7002c10242bd8f8a1bcc39c8824857705a40b787ea855b1ef41678758853f23343c887390fdd0a2e2028a64835f11e441141ad90163cfc3d94079813a2102001c00319ee00fc6438251000601e467b823300aa06bc14582ad010200140ff829f056a049c51881ac856b2e5c6de8674855b33dc0018079046619840ff829b1e520a7e21c8e8c8537003c598428b84aa33da0d7ccf7035e12046268003049e36820d7c271071e104c618810919ee104c0d78f4505160e3c209827102160ff2145c4b906ce284a141c38f08263644134427589a20eb2026c485070a013461141f1852a05d20afc9ff0e3905362ba87088167041460c846a813b065402288a3013a065402280b31016057c3d940b3832a1ecc01b887310c902760ca8045013a07c43a4814d0cee248421687ad04ca24e405980e909ca247a0a6c195008a1d244d3809d03e2053433b81951eba10b42bc81311fbe219413a81cb0d3e152c7178938829b0654022874911a60d044d3809d03e211b44058a49029a14dc25a852d0aea0a6c33b414d806227940a6816d02623d744a541f1832a01144a3409d88f20654022848d0bc615842ef84cd0bb216641418635134e1d244a38205041607a47ef81f1013a03a4709880b12720254145894b1d46305c14b8f7300510a2e2088921053635bc12c875d01650a0e23c8195008a12342ec854b0f66251c0b781691296202c7ae85790262072c4324281942e22c2136c6991201092e0888a40847305640ba422d848a0a2c649422387da0b3a10fcdf3007d07e61c583df076107ce25283350b7907ae2d583768083010435841e787ea149a0afc3c719723ed206ec0dd1246057c11141d1814e0caa0e7c9f102aa2d6a0ddc4a519e9057e1db815e837307145cd41b190e21a0c2d18144821f07a40878dee834f01540d3838d090a004424481790212000c0c8830d01e629d404c837306c6006c6048f631e2e298c57441a7914e06c41c68485002205e408581091c76000c0d38dd30132316c674832500161e241278bb68363229c0858e3b021205e41c6848503421764008846d001625c40d881b9136616f40c4ca83081e06220dcc1791d3a000c0c8834f0192388c0008dee836302643f841ab8342176423685bd094a00fa0d0c01109221e24227847508ee248c1ca8473089a05e43d0805508d6247c6ab85690a4a1ffa0c4c40911b5052e0fc85530295061e49c818380762012014c029145105d60148c9882c300a4270414b805213a2001c16102961214707838304960e341e98e3b1a82000c0398c5a82c30e3408d8485082633dc0c18dc3009a064a0a5c38d090a092c1e68ead1879002e0058cc90fc205bc3ac4007852e001a094c84d007d037e202846f02de133a05cc6cb115603943a740b7809614fa054c90f12821d3c054886a80a7228c0d8888a80831c7c367403f816624d401f889500a605d405b892f06120102029c0b3126a00fc24181c31ad6052c400810b0765010602088f0807f1e9441b8053126202e4088818b007d014e35788370f4a225405989351dfa12040ba892b125e01044788c830612155c25c84a1093a2444499805300de0be41f48ae88173385c3d288371262044435788950172217c0fd81eb03ba253c2a2855b0bb624cc4888b850a620f7c49588a7125d02e605c88010f4a20dc49881110d5e2254059893513ee04a4497804111e20c24488806f15420be4495846501be0b7c0c341298f6e02e641b87a5112a02cc49a814b05a624c4088812904e224ba059c51f01661e940c4892f00760fac03e8801091a05e42ec85b1017224cc2028d8d186624c41c4848508d6041460c81a0817302cc497803b100206ac05c88c50b82102c29789308173041420b816106a208e405c41ab925e06864788041112906260c4893302162004059892b046a0e3c67b88f106fa31fc1148a8b05fa23141fa8c75081e1cf42ec81e706bd06260858801016624ac3d283ed081205ac0d082a51f922312059c7a5016624cc1f6889502de147c6d385df0a5604ba059c8a7125e122444a80b301b623c20bac10b10020b4c0a54151882612f2020c041016724d40a888c5043e2442020c7a5008202cc1158e19118902ce0208911016605d4673893107160f7c357829f075105d60208ed7106e244415880b305de0c2c166892b0d5e164407585310ac232dc42f88731001054613580410862))) (q (ReplayFast.packedGroup 6 0x16c405e828f075a043c39240bd808a06842ec85b1002203f405e81150dba04cc6eb8d4b10e1045605e86ed008a06842ef852b00223d3436c40bd808a06842f185610bb20044003814b022a02f40b98a77039105ce19f879a822b011407e8115067e1fea08ac00708f606842ec80f7073e11b42de87fb14921ffc08a8c608297222c19f87e1026706842ec80070bea215207ec0fd000e3d8402281a10bb203dc45f8e6b0dd903f601f8045034217642d880f7073e03f40d880d90dcd03f601f8335000e3d8402281a10bb2162c07b839f039209d40d58a490b9a2042003c007007603f41be813302961b8c1a0828f0fcd052e003807d007603f41be84af0342162c07b846d02e600fc14781ba82670df419c832f067600fc0b9828f0dbd03f6003807d0342178c2b085e10b5a00441cf803b01ee03f42058405033607d409986e90fba19b430b8e9f060632046988dcf01c70a540718238826703dc003807d007603f40fa814b007e102c09987ee829706842f185610bc213fc0088195038e1f840a5867283eb0e7c00381868337001c1cf8187000e00ec33980fd033600fc003807d0342178c2b085e109fe00440ca803b038e03dc3f0814b8606373c74f80eb02b207ac4c780e306b6052a0cdc00700fa004407b839f0336142452887d50b0a287207ec00700fa004407b88ee80b71a3c4148d071179001e003834f0576001c1a7869f01ee016c0d085d9028a00fc25280fd08ce39ac40840fd81ee001c07e834f0d3e016c1cf8145007e06c40d085e30ac20cc419981f5144206140f482d283eb1f8c10288b483631f740e9888a828b02943e880fb1e4220ba02dc00701fa0d3c34f805b0c860e7c00487e901ee00fc25287f1195d03f6003848904860a3c003834f0d3e0e7c3f48007060a06842ec85b1041902ae3f481aa800f001c0a282b9008a0e7c07e8485034217642d88011039a02ac6d64145800e0e7c548899c821f08a40fa8d6d007d001e02281a10bb216c40088007085208742068d73021e222c0e484e301b20814341410f808a00440d085d90b620e9c2268389075a35cc214818101ee0e7c236822b0b7a138c3d881a9090a03640a2846b021e06c210ec045002210a40d085d901ee0e7c33487a3043a351433286df19461f9210ec7f51c69001e2e68007008a06842ec8549043a01140d085e30ac203dc33986ed0542222c38384f4854306842ec854900220db46dd84050ff9087633086cd0ea236ec3a940078b9a01141b580f7081a1e7402281a10bb216c400880070e76352c6eb4007895603dc20680450342176410287b5000e0c0432242058342178c2b085d90a66222c28b81e91a4204c42df4007895603dc022840d0342177c26685d90a6616c400887b500161ca436c8e691c72375c0038dc0837706ec0fa87e683a70c3c19881aa829b025405081d30a42345a0a2c0f7058a011400881a10bb216c46cc83ad065a0df40a2869f040903de43f89b3043a06842ec85b102f200440a684b1073e03dc646899b0a5e0e9c0e68389090a11ac6ea82c281ef064410e817909620e7c08680f70a5e0c9c0e6421d873e068c03e8045069e0aec004814d0f821bbc3e681a5098e19820a6c4b309620e7c14782a100fa00ec00881a10bb216c42cc814d00d208741a98c9d08ae00fc06480951e3e0c52150c2c909620d2c18282bb054212346b185d904523dd2164c4771aae078c3ff42bb8d3e1d5a150c4b1073e12342ec85b1041a0a82102c2c507d60e7c3f480530576081426582c914e1081615d8204834b11e41f58195008a12342ec85b1034a0adc17c851b04d2239217cc3eb032a07ec17c819117850be60ca807d1a120112041c39f07120e5404183a684d3102c32641e7832a01140d2885903ce0adc42d8225898e19f20f3c76d07ce1daa0cec233071e104c0848c3d1ea609a40a081ff14f903d614780f500320e7417c402f805e079a083c1950c860dfc0ca8381020e23240ca838108f2042c1b981cb02623e3c211853b033a0e0c112866087071fbc19e87fa86e7152c2ac8372820f12cc23c866f1322134c2a6858b18ea19a4083869a8703216c19e885900120994432810b0e650dfe23c83e7091a178c2b081950012190c1b9c4b306e60cf43c888af10b10dce3cd88af10b50da617e837686a32d4c5fe4293832a0a4c4a9434783c605241dc85cd0fd90cde67c8c708643017c6dd82f51c99046608c803e85f7375401f42f381420bca14dc2b3066e167a13ac46f1979037e085894d01be04e6455813905f635d44a0822f060d04e6085894d06aa22ac3df83210b9a2554786840507d20a6c4358f5902f609d42dc8561041207a40eb81390e7d0a6e085894d0642173445581dd05350c86190832b8cae00fa190c4210baa0a3c455832103ba1d0c43543218862250419786cb11561efc135863d121e03cc03a85590b52082c6d78f5502ca0d741ad817485f703ac365429b8cae291c3df846f12aa10141f482750b6a17bc4a480691ae9037e3a780df086a0a6c147830d01710a6e21a8925115607942108a6b12522554202828f0d9613dc48740df91561d3c3df803f148e0cd414d834d0d3e255406f86ca85371d3c01f8941053621ac147890f18de1b2a14dc421036d073e77e8922817302e40e7864106cd073e05c86cb051e02bc1bf83910266) (q (ReplayFast.packedGroup 6 0x34022800700fa380400488db001a001c439801700120034010881b034a1dc2010c405002e00340038009028620ac23c848d0bb2175c2f185b10a9615042b0887310b235cc04f4017801a001c439800d004201d419e8017141e07740d7848d026a176203ac021001a0114003807d1c021d5c006888b03ba129c2058045000e01f4700846d05d217642c585bd063600fc4188107121900860068045000e01f4700839f0042079c40b4021844a003400bc045000e01f47008756801b00440d085d90b62005c134800d000e01d400b81a10bb216640088009152e216401081811a860254214865f0e4a02c41798eb1007d01d62538017001a06842f185610bbe13342ec800908da2a5c01081dd0b7a38ac19e87db0c4a04cc34983010f220a7424585db02963b02010c0170022002443d84c70d15005e00488b70012003400b80210302001c14581a10bb216642d880111a8602c404a82f30fe200fc12c8e21074d01ce0b7879a804300844d6888a804306842ec800d00120a2c2d880111ae606842ec800d0d6611b42c5831b007e002414585bd111605e414581a10bb216c40088007091204141d68083013209dc24289050f2e14147604017801a002414581a10bb216c42c58011000e11b421483a71ae60e2400b810500420c6c25485bd007e23ec27182490c95008637f801780220034004828b034217642d883a7071235cc0038105039a12144598016801b06842c58011000e11b4214800d004201cc205812b06fa1a242e940738042002445b4021801a001c00881a10bb216c400482690862068443d86250e4a0084466884d01b200fc739848f0d2500860f285e30ac217842d682fd01d23db42fb820701c6082a006c007020a00440d085d90b6210c42f185610bc216b4004800d04d221ec31287910d260c04700837d119a36bc6988357052a0c8c01f85c106ba034c6b984b11d3e05940ba400d802206842ec85b1000e222c00684b103ba35cc42d85791211003600881a10bb210a40048007116e12a470088fa8013002400680070842054c1eb828907ee1112004c007001a173414781b3001200ec0394009807e08a41478009034217642a48df3111600340038009045206842ec8549007e37cc01082590226173414788fb0bc216b4475851d0e5d00862e6828f11f600fc0d085d90b323054475400d851e001c00481a10bb216c4008848900ea02d4082842f017a04f400682290042099414280f71eca038207bc50501da1a72070cf61007e0a3c00481a10bb215246f986ff117e38dc53d4021800e108400481a10bb216c4008829107f500360068f1100420a3c07980d5861a056a006c28f0e1a003205ec0b5051e093415583890dae0036006830d04ad02d62178e0280eb001c0048179084212141ca846b020a02641478075069a02bc628801b00b2350c0668007072a0a3c0bc848508d6041404c80b504b20abc05e840501aa1df445f878d100503563808515035502f601f81a10bb2166439d8711062d02d62108c4e815f0d34131874480eb00240bc8485072a11ac00384210912175403a813701c2350a03ac007084212242ea800902f212141ca810501320d8c147837d007e129400880f3061a02bc3c686511c6e10940f5407380e60f1201dc13b0c09009619782fd00e9001e07e811502ce1d5c0a781a10bbe13340128ea3000d00960a781a10bc615842ef84cd0a56045401d836b01fa02d4135875702ce03dc0058fa90416058c06a8007182e0a5c153857f02c200943044007829e0454206803b017a0dac07e80b5051e001c07b890d03a6057a0b9ce0b007d059e08a803b02e600fc0b380bd000e1a120b9c167029e03f407b839f051e06c20b3c11500760dac07e80b4829f03f408a803b06d6002405a413382ce3e2a08ac0fd000e03dc244846d08f604540a7836b00fa06842ec85e10bc612a42d685610fc21fbc147837d08ce16f409984030baa1ba20a7c7e1022a03f43ab80f71022002c402861b0eb2101405a826b00120a3c0d085df0bc619a426685610996385414e8b8d03da052e14b8fef0051045600387d281fb001c08a80fd06d600ec3e9811501fa0dac01d86ed022a03f41b5839f0aea01140d085e30ac217842d6803b086203dc3f0813386760dac24480e90c360a7c3ac820b040e0a3c0b281ef0ff619c42fb81f106d1045627d803b000e11ec08a813301ee0adc01d839f08da052a08ac4fb0076001c3e984fb00761f841cf80f7022a13ec01d818704d6001c0a7815f8d0a00fa0a7c61b0342178c2b085e10b5a0044218832f0ce60c0c6988dcf1d3e03ac1bb81ef06b608e20a5ca49070616f2099c5d90342045627d807c821f06844fa40b581fa02d415b81a10bc615842ef84cd0a5617643ab810f111604d443d410f8eae043c46d81351219043e08787ef02da3a8c60b85171bda0a5c153816301aa15fc0b080250c01043e00380f7026a1acc3fd800b029d02d63ab848908d203dc08785d909221234334844d0896045405a410f821e12240e280f708da04542de800b12d1045600381fb022a3ca40d288f4822b12240e2800b1725043e206840509f6204207ec183017b011407b80bd051e0c1407e8fe5034217642d8801108da0eb41148d6303e600fa07ec0bd051e0e7c07e840b02bd03f623680f7008a00440d0858b0bb2) (ReplayFast.packedGroup 6 0x124085803d051e06842ec80111206252c3a486bf008e269c1b64049851e00f40d0858b0022001c005805911e625c4024405993660a3c01e81a10bbe13342ec85490a66004400180090b4e00fc45f81ab11122894041822d01250126003846d1296202c68e8748808b05a440f403d80f2042c0018e93001200f442286f910461f1c1f28fb502d20b3c2ec85e3108e14cc2b088a71912279415e403d80f2042c0018e93001200f4453800b008a2294406822312a101161f2811119763ed201ec0790216000c70b89b300063a4c0048489038a19440028111114a203449d86c502d20c0c661403b8ef61ac41828d508007000c01d8079008a05ec01e40458006001c01d804901b20114244805908d21a6c7ec85df0a5617642a4803d0012083c32181c50326017446783ed025d00f60018045007a001c02480d90fd2002440382b712961a6c1f68099018638d204cc2b7000600f400388c880b3000c01d8078809300f4022803b000600240038049030e247c17b80b1030d01260038449013a15d4413403d808a000c003803b00121224147805904da3f642ec85df0b32133404c803d08462484024409986fa0964132803f0eaa238a02cc007000600ec02c8fdf0006001c01d80d900b2011424481fb041e07145c940498cee012202cc0030076068a022c045027a00ec5664045813201140018007007617042b8811d1fbe016420b839514ce0fea02cc42300b10266022803b03f6000c0038fdf09120a3c03c8fbf013213147ae842d0a7203fc1ea8755049e09b41b18be48133105c0578d75016e179a03cc00700f1011614680030076001c7ef8045084610b402cc009000e252c43288a30cee3ecc0ee83c2808b00ec001800700f20e5420b83fb04ce29fc1a48f64807705e401d800300b2026404f800711ce002402280b1800e234c4058e99129502ae003857511a5027e0018099000e00ec02c87e9072a121423581a10bb211b410780ab013e32344cd84b7016205142dd82c28157001c3f481a10bb211b440380c30b7a02ac15b88c88157001c055886d0ef5027e003803b0006026410780590fd20e54242846b034217642368c8d1336027c058c5cf015621b43bd85bd127a2562055c0070b9e1ac4055409f828a0b0c18280f4813300ec0018f5d1d1211f202cc395090a11ac15781a10bb216640018007051e0164216892101b234cc12c837d01310166147841500760e54242846b0342177c266801100060024003809f015e01646998832813f000c003803b0342177c2668011072a002404f80590cb5027e20a803b0006001c24483630eaa17541b84099813e00fa02cc4230093202c122894a807702c414780b5009202c400180070b9a0d3420b8395090a11ac00880af00760b0c02c804d0a5a350c36780bc809b0e54026403b8076026205ac003072a1214235800701a502c61ca848508d6000c00380b50162034e2b4869a816b000c1ca848508d6001c2b480b5046d02c61ca8485016a02c40248dcb072a121423580b5000615a42e080b1000e201c00880bd8e0638d4059c047129502c62358137017a3d0a024c395090a11ac15781a10006001c02480b106fa1a6405a80b2817b04dc09e8e50816b0e54242846b0582041434840b38bc216b42ec8599000e00fc3aa831304b2248449c88d306ea252a058c395090a02ca04fc755062501260018417072a121423582af034217842d685d90b32001c24481050ad202641be8699007e1d5418982591242175449c88a31eda1d22022c0450007104c165810b1c76000c14181a70912104c1658109038a05f400d819300963a9a001c4130596042400d817d0216069c64386ab013e02c44c38f7d0912000c0be801b001212240fd81c503260014024830d134a049c15a4003861e104c7e081c5000502c60a083f7014e3b4c1b381d0813f104c0d38c871b8e09441ea40938e9a249c4868dbb0d91020e339848f0dd901f6003890280eb0bf424885e109fe039c02f8092808b001c49c4035800e1afa00bc0071272001c0758cb7101500260048cf70012005c1b58229047a0df43cd82fd006a1e82010cf530241005e3d58661091200240858109114e1ef400b81c5133a1e04010847507c20ab2010c4130f7a042c3ac800b0ec61ee43cd81e3081225a423c8e3b1b8e3e640ce86d8802f00243c088a70216005c0d387b8802f11d400882ac801b042c3d940098f66001e0038009001a05740068489002e01f42348044802f005c205800d002206842ec85b102f200841d38d73075a0e241148dad00ea35f42ee8b3480eb003400b840b002206842ec85b100420e9c1c48d7302f2237c196846b11de12143c5402186a6237c3f9401780120034003815d000e105c00b840507ce002403a8045034217642d883ad0452008437e88ef065a10c400682d9097a122418284c480eb0adc006405b853200fa010ce61000d005e004887b002e002400388db10b210740db8006802f0034004801706961a7c46d4017802e0024006800700fa06842f085ad00420d5c46088cd06c60bdc7b683450e4a01a47a88396804304140d085e30ac217842d681dd0c4a230446682f70d26373c0758e9f02b207bc272803f06461c94738845d03e217aa00bc009001a1224008807d060a036c0e2872b00b50036003800d00fa01147008757002e)))) (q (q (ReplayFast.packedGroup 6 0x1294730801502720284032801910a6004c03c81e30ad61ef40a481c1017901960508c3d002900fe02a8014805701d46c58078802b024c730802b01320054086402b9cc200ac03284a50822004c049803f027203d4206846f1c1a34840f48ecb00f103260f18078802b005400c839d0275024e73080c901b2024c08640c98056264c2628e610891024e015828f008e02642528993098a04e407a840d08de005400c80fb027e262c0c2809504b205340ab859b03c616cc70d803a807f0df4049803e805700ac20a807101920ccc252807d027203d42378e6101ee01e2015c15900e23c0403a813900f205b40f18099094a03d4237828f0056011a0acc09906663c0403a813900f205b40f184a501ea11bc2b54157866230da09dc01b027e08ec20040c99cc20196052817b1c1a076a01fc353014a00fc07d8065019104e67308010819705b40ed81d9026207a47424099814a04dc065403f827204ec01f403d813202740b7803c82ab09c43d94153800e04d416d414f92a20f7c3de414b887e3bec2418145828a1d8442183e9107905160a283e307be20fa0a2c7bd07b61d7a049c32f0666024a0a0c30f058500fe194803e827b099401f413b84ce00fa053c0a7007d0296052803e82730afc01f4137869200fa09ac345007d04ce1a1803e825f0774099412583ba0dba090c05f01c50476090828f02390486020834100e10476020833f008d04565968f91161e0eec491410f821603d42058070820f0bbc6da82128147028c01f40fd89ea038a001c003052503de001834681eb000c4a640df8006037a078c003027102e600180b88153000c05440e380061b2a070c00302a90366001895281ab000c1e440d380060782061c0030dd502f60018a60816f000c46840b58006224a059c00303bd02c600189248027000c00940af80063c32055c0031e79027e001863c813b000c43c409980062362049c0031195020e001882080fb000c3df4079800622aa03ac00312a901c600188dc80c7000c4354059800624a2024c0031281011e001890e8083000c3a7403d80061e3a01dc0030efd00d60018798804b000c485402180062122008c00310250026447803e800f0ae401f40038022042c02080350022000c0048007128e3ed42ec803b12060084012832a8043001c46980070d7e010401d890305fa0dac1be80090006251c7da85e10b5a17642a484750042219440380350022228c0ee8d311a3236bc082827906ae00f2020c035056e001c01a8003128e008443280111272228c700894b03ba11d440380470d36346403188c8807b0c8c10f4037885e29fa008c021000e00f400880030012251c4208865006e228a01ec03d002200d40108489125a1a5a01ec011006a005e0ce8cf68023008401a8011002e0e3c64483f519a207f40ab4017806a00442088f010342178c2b08009000e228c00b86be80230044001802108260e3c08483fc80770adc01a4021807600d40108109069e00f47ac8dc2807b33dc01d4021806a00ec010803f007a104c17780f50365008601d8021006900f600180350076042c017810f0bb2152400484a5007a327c13e837d12121fec48683e508ea349c0f1888a807b017401e803b0006043c2ec85490a8d00f601a8041014200d401d810b005e002413e8c3d11f6070401e4041807600d4085802f001203241aa835311f600f63fd88b71d32243201dc0070082000c244843f007a00ec10781b8808300f401d803507ea2b3201ec03b10e500460d085df0a5600440048007041e04ba01dce611d1206040eb81e90342178c2b08007035a228a01ac03b0092042402c899d021601d43d18071008200d4001803d111206842ec8549002200244d9800b0fde1ffc33487fb195a38545fc827b12b101d6038803d0076042c0d085df099a1764299801105be0022038c035007600f40848059133a06842ec85490125016601a803b0216012401e81a10b16004423680411366002c73889710ba5010601a803b0092042c0c4403b806a00f40d085e30ac2002401d8041000e269a020c00712961d2445184f9127100ee01a8007007a06842ec801108da00ec0208059041e173c4b885bc80b3398402c4041806a01240204059807600d40038049007a06842ec846d0e06201c2de80418fd203c400380b2807700d4024803d0022001c3bd8787007603c432e8191173500d602c810b000e00d44d4869b007a0684024803500b2213403a810b135205e46a18095000e14b401f84c3008217642cc854908da240c64f8df31a2e01c413989a70b7901d6208803d00b201240d085d90a92042c01a89a9109a00fc00384c300821c0c0d5869b02a61044003818f07ee01f464f8df304fe01c6140868c806b012402c803d0216001c4638035000e06842f085ad0a7a239c3aa8377127100d602c8105007a05e409280070092016408588c7020a00f40d085e10b5a162c2368703100e174c03881910a7a01d434d893906f6001c463837706ae12241868a37006a0a0413c826f168a0d4410b823e80eb1b1c12a829880e3016403a8071139d01d602c810b000e1224473853d036901663d78049015612243d7803d00220e3c11a821901a9012602485cd00920a3c01e801100b2322400389030e921afc03a818680b30a3c01e8011000e042c48187490d7e01d449c4049800e) (q (ReplayFast.packedGroup 6 0x1401a8661005200546438005006a1984017807b156a1aa433f80eb166100d65e18127172500c678a86b8805b05bc364401b91ae04444154015800607a400a848302f206f42768eae802b000c00a827100363ca4017871702163f740188fe11c2e035c0168367172900c600184811b7212dc35340158006006c7ef802f0e2e3ca426c8031007600541f48fe10d4a331c01a88a9007b14c4434403b8036294c663819302fe01fc55e8085166900c600d84d9005e1c5c02e803100d2331c28d82f51ae216442808201006a208c0758b34806b000c00d8fdf006a3ca2018c01b005e1c5c33c803b007a00c459a403d8006006c26c8fdf1e5200bc00a83e91fc21a94663807b0c923bba01dc003003619e47ef8f29005e1c5c0188b35006b00541f48fe10d4a211a018c0e7198d006e00181e9005e384c6908f4702f6012c07f80f9003600d44fb830900d602940628365006e043409681431a2a12f424982210b5e111c1138031028a0eba018c02f06ca0c740188021139100de6e18cf6806b000c7a381e91a4203e4709804b006a370c1c98e91094500d60f48e891a4100c600281271b7900be6238002805b05ac022402b9e06000a014c19311c23aea012c00309820e1a010c7a106b21eaa009c00700f63afc16d4007800612e424d846106a60084003834b090200e4005842f0a06194432a8b2d0026252a010c4bb0eb500567ef83df1e51001e003801500060c7c0404015800612e4080834b026a0d94128842f0b960c7c43980dc80270fa40a740118202000a003c00305b212e4251819105b9000e0018055004a00a400a8021009200a402080bd023a03d401280710816000c02c807908de004c0088e610162018c2f48c6b1f0e04d4003802b00b60b6402e8107017e2a6a015c079004a01c407a840b005201040108049023a02f42378013002239840588063000601642f48c6b1f0e001c114823101c2086c05585ef0b6a0e140514013828600a401280128043000c06d8029004a005600a8021002100560148143002900a615b8002802b0054012c28f0005008603c8e610082034c05b80f508de047405884b50ac2038c07280af0415005607a846f008200ec038401380820044038803100f203d4237800301b603844ab873502d201f2001c02f00ea011c001804100f211c4001811d005e02b40f28121002a3984009802100fa33140a3819112b900860f48e13012a000c08e80590126038a00ac0ad0162197c2ac807d02de03f2001c035000602b4017804700e2008400880c9067a11c40158015016217c42c780cf01c601746d18058804301e47308063016207740168561025e1c2c266833d08e2027c03e80af004a176c5c68e29087a0a5c0148555021610ac1e780f48007000c056802f004200d401b802b144200f420a8a21070a3094303811b028209440414037882a28840158fc9007e00dc7b2403f81b203d41c5843f002636fc2f9403d809a14fa01ac02f00e9000e20a80028043008400a80628043008403c402587d2037a010c021007e01840bb81dd038e02ac01780e3004a00f404b402581c600bc19e8025006a05bc04bc337016901860e381fb015600bc05681c512e602bc7d6403f838e07ec055802f015a00fc0788013093d00fe1be803f038a08bc45c403f805e004c023807d066204944a280d902620e5408c402f805e3984031802f007e380401f809d005e042c07a8e61016201e402380f101e601c40ee83d8807f0274017810b00c203d473080d3016202b408e85f10b1e011c02082b3012e048401f80a905a2366c12c822901aa0bbc08b409d805e042c07a8047016600bc09480c303ba02e404e40c3816611c4017812906fa398405880ad0bde16d420e8071027a020c49082290147028c06c40b3805e037c017833d08e2398405880ad045601e40ee870b005a17c42da85510b1e028c06c8f5d026202cc0e5802081670e540948179090a11ac0798df481470a8c03e402f814617341be8079014602cc0568011008e01f42388169005e24847ae813d02621dd2017c07d00220df403c80a3016603647e480f50ace376c058802f01c102ce061802f0165028e05180c300fa02b403880790022011c0208031019a229c0708cb70ab2255c3da40cd80e200c403c8169008e02b407a80d515663b3c29b84530059028e01780b300e2011c19e80a301ea035402380ad00560b1c34f80f28147106405140ad81ee03342078010814702b44c2802b014503360668070815b0e3c0018f33015a3762051c0a31ead03de066810e81bf042c07a40cd81be03da05cce6101e602e41aa8a210226377c1838259027a08a463680cc81730c3405c40f79f9203d42068010817f02541ab8172817b01040f28078812702fc6dd408385c604f4143406582f61f7c69f8a9a807f11c40ab403b8062004c4ac8734805704dc1a98047056611c403c834f00920d54038802b094a0cb403e803b01ea00fc08580111ca6038a01fc40f0216004201dc04701e623a2015c4bb0006018c0ee8078802b000c2098014800700bc01584ef027200fc0f1803b005e00ac041801502123c840c882cb000500fe03c8139005e01d40b68099007e011c1988471094a15aa017ce61005e0052015c18100ca07640f48099007e011c1988471094a00ac09c4065813200fc023833108e2) (ReplayFast.packedGroup 6 0x258c13040058052004c004807d007e052c0028926802700240148013007e01f40058017029600f4002c06f000a0bd4525807b155900160038029008e286401980050a36290a01ec04507b60f8c3cf4017949a2edc03d8ab101122cb2009c009002e0034451800b0025005e004800b000e00f400b8902807b001c1be8029002e202c420840903c6013448f4017801a004e1f480668013001c014801300aa222c44882b105ea0034005882308fe01bc01e8da30b1216442c9850105d602341ab8065113a19446338009109e005a032c07d007e22941f18bb6807b001c445837d067a00f403e803f10ea02043b883e315d1015602a80130052002c03280690f8e1ffc7ee85730fa501a600381fb001a1024034804712ba293452183e30a363f8415882f500fa0df46cd406983f613640238a4280cb001c00280611cb201944758069015a1cdc238817b0ad6032c19880a480d3011c4ae4065800e1024006800500c201bc4188065108a0f8c033c0471499019600382f500fa0df441d80ab06c101860238a1880ab001c01484b303c61fec72c87ff05ea368c2c88501011d013603782b105ea366c4af807b12b9004e014801300a201340f487bd00aa192402380ae80ab33dc2318a7c809b07fc026405183f600e4026c00f008e28ba01cce6f1151004e01488470026001c01f87bd00020014493806f00560bd4486402b95d22ab40938aa0802722a40158e6f000e00ac0fd8013008e02c45214013807e00ac0fd804714b2290c35b80b8800f00e400380bf0026118401c806a8097248c362884510ce14c44524013809a02f412b806506ce018402a8013016a019c16a8e0908d5004e01480590186015403082d5009a01a400980bd00ca012c028405580b2030c0268029002602f402a84b900ca054c16d836519aa1e5415b80518016014405480c0818712e40268047020a15ba060c115164502fe02382da817b12e40268251008e0b8205cc00305ea1ff205bccc70a360bfc38b400583520012031c063000901860308004816b0634002404d809a0012017c02f0dc10146028866301de0752059c18b000902c644586b71f4d02be51c8a2d0002049c51540ad8812039432f80c0815703ac4b14027804e1cba054c8910d461a042914083826e020a051c05b1ba5027e017872e803300640c2409d91ca20aa038c25300e1000e1388002812f034400140938db6000a041cd15000501fe3a0800280fb3bf400140799db2000a03ace19000501c6629800280d7126c00140658982000a031c4970005018624a800280b712040014059897e000a026c4990005012e081811e809315b46664045839e000a020c02f0e5900ee01786d280730c2400140219ac2000a006c00d007200843cd403980060c2400340218042010436c87810f56198407580290ec60c843d04021800600341aa87910042101c20581550f79008600683530f36198402087ab08e20cb43c080eb00521d8c26b876f0042078c4398758804301043d5800d0cc20d4c3cd8471026e0bfc25283550f22008414d400d80061e0402087ab0cc203ac01d87b304e21ef4006875903c637b4204855900721e6c1be82ff07a20d7a006c00d00771e0402087ab0cc203ac014876308de01143c8828f06fa0124025803b09ae1d0c3b7404b8006012402287910842198402087ab051e1e6c17f837d0f0203ac36c84db00be012c0268d5d0f790136237866101d600a4202821b00ca3ca2025c003000a259424c8c448093000c02080450f220a3c1be87810f56198407587591da21ef40058ded0ab2258c0e440458f0201043d583390cc200a43b1846f01d6102c26b876f10e6000c3c080410f561984075875903c6011425f87bd00160a946f6855912da12a2022c7810eb2078c02087ab06721984014876308de03ac20584d70ede05ec4fb8d5f0f7a002c1528ded0ab2157c25485ad12be34c41bc82e50f4101060018781098200f43c880450f660104252845308aa12ac09980490f3608ac77e869f0f721ef41ed80ed062216dc2dc858f0ac20b34330808b03ee212a024c03f008212940a9804783220012020c003007a1e4402287b3081611bc3c0802b0cc20124023879b0082267412386d901ca086c0f484631e51011e33082c5008e0bd43d04049800613043c084db03c60d3c0fb8758808f000c02287b3007a00ac3cd879104563bf43dc838b067a1d8c023876f02ee0eac3d040478006011c02287b3007a00fc015879b0f223bf43dc838b0ec619840bd812313ee08fc10a87a100de0ec456a83bb1541011e0158763007a00fc022879b0f661e441158661008e05ec4fb89df15a1011e0fd8f2917a101160228003098212940998150808b000c01c879b0f420ac401e8791067a09c43de84070f0233dc20982290cc2042c78982f50f9e3672020c003007a0fca01fc30b000500f677c80028077000c20684050eb234543de4035806a1a54460853110b100d601e8926805f00a4418888b004e23ec07488eb0d4201bc298885b000a321c0d4879b150e2a640938a88804f1e6c0018029106223ac44581e50d423bf4072806f004e00bc0cc85450ab6176c104890d02d204ac3fd402f8006001477e80270a36321c0d48a868053000c0e18004802b2064037885c800b0004001800502f2120c0df84ed18f900160ff8015190e))) (q (q (ReplayFast.packedGroup 5 0x19840118049018e033c09b831900622e940938b82802f016c01486e501461a9c11084b700e1003e01480050cc20b5c01481fb000a331c3308b8516ce158c08582a88017001c350868b0d2619cc23881e3185d00263458005802e002c002800900be1c6c0078d211c26028407c8032801f003c00280290072002402f867900ba001c01484d91a121c5c05b8d75018e033c04e8095141604da007c0290102002c4488029104601bc0078a8c802f00a40ff400b801a00a4002805d0016005c0fd80350052342406780c70e2e04dc04a80eb0886136200bc0050052017400c400b805e05bc002800900be00a40598037000227dc0ff800b0056137c5878a890caa005c0cb842f012e1bd2015c02f02de001404280eb01162ac401583e3007e094c49d80a3009100de0fd8679001e2c7a017c02f005200e40fd80358002002a017c00500ba00bc0148019818e07fc0508acd003200ce01b8e88805f0014004805f0e99007e003888b00e62432004c0070012042c4458029003e0df447d80eb121a20c4481846f080a135c04d4027800e027a00fc007000a009c02e8d088013001402e80091a12001c0134009800e02c44458029000a23ec075800900c6005e0408b29010e2a22004c0070012222c47d80eb016200a4002805d00ae01ac040825504a6033c06389bf164e2c8459183191f22007a004c007111623ec075837d016200bc01d804112c625842048e52800b001473080088027001c1be8841123e24e4451890300de0bd47258da2801300a40048005002601f40858093002e003400381fb006600d423882f51122011426c88bb12ea20d442e853b087500d6003807f013d00ce00383e907c600f417a88fc802f004c0028093021600fc03e802903f6002400b8a5917ce01ec0a58c270079005e003851b1fc23f7c4e1809c8027001c0148013111611c444e82ff104621542538177002e016c44882b11ae201bc23f85890a82164c2e1819f04820bb200bc0291c2e001401480131046002400681fb0066005c7f08047049500ce006810b11460fa40078b3e802f00a41f4810b1fbd004e01480090026218438b81dd001a20ec48d816f0ae5004e0098029002b001c475885b0a6220c2009c0eb0052002417f80131ae200342c885610a02122c00a808c8027001c17f847101d60df40148009001a20d442e816f1f5e129c0ee8405006a3f2448f40098f7a00a4454800902f600044fb8013008e02bc101806109ce28ea009c7bd000200a40ff800b801e008a004c02900a100160058067002600244a58013000a00a4028817b13ee018400b881f00de224200bc00706fa1ef449f80eb1022) (ReplayFast.packedGroup 4 0xa401680eb00420034013801d0016376c00780230106001c12e8016802700a4001807d00120bbc49c88a300321afc48f8013108203ac02e805f0a6209743a482fb10c9007e001802910821afc00c88a301ca0c8448f400b88620034014802d003e00746ed8125004621cc0054041800e00ac17886ac807b1b2401580790a861ab200dc36b007a020c091836505ce27a400d8b8a807b1ffc1d887ee8077008445286c5005221143a580e50642248a003c36b000e0bfc00b40398062246c17a86b8806f00a4411806f005a0c84048871b09fa15240b8807910f500d641588cd01d60c8412e80050e4900ce1e08000800f001c37b4011800e014a004c009002100c600388fa805f001c1be402d800e222a015c0070d41008e00387fa8043001c484401d800e20c200cc0071205005e00388ea801f001c486400b800e216a004c0590001000e0018000800b04dc0104001805202040008047001e00240f48d211d1207a469081311c26001408582a9002e117c03b825f0016029a00bce131a42097c1c7804e801300a40ff800f1c26348400b842f0012042c192825f1f9235041198fb88013002400286610ac600b45d340179a42005c744400f800a19840148cc703f6008c007807d002e006452e8ac913f22e9c021801d01761a1c2784019800a)) (q (ReplayFast.packedGroup 3 0x1bc01b89a10ca2096c002400f8006001c00989468017002c003802907822112005c3c1000e1b140038923032a03ac12e803b0132012a003c003000e0dac01783b500520034005800100ea247c3568835112223041c583df05fe01b4115801b04221cda005c0010006001c178800d00ea002c43d80111146102c28c400b8006001c178802900161afc00f884101d61d24298825d01322192005c075000e0bc4006802906d60e2c1ef800b076200d400683df00520ed433d8e1702222c5a005c00d07be0e2c218836b0ca203ac01e400780060064014802d000e0024177802b01d6009c00e8017002a097404c40078056) (ReplayFast.packedGroup 2 0x6600140018007000200c4006800b00ea002449c891b03f22332005c003000a001c0068001005224e441d83ef022214a2000c7af0001002600287af0071001e002893b007e00ec1a78024800b0004003836b001e010400588a5112200a403a80090102208c345887b04aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22937 : (runProg 6 (evenMask 217) (s22937,get4 s22937 0) p22937).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h63 h64 h68 h76 h82 h84 h90 h94 h96 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u68 (R u65 Z64 65) 68) 82)
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u72 := (R (R (R u68 (R (R Z188 u66 66) u67 67) 68) u76 76) u84 84)
  have u100 := (R (R (R u68 (R (R Z191 u66 66) u67 67) 68) u76 76) u84 84)
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u70 := (R u72 (R u71 (R u68 Z361 68) 71) 72)
  have u80 := (R u72 (R u71 (R u68 Z365 68) 71) 72)
  have u88 := (R u72 (R u71 (R u68 Z366 68) 71) 72)
  have u36 := (R u100 Z1818 100)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s22937 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5291 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R Z7022 u70 70) u104 104),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7837,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,(R Z4145 u84 84)⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R Z5610 u96 96),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107)⟩,⟨Z1948,(R Z7183 u104 104),Z1948,Z1948⟩,(R u121 Z3046 121),(R (R (R Z4829 u76 76) u96 96) u107 107)⟩,⟨⟨(R u65 Z851 65),Z5777,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2258,(R Z7368 u116 116),Z2258,Z2258⟩,Z3439,(R Z4970 u107 107)⟩,⟨⟨(R u121 Z1274 121),(R (R Z6890 u70 70) u88 88),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2502 u80 80) u104 104),Z7601,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,Z3690,(R (R (R (R Z5126 u63 63) u84 84) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5441 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z1701 65),(R Z7051 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2818 126),(R (R Z4419 u63 63) u127 127)⟩,⟨⟨Z631,(R Z5640 u96 96),Z631,Z631⟩,⟨(R u7 Z1996 7),Z7223,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3121 u116 116) u122 122),(R (R (R Z4867 u63 63) u76 76) u127 127)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5809 u107 107),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2339,(R (R Z7436 u80 80) u88 88),Z2339,Z2339⟩,Z3501,Z5009⟩,⟨⟨(R Z1366 u28 28),(R Z6909 u70 70),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2566,(R (R Z7700 u88 88) u104 104),Z2566,Z2566⟩,Z3754,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127)⟩⟩,⟨⟨⟨Z387,(R (R Z5498 u63 63) u127 127),Z387,Z387⟩,⟨Z1765,(R Z7105 u116 116),Z1765,Z1765⟩,(R (R Z2925 u104 104) u116 116),(R (R Z4733 u76 76) u84 84)⟩,⟨⟨Z676,(R (R (R Z5724 u63 63) u107 107) u127 127),Z676,Z676⟩,⟨(R u121 Z2128 121),Z7259,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3302 126),(R Z4895 u76 76)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R Z5852 u63 63) u127 127),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u62 Z2368 62),(R Z7462 u80 80),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3572,Z5037⟩,⟨⟨Z1393,(R (R Z6937 u70 70) u80 80),Z1393,Z1393⟩,⟨Z2637,(R Z7738 u28 28),Z2637,Z2637⟩,Z3821,Z5208⟩⟩,⟨⟨⟨(R Z461 u26 26),(R (R Z5571 u63 63) u127 127),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1902,Z7152,Z1902,Z1902⟩,(R u121 Z2956 121),(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127)⟩,⟨⟨(R u7 Z723 7),(R Z5754 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z2188 u122 122),(R Z7283 u104 104),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3382,Z4927⟩,⟨⟨(R u7 Z1146 7),(R (R Z6305 u80 80) u88 88),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R Z7488 u80 80) u116 116),(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R (R Z2449 u79 79) u103 103) u107 107)⟩,Z3619,(R Z5097 u84 84)⟩,⟨⟨(R u62 Z1510 62),(R (R Z6986 u70 70) u88 88),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2671,(R Z7788 u104 104),Z2671,Z2671⟩,Z3863,(R (R (R Z5246 u63 63) u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5301,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z7030 u70 70) u104 104),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u62 Z2787 62),(R Z7849 u116 116),(R u62 Z2787 62),(R u62 Z2787 62)⟩,(R (R (R Z4185 u63 63) u84 84) u127 127)⟩,⟨⟨Z553,(R Z5615 u96 96),Z553,Z553⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R Z7191 u80 80) u88 88),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,Z3071,(R (R Z4836 u76 76) u96 96)⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R (R Z5782 u63 63) u127 127),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u100 Z2282 100),Z7392,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3447,(R Z4980 u96 96)⟩,⟨⟨(R u121 Z1280 121),(R Z6894 u70 70),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2507,Z7615,Z2507,Z2507⟩,Z3707,(R Z5142 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5461,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1712,Z7064,Z1712,Z1712⟩,(R Z2850 u63 63),(R (R Z4587 u63 63) u127 127)⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R (R Z5651 u63 63) u96 96) u127 127),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R (R Z2053 u8 8) u36 36),(R Z7242 u88 88),(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,(R u62 Z3181 62),(R (R Z4873 u76 76) u107 107)⟩,⟨⟨(R (R Z992 u18 18) u28 28),(R (R (R Z5816 u63 63) u107 107) u127 127),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨(R Z2346 u125 125),(R (R Z7440 u80 80) u88 88),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3509,Z5015⟩,⟨⟨Z1373,(R (R Z6915 u70 70) u116 116),Z1373,Z1373⟩,⟨(R Z2584 u18 18),(R (R Z7713 u88 88) u104 104),(R Z2584 u18 18),(R Z2584 u18 18)⟩,Z3759,(R Z5176 u84 84)⟩⟩,⟨⟨⟨(R u65 Z415 65),(R (R Z5508 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1791,(R (R Z7123 u88 88) u104 104),Z1791,Z1791⟩,(R (R (R Z2930 u88 88) u104 104) u116 116),(R Z4745 u76 76)⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5733,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z2147,(R Z7263 u116 116),Z2147,Z2147⟩,Z3328,(R (R (R Z4902 u63 63) u76 76) u127 127)⟩,⟨⟨(R Z1098 u18 18),Z5860,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u126 Z2384 126),(R (R Z7469 u80 80) u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3589,(R (R Z5046 u63 63) u127 127)⟩,⟨⟨Z1461,(R (R Z6942 u70 70) u80 80),Z1461,Z1461⟩,⟨Z2656,(R (R Z7759 u28 28) u104 104),Z2656,Z2656⟩,Z3828,(R Z5222 u96 96)⟩⟩,⟨⟨⟨(R u90 Z485 90),(R (R Z5585 u63 63) u127 127),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z7158 u104 104),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u121 Z2963 121),(R (R Z4775 u76 76) u107 107)⟩,⟨⟨Z774,(R Z5759 u107 107),Z774,Z774⟩,⟨Z2207,(R Z7288 u116 116),Z2207,Z2207⟩,Z3388,Z4934⟩,⟨⟨Z1193,(R (R Z6495 u28 28) u88 88),Z1193,Z1193⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),(R Z7588 u28 28),(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127)⟩,Z3642,(R (R Z5106 u84 84) u107 107)⟩,⟨⟨Z1553,(R (R Z6991 u70 70) u88 88),Z1553,Z1553⟩,⟨Z2679,(R Z7796 u116 116),Z2679,Z2679⟩,Z3873,Z5262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5311 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z1666 1),(R Z7035 u70 70),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 (R u117 Z2800 117) 126),Z4215⟩,⟨⟨(R (R Z571 u4 4) u28 28),(R (R (R (R Z5624 u63 63) u96 96) u107 107) u127 127),(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,⟨(R u7 Z1981 7),(R Z7196 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3097 u28 28) u64 64),(R Z4857 u76 76)⟩,⟨⟨Z926,(R (R (R Z5795 u63 63) u107 107) u127 127),Z926,Z926⟩,⟨Z2310,(R (R Z7413 u28 28) u80 80),Z2310,Z2310⟩,Z3454,(R Z4984 u96 96)⟩,⟨⟨(R u90 (R u82 Z1328 82) 90),(R Z6898 u70 70),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u121 Z2541 121),(R (R Z7680 u104 104) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3715,(R (R (R Z5147 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z267,(R (R Z5472 u63 63) u127 127),Z267,Z267⟩,⟨(R u100 Z1740 100),(R Z7075 u80 80),(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2878,Z4665⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5711,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u57 Z2086 57),(R (R Z7246 u88 88) u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u62 Z3192 62),(R Z4883 u76 76)⟩,⟨⟨Z1023,(R (R Z5831 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u62 Z2354 62),(R (R Z7444 u28 28) u80 80),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3524,(R Z5021 u107 107)⟩,⟨⟨Z1377,(R Z6923 u70 70),Z1377,Z1377⟩,⟨(R u82 Z2605 82),(R (R Z7723 u88 88) u104 104),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3776,(R Z5181 u84 84)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z5515 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u100 (R u68 Z1848 68) 100),(R (R Z7132 u28 28) u104 104),(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,(R u57 Z2941 57),(R (R (R Z4750 u63 63) u76 76) u127 127)⟩,⟨⟨(R u7 Z707 7),Z5741,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z2161,Z7268,Z2161,Z2161⟩,Z3339,(R Z4910 u84 84)⟩,⟨⟨(R u82 Z1109 82),(R (R Z5867 u63 63) u127 127),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u126 Z2391 126),(R Z7475 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3596,(R Z5063 u84 84)⟩,⟨⟨Z1472,(R (R Z6961 u28 28) u70 70),Z1472,Z1472⟩,⟨(R Z2660 u116 116),Z7772,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3835,Z5233⟩⟩,⟨⟨⟨Z514,(R Z5600 u96 96),Z514,Z514⟩,⟨Z1928,(R Z7166 u104 104),Z1928,Z1928⟩,(R u62 (R u57 Z2971 57) 62),(R Z4782 u76 76)⟩,⟨⟨(R Z782 u8 8),(R (R Z5767 u63 63) u127 127),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨Z2243,(R (R Z7302 u80 80) u104 104),Z2243,Z2243⟩,Z3415,(R Z4953 u96 96)⟩,⟨⟨(R Z1205 u8 8),(R (R Z6527 u88 88) u116 116),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨Z2463,(R (R Z7592 u28 28) u104 104),Z2463,Z2463⟩,Z3649,(R (R Z5116 u84 84) u96 96)⟩,⟨⟨Z1558,(R Z7001 u70 70),Z1558,Z1558⟩,⟨(R u117 Z2755 117),(R Z7821 u116 116),(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3877,(R Z5268 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5430 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z1694 65),(R Z7042 u88 88),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z2809 126),Z4243⟩,⟨⟨Z615,(R Z5633 u96 96),Z615,Z615⟩,⟨(R u7 Z1990 7),(R (R Z7200 u80 80) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3116,(R Z4862 u76 76)⟩,⟨⟨Z943,(R Z5800 u107 107),Z943,Z943⟩,⟨Z2325,(R (R Z7429 u80 80) u104 104),Z2325,Z2325⟩,Z3471,(R Z4989 u96 96)⟩,⟨⟨(R Z1362 u28 28),(R Z6905 u70 70),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2548 121),(R (R Z7694 u28 28) u88 88),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3735,(R Z5155 u84 84)⟩⟩,⟨⟨⟨(R Z271 u8 8),Z5489,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u100 Z1749 100),(R (R Z7080 u80 80) u116 116),(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2890,(R (R Z4707 u63 63) u127 127)⟩,⟨⟨Z657,(R Z5718 u107 107),Z657,Z657⟩,⟨(R u121 Z2115 121),(R Z7253 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3202 126),(R (R (R Z4888 u63 63) u76 76) u127 127)⟩,⟨⟨Z1054,(R (R Z5842 u63 63) u127 127),Z1054,Z1054⟩,⟨(R u62 Z2362 62),(R (R Z7456 u80 80) u104 104),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3545,Z5030⟩,⟨⟨Z1387,(R Z6929 u70 70),Z1387,Z1387⟩,⟨Z2620,(R Z7733 u28 28),Z2620,Z2620⟩,Z3783,(R (R (R Z5186 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z431 65),(R (R Z5541 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1871,Z7141,Z1871,Z1871⟩,(R u57 Z2946 57),(R (R Z4758 u76 76) u84 84)⟩,⟨⟨(R u7 Z716 7),Z5750,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z2183 u122 122),(R Z7276 u116 116),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3375,(R (R (R Z4920 u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z1137 7),(R (R Z6059 u70 70) u88 88),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2402,(R (R Z7482 u80 80) u104 104),Z2402,Z2402⟩,Z3615,(R (R (R Z5072 u63 63) u84 84) u127 127)⟩,⟨⟨(R (R Z1496 u94 94) u125 125),(R Z6975 u70 70),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2664 u116 116),Z7779,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3859,(R Z5241 u96 96)⟩⟩,⟨⟨⟨Z519,(R Z5606 u96 96),Z519,Z519⟩,⟨Z1936,(R Z7173 u80 80),Z1936,Z1936⟩,(R u57 Z3022 57),(R Z4811 u76 76)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z5772,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z2249,(R Z7333 u28 28),Z2249,Z2249⟩,Z3428,(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),(R Z6885 u70 70),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2478 u64 64),(R Z7596 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3670,(R (R Z5121 u84 84) u96 96)⟩,⟨⟨(R Z1579 u63 63),(R (R Z7007 u70 70) u116 116),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u117 Z2764 117),(R Z7830 u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩,(R (R (R Z4047 u63 63) u76 76) u127 127),Z5275⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5296,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1614,(R Z7023 u70 70),Z1614,Z1614⟩,⟨Z2772,(R Z7838 u116 116),Z2772,Z2772⟩,(R Z4151 u84 84)⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R Z5611 u96 96),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨Z1949,Z7184,Z1949,Z1949⟩,(R u121 Z3048 121),(R (R Z4832 u76 76) u96 96)⟩,⟨⟨(R u65 Z853 65),(R (R Z5778 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2261,(R Z7381 u116 116),Z2261,Z2261⟩,Z3441,Z4973⟩,⟨⟨(R u121 Z1276 121),(R (R Z6891 u28 28) u70 70),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2504 u80 80) u104 104),Z7602,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,Z3691,(R Z5138 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5442 u63 63) u96 96) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z1703 65),Z7059,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2825,(R (R (R Z4467 u63 63) u96 96) u127 127)⟩,⟨⟨Z632,(R (R (R Z5642 u63 63) u96 96) u127 127),Z632,Z632⟩,⟨(R u7 Z1997 7),(R (R Z7238 u28 28) u88 88),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3123 u116 116) u122 122),(R (R Z4869 u76 76) u107 107)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z5810 u63 63) u107 107) u127 127),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R Z2342 u125 125),(R (R Z7437 u80 80) u88 88),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3503,Z5010⟩,⟨⟨Z1369,(R Z6911 u70 70),Z1369,Z1369⟩,⟨Z2572,(R Z7701 u88 88),Z2572,Z2572⟩,Z3756,(R Z5165 u84 84)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5500,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1787 u36 36),(R Z7119 u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R (R Z2927 u88 88) u104 104) u116 116),(R (R Z4738 u76 76) u96 96)⟩,⟨⟨Z678,Z5726,Z678,Z678⟩,⟨(R Z2131 u107 107),(R Z7260 u104 104),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u126 Z3304 126),(R Z4896 u76 76)⟩,⟨⟨Z1076,Z5854,Z1076,Z1076⟩,⟨(R u126 Z2377 126),(R (R Z7463 u80 80) u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3574,Z5039⟩,⟨⟨(R u90 Z1424 90),(R (R Z6939 u70 70) u80 80),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2651,(R (R Z7739 u28 28) u116 116),Z2651,Z2651⟩,Z3823,(R Z5209 u96 96)⟩⟩,⟨⟨⟨(R u90 Z472 90),Z5574,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u117 Z1903 117),(R Z7153 u104 104),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2957 121),(R (R Z4771 u76 76) u96 96)⟩,⟨⟨(R u7 Z725 7),(R Z5755 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z2194,(R (R Z7285 u104 104) u116 116),Z2194,Z2194⟩,Z3384,Z4930⟩,⟨⟨(R u7 Z1149 7),(R (R Z6307 u80 80) u88 88),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),(R Z7568 u28 28),(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,Z3620,(R (R (R Z5101 u63 63) u84 84) u127 127)⟩,⟨⟨(R u62 Z1515 62),(R (R (R Z6987 u70 70) u88 88) u104 104),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2673,(R (R Z7789 u104 104) u116 116),Z2673,Z2673⟩,Z3864,Z5258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5302 u63 63) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z7031 u70 70),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 Z2789 62),Z7850,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩,⟨⟨Z559,(R (R (R Z5616 u63 63) u96 96) u127 127),Z559,Z559⟩,⟨(R (R Z1973 u70 70) u104 104),(R (R Z7192 u28 28) u80 80),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,(R Z3092 u64 64),(R (R (R (R Z4837 u63 63) u76 76) u96 96) u127 127)⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z5786,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u100 Z2285 100),(R Z7393 u116 116),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3449,(R Z4981 u96 96)⟩,⟨⟨(R u90 (R u82 Z1316 82) 90),(R Z6895 u70 70),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u57 Z2509 57),(R Z7630 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3708,(R Z5143 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5463 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1729,(R Z7069 u80 80),Z1729,Z1729⟩,(R (R Z2851 u53 53) u63 63),(R (R (R Z4619 u63 63) u107 107) u127 127)⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R (R Z5652 u63 63) u96 96) u127 127),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R (R Z2055 u8 8) u36 36),(R (R Z7243 u88 88) u104 104),(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,(R u62 Z3182 62),(R (R Z4874 u76 76) u107 107)⟩,⟨⟨(R (R (R Z994 u4 4) u18 18) u28 28),(R (R Z5822 u63 63) u127 127),(R (R (R Z994 u4 4) u18 18) u28 28),(R (R (R Z994 u4 4) u18 18) u28 28)⟩,⟨(R Z2347 u125 125),(R (R Z7441 u80 80) u88 88),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3512,Z5016⟩,⟨⟨Z1374,(R Z6920 u70 70),Z1374,Z1374⟩,⟨(R Z2585 u18 18),(R Z7714 u88 88),(R Z2585 u18 18),(R Z2585 u18 18)⟩,Z3760,(R (R (R Z5177 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z5510 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u100 Z1794 100),(R Z7124 u88 88),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u57 Z2938 57),(R Z4746 u76 76)⟩,⟨⟨(R (R (R Z702 u70 70) u80 80) u94 94),Z5736,(R (R (R Z702 u70 70) u80 80) u94 94),(R (R (R Z702 u70 70) u80 80) u94 94)⟩,⟨Z2151,Z7264,Z2151,Z2151⟩,Z3333,(R (R (R Z4903 u63 63) u76 76) u127 127)⟩,⟨⟨Z1100,(R (R Z5861 u63 63) u127 127),Z1100,Z1100⟩,⟨(R u126 Z2386 126),(R Z7470 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3591,(R (R Z5050 u63 63) u127 127)⟩,⟨⟨Z1469,(R (R (R Z6944 u70 70) u80 80) u116 116),Z1469,Z1469⟩,⟨Z2657,(R (R (R Z7761 u28 28) u104 104) u116 116),Z2657,Z2657⟩,Z3829,Z5224⟩⟩,⟨⟨⟨(R (R Z488 u66 66) u76 76),(R (R Z5586 u63 63) u127 127),(R (R Z488 u66 66) u76 76),(R (R Z488 u66 66) u76 76)⟩,⟨Z1924,Z7159,Z1924,Z1924⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4777 u76 76)⟩,⟨⟨Z777,(R (R (R Z5760 u63 63) u107 107) u127 127),Z777,Z777⟩,⟨Z2212,(R Z7290 u116 116),Z2212,Z2212⟩,Z3390,Z4935⟩,⟨⟨Z1195,(R Z6497 u88 88),Z1195,Z1195⟩,⟨Z2454,(R Z7589 u28 28),Z2454,Z2454⟩,Z3644,(R Z5109 u84 84)⟩,⟨⟨Z1554,(R (R Z6992 u28 28) u70 70),Z1554,Z1554⟩,⟨Z2681,Z7804,Z2681,Z2681⟩,Z3874,Z5265⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5312 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z1672 1),(R (R Z7036 u70 70) u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 (R u117 Z2803 117) 126),Z4223⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R Z5625 u96 96),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R u7 Z1984 7),(R (R Z7197 u80 80) u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3103,(R (R (R Z4858 u63 63) u76 76) u127 127)⟩,⟨⟨Z938,(R Z5796 u107 107),Z938,Z938⟩,⟨Z2316,(R Z7414 u80 80),Z2316,Z2316⟩,Z3456,(R Z4985 u96 96)⟩,⟨⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z6899 u70 70) u116 116),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u121 Z2542 121),(R (R Z7688 u28 28) u88 88),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3716,(R (R Z5148 u84 84) u107 107)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z5479 u107 107),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u100 Z1741 100),(R Z7076 u80 80),(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2884,(R (R Z4671 u63 63) u127 127)⟩,⟨⟨Z652,Z5712,Z652,Z652⟩,⟨(R u57 Z2089 57),(R Z7247 u88 88),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 Z3193 62),(R Z4884 u76 76)⟩,⟨⟨Z1044,(R (R Z5836 u63 63) u127 127),Z1044,Z1044⟩,⟨(R u62 Z2356 62),(R (R Z7449 u28 28) u80 80),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3528,(R Z5022 u107 107)⟩,⟨⟨Z1378,(R Z6925 u70 70),Z1378,Z1378⟩,⟨(R (R Z2607 u116 116) u122 122),(R (R (R Z7725 u88 88) u104 104) u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3778,(R (R (R Z5182 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z427 65),(R Z5519 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u100 (R u68 Z1853 68) 100),(R (R Z7135 u28 28) u116 116),(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,(R u57 Z2942 57),(R (R Z4751 u76 76) u84 84)⟩,⟨⟨(R u7 Z710 7),(R (R Z5742 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z2162,(R Z7270 u116 116),Z2162,Z2162⟩,Z3341,(R Z4911 u84 84)⟩,⟨⟨(R (R (R Z1126 u70 70) u88 88) u94 94),(R (R Z5868 u63 63) u127 127),(R (R (R Z1126 u70 70) u88 88) u94 94),(R (R (R Z1126 u70 70) u88 88) u94 94)⟩,⟨(R u126 Z2393 126),(R Z7476 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3611,(R (R Z5064 u84 84) u107 107)⟩,⟨⟨Z1487,(R Z6962 u70 70),Z1487,Z1487⟩,⟨(R Z2661 u116 116),(R Z7774 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3840,(R (R Z5234 u63 63) u127 127)⟩⟩,⟨⟨⟨Z515,(R Z5602 u96 96),Z515,Z515⟩,⟨Z1930,Z7167,Z1930,Z1930⟩,Z3018,(R (R (R Z4783 u63 63) u76 76) u127 127)⟩,⟨⟨(R Z783 u8 8),Z5768,(R Z783 u8 8),(R Z783 u8 8)⟩,⟨Z2245,(R Z7303 u80 80),Z2245,Z2245⟩,Z3422,Z4955⟩,⟨⟨(R Z1207 u8 8),(R Z6533 u28 28),(R Z1207 u8 8),(R Z1207 u8 8)⟩,⟨Z2472,(R Z7593 u28 28),Z2472,Z2472⟩,Z3651,(R (R Z5117 u84 84) u96 96)⟩,⟨⟨Z1559,(R Z7003 u70 70),Z1559,Z1559⟩,⟨(R u117 Z2757 117),Z7822,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3878,Z5270⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z5432 u96 96),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u65 Z1695 65),Z7044,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2812 126),(R (R Z4249 u63 63) u127 127)⟩,⟨⟨Z620,(R Z5635 u96 96),Z620,Z620⟩,⟨(R u7 Z1992 7),(R Z7201 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3118 u116 116) u122 122),(R Z4863 u76 76)⟩,⟨⟨Z958,(R (R (R Z5801 u63 63) u107 107) u127 127),Z958,Z958⟩,⟨Z2332,(R Z7430 u80 80),Z2332,Z2332⟩,Z3472,(R (R (R Z4990 u63 63) u96 96) u127 127)⟩,⟨⟨(R Z1363 u28 28),(R (R Z6906 u70 70) u88 88),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z7695 u28 28) u88 88) u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3737,(R (R (R Z5156 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5493 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u100 Z1750 100),(R Z7096 u88 88),(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2897,(R (R Z4727 u63 63) u127 127)⟩,⟨⟨Z663,(R Z5719 u107 107),Z663,Z663⟩,⟨(R u121 Z2117 121),(R Z7254 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3207 126),(R Z4889 u76 76)⟩,⟨⟨(R u117 Z1056 117),(R (R Z5846 u63 63) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u62 Z2364 62),(R Z7457 u80 80),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3546,Z5033⟩,⟨⟨Z1389,(R (R Z6933 u70 70) u80 80),Z1389,Z1389⟩,⟨Z2623,(R Z7734 u28 28),Z2623,Z2623⟩,Z3789,(R Z5190 u84 84)⟩⟩,⟨⟨⟨Z436,(R (R Z5550 u63 63) u127 127),Z436,Z436⟩,⟨Z1893,Z7142,Z1893,Z1893⟩,(R u57 Z2947 57),(R (R Z4761 u76 76) u84 84)⟩,⟨⟨(R u7 Z719 7),(R (R Z5751 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z2185 u122 122),(R Z7278 u104 104),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3376,Z4923⟩,⟨⟨(R u7 Z1139 7),(R Z6111 u80 80),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2403,(R Z7483 u80 80),Z2403,Z2403⟩,Z3616,(R (R Z5089 u84 84) u96 96)⟩,⟨⟨(R (R Z1498 u94 94) u125 125),(R Z6979 u70 70),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2667,(R Z7780 u116 116),Z2667,Z2667⟩,Z3860,(R Z5242 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z5607 u63 63) u96 96) u127 127),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1937,(R Z7177 u88 88),Z1937,Z1937⟩,(R u57 Z3032 57),(R (R (R Z4812 u63 63) u76 76) u127 127)⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R Z5773 u63 63) u127 127),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z2252,Z7334,Z2252,Z2252⟩,Z3430,(R Z4966 u96 96)⟩,⟨⟨(R u121 (R u90 Z1268 90) 121),(R (R Z6886 u70 70) u80 80),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2480 u64 64),Z7597,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3672,(R (R Z5122 u84 84) u96 96)⟩,⟨⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R Z7016 u70 70),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7831,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z4055,(R (R Z5276 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5297 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z7024 u70 70),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 Z2783 62),(R (R Z7844 u104 104) u116 116),(R u62 Z2783 62),(R u62 Z2783 62)⟩,(R Z4177 u84 84)⟩,⟨⟨Z547,(R Z5612 u96 96),Z547,Z547⟩,⟨Z1955,(R Z7186 u116 116),Z1955,Z1955⟩,(R u121 Z3059 121),(R (R Z4833 u76 76) u96 96)⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z5780,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u100 Z2279 100),Z7384,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3443,Z4977⟩,⟨⟨(R u121 Z1277 121),(R Z6892 u70 70),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2505 u80 80) u104 104),(R Z7603 u116 116),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,Z3694,(R (R Z5139 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5457,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z1704 65),Z7061,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2848 u53 53),(R (R Z4549 u63 63) u127 127)⟩,⟨⟨Z635,(R (R (R Z5646 u63 63) u96 96) u127 127),Z635,Z635⟩,⟨Z2044,(R Z7239 u88 88),Z2044,Z2044⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4870 u76 76) u107 107)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5814 u107 107),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R Z2344 u125 125),(R (R Z7438 u80 80) u88 88),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3505,(R (R Z5011 u63 63) u127 127)⟩,⟨⟨Z1370,(R (R Z6912 u70 70) u104 104),Z1370,Z1370⟩,⟨Z2581,(R Z7702 u88 88),Z2581,Z2581⟩,Z3757,(R (R (R Z5171 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R Z5502 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1788 u36 36),(R Z7120 u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z2928 u88 88) u104 104),(R Z4741 u76 76)⟩,⟨⟨Z685,(R (R Z5731 u63 63) u127 127),Z685,Z685⟩,⟨Z2136,Z7261,Z2136,Z2136⟩,(R (R Z3315 u96 96) u127 127),(R (R (R Z4897 u63 63) u76 76) u127 127)⟩,⟨⟨Z1079,Z5855,Z1079,Z1079⟩,⟨(R u126 Z2380 126),(R Z7464 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3575,Z5040⟩,⟨⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z6940 u70 70) u80 80),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2652,(R (R Z7746 u28 28) u116 116),Z2652,Z2652⟩,Z3824,Z5211⟩⟩,⟨⟨⟨Z473,(R (R Z5576 u63 63) u127 127),Z473,Z473⟩,⟨(R u117 Z1905 117),Z7155,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2961 121),(R Z4773 u76 76)⟩,⟨⟨Z770,(R Z5756 u107 107),Z770,Z770⟩,⟨Z2196,(R Z7286 u104 104),Z2196,Z2196⟩,Z3385,Z4931⟩,⟨⟨Z1187,(R Z6335 u80 80),Z1187,Z1187⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R Z7578 u28 28) u88 88),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3632,(R Z5104 u84 84)⟩,⟨⟨(R u62 Z1516 62),(R (R Z6988 u70 70) u88 88),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2675,Z7791,Z2675,Z2675⟩,Z3866,(R Z5259 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5306 u63 63) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1659,(R (R Z7032 u70 70) u116 116),Z1659,Z1659⟩,⟨(R u62 Z2790 62),(R Z7851 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4199⟩,⟨⟨(R Z569 u28 28),(R (R Z5618 u96 96) u107 107),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1974 u70 70) u104 104),(R Z7193 u80 80),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,(R (R Z3093 u28 28) u64 64),(R Z4853 u76 76)⟩,⟨⟨(R (R u82 (R Z913 u66 66) 82) u84 84),(R (R Z5787 u63 63) u127 127),(R (R u82 (R Z913 u66 66) 82) u84 84),(R (R u82 (R Z913 u66 66) 82) u84 84)⟩,⟨(R (R Z2291 u76 76) u107 107),Z7394,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3451,(R (R Z4982 u96 96) u107 107)⟩,⟨⟨(R u90 Z1317 90),(R (R Z6896 u70 70) u104 104),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u121 Z2535 121),Z7631,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3710,(R Z5145 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5464 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1734 u36 36),(R (R Z7071 u80 80) u88 88),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u117 Z2852 117),(R (R Z4645 u63 63) u127 127)⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5708 u107 107),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R (R Z2056 u8 8) u36 36),(R Z7244 u88 88),(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,(R u62 Z3183 62),(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127)⟩,⟨⟨(R (R Z995 u4 4) u28 28),Z5825,(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨Z2348,(R (R (R Z7442 u80 80) u88 88) u116 116),Z2348,Z2348⟩,Z3515,Z5018⟩,⟨⟨Z1375,(R (R Z6921 u70 70) u88 88),Z1375,Z1375⟩,⟨(R Z2586 u18 18),(R Z7715 u88 88),(R Z2586 u18 18),(R Z2586 u18 18)⟩,Z3762,(R Z5178 u84 84)⟩⟩,⟨⟨⟨(R u65 Z421 65),(R Z5511 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R Z7126 u88 88) u116 116),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,(R u57 Z2939 57),(R Z4748 u76 76)⟩,⟨⟨(R (R Z703 u70 70) u94 94),(R (R Z5737 u63 63) u127 127),(R (R Z703 u70 70) u94 94),(R (R Z703 u70 70) u94 94)⟩,⟨Z2157,Z7266,Z2157,Z2157⟩,Z3335,(R Z4904 u84 84)⟩,⟨⟨(R Z1101 u18 18),(R (R Z5862 u63 63) u127 127),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u126 Z2388 126),(R (R Z7472 u80 80) u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3593,(R (R Z5055 u63 63) u127 127)⟩,⟨⟨Z1470,(R (R Z6945 u70 70) u80 80),Z1470,Z1470⟩,⟨Z2658,(R (R Z7764 u28 28) u116 116),Z2658,Z2658⟩,Z3830,Z5225⟩⟩,⟨⟨⟨Z493,(R Z5598 u96 96),Z493,Z493⟩,⟨Z1925,(R Z7163 u104 104),Z1925,Z1925⟩,(R u62 (R u57 Z2966 57) 62),(R Z4778 u76 76)⟩,⟨⟨(R Z779 u8 8),Z5762,(R Z779 u8 8),(R Z779 u8 8)⟩,⟨Z2213,(R Z7298 u80 80),Z2213,Z2213⟩,Z3412,(R (R Z4936 u63 63) u127 127)⟩,⟨⟨Z1197,(R (R Z6515 u88 88) u104 104),Z1197,Z1197⟩,⟨Z2459,(R Z7590 u28 28),Z2459,Z2459⟩,Z3645,(R Z5112 u84 84)⟩,⟨⟨Z1555,(R (R Z6995 u28 28) u70 70),Z1555,Z1555⟩,⟨Z2684,Z7812,Z2684,Z2684⟩,Z3875,Z5266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5418 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z1689 65),Z7037,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 (R u117 Z2806 117) 126),Z4227⟩,⟨⟨Z599,(R (R (R Z5631 u63 63) u96 96) u127 127),Z599,Z599⟩,⟨(R u7 Z1986 7),(R Z7198 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3104,(R (R Z4859 u76 76) u107 107)⟩,⟨⟨Z940,(R Z5797 u107 107),Z940,Z940⟩,⟨Z2318,(R Z7419 u80 80),Z2318,Z2318⟩,Z3469,(R Z4986 u96 96)⟩,⟨⟨Z1341,(R Z6900 u70 70),Z1341,Z1341⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z7692 u28 28) u88 88) u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3719,(R Z5150 u84 84)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R (R Z5480 u63 63) u107 107) u127 127),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1743,(R (R Z7077 u80 80) u104 104),Z1743,Z1743⟩,Z2885,(R (R Z4689 u63 63) u127 127)⟩,⟨⟨Z653,Z5714,Z653,Z653⟩,⟨(R u57 Z2095 57),(R Z7248 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R u62 Z3194 62) u64 64),(R Z4886 u76 76)⟩,⟨⟨(R Z1046 u53 53),(R (R Z5837 u63 63) u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u62 Z2358 62),(R (R (R Z7451 u28 28) u80 80) u116 116),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3531,(R Z5026 u107 107)⟩,⟨⟨Z1381,(R (R Z6927 u70 70) u104 104),Z1381,Z1381⟩,⟨Z2613,(R Z7727 u88 88),Z2613,Z2613⟩,Z3780,(R Z5184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z428 65),(R (R (R Z5520 u63 63) u96 96) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u100 (R u68 Z1859 68) 100),Z7137,(R u100 (R u68 Z1859 68) 100),(R u100 (R u68 Z1859 68) 100)⟩,(R u57 Z2943 57),(R (R (R Z4755 u76 76) u84 84) u96 96)⟩,⟨⟨(R u7 Z713 7),Z5744,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z2171,Z7274,Z2171,Z2171⟩,Z3372,(R Z4913 u84 84)⟩,⟨⟨(R u7 Z1132 7),(R (R Z5872 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u126 Z2394 126),(R (R Z7479 u80 80) u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3613,(R Z5067 u84 84)⟩,⟨⟨Z1490,(R Z6968 u70 70),Z1490,Z1490⟩,⟨(R Z2662 u116 116),(R Z7777 u104 104),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3854,(R Z5236 u96 96)⟩⟩,⟨⟨⟨Z517,(R Z5603 u96 96),Z517,Z517⟩,⟨Z1931,(R Z7168 u116 116),Z1931,Z1931⟩,(R u57 Z3020 57),(R Z4803 u76 76)⟩,⟨⟨(R u1 Z823 1),Z5769,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2246,(R (R Z7305 u80 80) u116 116),Z2246,Z2246⟩,Z3425,Z4960⟩,⟨⟨Z1235,(R Z6595 u116 116),Z1235,Z1235⟩,⟨(R Z2475 u64 64),(R Z7594 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3661,(R (R (R Z5118 u84 84) u96 96) u107 107)⟩,⟨⟨Z1574,(R (R Z7004 u70 70) u104 104),Z1574,Z1574⟩,⟨(R u117 Z2758 117),(R (R Z7825 u104 104) u116 116),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3879,Z5271⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5438 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z1698 65),(R Z7048 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z2813 126),(R (R Z4251 u63 63) u127 127)⟩,⟨⟨Z621,(R (R (R Z5637 u63 63) u96 96) u127 127),Z621,Z621⟩,⟨(R u7 Z1993 7),(R Z7217 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3119 u116 116) u122 122),(R Z4865 u76 76)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5805 u107 107),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z2334,(R (R (R Z7434 u28 28) u80 80) u88 88),Z2334,Z2334⟩,Z3475,Z5006⟩,⟨⟨(R Z1364 u28 28),(R (R Z6907 u28 28) u70 70),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7697 u88 88),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3738,(R (R Z5158 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5494,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u100 Z1752 100),(R Z7097 u28 28),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R Z2900 u64 64),(R (R Z4729 u63 63) u127 127)⟩,⟨⟨Z667,(R Z5722 u107 107),Z667,Z667⟩,⟨(R u121 Z2119 121),(R (R Z7255 u28 28) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z4891 u76 76)⟩,⟨⟨(R u117 Z1058 117),Z5850,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u62 Z2365 62),(R Z7458 u80 80),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3547,(R (R Z5035 u63 63) u127 127)⟩,⟨⟨Z1390,(R (R Z6934 u70 70) u80 80),Z1390,Z1390⟩,⟨Z2632,(R (R Z7736 u28 28) u104 104),Z2632,Z2632⟩,Z3795,(R (R (R Z5191 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z440,(R (R (R Z5558 u63 63) u107 107) u127 127),Z440,Z440⟩,⟨(R Z1894 u53 53),(R Z7143 u116 116),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u57 Z2948 57),(R (R Z4765 u76 76) u84 84)⟩,⟨⟨(R u7 Z720 7),(R (R Z5752 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z2186 u122 122),Z7279,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3378,(R Z4924 u96 96)⟩,⟨⟨(R u7 Z1141 7),(R Z6127 u88 88),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2405,(R (R Z7484 u80 80) u116 116),Z2405,Z2405⟩,Z3617,(R Z5095 u84 84)⟩,⟨⟨(R u62 Z1504 62),(R (R Z6983 u70 70) u88 88),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2668,Z7781,Z2668,Z2668⟩,Z3861,(R Z5244 u96 96)⟩⟩,⟨⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R Z5608 u96 96) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨Z1942,(R Z7178 u28 28),Z1942,Z1942⟩,(R u57 Z3033 57),(R (R (R Z4825 u63 63) u76 76) u127 127)⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z5774,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z2254,(R Z7349 u88 88),Z2254,Z2254⟩,Z3433,Z4968⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),(R Z6888 u70 70),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2486,Z7598,Z2486,Z2486⟩,Z3675,(R (R Z5124 u84 84) u96 96)⟩,⟨⟨(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R Z7019 u70 70),(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7833 u104 104),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,(R (R Z4119 u63 63) u127 127),(R Z5282 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5300,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R (R Z7029 u70 70) u104 104) u116 116),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u62 Z2786 62),(R Z7845 u104 104),(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R Z4179 u84 84)⟩,⟨⟨Z550,(R Z5614 u96 96),Z550,Z550⟩,⟨(R Z1971 u104 104),(R Z7189 u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R (R Z3069 u107 107) u127 127),(R (R Z4835 u76 76) u96 96)⟩,⟨⟨(R u82 Z897 82),Z5781,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z2280,(R (R Z7390 u104 104) u116 116),Z2280,Z2280⟩,Z3446,(R (R Z4978 u63 63) u127 127)⟩,⟨⟨(R u121 Z1279 121),(R Z6893 u70 70),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2506 u80 80) u104 104),Z7604,(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,Z3696,(R Z5141 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5458,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1706,(R Z7063 u104 104),Z1706,Z1706⟩,(R (R Z2849 u53 53) u63 63),(R (R Z4551 u63 63) u127 127)⟩,⟨⟨Z644,(R Z5650 u96 96),Z644,Z644⟩,⟨(R (R Z2052 u8 8) u36 36),(R Z7241 u88 88),(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4871 u76 76) u107 107)⟩,⟨⟨Z977,(R (R (R Z5815 u63 63) u107 107) u127 127),Z977,Z977⟩,⟨(R Z2345 u125 125),(R (R (R Z7439 u80 80) u88 88) u104 104),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3506,(R Z5012 u107 107)⟩,⟨⟨Z1372,(R Z6913 u70 70),Z1372,Z1372⟩,⟨(R Z2582 u18 18),(R (R Z7703 u88 88) u116 116),(R Z2582 u18 18),(R Z2582 u18 18)⟩,Z3758,(R Z5173 u84 84)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R Z5507 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1790 u36 36),(R Z7122 u88 88),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R (R (R Z2929 u88 88) u104 104) u116 116),(R (R Z4742 u76 76) u107 107)⟩,⟨⟨(R (R (R Z699 u70 70) u80 80) u94 94),Z5732,(R (R (R Z699 u70 70) u80 80) u94 94),(R (R (R Z699 u70 70) u80 80) u94 94)⟩,⟨Z2145,Z7262,Z2145,Z2145⟩,Z3326,(R Z4901 u76 76)⟩,⟨⟨(R Z1097 u18 18),(R (R Z5856 u63 63) u127 127),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u126 Z2382 126),(R Z7468 u80 80),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3579,(R (R Z5041 u63 63) u127 127)⟩,⟨⟨Z1447,(R (R (R Z6941 u70 70) u80 80) u104 104),Z1447,Z1447⟩,⟨Z2655,(R (R Z7752 u28 28) u116 116),Z2655,Z2655⟩,Z3825,(R (R Z5221 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u90 Z476 90),(R (R Z5580 u63 63) u127 127),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u117 Z1914 117),(R Z7156 u116 116),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2962 121),(R Z4774 u76 76)⟩,⟨⟨Z771,(R Z5758 u107 107),Z771,Z771⟩,⟨Z2198,Z7287,Z2198,Z2198⟩,Z3386,Z4932⟩,⟨⟨Z1191,(R (R Z6493 u28 28) u88 88),Z1191,Z1191⟩,⟨(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R Z7579 u88 88),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127)⟩,Z3635,(R Z5105 u84 84)⟩,⟨⟨(R u62 Z1520 62),(R (R (R Z6990 u70 70) u88 88) u116 116),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2677,(R Z7792 u116 116),Z2677,Z2677⟩,Z3868,Z5261⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5310,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z1663 1),(R Z7033 u70 70),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2792 62),(R Z7852 u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4211⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R (R Z5623 u96 96) u107 107),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨(R (R Z1976 u70 70) u104 104),(R Z7195 u80 80),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,(R (R Z3094 u28 28) u64 64),(R Z4856 u76 76)⟩,⟨⟨Z917,(R (R Z5788 u63 63) u127 127),Z917,Z917⟩,⟨Z2295,(R (R Z7412 u80 80) u88 88),Z2295,Z2295⟩,Z3452,(R Z4983 u96 96)⟩,⟨⟨(R u90 (R u82 Z1322 82) 90),(R Z6897 u70 70),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7671 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3713,(R Z5146 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5471,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u100 Z1739 100),(R Z7073 u80 80),(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R Z4647 u63 63) u127 127)⟩,⟨⟨(R Z650 u69 69),Z5710,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z2083,(R Z7245 u88 88),Z2083,Z2083⟩,(R u62 Z3191 62),(R (R (R Z4882 u63 63) u76 76) u127 127)⟩,⟨⟨(R (R (R Z996 u4 4) u18 18) u28 28),(R (R Z5827 u63 63) u127 127),(R (R (R Z996 u4 4) u18 18) u28 28),(R (R (R Z996 u4 4) u18 18) u28 28)⟩,⟨(R u62 Z2351 62),(R (R Z7443 u80 80) u88 88),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3519,(R (R Z5020 u63 63) u127 127)⟩,⟨⟨Z1376,(R (R Z6922 u28 28) u70 70),Z1376,Z1376⟩,⟨(R u82 Z2596 82),(R Z7719 u88 88),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3763,(R Z5180 u84 84)⟩⟩,⟨⟨⟨(R u65 Z422 65),(R (R Z5512 u96 96) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u100 Z1846 100),(R Z7128 u28 28),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u57 Z2940 57),(R Z4749 u76 76)⟩,⟨⟨(R (R (R Z704 u70 70) u80 80) u94 94),Z5740,(R (R (R Z704 u70 70) u80 80) u94 94),(R (R (R Z704 u70 70) u80 80) u94 94)⟩,⟨Z2159,(R Z7267 u104 104),Z2159,Z2159⟩,Z3337,(R (R Z4908 u84 84) u96 96)⟩,⟨⟨(R Z1102 u18 18),Z5866,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u126 Z2390 126),(R (R Z7474 u80 80) u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3594,(R (R Z5056 u63 63) u127 127)⟩,⟨⟨Z1471,(R (R Z6960 u70 70) u88 88),Z1471,Z1471⟩,⟨Z2659,(R (R Z7766 u28 28) u116 116),Z2659,Z2659⟩,Z3833,Z5229⟩⟩,⟨⟨⟨Z503,(R (R Z5599 u96 96) u107 107),Z503,Z503⟩,⟨Z1927,(R (R Z7165 u104 104) u116 116),Z1927,Z1927⟩,(R u62 (R u57 Z2970 57) 62),(R Z4781 u76 76)⟩,⟨⟨(R Z780 u8 8),Z5765,(R Z780 u8 8),(R Z780 u8 8)⟩,⟨Z2242,(R Z7300 u80 80),Z2242,Z2242⟩,Z3413,Z4952⟩,⟨⟨Z1200,(R Z6519 u88 88),Z1200,Z1200⟩,⟨Z2461,(R Z7591 u28 28),Z2461,Z2461⟩,Z3647,(R (R (R Z5114 u63 63) u84 84) u127 127)⟩,⟨⟨Z1556,(R (R (R Z6999 u28 28) u70 70) u116 116),Z1556,Z1556⟩,⟨(R Z2689 u36 36),Z7819,(R Z2689 u36 36),(R Z2689 u36 36)⟩,Z3876,(R (R Z5267 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5421,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z1692 65),(R Z7038 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 (R u117 Z2807 117) 126),Z4241⟩,⟨⟨Z609,(R Z5632 u96 96),Z609,Z609⟩,⟨(R u7 Z1987 7),(R Z7199 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3107,(R Z4861 u76 76)⟩,⟨⟨Z942,(R Z5799 u107 107),Z942,Z942⟩,⟨Z2320,(R (R Z7421 u80 80) u116 116),Z2320,Z2320⟩,Z3470,(R Z4988 u96 96)⟩,⟨⟨Z1358,(R (R Z6902 u70 70) u80 80),Z1358,Z1358⟩,⟨(R u121 Z2547 121),(R (R Z7693 u28 28) u88 88),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3733,(R Z5152 u84 84)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z5487 u63 63) u127 127),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1744,(R Z7078 u80 80),Z1744,Z1744⟩,Z2888,(R (R Z4691 u63 63) u127 127)⟩,⟨⟨Z654,(R (R Z5716 u63 63) u127 127),Z654,Z654⟩,⟨(R u57 Z2099 57),(R (R Z7252 u28 28) u104 104),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 Z3201 126),(R Z4887 u76 76)⟩,⟨⟨(R Z1049 u53 53),Z5841,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u62 Z2360 62),(R Z7455 u80 80),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3534,(R (R (R Z5028 u63 63) u107 107) u127 127)⟩,⟨⟨Z1386,(R Z6928 u70 70),Z1386,Z1386⟩,⟨Z2619,(R (R Z7728 u88 88) u116 116),Z2619,Z2619⟩,Z3782,(R Z5185 u84 84)⟩⟩,⟨⟨⟨(R u65 Z430 65),Z5536,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z7140 u104 104),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,(R u57 Z2945 57),(R (R Z4757 u76 76) u84 84)⟩,⟨⟨(R u7 Z714 7),(R (R Z5746 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z2177,Z7275,Z2177,Z2177⟩,Z3373,(R Z4914 u84 84)⟩,⟨⟨(R u7 Z1135 7),(R (R Z6043 u70 70) u80 80),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2401,(R (R (R Z7481 u80 80) u104 104) u116 116),Z2401,Z2401⟩,Z3614,(R Z5071 u84 84)⟩,⟨⟨(R (R Z1495 u94 94) u125 125),(R (R Z6972 u28 28) u70 70),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2663 u116 116),Z7778,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3858,(R Z5237 u96 96)⟩⟩,⟨⟨⟨Z518,(R Z5605 u96 96),Z518,Z518⟩,⟨Z1935,Z7169,Z1935,Z1935⟩,(R u57 Z3021 57),(R (R Z4804 u76 76) u107 107)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z5771,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z2248,(R Z7322 u28 28),Z2248,Z2248⟩,Z3427,Z4961⟩,⟨⟨(R u57 Z1248 57),(R Z6884 u70 70),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2477 u64 64),(R (R Z7595 u28 28) u116 116),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3663,(R (R Z5120 u84 84) u96 96)⟩,⟨⟨(R Z1578 u63 63),(R Z7005 u70 70),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u117 Z2761 117),(R Z7828 u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3881,Z5274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z5440 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z1700 65),Z7050,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2815 126),(R (R Z4367 u63 63) u127 127)⟩,⟨⟨Z625,(R Z5638 u96 96),Z625,Z625⟩,⟨(R u7 Z1995 7),Z7218,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3120 u122 122),(R Z4866 u76 76)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z5806 u63 63) u107 107) u127 127),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z2336,(R (R Z7435 u80 80) u88 88),Z2336,Z2336⟩,Z3500,Z5007⟩,⟨⟨(R Z1365 u28 28),(R Z6908 u70 70),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2560,(R Z7698 u88 88),Z2560,Z2560⟩,Z3739,(R (R Z5159 u84 84) u107 107)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u8 8),Z5496,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R Z1763 u66 66),Z7098,(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R Z2904 u64 64),(R (R Z4731 u63 63) u127 127)⟩,⟨⟨Z675,(R Z5723 u107 107),Z675,Z675⟩,⟨(R u121 Z2126 121),Z7258,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3301 126),(R (R (R Z4893 u63 63) u76 76) u127 127)⟩,⟨⟨(R u117 Z1067 117),(R (R Z5851 u63 63) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u62 Z2367 62),(R (R Z7459 u80 80) u116 116),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3550,Z5036⟩,⟨⟨Z1391,(R (R (R Z6935 u70 70) u80 80) u88 88),Z1391,Z1391⟩,⟨Z2635,(R Z7737 u28 28),Z2635,Z2635⟩,Z3818,(R (R (R Z5192 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z453,(R (R Z5565 u63 63) u127 127),Z453,Z453⟩,⟨(R Z1897 u53 53),(R Z7147 u104 104),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u121 Z2955 121),(R (R Z4766 u76 76) u84 84)⟩,⟨⟨(R u7 Z722 7),(R Z5753 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z2187 u122 122),(R Z7281 u116 116),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3380,Z4926⟩,⟨⟨(R u7 Z1143 7),(R Z6191 u88 88),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2423,(R Z7485 u80 80),Z2423,Z2423⟩,Z3618,(R Z5096 u84 84)⟩,⟨⟨(R u62 Z1509 62),(R (R Z6984 u70 70) u88 88),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2670,(R Z7787 u104 104),Z2670,Z2670⟩,Z3862,(R Z5245 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z5609 u96 96),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1943,Z7179,Z1943,Z1943⟩,(R u57 Z3034 57),(R (R Z4828 u76 76) u96 96)⟩,⟨⟨(R u65 Z849 65),Z5776,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2255,Z7366,Z2255,Z2255⟩,Z3437,Z4969⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),(R Z6889 u70 70),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2501 u104 104),(R Z7600 u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3689,(R (R Z5125 u84 84) u96 96)⟩,⟨⟨(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),(R (R Z7020 u70 70) u116 116),(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127)⟩,⟨(R (R u117 Z2769 117) u125 125),(R (R Z7835 u104 104) u116 116),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,(R Z4135 u84 84),(R (R (R Z5284 u63 63) u107 107) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22937 ok22937)
