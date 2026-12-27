import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s39440 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391851) (lf 10067337238) (lf 90117)) (node (lf 26940786663461) (lf 1053965465221333003) (lf 891813893100847152) (lf 26940786663461)) (node (lf 1646665) (lf 981879282806915112) (lf 1646665) (lf 1646665)) (node (lf 109412288176133265261609002) (lf 8633941019886220738618) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1155085) (lf 125351036649479) (lf 107761266884616) (lf 1155085)) (node (lf 4228243499) (lf 1035927976698888216) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 1053958868151468072) (lf 16040845519) (lf 16040845519)) (node (lf 132507192107185) (lf 954875284074168384) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14295474323) (lf 864785695783780396) (lf 891813891356016662) (lf 14295474323)) (node (lf 11437512780695877238806) (lf 1117019159478976536) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711950549) (lf 8043681230626878980140) (lf 16711950549) (lf 16711950549)) (node (lf 16577716415) (lf 8634058121173113978952) (lf 16577716415) (lf 16577716415))) (node (node (lf 1318945) (lf 1026926277485690944) (lf 7231871364596804927524) (lf 1318945)) (node (lf 1441187619047702560) (lf 1035933477881299008) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1585320401457348640) (lf 8043645207327418089526) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3473723) (lf 9150593983432754987092) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335443) (lf 3424627) (lf 11812167728) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 1117024658312331376) (lf 13154844740) (lf 90068884532267569981440010)) (node (lf 113813212455107) (lf 1053942375476805672) (lf 113813212455107) (lf 113813212455107)) (node (lf 7584194667) (lf 1008918479200059450) (lf 7584194667) (lf 7584194667))) (node (node (lf 1187979) (lf 100066028249142) (lf 828750301761896460) (lf 1187979)) (node (lf 62125695688745) (lf 112163071459352) (lf 62125695688745) (lf 62125695688745)) (node (lf 132506252353741) (lf 1053965465221333032) (lf 132506252353741) (lf 132506252353741)) (node (lf 811091) (lf 9150539929242110165056) (lf 811091) (lf 811091))) (node (node (lf 819742003734659206) (lf 837769595577647158) (lf 130851950936086) (lf 819742003734659206)) (node (lf 16711688377) (lf 131951865233448) (lf 16711688377) (lf 16711688377)) (node (lf 104576584816600607743361050) (lf 954857684774584364) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3383707) (lf 1008922878454530132) (lf 3383707) (lf 3383707))) (node (node (lf 864779649745649808) (lf 1026930675263766600) (lf 12349374500) (lf 864779649745649808)) (node (lf 5570617411) (lf 119860458913882) (lf 5570617411) (lf 5570617411)) (node (lf 7181475939) (lf 981896881167351862) (lf 7181475939) (lf 7181475939)) (node (lf 3162439) (lf 1026943867054456918) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 7231844327605877866504) (lf 13221601413)) (node (lf 33538393350187) (lf 94560953106456) (lf 108864805060676) (lf 33538393350187)) (node (lf 130306155323595) (lf 954868679756480552) (lf 130306155323595) (lf 130306155323595)) (node (lf 8855504637150434525356) (lf 1026922976333447226) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1140957193) (lf 125354795688036) (lf 104463000387596) (lf 1140957193)) (node (lf 864788446912544912) (lf 123158993305624) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5704933443) (lf 8043600165833586163756) (lf 5704933443) (lf 5704933443)) (node (lf 8121147447) (lf 8855446067257749012544) (lf 8121147447) (lf 8121147447))) (node (node (lf 6862900449933387776138) (lf 1026920779927552054) (lf 828753601639006240) (lf 6862900449933387776138)) (node (lf 102816283967642) (lf 837769596718497846) (lf 102816283967642) (lf 102816283967642)) (node (lf 6510321755) (lf 8412697176895033917484) (lf 6510321755) (lf 6510321755)) (node (lf 3408153) (lf 1080983771027472474) (lf 3408153) (lf 3408153))) (node (node (lf 15235080355) (lf 125358016913508) (lf 93469628776486) (lf 15235080355)) (node (lf 11953940559313576148996) (lf 123155772080214) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13134604257418382426148) (lf 1035927976699150390) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3539285) (lf 8486529214475047567450) (lf 3539285) (lf 3539285)))) (node (node (node (lf 79790579942186610048679940) (lf 100059182202887) (lf 7453232278088559411208) (lf 79790579942186610048679940)) (node (lf 130303739125925) (lf 864785690750451736) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465227) (lf 1080973869248479272) (lf 5436465227) (lf 5436465227)) (node (lf 16175194287) (lf 8855464078357723643962) (lf 16175194287) (lf 16175194287))) (node (node (lf 11879587985) (lf 119855827861544) (lf 7231862349700968775702) (lf 11879587985)) (node (lf 12550824099) (lf 128649974693912) (lf 12550824099) (lf 12550824099)) (node (lf 1531287651155091524) (lf 8855274919476792344620) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 16712122552) (lf 1035940077903855688) (lf 16712122552) (lf 16712122552))) (node (node (lf 6375612447) (lf 1026922978950807610) (lf 104464342564896) (lf 6375612447)) (node (lf 106115691405471) (lf 954865386053599290) (lf 106115691405471) (lf 106115691405471)) (node (lf 52232909938767) (lf 9150638997438796218412) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195179) (lf 1008922871206690900) (lf 3195179) (lf 3195179))) (node (node (lf 125905692565637) (lf 119855827861590) (lf 7674737338654227218470) (lf 125905692565637)) (node (lf 8412670172896167501956) (lf 1035953269090599012) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407143526599) (lf 8855464076158700388406) (lf 131407143526599) (lf 131407143526599)) (node (lf 3440993) (lf 9150639026026098540640) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1106053) (lf 3539307) (lf 10738376736) (lf 1106053)) (node (lf 1333091880732508196) (lf 1035953267949748324) (lf 104465416306736) (lf 1333091880732508196)) (node (lf 44535120437257) (lf 1053936877918584872) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407546245291) (lf 7822320309438543102010) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 112710479126669) (lf 126452897726488) (lf 122054918258696) (lf 112710479126669)) (node (lf 7449600047) (lf 864793387331960856) (lf 7449600047) (lf 7449600047)) (node (lf 12396716465226540187664) (lf 123151745466408) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507124990128) (lf 1026932878112227392) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1745029) (lf 954857688331354156) (lf 1071957876451164182) (lf 1745029)) (node (lf 105015777091735) (lf 94568469332008) (lf 105015777091735) (lf 105015777091735)) (node (lf 15034122440) (lf 8633977040986658373676) (lf 15034122440) (lf 15034122440)) (node (lf 16510599358) (lf 8486511190180933402696) (lf 16510599358) (lf 16510599358))) (node (node (lf 53330676293649) (lf 1080969472745799744) (lf 91270471270436) (lf 53330676293649)) (node (lf 106115691389105) (lf 112163609083976) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321437) (lf 8855301946572114755638) (lf 15101321437) (lf 15101321437)) (node (lf 3277119) (lf 9150611997831264501844) (lf 3277119) (lf 3277119)))) (node (node (node (lf 872488965) (lf 3252619) (lf 130854232744046) (lf 872488965)) (node (lf 129204227498147) (lf 102265050841112) (lf 13289062470) (lf 129204227498147)) (node (lf 129206375243971) (lf 900822184887795752) (lf 129206375243971) (lf 129206375243971)) (node (lf 7584194605) (lf 1080976073238118458) (lf 7584194605) (lf 7584194605))) (node (node (lf 1695889) (lf 109961632350215) (lf 7305658327697637818380) (lf 1695889)) (node (lf 35737416572945) (lf 1053947873035026456) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085524113) (lf 1080989262411497512) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023635) (lf 1035933474257289280) (lf 2023635) (lf 2023635))) (node (node (lf 153933775577096) (lf 112162400952374) (lf 6272640667264605274138) (lf 153933775577096)) (node (lf 34638710399003) (lf 864785696924631084) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610379350171) (lf 8486457131592242069548) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326217) (lf 1080980472492589140) (lf 3326217) (lf 3326217))) (node (node (lf 1008911880453062800) (lf 1117002667811340360) (lf 104464611000356) (lf 1008911880453062800)) (node (lf 14161584323) (lf 128656551936106) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 1053954475205410870) (lf 15504023779) (lf 15504023779)) (node (lf 3195211) (lf 1117018059967332438) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1105927) (lf 3539325) (lf 6493992579054663139336) (lf 1105927)) (node (lf 24741897609229) (lf 109955994943512) (lf 8191291226307494019142) (lf 24741897609229)) (node (lf 130305886871693) (lf 1026926274868150312) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856929839) (lf 8265123232001670463546) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 2214731785) (lf 94567328481320) (lf 6272586621870053474326) (lf 2214731785)) (node (lf 1080969475564880016) (lf 131955086458904) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 102157552558725185994768402) (lf 8855256905078282829868) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2040055) (lf 8855464081656258527296) (lf 2040055) (lf 2040055))) (node (node (lf 8043618172539877081226) (lf 1080963975187660854) (lf 8191102054232423186464) (lf 8043618172539877081226)) (node (lf 4362575917) (lf 954863187030343734) (lf 4362575917) (lf 4362575917)) (node (lf 14832853205) (lf 8412724198492798189612) (lf 14832853205) (lf 14832853205)) (node (lf 3162395) (lf 1053965471798083680) (lf 3162395) (lf 3162395))) (node (node (lf 1351717) (lf 136353133191288) (lf 7453277330577507614758) (lf 1351717)) (node (lf 125907840311491) (lf 131951865233494) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307497435301) (lf 8265123229802647207990) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490135) (lf 8634112174264247173210) (lf 3490135) (lf 3490135)))) (node (node (node (lf 900799099506311300) (lf 105557411430407) (lf 6494019600652427411464) (lf 900799099506311300)) (node (lf 130304007577741) (lf 94563771711512) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 119860458373160) (lf 5302214727) (lf 5302214727)) (node (lf 16040911055) (lf 8855491099955487916090) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812127763) (lf 125353654517800) (lf 6494001593950499291158) (lf 1812127763)) (node (lf 1466533) (lf 1035947767908483096) (lf 1466533) (lf 1466533)) (node (lf 14832804051) (lf 7822284272944942678060) (lf 14832804051) (lf 14832804051)) (node (lf 1007725) (lf 8043735289215570313288) (lf 1007725) (lf 1007725))) (node (node (lf 6375596055) (lf 1116994971498381370) (lf 8191237162221244547104) (lf 6375596055)) (node (lf 12953575583) (lf 1026922980091658298) (lf 12953575583) (lf 12953575583)) (node (lf 123710025195727) (lf 918836590779252790) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391789) (lf 1080980466318360660) (lf 3391789) (lf 3391789))) (node (node (lf 56628003282983) (lf 131950455947350) (lf 114360350015526) (lf 56628003282983)) (node (lf 56630687883331) (lf 1053968767111741542) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805726941351) (lf 9150620988537844842550) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375461) (lf 8855491123045232099428) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 101166210834470) (lf 1597573)) (node (lf 1400875) (lf 1053968765970890854) (lf 111062486171696) (lf 1400875)) (node (lf 13490512009) (lf 864791188308672552) (lf 13490512009) (lf 13490512009)) (node (lf 131407411765419) (lf 8412616119798322495546) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 112711552966797) (lf 131950724382744) (lf 6272568601973985820684) (lf 112711552966797)) (node (lf 16040468655) (lf 981886979388424216) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573325) (lf 1008926169741606952) (lf 123709085573325) (lf 123709085573325)) (node (lf 974965) (lf 1117004870659801152) (lf 974965) (lf 974965))) (node (node (lf 30238650343447) (lf 981879286095626284) (lf 7674728322658879438870) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 109961632350248) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354475966664) (lf 112161729462316) (lf 136354475966664) (lf 136354475966664)) (node (lf 3195139) (lf 9150611991234194735176) (lf 3195139) (lf 3195139))) (node (node (lf 10625756967207516176400) (lf 112163608944712) (lf 828759099465662500) (lf 10625756967207516176400)) (node (lf 106115624272048) (lf 1008916278163537992) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101321377) (lf 900819986804178998) (lf 15101321377) (lf 15101321377)) (node (lf 3440961) (lf 9150639019429028773972) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 5903633718300100444168) (lf 4630618117)) (node (lf 129205167022243) (lf 116558702215192) (lf 1071967774337515594) (lf 129205167022243)) (node (lf 129207314800843) (lf 981886979388424232) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726093) (lf 8265096210403906191418) (lf 15906726093) (lf 15906726093))) (node (node (lf 1302663) (lf 13691486343) (lf 7010528436916257636364) (lf 1302663)) (node (lf 91880723694654925561987088) (lf 981894675969933336) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8265082710607389065360) (lf 1117021358502264872) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1728691) (lf 8265123235300205346880) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957989897410068490) (lf 954863185889493046) (lf 96767358402586) (lf 85232590957989897410068490)) (node (lf 94905178115550791936065562) (lf 94568469676076) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245001371) (lf 981879282807259180) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326221) (lf 125358016594006) (lf 3326221) (lf 3326221))) (node (node (lf 3422871587) (lf 13691314262) (lf 7674737337554715590692) (lf 3422871587)) (node (lf 15235342531) (lf 981901277469032532) (lf 15235342531) (lf 15235342531)) (node (lf 15772475619) (lf 8265096208204882935862) (lf 15772475619) (lf 15772475619)) (node (lf 3244369) (lf 1080992560946430038) (lf 3244369) (lf 3244369)))) (node (node (node (lf 581639) (lf 123154362793995) (lf 7305649318299359805448) (lf 581639)) (node (lf 90673421238059478307651620) (lf 123151745089560) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121509793800333) (lf 112163608395816) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192090855) (lf 9150566947541339553850) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5436219409) (lf 105557411561479) (lf 7010483406417541988374) (lf 5436219409)) (node (lf 3691405331) (lf 1008922871206674456) (lf 3691405331) (lf 3691405331)) (node (lf 14698569923) (lf 918836590108164140) (lf 14698569923) (lf 14698569923)) (node (lf 2023607) (lf 8855491103254022799424) (lf 2023607) (lf 2023607))) (node (node (lf 14832345243) (lf 900822189384204346) (lf 96767761055776) (lf 14832345243)) (node (lf 35738356244527) (lf 1026920781068402742) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305037) (lf 9150593961442522431532) (lf 15101305037) (lf 15101305037)) (node (lf 3195173) (lf 1080989268585611364) (lf 3195173) (lf 3195173))) (node (node (lf 55528088969221) (lf 981901276328181844) (lf 999900283486847014) (lf 55528088969221)) (node (lf 125908377215173) (lf 1053962170041974874) (lf 125908377215173) (lf 125908377215173)) (node (lf 1062975421309026468) (lf 9150566945342316298294) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3473755) (lf 9150666044325327929434) (lf 3473755) (lf 3473755)))) (node (node (node (lf 106507) (lf 13691314200) (lf 891813890416492552) (lf 106507)) (node (lf 1062946280693907596) (lf 1053936877918584856) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027448519) (lf 128656551526440) (lf 14027448519) (lf 14027448519)) (node (lf 62129856716849) (lf 7822320312737077985344) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1466515) (lf 131950455947304) (lf 6494019608349008805910) (lf 1466515)) (node (lf 34638307680295) (lf 1053965465221333016) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832804037) (lf 8412580083304722071596) (lf 14832804037) (lf 14832804037)) (node (lf 893021) (lf 8855392028460266979400) (lf 893021) (lf 893021))) (node (node (lf 14966595743) (lf 112163071459339) (lf 108862389141536) (lf 14966595743)) (node (lf 12819292335) (lf 1116994972639232058) (lf 12819292335) (lf 12819292335)) (node (lf 15101321375) (lf 8412553067204515938358) (lf 15101321375) (lf 15101321375)) (node (lf 3211569) (lf 8486484175180238897236) (lf 3211569) (lf 3211569))) (node (node (lf 88859811084653856798556166) (lf 1080983766396960858) (lf 7010555475006696325162) (lf 88859811084653856798556166)) (node (lf 98531217821735768159698950) (lf 1117024659453182064) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720846502) (lf 7379562422871689527354) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3506533) (lf 9150666050922397696102) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 855777395541000234) (lf 1597575)) (node (lf 58827831894059) (lf 1080992562489983082) (lf 891817192172601406) (lf 58827831894059)) (node (lf 936859236700815496) (lf 981884780365135912) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1071986469458493610) (lf 9150485882748046737466) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7527046286980976582794) (lf 94568470110252) (lf 6051225687487578062860) (lf 7527046286980976582794)) (node (lf 12819226791) (lf 1053944574500093976) (lf 12819226791) (lf 12819226791)) (node (lf 132506252353743) (lf 1080983764853276712) (lf 132506252353743) (lf 132506252353743)) (node (lf 974899) (lf 8412670166292385923136) (lf 974899) (lf 974899))) (node (node (lf 819742003734659206) (lf 1053936879865249836) (lf 8191246163922941165590) (lf 819742003734659206)) (node (lf 9076653868811560468630) (lf 119857237147688) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398278171) (lf 1035940076024807468) (lf 51133398278171) (lf 51133398278171)) (node (lf 3449251) (lf 9150639012831959007304) (lf 3449251) (lf 3449251))) (node (node (lf 106113677893777) (lf 981894678989979720) (lf 7453277329477995986980) (lf 106113677893777)) (node (lf 4765294659) (lf 1080973872201597000) (lf 4765294659) (lf 4765294659)) (node (lf 15101206689) (lf 8855337975369133785142) (lf 15101206689) (lf 15101206689)) (node (lf 3547567) (lf 1035947767908483158) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 6272586614173472079880) (lf 11074084997)) (node (lf 8633913990596238000266) (lf 125354795368472) (lf 107764890763326) (lf 8633913990596238000266)) (node (lf 8634058124478226456714) (lf 1080966172666970152) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16175177901) (lf 8855392020763685584954) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695903) (lf 10470121558) (lf 96766418878476) (lf 1695903)) (node (lf 106114751766673) (lf 1080973869248479256) (lf 106114751766673) (lf 106114751766673)) (node (lf 8855446076609772716176) (lf 7379517379178834346028) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 958549) (lf 9150566950839874437184) (lf 958549) (lf 958549))) (node (node (lf 120407060603027) (lf 981884783653765174) (lf 6493992592248802672672) (lf 120407060603027)) (node (lf 102816351084699) (lf 1035922482765021228) (lf 102816351084699) (lf 102816351084699)) (node (lf 999920078253801626) (lf 1053936877918928940) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260687) (lf 1008926176989413466) (lf 3260687) (lf 3260687))) (node (node (lf 12013838499) (lf 123158993625184) (lf 114360215797796) (lf 12013838499)) (node (lf 1613893) (lf 1053958871507091540) (lf 1613893) (lf 1613893)) (node (lf 15772442787) (lf 8855392018564662329398) (lf 15772442787) (lf 15772442787)) (node (lf 3391829) (lf 8486511200076538052698) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1630343) (lf 2684551175) (lf 6272640657369000624136) (lf 1630343)) (node (lf 97318390292645) (lf 131948911853592) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 1008916274136809512) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194343) (lf 8855446063959214129210) (lf 16175194343) (lf 16175194343))) (node (node (lf 14026940557) (lf 13691314216) (lf 6125057705276382412822) (lf 14026940557)) (node (lf 1466515) (lf 1080980466318344216) (lf 1466515) (lf 1466515)) (node (lf 51132995625029) (lf 8264979109117012951084) (lf 51132995625029) (lf 51132995625029)) (node (lf 206716307161204) (lf 112163608510536) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 990879889489084556) (lf 102263910219834) (lf 909828290536620064) (lf 990879889489084556)) (node (lf 34638576148511) (lf 1116992773615976502) (lf 34638576148511) (lf 34638576148511)) (node (lf 14832738461) (lf 8634112148975479734316) (lf 14832738461) (lf 14832738461)) (node (lf 3408169) (lf 1117019165116268646) (lf 3408169) (lf 3408169))) (node (node (lf 125905692565667) (lf 1026937272601968724) (lf 7305793449980110340134) (lf 125905692565667)) (node (lf 7822338331541218279556) (lf 1035951070067343456) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029808136231) (lf 8855446061760190873654) (lf 61029808136231) (lf 61029808136231)) (node (lf 3318163) (lf 9150612004428334268512) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155211) (lf 9060401176) (lf 7231979435594699227144) (lf 1155211)) (node (lf 3288719399) (lf 900819985864507416) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 981901273039798312) (lf 14966972619) (lf 14966972619)) (node (lf 13577312605488510795824) (lf 8412616123096857378880) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161207443) (lf 819749699241558060) (lf 96767089967126) (lf 14161207443)) (node (lf 65424633159703) (lf 1080989262411497496) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104422856248672278) (lf 9150449846254446313516) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1941725) (lf 1080973869248593992) (lf 1941725) (lf 1941725))) (node (node (lf 12819095703) (lf 981890280943468608) (lf 6272640672762163413028) (lf 12819095703)) (node (lf 35738356260897) (lf 105563585953856) (lf 35738356260897) (lf 35738356260897)) (node (lf 1843297) (lf 7379562420672666271798) (lf 1843297) (lf 1843297)) (node (lf 3522871) (lf 8412724220483030745172) (lf 3522871) (lf 3522871))) (node (node (lf 1035923583015338118) (lf 1026943869671735392) (lf 12349423658) (lf 1035923583015338118)) (node (lf 927851487757353094) (lf 900814488306286632) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9076870067985174806694) (lf 8043645209526441345082) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424615) (lf 720658412006014998) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 286725) (lf 3441003) (lf 101165405528090) (lf 286725)) (node (lf 22542605918217) (lf 1080987064931844192) (lf 936849889374634032) (lf 22542605918217)) (node (lf 44535120453701) (lf 1008900880973791272) (lf 44535120453701) (lf 44535120453701)) (node (lf 109412288176133265261412394) (lf 8855301948771138011194) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9887652990688889487364) (lf 125353386082328) (lf 108860778528776) (lf 9887652990688889487364)) (node (lf 7449468971) (lf 1053942375476805656) (lf 7449468971) (lf 7449468971)) (node (lf 1712209) (lf 1080980466318344232) (lf 1712209) (lf 1712209)) (node (lf 132507191877809) (lf 112163071639616) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1745043) (lf 900814492534374444) (lf 936849887629803542) (lf 1745043)) (node (lf 11437512784544503480342) (lf 1080992560946429976) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16711852233) (lf 8265042159511796252716) (lf 16711852233) (lf 16711852233)) (node (lf 16040845503) (lf 8855419050058031251528) (lf 16040845503) (lf 16040845503))) (node (node (lf 35736342749209) (lf 1035933476472012864) (lf 7305658340891777351716) (lf 35736342749209)) (node (lf 11806208975238779502624) (lf 1053947876390813760) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 12986944728738600452128) (lf 8265006136212335362102) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3506491) (lf 8486529211176512684116) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597587) (lf 3473779) (lf 108864000188486) (lf 1597587)) (node (lf 102816082665643) (lf 10469310488) (lf 1071964475802632260) (lf 102816082665643)) (node (lf 120410416455883) (lf 1080963973643681832) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742821) (lf 1026932877709574202) (lf 7315742821) (lf 7315742821))) (node (node (lf 1187975) (lf 102265051504698) (lf 7231844329804901122060) (lf 1187975)) (node (lf 35737416605737) (lf 954868679756480536) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085556881) (lf 1080987063388209192) (lf 123709085556881) (lf 123709085556881)) (node (lf 811059) (lf 981890277923536960) (lf 811059) (lf 811059))) (node (node (lf 18143619768329) (lf 864791193073483830) (lf 7010483408616565243930) (lf 18143619768329)) (node (lf 136352328261814) (lf 136349911810088) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825607806998102042) (lf 8043735273822407524396) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178761) (lf 1026937276964044884) (lf 3178761) (lf 3178761))) (node (node (lf 1008894837821505680) (lf 1035937874518523976) (lf 7231979450987862016036) (lf 1008894837821505680)) (node (lf 6644359235) (lf 123158993797216) (lf 6644359235) (lf 6644359235)) (node (lf 6778806339) (lf 1008918478931623990) (lf 6778806339) (lf 6778806339)) (node (lf 3211591) (lf 1053965465221333078) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1351813) (lf 3441021) (lf 87970057289736) (lf 1351813)) (node (lf 26941055131661) (lf 100059182333976) (lf 8191291225207982391364) (lf 26941055131661)) (node (lf 121509793849541) (lf 105558888153128) (lf 121509793849541) (lf 121509793849541)) (node (lf 1957999) (lf 1053944574500323386) (lf 1957999) (lf 1957999))) (node (node (lf 2214731789) (lf 128653330571370) (lf 7674728317161321299980) (lf 2214731789)) (node (lf 1080969475564880044) (lf 125358016593944) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6107619411) (lf 8264961094718503436332) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 9150593972437638709312) (lf 7986798679) (lf 7986798679))) (node (node (lf 8043492070650799079562) (lf 1035927979182309430) (lf 7231871362397781671968) (lf 8043492070650799079562)) (node (lf 855786745484361882) (lf 864791194482769974) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241869909) (lf 8634058105779951190060) (lf 6241869909) (lf 6241869909)) (node (lf 3424537) (lf 1117012568046501978) (lf 3424537) (lf 3424537))) (node (node (lf 12013887651) (lf 128656551796842) (lf 828759099599880230) (lf 12013887651)) (node (lf 112713432342723) (lf 125354795368534) (lf 112713432342723) (lf 112713432342723)) (node (lf 107598678076771388835266596) (lf 1053942375477067830) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359063) (lf 8634103167064992415834) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79791760533807327459983364) (lf 100064618266648) (lf 7674593206973476683784) (lf 79791760533807327459983364)) (node (lf 130303739125901) (lf 900814488306286616) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465223) (lf 1117002666804314152) (lf 5436465223) (lf 5436465223)) (node (lf 16040943847) (lf 9150611983537613340730) (lf 16040943847) (lf 16040943847))) (node (node (lf 14027071633) (lf 123154362794024) (lf 7305649325995941199894) (lf 14027071633)) (node (lf 12550824083) (lf 131948912230424) (lf 12550824083) (lf 12550824083)) (node (lf 14832804051) (lf 9150422824656682041388) (lf 14832804051) (lf 14832804051)) (node (lf 1007723) (lf 1053954476413370440) (lf 1007723) (lf 1007723))) (node (node (lf 2080595991) (lf 1053944576715079738) (lf 7305793446681575456800) (lf 2080595991)) (node (lf 12953575611) (lf 102265051070522) (lf 12953575611) (lf 12953575611)) (node (lf 105784551419033653416149022) (lf 9150666019036560490540) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244331) (lf 1026937269984608340) (lf 3244331) (lf 3244331))) (node (node (lf 15369281669) (lf 123154362794070) (lf 8191246172719034187814) (lf 15369281669)) (node (lf 1630279) (lf 1053967667600113764) (lf 1630279) (lf 1630279)) (node (lf 131407143526567) (lf 9150611981338590085174) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490145) (lf 9150666047623862812768) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 10738425888) (lf 1138821)) (node (lf 1333088032240467976) (lf 1053967666190827620) (lf 7674728336952530599984) (lf 1333088032240467976)) (node (lf 13490512069) (lf 1080958476085461032) (lf 13490512069) (lf 13490512069)) (node (lf 130307900137643) (lf 900822185827434554) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 112711552868493) (lf 128651921014808) (lf 130851011411976) (lf 112711552868493)) (node (lf 11879702699) (lf 900822184887795736) (lf 11879702699) (lf 11879702699)) (node (lf 101553901350691461298454544) (lf 125351037157416) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1085498367919390896) (lf 1035940077366984768) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 116558702723204) (lf 94567060389932) (lf 7305766419586253045782) (lf 116558702723204)) (node (lf 135802102669479) (lf 100066027552808) (lf 135802102669479) (lf 135802102669479)) (node (lf 16644833492) (lf 8855337969871575646252) (lf 16644833492) (lf 16644833492)) (node (lf 15973728446) (lf 8634085142770878251080) (lf 15973728446) (lf 15973728446))) (node (node (lf 10625612834976808763408) (lf 1080969473014235200) (lf 6494019616045590200356) (lf 10625612834976808763408)) (node (lf 106115691389089) (lf 954873082634993736) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025212113) (lf 9150449851752004452406) (lf 123710025212113) (lf 123710025212113)) (node (lf 3350935) (lf 8634112170965712289876) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3375481) (lf 6051162634893771505672) (lf 2483101701)) (node (lf 129205167038635) (lf 105563585773592) (lf 1071965575314260038) (lf 129205167038635)) (node (lf 129207314784459) (lf 112162668757032) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315693613) (lf 1117004870257147962) (lf 7315693613) (lf 7315693613))) (node (node (lf 1302667) (lf 109961632866376) (lf 7453232280287582666764) (lf 1302667)) (node (lf 62126769446953) (lf 1080969471201902616) (lf 62126769446953) (lf 62126769446953)) (node (lf 132505178546321) (lf 1117018059967332392) (lf 132505178546321) (lf 132505178546321)) (node (lf 2023603) (lf 1053947873035206720) (lf 2023603) (lf 2023603))) (node (node (lf 1269787) (lf 112162400288779) (lf 6494019610548032061466) (lf 1269787)) (node (lf 34638576050203) (lf 900814493943660588) (lf 34638576050203) (lf 34638576050203)) (node (lf 121510733373595) (lf 8634031084182186917932) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178765) (lf 1117009269511618644) (lf 3178765) (lf 3178765))) (node (node (lf 2617548835) (lf 1117002668079775816) (lf 7305793448880598712356) (lf 2617548835)) (node (lf 15235326147) (lf 131955086819440) (lf 15235326147) (lf 15235326147)) (node (lf 15772459235) (lf 1080976072969682998) (lf 15772459235) (lf 15772459235)) (node (lf 3244363) (lf 1053968763756265558) (lf 3244363) (lf 3244363)))) (node (node (node (lf 73735) (lf 3383707) (lf 828752500516749320) (lf 73735)) (node (lf 33538124898317) (lf 13690535960) (lf 114362497499206) (lf 33538124898317)) (node (lf 114912724033677) (lf 1053947873035026472) (lf 114912724033677) (lf 114912724033677)) (node (lf 61030076833871) (lf 8412697184591615311930) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3288473609) (lf 100064618266664) (lf 7010456384819777716246) (lf 3288473609)) (node (lf 1080969475564863632) (lf 136353133035544) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14698586323) (lf 9150404810258172526636) (lf 14698586323) (lf 14698586323)) (node (lf 16712130791) (lf 9150611986836148224064) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805813403) (lf 1080963975456096310) (lf 91270202834976) (lf 10805813403)) (node (lf 1423172670715281452) (lf 100066027814966) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 14832853197) (lf 8486511174787770613804) (lf 14832853197) (lf 14832853197)) (node (lf 3277083) (lf 1080987069562355808) (lf 3277083) (lf 3277083))) (node (node (lf 55528088969251) (lf 116557292945492) (lf 7674638259462424887334) (lf 55528088969251)) (node (lf 125908377182403) (lf 136349911810134) (lf 125908377182403) (lf 125908377182403)) (node (lf 129757741859012) (lf 8412697182392592056374) (lf 129757741859012) (lf 129757741859012)) (node (lf 3359067) (lf 9150621008329054142554) (lf 3359067) (lf 3359067)))) (node (node (node (lf 900799099506311300) (lf 105562176487448) (lf 828759097586614280) (lf 900799099506311300)) (node (lf 130303739076749) (lf 981879282806915096) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731147) (lf 123158993305640) (lf 7449731147) (lf 7449731147)) (node (lf 16040911023) (lf 9150639005135377612858) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570256915) (lf 126452897726504) (lf 828753600967917590) (lf 5570256915)) (node (lf 1515685) (lf 1053962166686400536) (lf 1515685) (lf 1515685)) (node (lf 14295916741) (lf 864785692227010604) (lf 14295916741) (lf 14295916741)) (node (lf 1007709) (lf 8265096218100487585864) (lf 1007709) (lf 1007709))) (node (node (lf 10805829787) (lf 900825487650652224) (lf 107762877497376) (lf 10805829787)) (node (lf 12819325111) (lf 1035930179346415674) (lf 12819325111) (lf 12819325111)) (node (lf 15101321435) (lf 7822257256844736544822) (lf 15101321435) (lf 15101321435)) (node (lf 3457325) (lf 1117009263874195540) (lf 3457325) (lf 3457325))) (node (node (lf 56628540153895) (lf 131950724382806) (lf 122056931524646) (lf 56628540153895)) (node (lf 56630687948871) (lf 1117019161895043174) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143297191) (lf 8855491097756464660534) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391845) (lf 9150639028225121796196) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1138823) (lf 3408241) (lf 11141029926) (lf 1138823)) (node (lf 32438747504683) (lf 1080990363735162982) (lf 114361021104176) (lf 32438747504683)) (node (lf 14027399365) (lf 900819985864507432) (lf 14027399365) (lf 14027399365)) (node (lf 129207851638955) (lf 8486403096093294919738) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 6346382602072256233604) (lf 136348502523928) (lf 6493929530858903093260) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 1008908577555300376) (lf 11745452199) (lf 11745452199)) (node (lf 132505178595533) (lf 1026940568519524392) (lf 132505178595533) (lf 132505178595533)) (node (lf 1007735) (lf 954868679890862144) (lf 1007735) (lf 1007735))) (node (node (lf 47830836387863) (lf 1008900883591462956) (lf 8191237156723686408214) (lf 47830836387863)) (node (lf 9076653869361651925142) (lf 13691486248) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 981896880496263212) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 8855473093253559795784) (lf 3227907) (lf 3227907))) (node (node (lf 106113677910173) (lf 954873081225707592) (lf 7010555471708161441828) (lf 106113677910173)) (node (lf 106115624272032) (lf 1026930676673052744) (lf 106115624272032) (lf 106115624272032)) (node (lf 123710025113761) (lf 8043681236124437119030) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473729) (lf 9150666041026793046100) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630814725) (lf 3473785) (lf 828744803935240200) (lf 4630814725)) (node (lf 6862972516324592599178) (lf 10469687320) (lf 13960151120) (lf 6862972516324592599178)) (node (lf 129207314768067) (lf 1008908577555300392) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906726061) (lf 8412670162993851039802) (lf 15906726061) (lf 15906726061))) (node (node (lf 1433735) (lf 13691486347) (lf 93467883945996) (lf 1433735)) (node (lf 106114751783085) (lf 1026930672914726936) (lf 106114751783085) (lf 106114751783085)) (node (lf 8855378520966094717072) (lf 1117024657037197352) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 135255098540210) (lf 8412697187890150195264) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 102815008792731) (lf 100064618528822) (lf 909828290133966874) (lf 102815008792731)) (node (lf 105015911276715) (lf 981879287236476972) (lf 105015911276715) (lf 105015911276715)) (node (lf 120410684874907) (lf 1008900880974135340) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162383) (lf 126457528238166) (lf 3162383) (lf 3162383))) (node (node (lf 6644097059) (lf 119860458741850) (lf 8191246171619522560036) (lf 6644097059)) (node (lf 14161633475) (lf 1008922875233304660) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 8412670160794827784246) (lf 15504007363) (lf 15504007363)) (node (lf 3342673) (lf 1117021358502264918) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1122439) (lf 136348502523915) (lf 7674584199774221926408) (lf 1122439)) (node (lf 90673421184014633310388236) (lf 125351036780568) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130305886822541) (lf 954873077803057192) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194347) (lf 8412724206189379584058) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731940489) (lf 105562176487464) (lf 7231844335302459260950) (lf 9731940489)) (node (lf 1499315) (lf 1026937269984591896) (lf 1499315) (lf 1499315)) (node (lf 14698569875) (lf 7822257251347178405932) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 9150639008433912496192) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805813389) (lf 112162669420602) (lf 855785095008075808) (lf 10805813389)) (node (lf 35738356244511) (lf 1035927980323160118) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101304989) (lf 8634103141776224976940) (lf 15101304989) (lf 15101304989)) (node (lf 3162407) (lf 1117018065604640868) (lf 3162407) (lf 3162407))) (node (node (lf 55528357404677) (lf 1008922873824018516) (lf 12349390886) (lf 55528357404677)) (node (lf 125907571875973) (lf 1080983767806247002) (lf 125907571875973) (lf 125907571875973)) (node (lf 129757741613220) (lf 8412724203990356328502) (lf 129757741613220) (lf 129757741613220)) (node (lf 3490139) (lf 8486529217773582450784) (lf 3490139) (lf 3490139)))) (node (node (node (lf 221195) (lf 13691346968) (lf 936849886690279432) (lf 221195)) (node (lf 1062944631225090188) (lf 1080958476085461016) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966989007) (lf 131955086458920) (lf 14966989007) (lf 14966989007)) (node (lf 62129722499121) (lf 900825484362317888) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1728659) (lf 131950724382760) (lf 828755799991205910) (lf 1728659)) (node (lf 34638307680279) (lf 1080987063388209176) (lf 34638307680279) (lf 34638307680279)) (node (lf 47834326425623) (lf 8486367059599694495788) (lf 47834326425623) (lf 47834326425623)) (node (lf 892989) (lf 9150539933640156676168) (lf 892989) (lf 892989))) (node (node (lf 10671579287) (lf 954868683179196480) (lf 7674755349754201849888) (lf 10671579287)) (node (lf 12819292319) (lf 900825489059938368) (lf 12819292319) (lf 12819292319)) (node (lf 14967070927) (lf 8633913996089433210934) (lf 14967070927) (lf 14967070927)) (node (lf 3359031) (lf 8634058127770183745620) (lf 3359031) (lf 3359031))) (node (node (lf 127005875298467) (lf 1117012563415990362) (lf 96768432144426) (lf 127005875298467)) (node (lf 113812943986883) (lf 819749693805658152) (lf 113812943986883) (lf 113812943986883)) (node (lf 1071983720075411622) (lf 918839889582620730) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3539301) (lf 9150666053121420951658) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1204363) (lf 3539313) (lf 101166881923120) (lf 1204363)) (node (lf 58827831861283) (lf 1117021359509012586) (lf 12752191550) (lf 58827831861283)) (node (lf 1663051) (lf 1008906378532012072) (lf 1663051) (lf 1663051)) (node (lf 1062978719843958954) (lf 954875283671515194) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 7527046286980775231620) (lf 100066027552775) (lf 6272586616372495335436) (lf 7527046286980775231620)) (node (lf 16040452263) (lf 1080966172666970136) (lf 16040452263) (lf 16040452263)) (node (lf 123709085556937) (lf 1117012562409111592) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007715) (lf 8486457142587358347328) (lf 1007715) (lf 1007715))) (node (node (lf 86871553228934) (lf 1080958477897957420) (lf 108861718052886) (lf 86871553228934)) (node (lf 12953526455) (lf 123155772080168) (lf 12953526455) (lf 12953526455)) (node (lf 51133398212635) (lf 1053954474534322220) (lf 51133398212635) (lf 51133398212635)) (node (lf 3482023) (lf 9150666034429723279432) (lf 3482023) (lf 3482023))) (node (node (lf 123705863938193) (lf 981894675969933323) (lf 96768029491236) (lf 123705863938193)) (node (lf 5033730115) (lf 1117002669220626504) (lf 5033730115) (lf 5033730115)) (node (lf 1013431976714698912) (lf 9150485880549023481910) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3178821) (lf 1053962166686400598) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 6051252706886319079432) (lf 13221568645)) (node (lf 8633913991695749628042) (lf 126454307012632) (lf 108864402407486) (lf 8633913991695749628042)) (node (lf 8634058124478159274122) (lf 1116994970222805032) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906676941) (lf 9150539925943575281722) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695919) (lf 119857237549146) (lf 936849886958714892) (lf 1695919)) (node (lf 132504104607917) (lf 116561923440664) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728595) (lf 918834391084875820) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 8412724209487914467392) (lf 2023543) (lf 2023543))) (node (node (lf 120409073885339) (lf 1008906381149601846) (lf 90170691190816) (lf 120409073885339)) (node (lf 104466155454634) (lf 1053936881274535980) (lf 104466155454634) (lf 104466155454634)) (node (lf 990912328639266970) (lf 1080958476085805100) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293455) (lf 1026940575498928218) (lf 3293455) (lf 3293455))) (node (node (lf 15235063971) (lf 123158993305611) (lf 122056797306916) (lf 15235063971)) (node (lf 55531042021443) (lf 1080980469271363668) (lf 55531042021443) (lf 55531042021443)) (node (lf 8634112179769926238370) (lf 9150539923744552026166) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3424597) (lf 8634085152666482901082) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122313) (lf 9060024344) (lf 828753600028393480) (lf 1122313)) (node (lf 97318390292621) (lf 136347495235608) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 1026930672914726952) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192058063) (lf 9150593969139103825978) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10805715081) (lf 116557292929064) (lf 6272631657866327261206) (lf 10805715081)) (node (lf 12550856883) (lf 1117009263874179096) (lf 12550856883) (lf 12550856883)) (node (lf 12544308438262509879364) (lf 8412553061706957799468) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 206716307161204) (lf 981896882375311432) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 2214846491) (lf 981886982677020730) (lf 936849888300892192) (lf 2214846491)) (node (lf 11732412989545260630046) (lf 864793393506025530) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8265136760400524181660) (lf 8855473077860397006892) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3424553) (lf 1080992567120494698) (lf 3424553) (lf 3424553))) (node (node (lf 15369281699) (lf 1053958870097805396) (lf 7674728331454972461094) (lf 15369281699)) (node (lf 8412634141899923931268) (lf 1053965468576858208) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13208400242012121219142) (lf 9150593966940080570422) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342687) (lf 8855473106447699329120) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1269899) (lf 119855827861528) (lf 104462731952136) (lf 1269899)) (node (lf 4228259887) (lf 112162400288792) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 1008922871206674472) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792661942320) (lf 8633977051981774651456) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 12013756563) (lf 819749699509993516) (lf 8781442895090918227990) (lf 12013756563)) (node (lf 11437260579116744491030) (lf 1117018059967332376) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12618104419007622332438) (lf 918844286689673260) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1933532) (lf 8265123239698251857992) (lf 1933532) (lf 1933532))) (node (node (lf 14966579351) (lf 1008911876090232839) (lf 6494001601647080685604) (lf 14966579351)) (node (lf 35738356162593) (lf 981890282352754752) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332689952801) (lf 918839889314185270) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359035) (lf 8486511196778003169364) (lf 3359035) (lf 3359035))) (node (node (lf 1035927981061849222) (lf 1035951068658057312) (lf 104465013653546) (lf 1035927981061849222)) (node (lf 1035937878814244998) (lf 112161729118248) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925227) (lf 8265006138411358617658) (lf 1925227) (lf 1925227)) (node (lf 3457383) (lf 792716005641420822) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 548883) (lf 3457387) (lf 792721503199559712) (lf 548883)) (node (lf 26940786663433) (lf 1117015861950873696) (lf 12349472816) (lf 26940786663433)) (node (lf 40136939708425) (lf 1026915279751708712) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288167125515646877738) (lf 9150449853951027707962) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1206973497100812292) (lf 125351036649483) (lf 8191291192222633558024) (lf 1206973497100812292)) (node (lf 4228243495) (lf 1080963973643681816) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192777) (lf 1117009263874179112) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057660081) (lf 981896881838440512) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1286277) (lf 112161729896492) (lf 999900282413105174) (lf 1286277)) (node (lf 105015777091763) (lf 1117021358502264856) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711950537) (lf 8412616112101741101100) (lf 16711950537) (lf 16711950537)) (node (lf 16510730462) (lf 9150566955237920948296) (lf 16510730462) (lf 16510730462))) (node (node (lf 35736342700049) (lf 1053947874981527616) (lf 7453232293481722200100) (lf 35736342700049)) (node (lf 1441187619047604256) (lf 1080969474155085888) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1585320401457250336) (lf 8412580088802280210486) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522875) (lf 8634103163766457532500) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597603) (lf 3506547) (lf 1507445) (lf 1597603)) (node (lf 129204361732267) (lf 94568469331992) (lf 936857586492899398) (lf 129204361732267)) (node (lf 129206509478091) (lf 1116992771199516712) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315742765) (lf 1035940076964331578) (lf 7315742765) (lf 7315742765))) (node (node (lf 1302673) (lf 105563586355264) (lf 7010501415318493364236) (lf 1302673)) (node (lf 62125695672361) (lf 1008911876090232856) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178579089) (lf 1117015860944044072) (lf 132505178579089) (lf 132505178579089)) (node (lf 111830139851395718072385586) (lf 1008911876090413120) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 153933775577110) (lf 864791193341919286) (lf 6272631660065350516762) (lf 153933775577110)) (node (lf 1531963) (lf 819749700650844204) (lf 1531963) (lf 1531963)) (node (lf 122610379350227) (lf 8265096202707324796972) (lf 122610379350227) (lf 122610379350227)) (node (lf 3211529) (lf 1035944476218802260) (lf 3211529) (lf 3211529))) (node (node (lf 1008911880453079196) (lf 1053952273028038728) (lf 7305766427282834440228) (lf 1008911880453079196)) (node (lf 13356277955) (lf 125358017052772) (lf 13356277955) (lf 13356277955)) (node (lf 7181492323) (lf 1026932877441138742) (lf 7181492323) (lf 7181492323)) (node (lf 3227975) (lf 1035953265466703958) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1613957) (lf 3473789) (lf 6125057697579801018376) (lf 1613957)) (node (lf 59926672416811) (lf 102258474024984) (lf 114362363281476) (lf 59926672416811)) (node (lf 130305886871749) (lf 981890277923356712) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856929895) (lf 1080966172667199546) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288473613) (lf 131951865454704) (lf 108861046964236) (lf 3288473613)) (node (lf 1080961229026328720) (lf 126457528238104) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5839151171) (lf 8412535047308448284716) (lf 5839151171) (lf 5839151171)) (node (lf 7986798647) (lf 8486529200181396406336) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043618172539944263818) (lf 1053942377423388726) (lf 7305658338692754096160) (lf 8043618172539944263818)) (node (lf 4362575931) (lf 900819991501799478) (lf 4362575931) (lf 4362575931)) (node (lf 6510321749) (lf 8855419034664868462636) (lf 6510321749) (lf 6510321749)) (node (lf 3490073) (lf 1026943874033811552) (lf 3490073) (lf 3490073))) (node (node (lf 15235113123) (lf 131955086680176) (lf 7231916401692590342182) (lf 15235113123)) (node (lf 117111478853827) (lf 126454307012694) (lf 117111478853827) (lf 117111478853827)) (node (lf 13134604257418382180388) (lf 1080963973643943990) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3408215) (lf 8855464095949909688410) (lf 3408215) (lf 3408215)))) (node (node (node (lf 79791760605864921497911300) (lf 100059182202891) (lf 8191102041038283653128) (lf 79791760605864921497911300)) (node (lf 97318390243469) (lf 112161729118232) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 116561923440680) (lf 6376005711) (lf 6376005711)) (node (lf 16040943823) (lf 8634112156672061128762) (lf 16040943823) (lf 16040943823))) (node (node (lf 14027202705) (lf 123154631229480) (lf 90170020102166) (lf 14027202705)) (node (lf 12416606373) (lf 1008926169741606936) (lf 12416606373) (lf 12416606373)) (node (lf 1745107) (lf 7379562415175108132908) (lf 1745107) (lf 1745107)) (node (lf 1007707) (lf 1080976074177642568) (lf 1007707) (lf 1007707))) (node (node (lf 4228112411) (lf 1080966174479351866) (lf 7453367399271520305184) (lf 4228112411)) (node (lf 12953575607) (lf 981886983817871418) (lf 12953575607) (lf 12953575607)) (node (lf 12913153249393756454942) (lf 7084387493895012302902) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260715) (lf 1035944469373567060) (lf 3260715) (lf 3260715))) (node (node (lf 1026915284114751620) (lf 125353386082390) (lf 108862791794726) (lf 1026915284114751620)) (node (lf 56630151028807) (lf 1080989265364385892) (lf 56630151028807) (lf 56630151028807)) (node (lf 127008828350631) (lf 8634112154473037873206) (lf 127008828350631) (lf 127008828350631)) (node (lf 3514795) (lf 8855473108646722584676) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 101166076616740) (lf 1204357)) (node (lf 1333091880732508168) (lf 1080989263955099748) (lf 107763951239216) (lf 1333091880732508168)) (node (lf 14027399367) (lf 1116987273641295912) (lf 14027399367) (lf 14027399367)) (node (lf 131407411962059) (lf 8043681238323460374586) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112710479093893) (lf 128652189450264) (lf 6051207673089068548108) (lf 112710479093893)) (node (lf 11879702695) (lf 112162668757016) (lf 11879702695) (lf 11879702695)) (node (lf 12396716473473078722576) (lf 131948912230440) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507124760752) (lf 1053954475876499520) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1237015) (lf 94567328825388) (lf 104463671476246) (lf 1237015)) (node (lf 105015642841255) (lf 102265050841128) (lf 105015642841255) (lf 105015642841255)) (node (lf 16644735176) (lf 9150485875051465343020) (lf 16644735176) (lf 16644735176)) (node (lf 135255903944894) (lf 8634103157169387765832) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 10625756950164884619280) (lf 1116998269764829248) (lf 7010528450110397169700) (lf 10625756950164884619280)) (node (lf 106115691323553) (lf 109961632464968) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025212065) (lf 918844287360761910) (lf 123710025212065) (lf 123710025212065)) (node (lf 3375425) (lf 9150621005030519259220) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 3408249) (lf 6124949611188743929864) (lf 4630585349)) (node (lf 129204361715875) (lf 109961632350232) (lf 936859785516154954) (lf 129204361715875)) (node (lf 120410416439491) (lf 954865381221548072) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175177963) (lf 954865381355978810) (lf 16175177963) (lf 16175177963))) (node (node (lf 1433739) (lf 109961632350219) (lf 8191102043237306908684) (lf 1433739)) (node (lf 62125695639569) (lf 1116998268757737496) (lf 62125695639569) (lf 62125695639569)) (node (lf 132506252353681) (lf 1117019159478976552) (lf 132506252353681) (lf 132506252353681)) (node (lf 1859795) (lf 1080969471202082880) (lf 1859795) (lf 1859795))) (node (node (lf 10404224882845061103626) (lf 112162400985142) (lf 828755800259641370) (lf 10404224882845061103626)) (node (lf 94905178124558541550665770) (lf 112161730035756) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610245066955) (lf 8855392013067104190508) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 119860458373206) (lf 3195149) (lf 3195149))) (node (node (lf 2885984291) (lf 116561923858516) (lf 7674728330355460833316) (lf 2885984291)) (node (lf 13624729795) (lf 136353133330552) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 1117004869988712502) (lf 15369789635) (lf 15369789635)) (node (lf 3178833) (lf 1080990361923141718) (lf 3178833) (lf 3178833)))) (node (node (node (lf 188423) (lf 116557292929035) (lf 7010501413119470108680) (lf 188423)) (node (lf 33538393350181) (lf 116553870016536) (lf 122059079008326) (lf 33538393350181)) (node (lf 121510062301325) (lf 1080969471201902632) (lf 121510062301325) (lf 121510062301325)) (node (lf 13503521126143398363182) (lf 8634058113476532584506) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 5435957257) (lf 100064886702120) (lf 84672461881366) (lf 5435957257)) (node (lf 1466419) (lf 116554004594712) (lf 1466419) (lf 1466419)) (node (lf 14295916739) (lf 7084387488397454164012) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 8855473088855513284672) (lf 16712130743) (lf 16712130743))) (node (node (lf 88521223397517) (lf 1116992772206690358) (lf 93469226123296) (lf 88521223397517)) (node (lf 1564735) (lf 981884784794615862) (lf 1564735) (lf 1564735)) (node (lf 14832853149) (lf 8634085127377715462188) (lf 14832853149) (lf 14832853149)) (node (lf 3178785) (lf 1117015866581385312) (lf 3178785) (lf 3178785))) (node (node (lf 24741763391493) (lf 116557561380948) (lf 96768163708966) (lf 24741763391493)) (node (lf 117111747322053) (lf 1008926173768187994) (lf 117111747322053) (lf 117111747322053)) (node (lf 129757741858980) (lf 8634058111277509328950) (lf 129757741858980) (lf 129757741858980)) (node (lf 3391835) (lf 8855491117547673960538) (lf 3391835) (lf 3391835)))) (node (node (node (lf 109960357789828) (lf 105557411430411) (lf 96766150443016) (lf 109960357789828)) (node (lf 792728653582860428) (lf 1008900880973791256) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989319) (lf 125358016593960) (lf 6375989319) (lf 6375989319)) (node (lf 8855513644349823500462) (lf 9150666026733141884986) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1237139) (lf 126453166161960) (lf 7231871356900223533078) (lf 1237139)) (node (lf 12349489316) (lf 1117012562409111576) (lf 12349489316) (lf 12349489316)) (node (lf 1810645) (lf 8043645201829859950636) (lf 1810645) (lf 1810645)) (node (lf 1007677) (lf 8412670170690432434248) (lf 1007677) (lf 1007677))) (node (node (lf 10805829783) (lf 112163071459335) (lf 7453376406470775062560) (lf 10805829783)) (node (lf 12819325103) (lf 1053944577855930426) (lf 12819325103) (lf 12819325103)) (node (lf 123710025195679) (lf 837769592020877366) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522861) (lf 8265123246295321624660) (lf 3522861) (lf 3522861))) (node (node (lf 56628003266595) (lf 136348502523990) (lf 130853024677926) (lf 56628003266595)) (node (lf 98530627489893313900199942) (lf 1080992563899269226) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805189808295) (lf 9150639002936354357302) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424613) (lf 9150666049822886068324) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 11141079078) (lf 1204359)) (node (lf 32438613270563) (lf 1117019160485757030) (lf 122057602613296) (lf 32438613270563)) (node (lf 13490495625) (lf 112162400288808) (lf 13490495625) (lf 13490495625)) (node (lf 1071986469458690250) (lf 8633977048683239768122) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 7526974222789667537028) (lf 10470088744) (lf 828744804203675660) (lf 7526974222789667537028)) (node (lf 12819226795) (lf 1026922976333217816) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573321) (lf 1035947767908483112) (lf 123709085573321) (lf 123709085573321)) (node (lf 974947) (lf 8043735284817523802176) (lf 974947) (lf 974947))) (node (node (lf 47832447000599) (lf 1008900883859898412) (lf 107762206408726) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 116558702215208) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52233044189259) (lf 1008918478260535340) (lf 52233044189259) (lf 52233044189259)) (node (lf 3326211) (lf 9150620998433449492552) (lf 3326211) (lf 3326211))) (node (node (lf 123705863954589) (lf 109960223178824) (lf 7231916400593078714404) (lf 123705863954589)) (node (lf 106115624206496) (lf 1035937875927810120) (lf 106115624206496) (lf 106115624206496)) (node (lf 15101305041) (lf 8412616117599299239990) (lf 15101305041) (lf 15101305041)) (node (lf 3506497) (lf 1008926169741606998) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9463472261) (lf 3506553) (lf 7305586267904576503816) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 119857237147672) (lf 14899675230) (lf 8633859947400709554314)) (node (lf 8043708269824413548682) (lf 1026922976333217832) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175177957) (lf 8486457139288823463994) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695879) (lf 116558702665812) (lf 828759097855049740) (lf 1695879)) (node (lf 132503030849709) (lf 1035937872303685656) (lf 132503030849709) (lf 132503030849709)) (node (lf 8855446076609906966672) (lf 6863008545114027376684) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 991349) (lf 8634058116775067467840) (lf 991349) (lf 991349))) (node (node (lf 120407194837147) (lf 100064886964278) (lf 108861986488346) (lf 120407194837147)) (node (lf 105015911276699) (lf 1008900885000749100) (lf 105015911276699) (lf 105015911276699)) (node (lf 999920078253867210) (lf 1026915279752052780) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211535) (lf 131955086458966) (lf 3211535) (lf 3211535))) (node (node (lf 11208532131) (lf 119860458774618) (lf 108862657576996) (lf 11208532131)) (node (lf 15235375299) (lf 1026937273742819412) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 8486457137089800208438) (lf 15504007331) (lf 15504007331)) (node (lf 3342675) (lf 1117024657037197398) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1237127) (lf 10470088728) (lf 90169080578056) (lf 1237127)) (node (lf 90673421238059478307651596) (lf 126450682626072) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132676) (lf 109956934729768) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192090831) (lf 8486511182484352008250) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10805715085) (lf 105562444922920) (lf 7305631311597431685142) (lf 10805715085)) (node (lf 1532083) (lf 1035944469373550616) (lf 1532083) (lf 1532083)) (node (lf 981901281160872082) (lf 837764094462738476) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2039929) (lf 9150666030031676768320) (lf 2039929) (lf 2039929))) (node (node (lf 14832378013) (lf 954865384912748602) (lf 882806692772347936) (lf 14832378013)) (node (lf 35738356211759) (lf 1053942378832674870) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832804045) (lf 8855464070661142249516) (lf 14832804045) (lf 14832804045)) (node (lf 3211559) (lf 1053968770332967014) (lf 3211559) (lf 3211559))) (node (node (lf 10773096719422698307588) (lf 1008922874092453972) (lf 7231979452087373643814) (lf 10773096719422698307588)) (node (lf 125908377247941) (lf 1117012564825276506) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 8486511180285328752694) (lf 1892455) (lf 1892455)) (node (lf 3162463) (lf 8634103170363527299168) (lf 3162463) (lf 3162463)))) (node (node (node (lf 352267) (lf 116557292929048) (lf 999900281473581064) (lf 352267)) (node (lf 1062946280693858444) (lf 1116987273641295896) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040730831) (lf 136353133035560) (lf 16040730831) (lf 16040730831)) (node (lf 1657386792662171728) (lf 8043681241621995257920) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10403111059) (lf 136348502523944) (lf 93468555034646) (lf 10403111059)) (node (lf 30239992635415) (lf 1035953265466703896) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641372183) (lf 8633941012189639344172) (lf 52232641372183) (lf 52232641372183)) (node (lf 761917) (lf 1026930672914841672) (lf 761917) (lf 761917))) (node (node (lf 12819095707) (lf 954868683447631936) (lf 114359947362336) (lf 12819095707)) (node (lf 7084410014100092207262) (lf 112163072213056) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14967070879) (lf 8855274924974350483510) (lf 14967070879) (lf 14967070879)) (node (lf 3408183) (lf 8855419056655101018196) (lf 3408183) (lf 3408183))) (node (node (lf 127005875364007) (lf 1117012563684425818) (lf 909828291207708714) (lf 127005875364007)) (node (lf 127007083520195) (lf 837764092583575592) (lf 127007083520195) (lf 127007083520195)) (node (lf 1108012517094375590) (lf 7822284280641524072506) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3359079) (lf 9127763976) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1335435) (lf 3359091) (lf 882802292242808880) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 1117021359777448042) (lf 891820490707484740) (lf 90067113590792198824411146)) (node (lf 12175256455500754599946) (lf 1026920777309929512) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1071985919098699946) (lf 112162668986426) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 253969) (lf 100066028216374) (lf 6493947545257412608012) (lf 253969)) (node (lf 16040583343) (lf 1116994970222805016) (lf 16040583343) (lf 16040583343)) (node (lf 132505178579145) (lf 1026943867054456872) (lf 132505178579145) (lf 132505178579145)) (node (lf 1007699) (lf 8634031095177303195712) (lf 1007699) (lf 1007699))) (node (node (lf 100065692762246) (lf 1116987274648551468) (lf 114359276273686) (lf 100065692762246)) (node (lf 16711622839) (lf 125354795368488) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357961290) (lf 1080976072298594348) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3514795) (lf 116561923457108) (lf 3514795) (lf 3514795))) (node (node (lf 123708011454621) (lf 1008916276754251848) (lf 8781442902787499622436) (lf 123708011454621)) (node (lf 5570601027) (lf 116561924030548) (lf 5570601027) (lf 5570601027)) (node (lf 1859683) (lf 954875283403079734) (lf 1859683) (lf 1859683)) (node (lf 3227973) (lf 1080983764853276758) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1155205) (lf 3375485) (lf 6125039683181291503624) (lf 1155205)) (node (lf 1417261) (lf 128653330300952) (lf 114361960628286) (lf 1417261)) (node (lf 114912724082885) (lf 900825483422728232) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676909) (lf 981886979388653626) (lf 15906676909) (lf 15906676909))) (node (node (lf 7600842271574581133446) (lf 123155772399712) (lf 12349177868) (lf 7600842271574581133446)) (node (lf 132503030833297) (lf 13690912792) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839167571) (lf 7822239236948668891180) (lf 5839167571) (lf 5839167571)) (node (lf 8121147495) (lf 8486511185782886891584) (lf 8121147495) (lf 8121147495))) (node (node (lf 120409073901723) (lf 1008906381418037302) (lf 6272640670563140157472) (lf 120409073901723)) (node (lf 104466155454618) (lf 1080958479038808108) (lf 104466155454618) (lf 104466155454618)) (node (lf 999919527894007962) (lf 1116987273641639980) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326223) (lf 1035947774753685594) (lf 3326223) (lf 3326223))) (node (node (lf 11476983971) (lf 123158993657952) (lf 130852890460196) (lf 11476983971)) (node (lf 55531042054213) (lf 1117009266290393172) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 981884780365398070) (lf 1876069) (lf 1876069)) (node (lf 3473749) (lf 8855446081551400173658) (lf 3473749) (lf 3473749)))) (node (node (node (lf 22541666164741) (lf 2684551179) (lf 7231871349203642138632) (lf 22541666164741)) (node (lf 130304007577771) (lf 819749693805658136) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854107422429315212) (lf 1035937872303685672) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192058031) (lf 8486529196882861523002) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11879456905) (lf 116557561364520) (lf 6493992586751244533782) (lf 11879456905)) (node (lf 12282388643) (lf 123151745466392) (lf 12282388643) (lf 12282388643)) (node (lf 1531287651155091538) (lf 8486340038001930223660) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 25233924212) (lf 1008918480139583560) (lf 25233924212) (lf 25233924212))) (node (node (lf 2214846487) (lf 1008908580172857402) (lf 999900283084193824) (lf 2214846487)) (node (lf 106115691405495) (lf 900822190525055034) (lf 106115691405495) (lf 106115691405495)) (node (lf 1826911) (lf 9150620983040286703660) (lf 1826911) (lf 1826911)) (node (lf 3457321) (lf 1117021364139524202) (lf 3457321) (lf 3457321))) (node (node (lf 11611185285) (lf 1117009264881107028) (lf 107763280150566) (lf 11611185285)) (node (lf 8412670170696942895236) (lf 1080987066341130336) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13208400242012121219110) (lf 8486529194683838267446) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375457) (lf 9150621011627589025888) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1400971) (lf 123154362794008) (lf 7305793433487435923464) (lf 1400971)) (node (lf 7449485359) (lf 1008906378532012056) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 1026937269984591912) (lf 14966972615) (lf 14966972615)) (node (lf 1657386792527724592) (lf 8855337980866691924032) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 14161240211) (lf 837764098019508268) (lf 855785094336987158) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 1053968763756265496) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12618104422856248573974) (lf 7822320301741961707564) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577847519) (lf 8412697192288196706376) (lf 16577847519) (lf 16577847519))) (node (node (lf 14966841503) (lf 1008911878707740736) (lf 828753601907441700) (lf 14966841503)) (node (lf 35738221944865) (lf 1008911880117026880) (lf 35738221944865) (lf 35738221944865)) (node (lf 53332555735073) (lf 7822284278442500816950) (lf 53332555735073) (lf 53332555735073)) (node (lf 3391803) (lf 8634085149367948017748) (lf 3391803) (lf 3391803))) (node (node (lf 1035927981531652230) (lf 1053965465221332999) (lf 855785096081817648) (lf 1035927981531652230)) (node (lf 1035941177416278150) (lf 954857684640038952) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61030076604459) (lf 8412580091001303466042) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539303) (lf 101165137092630) (lf 3539303) (lf 3539303)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506539) (lf 792721503602212896) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 1117015862219309152) (lf 1071957878195994672) (lf 26940786647049)) (node (lf 44535120453641) (lf 1035922479140667432) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407546245323) (lf 918844287629197370) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 95118293082253) (lf 125353654517784) (lf 114358336749576) (lf 95118293082253)) (node (lf 7449468967) (lf 1116992771199516696) (lf 7449468967) (lf 7449468967)) (node (lf 12396644407632502259728) (lf 119852807929896) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 132507124990160) (lf 1008918479602712640) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1745053) (lf 954857688062918700) (lf 12349259798) (lf 1745053)) (node (lf 105015777091751) (lf 1117024657037197336) (lf 105015777091751) (lf 105015777091751)) (node (lf 136354475966664) (lf 8486403088396713525292) (lf 136354475966664) (lf 136354475966664)) (node (lf 16510730430) (lf 8412724213885960978504) (lf 16510730430) (lf 16510730430))) (node (node (lf 53330676293657) (lf 1053947875249963072) (lf 7674593222366639472676) (lf 53330676293657)) (node (lf 1441187618913386528) (lf 1116998271174115392) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1585320401323032608) (lf 8633941017687197483062) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3178813) (lf 8855464092651374805076) (lf 3178813) (lf 3178813)))) (node (node (node (lf 7158066364012550996100) (lf 3539315) (lf 1507451) (lf 7158066364012550996100)) (node (lf 102815948431523) (lf 100066027552792) (lf 999907981276201030) (lf 102815948431523)) (node (lf 120410282221763) (lf 864793387331960872) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584194661) (lf 1053954475473846330) (lf 7584194661) (lf 7584194661))) (node (node (lf 1433745) (lf 105563586388032) (lf 90169349013516) (lf 1433745)) (node (lf 62126769446957) (lf 1026926274868150296) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353737) (lf 1053967664244621352) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023651) (lf 1026926274868330560) (lf 2023651) (lf 2023651))) (node (node (lf 153933305790472) (lf 900819990092513334) (lf 6493992588950267789338) (lf 153933305790472)) (node (lf 34638710399019) (lf 837764099160358956) (lf 34638710399019) (lf 34638710399019)) (node (lf 122610379350219) (lf 8412670155297269645356) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227913) (lf 1053958874728317012) (lf 3227913) (lf 3227913))) (node (node (lf 1008911880453079184) (lf 1080973870792310856) (lf 7674701308757696561188) (lf 1008911880453079184)) (node (lf 13624713411) (lf 126457528680550) (lf 13624713411) (lf 13624713411)) (node (lf 7181459523) (lf 1035940076695896118) (lf 7181459523) (lf 7181459523)) (node (lf 3342663) (lf 1080989262411497558) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221798021) (lf 3506557) (lf 6272631650169745866760) (lf 13221798021)) (node (lf 33538124898341) (lf 105557411561496) (lf 122058944790596) (lf 33538124898341)) (node (lf 121509793849485) (lf 1008911876090232872) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856929871) (lf 1116994970223034426) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5435957261) (lf 136349911965816) (lf 5903651740395191353366) (lf 5435957261)) (node (lf 8855301943827497320592) (lf 128656551526424) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5839151123) (lf 8633895976193365557292) (lf 5839151123) (lf 5839151123)) (node (lf 7986667575) (lf 8634103152771341254720) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043618171440365453450) (lf 1053942377691824182) (lf 7674593220167616217120) (lf 8043618171440365453450)) (node (lf 4094124077) (lf 112162401124406) (lf 4094124077) (lf 4094124077)) (node (lf 15101305051) (lf 9150566939844758159404) (lf 15101305051) (lf 15101305051)) (node (lf 3522841) (lf 1035951073288568928) (lf 3522841) (lf 3522841))) (node (node (lf 8338730055520019054755) (lf 136353133158520) (lf 7305703377987562766374) (lf 8338730055520019054755)) (node (lf 125907571876035) (lf 128653330301014) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307497681061) (lf 1116992771199778870) (lf 130307497681061) (lf 130307497681061)) (node (lf 3424599) (lf 9150612001129799385178) (lf 3424599) (lf 3424599)))) (node (node (node (lf 79174032212100) (lf 102263641554968) (lf 91268592222216) (lf 79174032212100)) (node (lf 130304007577765) (lf 954857684640038936) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449747535) (lf 13690912808) (lf 7449747535) (lf 7449747535)) (node (lf 16040943791) (lf 9150620990736868098106) (lf 16040943791) (lf 16040943791))) (node (node (lf 7674638256168252833928) (lf 125353386082344) (lf 6272640665065582018582) (lf 7674638256168252833928)) (node (lf 1515699) (lf 1026940568519524376) (lf 1515699) (lf 1515699)) (node (lf 121510330785989) (lf 918839888643096620) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007675) (lf 1117004871196672072) (lf 1007675) (lf 1007675))) (node (node (lf 4228112407) (lf 1116994971229945914) (lf 7674728328156437577760) (lf 4228112407)) (node (lf 12953575599) (lf 1008908581582143546) (lf 12953575599) (lf 12953575599)) (node (lf 12913153249393488019486) (lf 7379535399074901999670) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3375405) (lf 1053958868151484500) (lf 3375405) (lf 3375405))) (node (node (lf 1368103) (lf 126452897726550) (lf 8191291208715307974694) (lf 1368103)) (node (lf 56630687899719) (lf 1117018062383415396) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941383) (lf 8855473083357955145782) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539297) (lf 9150621013826612281444) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 792724802137096230) (lf 1335429)) (node (lf 1333091880732491784) (lf 1117018061242564708) (lf 108863462883376) (lf 1333091880732491784)) (node (lf 114912455614601) (lf 837769590141796392) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407411962027) (lf 8265042167208377647162) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112711552835717) (lf 131950455947288) (lf 6124994649384040972300) (lf 112711552835717)) (node (lf 12819243183) (lf 954865381221548056) (lf 12819243183) (lf 12819243183)) (node (lf 114912858317001) (lf 136347495612456) (lf 114912858317001) (lf 114912858317001)) (node (lf 132506990543024) (lf 1080976073640771648) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 30238247673875) (lf 981879285827190828) (lf 7305793441184017317910) (lf 30238247673875)) (node (lf 7010591510958326464662) (lf 105563585773608) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16644833480) (lf 954875282731991084) (lf 16644833480) (lf 16644833480)) (node (lf 3162371) (lf 8855464086054305038408) (lf 3162371) (lf 3162371))) (node (node (lf 10625756967207516225560) (lf 112163608911944) (lf 93469494558756) (lf 10625756967207516225560)) (node (lf 106115288670369) (lf 981894680399265864) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101321425) (lf 7822320307239519846454) (lf 15101321425) (lf 15101321425)) (node (lf 3408193) (lf 8855491114249139077204) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 76974940848136) (lf 2483134469)) (node (lf 129205167055019) (lf 13691486232) (lf 13557497930) (lf 129205167055019)) (node (lf 129206509461699) (lf 102260353220648) (lf 129206509461699) (lf 129206509461699)) (node (lf 15906726117) (lf 8043735281518988918842) (lf 15906726117) (lf 15906726117))) (node (node (lf 1695883) (lf 109961632899144) (lf 91268860657676) (lf 1695883)) (node (lf 62126769446929) (lf 112163608395800) (lf 62126769446929) (lf 62126769446929)) (node (lf 8855446076609906966728) (lf 1080992560946429992) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1859763) (lf 1116998268757917760) (lf 1859763) (lf 1859763))) (node (node (lf 10404368998033136959498) (lf 954863185621057590) (lf 7010528444612839030810) (lf 10404368998033136959498)) (node (lf 94905178124558541550665754) (lf 954857689472204844) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245066907) (lf 9150539918246993887276) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 123158993305686) (lf 3244301) (lf 3244301))) (node (node (lf 2886000675) (lf 116561923891284) (lf 107763145932836) (lf 2886000675)) (node (lf 14161600707) (lf 116558702231636) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 8043735279319965663286) (lf 15369789603) (lf 15369789603)) (node (lf 3211601) (lf 1117019159478976598) (lf 3211601) (lf 3211601)))) (node (node (node (lf 319495) (lf 9060401163) (lf 7231862342004387381256) (lf 319495)) (node (lf 26941055082509) (lf 5771690008) (lf 122059750096976) (lf 26941055082509)) (node (lf 130306155323533) (lf 1116998268757737512) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503516619794991923246) (lf 8855419042361449857082) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5436088337) (lf 102263909990440) (lf 828750302432985110) (lf 5436088337)) (node (lf 3959873587) (lf 981901273039798296) (lf 3959873587) (lf 3959873587)) (node (lf 14295916691) (lf 7379535393577343860780) (lf 14295916691) (lf 14295916691)) (node (lf 2023655) (lf 9150620994035402981440) (lf 2023655) (lf 2023655))) (node (node (lf 10537361549) (lf 1116992772475125814) (lf 828759099197227040) (lf 10537361549)) (node (lf 35738356244535) (lf 1008906382558887990) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305045) (lf 8855446056262632734764) (lf 15101305045) (lf 15101305045)) (node (lf 3244321) (lf 1053967670821339236) (lf 3244321) (lf 3244321))) (node (node (lf 55528357437477) (lf 981901276059746388) (lf 891813892429758502) (lf 55528357437477)) (node (lf 125907840344261) (lf 1026940572277702746) (lf 125907840344261) (lf 125907840344261)) (node (lf 125909249589412) (lf 8855419040162426601526) (lf 125909249589412) (lf 125909249589412)) (node (lf 3440987) (lf 9150639022727563657306) (lf 3440987) (lf 3440987)))) (node (node (node (lf 109960827576454) (lf 109960223064088) (lf 855785093397463048) (lf 109960827576454)) (node (lf 1062946280693907620) (lf 1026915279751708696) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027448523) (lf 126457528238120) (lf 14027448523) (lf 14027448523)) (node (lf 1974385) (lf 918844288031850560) (lf 1974385) (lf 1974385))) (node (node (lf 1269907) (lf 128652189450280) (lf 91269531746326) (lf 1269907)) (node (lf 1499191) (lf 1026943867054456856) (lf 1499191) (lf 1499191)) (node (lf 1745093) (lf 8265006130714777223212) (lf 1745093) (lf 1745093)) (node (lf 958525) (lf 8634031099575349706824) (lf 958525) (lf 958525))) (node (node (lf 12819112095) (lf 112163072041024) (lf 7674737335355692335136) (lf 12819112095)) (node (lf 12819325087) (lf 1080966175620202554) (lf 12819325087) (lf 12819325087)) (node (lf 15101321423) (lf 8264979114614571089974) (lf 15101321423) (lf 15101321423)) (node (lf 3178801) (lf 8412697198885266473044) (lf 3178801) (lf 3178801))) (node (node (lf 88858040197222780681601030) (lf 1053962168632688730) (lf 828759099868315690) (lf 88858040197222780681601030)) (node (lf 98531217785703672605851654) (lf 1117021360918298730) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720846534) (lf 9150666024534118629430) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3457381) (lf 9150639029324633423974) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 101166479269930) (lf 1335431)) (node (lf 58827831877675) (lf 1117019160754192486) (lf 130853695766576) (lf 58827831877675)) (node (lf 14027399305) (lf 954863182198259752) (lf 14027399305) (lf 14027399305)) (node (lf 1071986469458690218) (lf 8855337977568157040698) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 7527046280383705464964) (lf 10470121512) (lf 82472767504396) (lf 7527046280383705464964)) (node (lf 16040452267) (lf 1035930175722176536) (lf 16040452267) (lf 16040452267)) (node (lf 132505178595529) (lf 1053962166686400552) (lf 132505178595529) (lf 132505178595529)) (node (lf 974931) (lf 8265096213702441074752) (lf 974931) (lf 974931))) (node (node (lf 84023517546408279781031942) (lf 1026915282100977708) (lf 7674737329858134196246) (lf 84023517546408279781031942)) (node (lf 9076653869361651826838) (lf 10469687336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398278219) (lf 1026932876770050092) (lf 51133398278219) (lf 51133398278219)) (node (lf 3350935) (lf 8855491107652069310536) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454623) (lf 981894675969933319) (lf 7305703376888051138596) (lf 123708011454623)) (node (lf 106115221553312) (lf 1053952274437324872) (lf 106115221553312) (lf 106115221553312)) (node (lf 15101304993) (lf 8633977046484216512566) (lf 15101304993) (lf 15101304993)) (node (lf 3522881) (lf 1026940568519524438) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122437) (lf 3539321) (lf 82472499068936) (lf 1122437)) (node (lf 8633913991695816810634) (lf 123155772080152) (lf 15973417070) (lf 8633913991695816810634)) (node (lf 8634004080183119200394) (lf 1053944574500093992) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175177933) (lf 8634031091878768312378) (lf 16175177933) (lf 16175177933))) (node (node (lf 1433759) (lf 10470088790) (lf 7010555458514021908492) (lf 1433759)) (node (lf 132504104607919) (lf 1053952271081603096) (lf 132504104607919) (lf 132504104607919)) (node (lf 8855446076609906933904) (lf 7084369473998944649260) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 958565) (lf 8855419045659984740416) (lf 958565) (lf 958565))) (node (node (lf 102814874558611) (lf 981884783385329718) (lf 6125057710773940551712) (lf 102814874558611)) (node (lf 105015911211163) (lf 1026915283510263852) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253867162) (lf 1035922479141011500) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244303) (lf 136353133035606) (lf 3244303) (lf 3244303))) (node (node (lf 11476967587) (lf 123158993305607) (lf 111061680865316) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 1035944472997576788) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442819) (lf 8634031089679745056822) (lf 15772442819) (lf 15772442819)) (node (lf 3375445) (lf 8412724223781565628506) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1368199) (lf 10470121496) (lf 8781388844198808289288) (lf 1368199)) (node (lf 90673421238059478307602444) (lf 128649974317080) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8117504253868195217548) (lf 981894675969933352) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192090799) (lf 8634085135074296856634) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11879456909) (lf 109960223064104) (lf 87970996813846) (lf 11879456909)) (node (lf 1466531) (lf 1053958868151468056) (lf 1466531) (lf 1466531)) (node (lf 1744981) (lf 8043618180232095678508) (lf 1744981) (lf 1744981)) (node (lf 206716307161204) (lf 954875284611039304) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14832345229) (lf 102263641784378) (lf 891813892027105312) (lf 14832345229)) (node (lf 35738356211743) (lf 1080963976596946998) (lf 35738356211743) (lf 35738356211743)) (node (lf 14832803997) (lf 9150611975841031946284) (lf 14832803997) (lf 14832803997)) (node (lf 3227943) (lf 1080990368097239142) (lf 3227943) (lf 3227943))) (node (node (lf 11611185315) (lf 1026937272333533268) (lf 104464745218086) (lf 11611185315)) (node (lf 8412670172896167502018) (lf 1026943870812586080) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029808365639) (lf 8634085132875273601078) (lf 61029808365639) (lf 61029808365639)) (node (lf 3244383) (lf 8855464099248444571744) (lf 3244383) (lf 3244383)))) (node (node (node (lf 614411) (lf 116557561364504) (lf 12349145096) (lf 614411)) (node (lf 3288719403) (lf 864791188308672536) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 116554004594728) (lf 13893198023) (lf 13893198023)) (node (lf 1657386792662171696) (lf 8265042170506912530496) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 12013723795) (lf 136348770959400) (lf 828759098526138390) (lf 12013723795)) (node (lf 34638307581975) (lf 1053967664244621336) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104422856248672326) (lf 8855301941074556616748) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 14020074998952721350716) (lf 1053952271081717832) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 14966579355) (lf 105562176667712) (lf 122056528871456) (lf 14966579355)) (node (lf 1581121) (lf 954868684588482624) (lf 1581121) (lf 1581121)) (node (lf 1008928926708908190) (lf 9150422830154240180278) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424567) (lf 9150566961834990714964) (lf 3424567) (lf 3424567))) (node (node (lf 819750800901554310) (lf 1026943869403299936) (lf 936849888971980842) (lf 819750800901554310)) (node (lf 127007486189767) (lf 864785690750451752) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108016365720617126) (lf 864793388808405050) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3408231) (lf 9127813128) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1597579) (lf 3391859) (lf 11812118576) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 1117024658043895920) (lf 936856486981271620) (lf 90068884478223274941366282)) (node (lf 12175328513094792527882) (lf 1035927976698888232) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1941613) (lf 981896881435787322) (lf 1941613) (lf 1941613))) (node (node (lf 81605370723245044590002182) (lf 100066027552779) (lf 6125039685380314759180) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 900825483422728216) (lf 1450033) (lf 1450033)) (node (lf 114912724066449) (lf 1035951066443415592) (lf 114912724066449) (lf 114912724066449)) (node (lf 1007667) (lf 8855392024062220468288) (lf 1007667) (lf 1007667))) (node (node (lf 100066162565254) (lf 1116987274916986924) (lf 122055857782806) (lf 100066162565254)) (node (lf 136902151184567) (lf 128653330300968) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357961242) (lf 1117004869317623852) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3547567) (lf 981901280690258004) (lf 3547567) (lf 3547567))) (node (node (lf 123708011454609) (lf 1008916277022687304) (lf 882806693040783396) (lf 123708011454609)) (node (lf 5033746499) (lf 13691486294) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 112162400550966) (lf 6913040483) (lf 6913040483)) (node (lf 3342661) (lf 1117012562409111638) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074117765) (lf 3391869) (lf 6493974564656153624584) (lf 11074117765)) (node (lf 26941055131685) (lf 131951865233432) (lf 8191246189211708604484) (lf 26941055131685)) (node (lf 121510062301387) (lf 112163071459368) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906480301) (lf 1008908577555529786) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187857) (lf 123155772432480) (lf 1071957875780075532) (lf 1187857)) (node (lf 132504104607889) (lf 119860458373144) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107603027) (lf 819749695953223724) (lf 6107603027) (lf 6107603027)) (node (lf 8121147479) (lf 8634085138372831739968) (lf 8121147479) (lf 8121147479))) (node (node (lf 120409073868947) (lf 1026920779659116598) (lf 6494001599448057430048) (lf 120409073868947)) (node (lf 104466155389082) (lf 1116987276057837612) (lf 104466155389082) (lf 104466155389082)) (node (lf 1810525) (lf 8265123224305089069100) (lf 1810525) (lf 1810525)) (node (lf 3227927) (lf 1053962173263200346) (lf 3227927) (lf 3227927))) (node (node (lf 12013854883) (lf 125358016880740) (lf 6494019617145101828134) (lf 12013854883)) (node (lf 11953868501719538221060) (lf 119857237147734) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13134604257418382426180) (lf 1008906378532274230) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3490133) (lf 9150593986731289870426) (lf 3490133) (lf 3490133)))) (node (node (node (lf 40134926082057) (lf 94567060045848) (lf 7305658325498614562824) (lf 40134926082057)) (node (lf 95119232770189) (lf 837764092583575576) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898083468) (lf 1053952271081603112) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194319) (lf 8634103149472806371386) (lf 16175194319) (lf 16175194319))) (node (node (lf 14026940553) (lf 9060401192) (lf 7010501420816051503126) (lf 14026940553)) (node (lf 12282388627) (lf 125351037157400) (lf 12282388627) (lf 12282388627)) (node (lf 1531287650685304900) (lf 8633913990591875072044) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16712130745) (lf 1026932878649098312) (lf 16712130745) (lf 16712130745))) (node (node (lf 4228128799) (lf 1008908580441292858) (lf 12349341728) (lf 4228128799)) (node (lf 106115691405487) (lf 112162669559866) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690034775) (lf 8855491092258906521644) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522857) (lf 1117024662674407536) (lf 3522857) (lf 3522857))) (node (node (lf 15369347237) (lf 1117009265149542484) (lf 8781532975879558823974) (lf 15369347237)) (node (lf 8412670172895966150788) (lf 1117015863360159840) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13208400238163494748198) (lf 8634103147273783115830) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3408225) (lf 8855491120846208843872) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1663115) (lf 123154631229464) (lf 8191237149027105013768) (lf 1663115)) (node (lf 3154468903) (lf 1026920777309929496) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 1035944469373550632) (lf 16040714439) (lf 16040714439)) (node (lf 132507192107217) (lf 9150485886046581620800) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1286291) (lf 864785695515344940) (lf 882806692101259286) (lf 1286291)) (node (lf 11437512784544503578646) (lf 1080990361923141656) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101239497) (lf 900814489246040108) (lf 15101239497) (lf 15101239497)) (node (lf 16577847487) (lf 8486484168583169130568) (lf 16577847487) (lf 16577847487))) (node (node (lf 8191210140627843104918) (lf 1026926277217255488) (lf 7010510435711887654948) (lf 8191210140627843104918)) (node (lf 1441187619047702576) (lf 1026926278626541632) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1585320401457348688) (lf 864791189785149494) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440955) (lf 8855446078252865290324) (lf 3440955) (lf 3440955))) (node (node (lf 8486322024707295297670) (lf 1053965467167572064) (lf 882806693846089776) (lf 8486322024707295297670)) (node (lf 1035941177349128326) (lf 94563771711528) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 109412288176133265261609034) (lf 8486367067296275890234) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3359083) (lf 882787998591647766) (lf 3359083) (lf 3359083)))))))
set_option maxRecDepth 524288 in
private def p39440 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x103e02c840e886b01fc21a409b80f2026a04bc079012d07de02b81f6886f01fc21b41fb80ae07ea0fcc05703f107f602b81fc847701f411d423380fa08ca11ac07d046908de03e8236a4ff01f493f423980fa08e2941c07d2505048602a812080df014c037409580f20252049c0790125026603c80988237015408d406b80a601aa935c07b24d5050e03d8142828301ec0a0414780f6051a1fdc05907f50ff602c83fc83ff0eb4952418b80ae07fa030c18b00c14dc62db8026a6df03b408ec05502391dae40c876aa6db05b408fc055023d4dae0f287718c761bea3b0c63f04dd1ce63b8876087ff00d4069929a826301cc098435b8e720d6a110c05907fd04c6098874b04414da631982708ecb194c385474b8eca1d2a9b3c6a90e114ace01c92b2a62f127422a474990721d22958d317042e4ac29b2c07b02ee4d7a9b1c1b503c94a0603e9280a6c300e494e535f81ca4d7623980bca6b709fc98b53598f461ea641d87a8a6af01f414580bc887301fc21c5355857a02f29a9c0d726a110ee03f843aa6a3015c14680bca65302a4164473788c2012c1cf840707dd027e39b809e903f4ca404147378e6e1c9c032473d8e7a027a399c733013d1ce639c809e9017210440f86a48f13012c101802b00c11ce639c880b0f111cd6003809f0e6a1c429a7c05502f6046a3cec8290f394d3607681188f4f1e2c3d35329a652027a949c09f090e4a4c399534b85221a1a9a4d341070d4d1e06b82c083171cfc0c55321836a4c829a2c5410986157c28f530f80ae4c3a10ec07504394d0e1a482a3070d1df6420877c8ecb202c3b253318f661e2c398426580f2035c1329330a68320bc3c847178e2e1eca99fc28d03ed1b6636c933d8dee20b4420883e8ebb20643ae4067814a02c403346db8d6a12fc2a186da8e3b1c743df530f851a4c3a3e6c8410f994cee155837e905f20c4417473b8e76027a3dcc31b07251dee42087b88e430dfc390877aa67306741ca5337872e4c4e06a9312a64f11d405e430981a64c9a08cc05502f20c2408c475790521d5a39fc74f0e4f20a43934117809a027c39f8116a66b212c3bd533381c616640d34069806e01a2396c83b0e594a1635286f7250a207298dc6a526361fa2998c03f01254cbe3aa883b0ec14cb60ce8396a657027c04293298e6620e4395532780f200d40494717813e1c5c39e53258e6e027a3d2c8290f494c8e04182b10e5a1dc641d877080cf00dc033473f8e7e20a439b531380f2054c98953218532015c18381f6a63f0c1c17652b1a5620ac23a9c8390ea51e8641c87a08e6b20ec39a474d8e9a063298ac18b013e4c543a6414580f6051298ec0a505814c6e425881ca63301f498c52a380fe4a8a400c84110014c6614a8236a62f06bc0f7476f8562027c3b7931590721cca989c03d01254c4602b8299261f06d40fb406d80a601b2986c057053206d40fc48178cee1c6e38d8816829301ec0a447798cb21c1a38fc71f0ef14c2e0df81c10d654b2e2ac92caa613079c17e46db89ba1efc36d871d8e3a20d2983c6bd0dad4b86970877a8e3320bc38c879106fd4c1636183e709ed4c0e2c287e30e3a1e541c053018dea0e023c6d2a7004d1c86390878ca5ff160435c84bd0fc21eec26e52fd83d644fa97dc2ab1aa94be60db803f03c94bde3c6877390961dca97ac7b910821f7a979c54b0df54bc625e92c8a5df045417f482190421a92252c4a50d151eee41887baa5db1b2438352eb8ade4b4a974c11502494b9e07183968e8b1c743a252e58fa61f943c152e38f6e1f2e42587caa5c3212c41552df81c20b0296ec55302b14b6e35287cf1062208296cc4f725af1edc3e1c84b0f854b5619e833f05c208d2968d2d10d654b4e15f82b701794b4601080230b754b3e2ac808903360562966c1c5052e08d2965c19901120562964c6c7258f045427c52c5852a08ca157c2af030a0e1a961c29304694b061df80070f3620e438752bf8dae15fc25cc82f10621f82257c4af015212e295ec6b9097a136a95dc00d00460f620dcc1b9036e0d0295cc33d06824ade03e81b7052a08d295ac36306794ace02980dd00cd4a461d69290a5631d4c41c876ea55f02a405c81a287f301641fc406980a6036c03452ad85aa0bb2955c0af016a009a954c6f70fda20c442152a7837206ec35952a580b211dc1fc52a388f210ea950c0f309a94a7e2a8845aa53b036c94dc05300cd1f5641c87d4a53303b408541a98aa2117a0d2c1a9014a069294bc63f0df50b1e07082c6a52b121c3d0929390721eb2948c07f08ee10d22c5c58b0df516360b881a30b1a1bea21ec07f074e10f42378434881f11c420783f8a51f1bdc1bf883f10821e3a946c1e303b6009a945c63f2513156437d52878a3a1bdc3e59285909620f2941c60925030a5c11b527f837a08ca93ec6b50db2170493dc82d0fd721043f5527984a249de37b876b1032211293ac63f24e7154437d52718a82147a937c495095202f2936c6b50d7e1b6a935c0fd028549a635686a90bea17bc14d81f68dbb1ad436e52678d6a499636086daa4c72e141a28b6ea4c33a7c1a48d2ca4bf2e141a48b3ca4bb13342678026a4b7189465752598c520a9c33e52578dce0b3c1a78345065907fe0de829303fd49562a086e50abe130c28e5253854e18a4128525183d6082236bc6b50dad) (ReplayFast.packedGroup 6 0x529614981bd03f1139e07094a5036a4cfc369828d03ca0b0416286350b52172c1c682d30df61acc18984e702aa4a62a52c28d2935528e34a86a109ed52863128217104a4cd419641c383860714359549f8d6607141a0549d8fbe1602a4dc1b503f1526607284b4a92f06ac0ea549581c2524e0b780bca92303840b880bca91f11fc1fe548d85160964a45c1b704655226011945f24ba042aa43c62728ad52162d0927ca9071714a40d27b0dad51fe1a48380a8fb16842e1547ba8ca02f403d8340937f263c1de89bea8f31ad4a3bd26706924cf2a3ac349054e4a3aa39d3f50c0151c633b946f8e3620caa36c7bb10050c0e30e863108690bee17d8699060504b60b180e9025951ae1478374a8d30a3c16054678fc620f2a32c07d052a02f2a31c29903ed518622780970c7212d2a2fc5b30e731b4c35942b184ee0ac439c821ca8bb05cc07a8120a8b705d419b829506e90b2e13480d7012d0b0e16580a7058551661ae82db06754bfe37a92fea8af167c2e05455897a1372a29c54f0df551460778140a89f0f3c2e5544d863a0c4aa25c62d0df551263f2880287c318d434743d787ae00441f0544790461c6c33e544581b2025aa21c6af0ba151063df883ca87f15042c053f98c464fe2a1ec13b26b550ee3bd87eb0b7e1a8426d543990461ffc302543784560d02a1ac5ab0c2950ce0ce8392a863152c2158534a85f1534a16c13b0a6d50ae3df88350dad50a603980770a4212fca13c7cf284b1eec26e5423905a1b5aa10c82f09ba1a5c36b541f877216faa0ec5af0b5a009aa0dc7f5104950662658534a82f151c37d54158aa2210a9aac2b526a914862a18520a827198432f80bd033612b42cd54118cc202f2a07c6d726834d041c0419b8336065405e540d8c5e1beaa05c61f0df5502615d8394a80f08ac30b54058a7e1beaa01c6f70d261b5aa00c5ab0b994ffe16a833aa7fb0aec34553fb836e08d29fcc07700ea4faa9fbc6d727eb20bc40153f38e020cf29f8c77f27df20bc36b53ed88e612b405e53eb8b4218129f4c47b0cd9148625f8520a7cf01dc2358732a597156496580bd00f205629f2c54b0a754f8e1d2840b07f11e1e2ee87fb0f0d4f860208094a7bf10e421d83a703514f7639687a2a6bb05c4071935ca7b716c430a53cd818a4f329ecc03110314f5e148868327ab11d433653d38c7e11729e8c52f24d54f3e06393cd8062020a9c1c62f270505160a0814501fa14d29b8c2c5017612ca2f3c179023516e62dc93708bc3008c07880f3044217842f386b2a7971a0c16453c98b761aca9e3c5570df54f1620b806ea7871b4438253c187620ebc35953bf8aa211529dec3ab07b14eee3fc87cf0a394ee632f8704a76f0b4c17645938b26069a18bc02908120c5a9dac6310c354ece97b837ea763295c9d7c63125114eb63328704a757186c46153a981ba20a29d3c00d25354e962d585caa74718b49d0c6530c314e7e05b81a0862f0c5c031539d8d0a1bea9cdc2670df54e660be8374a72f155437d53958c6e1bea9c9c63904e54e461b080bca6bf0a3c0be935ea71f18dc944538d821603c4176538b87320fb29c4c3ab07b901860148060a70f11f4110538588fa0ff29c1c5ab0c351cfe076811a831b1cfc0c65381882a01b29bfc47107f14df617286b2a6f709ac37d537981b2055c2268094a6ef18ec22a5375a54e07923a6c7330e994dce0be8576a5634ac41ba535b85aa0d02991c72700c945b6231916ca5630a74382527187320fba929c7970ded212e253868e909311fc05e4847893a1a3a422c6270f31210e31886fa908318ec94447c98f921ed241fc179023d20ee2bc851090731bdc3cb838087570eac1d486b29063036c414c0372535209e41e87e30afd207e13c8201018a00bc127881e862f1c943968084861f0c3c35583169043013c958481f80e24c8a40cc071103d0196025806480c7012c03146038dc6180a302c6e30c09180637186008bff1b8c2ff45238dca148a28ec6e50a39170e35b85c2825b01cc09641ef809e07ba10fc075043d04be039812e87df01441f7408380e2020a20fc077083d0fb602883ec87e301441f841f1809e07c220ec07708390216038808489bf1ae426f44e18d72138226ec6b909b90cb6373832c8a431b94290451f8dca147a407c6e524e10cc63738330865f1b9c19744db8d72136a402c34924a5171635b85c48b7f1adc2df45c18d6e17023fcc83110411fb641887f88f8f20c43e3477790621dda3adc8310eb51d0e41887428fcb20c43f647999082209a3b4c8410ed11c4e41487128e6720e4399470f90721c3a3cbc7990f2d1e163cc87848edb1e643b6475f8f321d7a3a3c7990e8d1f8e3f287e28fa71f943e947c98fca1f223dfc7e50f7d1ffe40c88048ff720643fd47ef90321fba38ac84b0e291fd642587fe8f17212c3fa44c98f161322406c78b101d1f6e3c587da8f671e2c3d9479f8f161e7a3ecc7d910191c4641d87108ea320ec3a846f790921bda41ec8470ded209e41f86f6904b20f437b4823908a1bda40ec8430ded1a9641386a48f6b2094352478790461a9238ac81d0d4913263da84c886971e1c1a540078e2a001a389c713000d1c4638880068e1f1c3c00340618192012c0305345809e4d6a99fc057267d4b363729344a58b01f496652c380fa4b0a952c07d2589)) (q (ReplayFast.packedGroup 6 0x27d42a2891f068e0b3c03f807d093a45fc9c18a1d042e13743db89d9266a16941968a17069a1de6367877893b3085c35c8347059e1b9c3de87b70ffe4cd438a919f065a1aec4ec517f91ee26ac4ef891f003e002c00e8a0f07ba07941de917ea33f190c10b8625233e18024fac07f00f612ec25f93e513e947c62e686af05d946fe43b89351391467e2d28659142d45fe0e7919ea2f3085c8fb512f839e1712896c59f0d6e4a12895c66d0e0944a603f807b0a9a14e2893c27f0e6501860ad806092871b2c370493d873e1cd249cc01d03ed24d619589318d921b8248ac2c5072d23ee47d8915127a250c49c94dd126224d437394b3068e1514826c6b9107a27463df945492872284083894292c3519c2c0494391f624c449e86b90a8252cc1a386e72959245647288a090ef274443b88a0918b15444b04877922a21dc4e888c529ba22fc45d94530d820cac4598943068e1ad4373807f00fa01ec31888c3042e1b5c89691f5105a146c3cc48c5922a21dc4e888c5117e22d489385432099449e4a186c1138b0d1c4e250c98c861c2a858c62d2741231643b89d1118a22fa4e8c10713a142663df84da93a323944d749cd8f7e1ed24d7c6d50a1524b631a86fa90ef245449689af10ed250e03f807d128526bea6e83470d6a1b9c03f807d020e22ec2a09265105a1e644a1c6250c56230c9c188c090ef24b435a807f00f642644a1853f0a8a150443b89d124ca14e429d882b139a157425d87c32591250e4d78181068e1ad4373807f00f2250c3f185870906499c41687990c3e270484ec55908b526be2bc80af015a02ac009807b259626ba84cc32b125a22d42a289430f7e1f8c84e90b103020b3c1a386b50dce01fc03e8393069a5284461938321322302858c54500fe01e403d85870b02120c2ae8539117612fc26d83b908ae22ca84ec8b50a8a250c3f187bf213a152c459509d8df222d42a2857900fe01e445d855b097e136c1dc8459090615fc2af88b8925b0d1c35a86e72966228408389310a8a20f43df87e30a8a01e403d892d030205642a694e4925b15142c0855d213a1564496509d8a8a01fc03d853929c94266315917ea0d31e64823c82d0db940e62d886630c3927e632189d9869a1c1a4a1c3470d6a1b9c41a883d24ce52ca195c321224e0cac4a18915922a22624e2c6e72679258631b94ea922b23ec36088e5020e245448485450dae20b441a877b0fc627140c085810aba27642a2807f00f614e44b049d98ab224124e2c07900f605642a68961a9c224424a1c961128622824b0c9611386250c4e2863f11652716360807f00f201f413981c90dae20b43f588c10c4e1704a62859d2755270e03c807d0c7a53224b0c07900fa0bac13989590c7e27124acc07900fa0aeca67494385d6536a195c321224e0cac49088a311ca257c9338107105a250c4aa48e580f201ec47249438ef61514a2a895891bb01fc03e86250c56258c9c189608fb3151c4fc473ba3e2093c858464d88d619343ec873a918b1544459432b865652bc190912711ba22cc2aa94e2912f1b0435e8942865752bc1909127047a002c4ec838f07164a741958897042e42744e19098912f02b400e81f700fa01ec8649129225644bc81c82f726d50cae005929d07160e3c46e80ad003a07dc03e832b118a411c44b906920b2081c8df5069840608048345047815a00740fb807d22f2462ca74904726d7081446648c586561bec005838f003a08f40f2863500fa225c46282a523e50cae1c5838f047a01e410b832b216e270ca7650b7849208fc85b49c380fe002c03e801d03ca4dac9c189c2a13b01e403d8249047e4272a76d0a50486464aa75c07f00f2128422d49d9a95e0c8489388dd13b21beaa10c6c1267b1ad436c49d99142276446186311165276616786c1068e085c99e834d13b14fc60e794c4a67b08f405680a1072a0b1431b88b2a09b22ec4fcc07f00f615ac29c49d9a7e20cb246ec07900f62374472c553033a056246ec0a100164a6c056801d03ee0d1c37380af0156004c03d89af0ab24b2c175838f0716041c37d861f0c76237499e893d11ca41344fc48dd815a00740fb88dd12622764826c1cf20994cf62a286b5107a20743df9420a2ff4cf493249af868e1b9c35a892d137a499441789c1103a151408389ae938301fc03e86250c562702826c07d213253a4195917f209a08148c954e9a31a436c17b9178a9cf085c30054e589ba12fc49c54dd80fe01ec2a494dca5df1b1c9775127a24e231aa71c01b0016042a893d4d7224d538625f84dca9bf1b9ca20512780f201ec0ac819d224b041c285509980f201f403d9099224a090c89354dd899614eaa6dc07900fa01ec1368273071e536637c8158a9af15644e454d58aba147aa69c48310461c6c33a54d18c661beaa67c63904e153363128217066218043c0c7ff0f01205e40b8822a9971ffc30054c983be09caa0dd41b0c01528637383472941531e41186798e3619e24e0c9c327062702a5bc6c1059e52da9d0c07f00fa4e82a62c5a10b81530e37394a0a9830dfc3c894bf905e1b72a5ec6c1296d52ee3be8774a973099c16254b785fe1b5ca5ac71f106d52ce03f807d0c4a18ac4a39383128152c638e84dca95f006c0558120a95b12fca12d425103952aea2084daa9531ad436b882d294f1fac3cc869b0b81) (q (ReplayFast.packedGroup 6 0x16168ba85850fce1e5c9c0544380a626749e5c05f20854e0602b80532086452ca278205070a1a0c96bc34d25d945de05880a3034e216c47188d3030e45d405180b5096e12c431b92891129232e498850322ee216c46f88e311b612f419088d3030e16143f087c725920c744655177a5ae0c8418e9381279645da9c0c6c9016a02cc05892ed0e0a0dd4a218576a2ef0c8418e917700ae01540299381206e422483690670e0641ec1bd82f712454e0602b93810e064854a57c20523d54e0602a94af040a43e49048123270152be02b805521de47348eb812306f621aa8bbc0b10146069c05a80b322ee15dca21837525da4f2ca27c05700a63eb29e5c0b301464f2a7d6cfad2085510e05880a3034e02d400a80090216153409d86fb28c205629e4c54d0df54eae02b805506d60b6c18c52d780b2014c20c831d25ad274e43a89d3030e25ca96bc3b92756237c47188db11964dac3638545097a13e496b84daa7571b2405980a327424eac9e486350d1e0c840ef82c0a793006400a8009002e0f7c31b86fb05ca1a1c2a586530cb213549e453ab8166028c02b8053210e47a4102921306420b229d0c05700a6421c8f4820323714e0617b8862a2af016402a8053220241c40919156a6d7216c46f811511954646102820323214c8e31e81df25cb510c176529f80ae01541698314a53b18f42e952658406421a917c05900ae48062d485f4a3f301640299071040a48023eec7c30fb947de02b805506ca0c3a8fad2f7070146fe35686b1038d45fe11d917985b60cf20b9c173023543fe24393230f61405e01d9380a00711843d5c41d077e1e743d54fb18b6218727d6d151040a452a50ec3a70869285e3688706942714bc0a44a11a61607da507c3b50d65282602284ef07bd27d60c389eba6821b724efc19f0946166a3dcc1590d3303bc0a4452388f618341da843682031af435f86c10d7637144f489eb1f5a04047ce856b0e121c141b8837313e9040635e86bf1f5a1b046e286990d761a5c34986b50f723ab44ef834d06e20dcc1b58e45068a28242ae856f0e0604042d88523141e187c37b88250f0a1f2c196851d0422106c30e4a0f8b621a6434b93db0c2e106c108851d25ca0cb2291c53f10863cd2080c9eb13d202f472285131f62148c79a863f1a7652842a18f6917924b3c0808148941327ac4f486bb0e0a27d633480bd1e6a2f2425189d9833624823c1c8230ffe17fa291cf350946276419787830fa6148c20d8bc901124a7a4efc6bf0d2a1aec34c86c10d7a1ee47568fad13d627a46e287090e0e15c42b786430cd6198c05e89f51c8a0b6c28989eb13d20cec4ef8f348fa31ffc3e849df817a128c5048235011618fc4ef4a09804207cc503c11b063127d67d883451e6a27d431f8d3b13b253324fac4a31f62144c4ec94cd1a76022c4efd3df253d276609592cf17911ee66e28fad06ca23f42b887070cd615bc4f589e9017a067c3dc49ab80ae07e400e80bc92cb20b43f585be92c719644a9c6cf0e09252e01b806c92830ef449ac5a10b7d24862a9859a91fb1b441b2870891ef0ef4a1d48ef8df2056401e809691db10ac22e48e98b52172a46ec6450b4a17fa467c63f012209c21e3c3c707a6009a461c62b0692073c1518256912f010404d4877822a441a125c32b126202b400e81f702622564195824b129623cc42b8a12849704c44ac832b00fe01e403e88770496225c9c186330c3623a413882730c321674313829f0392190c33b88c10b81225e47680af015a23bc3368645246d092e44b813112b20cac05780ad00fe01f412591f9245e1b5c41687eb118619b450885fd246d230e03f807900fa4e0c319861b141209cc2ce862703921702125c0ad003a07dc0988959065602bc03f807d10ae092c33693831186189c4a0424b815a00740fb8857049648da461c24b00fe01e403e93830c6625041388273053e072433b948711831f9440a424b80fe01f432186450496251a43bc0ad003a07dc1958a17129e23dc42bc1eb23a5092e31986188263215c49a896911860cac49086c1295e23041a686d710ee1b0435a88fd11ba01f403d882d10561dcc12587990dca1a7c37190171ffa400c17e827f035e058c07481308497259447e80ad014201e403e88cf058a0a9485a824b23dd230642b88c312ca0cac49088fd295e02b4050801d12a6233a43bc8c110ee257a4a9c2a503ee0b1447dd0f723860bdc8fe48c38656215c49a89690d6a248447e88dd1186257c93388c1105a23ec3cc807900fa47e412590bc91f71b8c85889629187215c4628952918315142a0895529ba256a45cd1f9217a090c90248b58f6e228e3e184f890ef2394451485791f626ac472887711320cac47294af117222d4461821700fa215c08a90f2916b22e403f801f001601f49c188c10a02141445a8857115e0f7408a83bd21fd21de4d5887711ca231a4d5c877126a26ac08388c6935721dc49a891f068e281c47d82cf0dce0cac4ef86b90a8a46fc4fa89d9144218a441187ff22fe287410b94a1069a467c50b86cf0e0e190c300859d0b42283c31d8a21140e02bc05089ab289e12da4d5c07f00f201f422c9179079e12144d5519f8d8a1694942517f80fe01f4318861b0b3a16c494286c5142d276643b8935237e281c47d832b00fe01e431b89d908b6156446349d993be) (ReplayFast.packedGroup 6 0x27b4002908b0cfe27a436e946f0ce9279602980150012140484089cb02160ef42a989e50ee226c28b1c155103f015c029906682ab016402b881f23ca459c0aa91632357165437d516382aa10048b380b5014612c4861d4cf218505568b391630812207c02c922505d646c41018154a2d3005400484ed0216154c288415580aa016488b885b024645bc37d859702a9459e8b18409103e100402c80552236492c8b39171024602cc051805910b60814101920f236a1a14a5c51678b3253228b1c3a1103e0164920511190661b7240fd16700be101c202818d0742015440f90852221207e20283a122c610141d0881f0b32459c091916a903f459c20384050742100402a9169103e45e60919114903f207ca64916b02aa1bea8b4c0592a05459e0c683a1080a458c27a8878a2c7015488a481f903e0bac8d6511980aa014c0b081692061159e2b3873ca22706ac0f743a18802006400483a08fb7085c92b45678fb6159a0aac0b1014605540d1508589ea237a83fca1f054e26321f8c009036651121f2c2790356093c40c808307ca1cbc3ab81f085f327a44bb82a7121506369e58053031a0be42c7908885f3063420080530032002417c83f1210a100c1d0907e87e34f2c0c682f908021624889840300a61bec84084ef07e1444e0c69380a21f04ec8bc4789937e26b21d1c6d127550be60c6805300b2420a17ac54329c106369e5950905ea101420483b900b206342c7924c831b016402b805529fe49248f091170b2245bc17580c9024605740c691b085eb4f2ca8482f90b1e100402c801900120bd41d0921d243d0bd69e5950905f2163c2c883a30b120bd4887850109de21e437d8893248a187c35f84070dae20b441587eb0f86528c2df87891105443e064840100b2015c02a82eb0df60fc488c8407221e476488991aaa233032402b80552222476c8d6911382ba06323c4c63b10e10fc600c800907ba18ec1ec43a38802016400c80090742458c203916685f3100400c800905f20e8c20383a1248616648b443a380b20064004923f074313bc1ee83d90c76430a17cc2f500b2015c02a80c905f2489c8f1911902ba0bac0c691b285f31004203924f0b2a0be4277924685f3491c00c800907ba1dc41ec418d831a1e2217ac4010032005400482f509de0f741ec884102150bd602c805505ea101c91f910f0b2253da17ac2f5248644442c8812322cd0bd62c785992226048c8b441b38c721bea0d8c82d0ef6138208bc1b303621c52002c5d9050e4c943d283f1000a0e8c1d0811705f20bd4a86c6d72a171c5441555098af24f2aa83c5a10c461702a27c5a90b99482ea279066a187005400492890215207e05880a300ae459c8ed950703460e3c0a983772416207c86145f78b3e16fa2f9c5f70d4e17caa83c0b10146069aa81d221080a48a2a7fd225080a487aa7bc12322c553be2158614a88718fc048845e917b1b3c45e53cb8802161428753a1816a0064838441d873e107297ac5490df541c631b862d086d265690e907091971fac3e24585a9de53dc4658995022a161428194fe8b0b232ca778995022a4f2c091858509060164029850908320ee497a93a129d624ba9d0c4bd09be1dec3ef89d2a5eb53ac49d49d38a8a16024cad3cb29de232c09194f70b0a120c02c8053132a278c281841913960ee42a2858125ea1382465d4f7016253d405194ef034e1614241805900a6510ca8193a10a0610644e983b9119622d636384bd116a137aa81c05521ad510e05894f5014653bc0d380552886435a9e5d509016253d405194ef034e014c9e581151196410a9e5c0b129ea028c0d393cb29ea53bca21d4eb288553de05894f5014653bc0d3858500b2015c02a94f70d92541c9e588cb2a120454a2195030bea17dc35787030631542602a8053206d541e02c8055080e541688d812322e1540e05880a3034e0164a82950311be23aca5983e722e1540e05880a3034e017c9e58187119627ec02c80532a05541602c805311a625dc4c1805f2a070f9c84154ef8b0a540ca77887125122152a81d4f50b0a120c02c805310fa21bc281841910f221d41dc84bd0a8a136c3de87ef10aa216c02c8053090610641dc886b0166028c02b8871079e220c9c782c9111e0aac31391cd20da080c2e255018c6a172a897c62b225d53fea758926a9df53bc31b8870a9fb085c879410f8222043c39a521d880e102490e54fba7ba0212a7cc62712c10c7e366831f0dc153de02c8053249a101c84454f5864224c2a79c63d0df553c6a59885aa9df21f4242888ea9d71b3418e929ea307016402b805320be460c10391c6a9d324ec4fd81eb11c5222642d888910c55396318866ca9b7155442154cf89da1bea8aec12322b9532605a80a3096e18dc25854b391c6061c469544f840241b2a21c93b030e248a9e5c05320854e864ce886f030e25aa8bbc2f722c1232e4f1818712ed22f602c80570cb217da2c2c93111960c842c2488983d622222c2c0b5014645dc2c29443117a21549e5886f0166028c02c8057003200249d0938123d2492c10284052426491416082670df6155c2ac83d8917b014c0c3899d117a017c84380b501464f2aa21c0b5014625ac435805f114a4e049e5c4b7271e12c29c0c053210d161605880a3034e02d40299175096e4e042c2896b279621aa9c0d44310f9)))) (q (q (ReplayFast.packedGroup 6 0xc261848418ac2f0d3494756158d7a1b046f256139fe618a46b056118a8a15047b9560dac1a3d6ab07c7cf0f8e4b22b06c6291a3557163e387cea9db53b4ae2560bac1618a43138d52ac173fa43158d5eac1315045e856078546453a32ec65d0be60a3434456058da6580e2da86b2ac03035c04955ff97be15045ea55fda5860cea8b4c34922d157ee1a0833d052a08d2afccdd30a82372aafbc637272d57d62a08b18abe72dec2a08b7cabe318d4474547d877251f2af7c2a3251d57b631a86869b5f36bc2a08db0abd7348c2a08d24abd3130c69053fd8c724ff2af3cbb10a822eca38cc7190dad579631194811269578e3158798abc30ef4aefd099126957761de8941213342643f855db8aa6050c1a055d9897e575e25e8f9ea5b71b1496d55d58a863ceaae9c3bd1dc55686ad08438aba3150c2a28fbaab9f150c2a28bccab9b12fca5555cb839e49f236cc3490db157261a4883cab8f150c2a28f38aa67129c346552f8df254bca16847b2a6557161b19528ab8712f438a55c1827a0dbc9b38536ab7f15145a755bd8f1620aaaddc59f0d7a49f2adcc1eb231156de4169306a6974d2c3475169830e45a2adac797268514ce29986b2a9571ae4a5555b38942166aad8c34d067556be3e08747024956b624e8686ab571b24382552d8a9a54b2507c3b3141d569631195a4ab4302ec05495a0ab530a7c241868eab4f3d3c3158d1aab4b189468b55a389761372ad0c2c12b25567e5ce8545174500fe01f8094ab3b0a7c137559b84020dfaaccc6231ea5565e06c8094ab2b0d34385559388de11ec345559189a604fc29b558f8d564ad2ac6c46f086d562e1b586d10e115106a2084e0ab130eb423b8436aa5354a43845587897e12f47cb5585897e558aac1c6e30b42188cac0d2a90b811e0e37185a10c461e0aabfc6cb0bf1556605380a92ab155f608a94bc87cb1f9449a40c5818a0f924d4c005135125ae002896a934b00144d2557b8d7e1b62abcc28b047555de8938386aaeb189c8345573a9621b72ab8c3cf288555be24f80bca6934d2436b53eb8c464faaab6c483288555ae1da843aaac30dacab055698ef61372ab3d3550d1555962418674aac71b8c2d286bd2a195586368870caabf1b3c2d485f8aabb11ec14b9558aab71b3c2fc551d8c865472aacc23b004a10ea9fbc6bd27ee2372aabc3cf11d153b61b194ecaaab51b426e52e3a5c6136a40cc0511031554e07282c8aaa34a84359554f8d924ee2aa6d29b083150aea1584e08973161c25c86dcaa970f9c2ed5549877a4af29a0d34124cd551e24e83cf083155160b580bca89351242e055438c423fb2aa0c28b059154fe00288aa932700144c94a198d6e2862a9ec2970d1154ee0de8293047553b638587090d9e53faa1cc6c90e11286637186230b4250e2506cff30c4e3faa505ca0b0c42188c5064a0b9416189c50c50ff819a43fa3dcc5530f71400e1cd9002a16f42dca7654cd868e53322f0c47f0bc10e8624183a08e6b18cc39a49418c462502476c54b11d9518606c9460aa73031c0425495851e5252423c637108d0c5e0638316aa631534a98516782ee459aa21c559288505b60b6811aa8fb188ca3e417381ea05ca46ec62111b954de2a29454a853150ca1454018c6a5002a1ac62f2869284e0bb8a12a7a305dc9e85379807a4de2962c60f258949fe149927eaa6b54aca9a8096a85b10e421b8025076650b411c5535801e004411a80bb086d54ce37c87050e161aa419b8536aa6304ec29c552f8df254b609d85370d620d02a95c0a7015208d40128436a7c711f49f155298d560ceaa93c29f07291c7638e926caa4b067449055238dc217c42f78299060e11f49f185cf2a4306d40fb5277a4ee0952a8fc365142d54761a68a16aa37204c33b5519839e18aca2b5517851a07f2105c1cf0c56082ca2b87eb0eb154560da81faaa2716ac31785cc86070c0c30b55118cfa51bc36e550f8d620c52a84c2d50679026606c8098a9ff11ec14b86110cd953de1a28b78a9cb150c5d054e1a9c253943138f4ea9cb3d6ca70c6210c463d42a64cd2b0c523e3a1d0c407074152e636985a90bdd528e06e82c8a8cf0ef462845c58c4e17149e5c8c10ced284e07e8a12a78706dc0f253ab899614da9cdc17728a14e062da8026a58706f4961524fa7860dd2924c6310b6e10a430a5243858218e4164524181c206840d382c1059248fe2a981b28e6b08ac13740418082024a397c07301d2058c39a41138732118c01893cf10321cbc08987a507d9489e037806d015200441fc49658d7a167c4b286d6a43b02d4059863729c946d62c486faa36718ec93951b18a8612fc26d51ad8d9e48ba8b4d4670b0d459e2988142a15701c403b90aaa2c7135435951278fc61e52861d39b03c93fd60ce885487e30a9c1a4838687434904204924a831b152c22d4155a24e1caa061c8330dad001600280c3080202d405184b12992430a061c3a102aa016402990832102100c843400582aa0e8402c8053000a420c029908100a6030c2cc90428187100c9c0400582aa01640299083080205547fa818d0df615740c0859b07e2058402a8053206e40bc061800487e302d4051844f07e212ca7fac015001227962a785530215001603883a102aa063427a89e508da458c200805300923fd47fb908122d2100c84386fb0c3e) (q (ReplayFast.packedGroup 6 0x59d416a9509069a2104a2c83d92c1a04ecb0e96c32d8a332c69e8a75022a54dc0c395aead8b1b8c2a286b90692572494787bf054e54dc7da56c38a8a1ae42a686c90d661bec25d96c109ba15743df877b2b921f7c2c0818714c90f66420835d02761534b0e92d507b2298465b8ceb0d8e045425e95370df61edcb6087c32d7b157427c43d986ba153409d92d52c3a210408382d528b21514b3a850b0d921acc37d84bb09ba1edc3e196c10aba0f645558d8925923ab21ecd2d528b20b0c364961d06824b0c95c96750b9e0f6420585f52d795b062a6813b2a5e14e2b5ecd7b187e3a2c0f582a52399572637186252b9106c61ae813b05aa4ae495681b106ee1b54b0e832283630b541ae813b2cea4ae40d8813b2c3a4b54b28882d0ef654dc74141b18a8a18ec2e883b903621b721aec84106b941a635a9068acfb1c6c3c9435d86ba0b54a2c81511259548e1a693fea97f0d8c9ff96a50469516631a967ca88f16a4a9149bb8c8626de2ae95aa86bb041cae382d506ba51644db92d506c604ac09993ff2d4a08d40e2814b072a0b1405496b70cda1b3cb1786b30aba12ec79c94bf0a3d26dea2c8f4928b23eec1ae960d020e571c1928f4b137626dc68a8e8718d61ad41a4879910261e3c153933d2686511c33b928f0d82057c23380cf0c920d6aa2cc10728b24b541b1813327fe5a9411a802502960e5416280a92d6e19b4367962cad4b02ec14b96b6a8b30d74b0681072d4a3c9c79f8d1b1d1a1b9435a81072b8e0d24a3b881d28b24fbc35f8dc2ad4b0d74b0681072b8e1b8cb5286b51a263a14a3b95fd1b415a96371835d0d6a583408395c72d7a343cb528e80ad7f0aaca8856bd86ba041cae384bf2ae552fea5f87cead7712fcb5cd4b124cd0d761ae96b929ea3d32b5cc35d1e9a3ce47dd81072b8e3c84b068f4b0d7212fc68a8e872d020d24b4fc825251e1f2c1a69509287204aca6a435d86ba3cfc1ae969f29ea3d0ab5bc5770e155a7e371835d020e3c7cb0681072b8e1ae4b5651698d7245a2b24cd1b18e23a34ada8ac68fbb0a9c1a4969e86bb041c3ee835d25aa04aca7a8f2b159636b425f8f372c92157cb0756b38d9e1c1ab4fd4c7251e449e32192d68fbb1f7408395c718ca3c742af9126957b0a9c1528c408fbb1f7453287dd157a5acab0bc34d04224ffa55ec6b90dca583408395c715420a9c1a4961715791f7608395c70fba347c63a86b90dca5834ada8e908fbb587cb4f84bf19ce32ec68881870abe4b243ee89d2ad3f1ae4372960d020e571cb5b8c3f2d3e319ab5bd61f097e1ae4372960d2b6a35ec741855f25921f14b5ac77b05e95ace08395c71e523474b068ac90d721b94747969f1e695ac600289a6ac2f04acb0b9508ad5f4fbc40a8674a8df51bc33e54c7854e0d24a6356ad98d2344c55f95b51d095aae15382a5188956d61a481872b6a1bda893ce811a1e2aec0c38581224e4d0ab54c47908715a9e0e4820ead4b0d2483456a3a5720bb240bc2a7102d5a863e5851ead3f0d242af969d830e2582b4dcea3069234c2b4cc2ab17f95a5e2ae9695869a50e2b49cacf2cfe3dd41538d22ad23130c2af92c887b359d4afd92b9001e00941ec85cead1f0a9c33b568d877252aa1e9c3d30b9d587e1b5961e8f171e2c40856819a2a0a946355635854e0a9462352d586c64b523b1c479086d1c4e32f84970d0d08760d687130ec60872b18c5a90b9d516637281072b8e587409581332d02583441e87d328b21574b189634ad1718d4a2756898c6a174ab3fc187070d571eae3967ead0f0a9c1c356859e4e1894687435dac3a04cc09b835ca8b312fc407435da8b24b0c368835cad071e6437286e31e7d3eee37286e31f755a061b5958b142e197c2bb567f9e42150478f567dacea4ae42e647398b521ce2b3dcf3f0c4a344a4ccc005133151cea3986d6a993532431086251a5959e637286e31ee5542ea859306acef1b0435e8db4aceb1abc2d795fa9f7f15142a18fbeace70a8c1bf56718a8a150c758486f800a21bab16c02109aa58b2b37d655067559b62a08f76acd701ec00e95faac431b241b1962f25da12042bb80ab2c4159a623c847b2b55599e2d286450c0159960298059014602d425a8418acc70cec1ca96618516035c162565f867a0cfc03e9654acbb01ec03e833eacb759540139659826e57eaafed61d026e5874afe81330235595e0548576acab0b841718026aca716bc0e356518dae35fe36086bf1afd593e0d38158a5ab0cfc19e807d0d564b52b26c0bb01520b12ac7d58f2c5d592e1b18392957b1b9441287cb259a2af2b24d2cd1e6d591e37286e31f9d591637286e31b99500e41b9402ac8715046d056418556362ab1fc28b046958860bb9620a5ab0d8c96a833f2c7b0a5c383563b8d7e1b046df55fd85b60dac36895fd063158e62bb84810e0d58de05d8576ac6b0b6cab0836b0da258ce19d92c50d6558c61b59366ac5f0d8c384562d85c216bc359560dac1a18943108d1cac5758ac7e686251a8958ae31086291a85584eb0986250c42358ab14cf5d0c4a347a503c6250c4233220ccc19907290d761ae82db140d589e31086251a9d58962fa85f12c4711fc1fc5621816e05f496a55578c76555ab0fc6cd05b60cec19e92c3026604dc503561d85b60dac19e561b85b60dac19d55cd8dca5732b0cc6430ced) (ReplayFast.packedGroup 6 0xb540a892890c6e1564b0f86c902760f94a8495fb06824ae41a6836f002e070ca3292ad020e4d3425d808902b20604485854509ba1f043cb8747122e51fc1c28c0913af0aac6af49179d56361c9748aa892170b0c0d88f671f0a59247c78d2b1b6e2b5c64082ab039e045486e48498b4a1b1432287d183d617722c1c0bb0b05180e97684812871160e1b6857728710f962b984230a7102360a892890c6e187cb0f81b105aa59acb6883e50a8a15042c1813b02661f4404685410a8a1bd42e2949d07720f3474a86032d251f46ab78107139d171636492e28b070f942a085450dea0b54b358151251218dc30f961f0d9206c4afd8341002e084496181c3038a041c2c18d231eea3a5463c8f6f2d565a4c0e7878f0ed209422c1c2d5020e54241b7834d06825b4494485832d962b4c6938db31ec604540c396cd28fd160eab7834d0c6e187c2ac86c90b42160c38187d10be20ee4229815903021714407c3810c071e3c3f589348b8b3a6c6748e9f1882191455e81cf0b89160e108861f0ab256ac29c8643089218040ac8803101206043a187970702203a1f2d6d105aa59ac0a8961f0362180c2c1813b02660f94046c12b011a0f345698db31ede583c7b14783ab8a13e2046c6c9011a5b4c424956f0a06275a1f2c6b70b0604cc09d812b0c065b4416a966b0dc6054494486370c3e06c424783cd07721adc371961f159e5a8c3c192cd07ca1f3a3c1cacd1a4256d463b448f8d921e0c046d5ab0aee02a4247847d08f202323c1c6432da6212448594c72ade157c2c245838c065b4416a966b0dc6054494486370c3e587c36481b12a1257ec1a092b906de005c96181c3038a4ab4083934d058659d42c18e9915a6349c6d98f8718fa3d8c08a8abd1ff656d22c1d56f04220d3431b861f0ab21b243c1855d0e061f442f883b908a605640c085828f07168435b86370c3e1564ad585390c86106c22485ff0f060564401880924c206043a18797122e203e4078e92922f0d24b4c8384901f35f49748aa28fa315642b9852d017a022422b45838dc61adc2d089350fd21fc43f987ef0fea1f8c3cb88230c02160c93086710c8a0e1474d4603ada20b54b3586e302a24a2430f86c90362180c095813b02661f444078917293a4b8eb6995ab22d311e42bb4917890655bc441897f22d2245a407c6b9251218dc30f83b9101e50e41a692e3097a136ca5587b70f964b3475983491a814b8e7538d3528ea3e9a407c55d2d5a12fc971880ea93b156442484572b5602242bb847d01191f46301813302761ae4b6882d52cd61b8c0a892890c6e187c36496812b56190c3e896d3298e527442454c7890655bc4f88979298e243ab69c47b141e10eaab7c48f2add1f4632185a102561ae437194270abe242c290841b10920ee425f95de8a4314843e885fe9217120c247849f017a27a448594c712ed21262ac84570112023402c8848a84f12fca13880ead93009426a568182a24a2430f8603027604cc2bb80a9091e11f423c808d293b0ee4b64408d8ab2115c046954c8c075b4416a966b02a24a2430f85590d925424afd834106de005c10881c309765a04a4e95ab0a72190c20d95550c05527625d85590aba15cc29680bd0112127c0ac845703020ee426d877b29395b461b692ed052e4ffab40c4d72d0152fe96a813b02660d8c16a832127fe52fc0db82ecad9f04543b982fead9b04943a18790ad97041c74c5649820e3a720a8c1512c5b041c28455a78d6e0d24ac181cf18c935662cf8d58ab4b1b1c942535dab4a569a0a8c6c903620544498850306424d74b2495c72cf25a14b1656a39afa2a8c749960f8986583ab24c6c903620544281893106424d7435c85452d46569cb2455cd8a8a46c4ae687b706921f2c9668d38ad9313843de87ef12695b0e67681cf18895ab62a286b92d855a8e0d895a50dc6151435c86c902a2140c498832126ba5a8cb56535d85aa59ac0d8813b0a9a5424afd834106de0db40078017004a071496183d907be15cc381935d28ca17c434680dd2d835b1c20c56a392620c8436485032d45583e2af960f25995a8e25f85130a8a1ae416a80ff09ba5b0409596a2ad8f4f0411056a3abf60d0401284d50385054632086fb02a25a8ab62c6b72b05592679f86e52c915b0e5738c931a8256d475956c18f6e1efc3e592cd1d06572468856a38c821bec2a685572d030b543649675abf60d0401292a1038556be7c28e9d1a562b5cad78c80959f3dbc6918e9518f256bc567562d95763a046878c651e4656be35b95b4a8b30b5419096a2a1f70094b16435d853628420d8c2d506ba04ec95c92ad2c3a4b5419181b1020e0d742a6892d02764b54b0e82d52a120d041a696750d92210435983d90976157487d535da88a4d740ac50fb9d023ca46878349157a0dfc3c887c715763c749648d9c836321040d88f4906ba04ec16a950906824ae496a83d90e021c0cb0e9459255a4d340d88323288e0b0c7a58ac11e5e368c7a3968121f554d635c84dd0f6e1efc3e195c914da330c9648d32a85b0b0c7608cef1b062a947528ebd2c6a43ee08a864521f506c642081b087b3153429c942d2a6a54ac05c964e83630b541ae813b25724ab40d896752c3a4b54191813b25aa0b542a2854d0d921acc37d84bb2d8213742ae877b0fbe16047468187158d06c60d8835d0276))) (q (ReplayFast.packedGroup 6 0x51d44b5490faa5e02342c1966b2d9a59d4487963d13a30d8ca3e490faa5e5b349c796590d6e274400b80b313de243c4bc89f1046a1b8ca2456cd8d921b3cb238fcf28fe351c7e591278c8a09024e8c08d2cd6160ca9786b72cb24e3c893963d2d5a3ae47e78f771a8e3e7c4e895c8ad971efc26e56ad8d6604cca97966b011a5b44b558105029624842b785052ad64e240a6563d82661aa426a801907560ecc0a6836d2c7a0cea0a6c5532d56115c0a68089124215bc05e56ab8946124405e5127867a59d41a686c91d72591c893552f811a59ac2a9813b0ad60cf4afd95c12a621bec1b680172a5e4b3c1f280bcad471ad4abd4dc98a863722b4fd2d3072d4e062d99380a62f18dc1e69316ac0b5814013569982760cf2b49c6c12b955a0602383db004a0792ae5c5a10c46572ab3fd1110b8159ee2a28c78acb358ac9c7967a811b041c04656218c4652126dec6bf0d8236f2ae1d5c30fd149de3b4878e943318ac3118d60900b0d2450c862b0b421adc41287f50c0211ac40e87e512821e6440982a7100a49dc33e81d3018e54e499884868e331b0438c54c78d6e4a3a402d4c71009560e1538718aaab0ee422b54d58cb2258c344935f0d0d44463f79110a97f4e3c7464dcf9b9e4e3c6d0549d8fa65352120c62b0d6e09043cc88252b06204c3fa8677047e532aa3fcfd1271e3d0a123ced5271e3a42120c24110261fac40094c5048e532a93dd27b0db951f6b198706a8b318ac3118d42a85b08443218600a7e318ac3118d2aa7970844128527ba4f65312929d4b10dad49461a4925328fd449e6a394751fa13ef625f86c71d610236046850a9f770c8c9564fa3abbe13741dc87bd08ae1ffc20d93ea9d6304540d84ae5833202f2566c3bd1dc91e0e26181b085c707ac87741b18f06147a08cc7f30ebe4942046d4bf023202340d88f45011a06c408c8ebb1a923f542ac93951fae0a9c1718fb7159a041c7bc4acd8692189437186b90a8612fcb4f42e3ac3e046404681b11ba63e8409d8ebb1a9215649ca8fd7054e0d2416a950925720d0457782e3069a4b0c08a837f0f223274161874321ba43a41018126823352fc0838119011a3df4566938f1e912b3608c808d1d7e587c6a6862b0d6e3f7c5728fbb2ba22b32572cebf1a9a3f7c1538dd715e20b5409d92b91f460b8c08a82c31942073c86e4abd8c460aac9e594c492171fcc3f5879710260dfc1ecd1270ced046608c962107b1160e010965887b3023408c858307b204cc2e285590a7e0d3431186b71d0e242c68a4583820e160a485c3490dc64a3c1518c6a8fbb04549f845c5a872180c2bb45838df60f640958119011a06c42c195c70c823c8468a86230dc61adc74383492b92208c3e987ef1e7212fc28f8c6b0aba54644b18f468b0704641ec813305aa17142c1808d0a121f7469f8d250a8651623eec08d02320f64099858305aa17149ca942d2c3e51741618abd1d621f742a18f951b922b947de96ab1ff51f769ca81330b06188c37186b710461fbc3ee8a031946242c0e7947c8fbb1b8c35b862310461fbc099858300f61f74241949d077224d2758c6230d6e25f4758890b0a860ee4a134abda72a51747b08db115a23dfc63d8abd022a073c87b82eb21b950b637a967f2aaa0d2469f84bf285a516669f84bf12265162aaad67f0dea3ac425f942d1d6212fc4be94598c46242c1dc95dea85b188c37a967f2bbe0ef468183491ced242e03d956f29390f6608386c91216046609d945902320f62407c7c509f10f66b0f82e30276023416a95092da20d04afd92c3002e0714a1683d914da203c560542d9b46203c66143d9ac3e0b8c2a6808d07b234546778d3318064e5408a82c31a9e4fc615590f887b304ec16a92b90d920d04afd81c5002e4b0cb6895092c3e0b8c046880f07b231ac7978703039e04542f890d903d63d1a407c54d02760d04108836f069a1b2431183e5272a51ec04481590302038c9f893eb2996106c32184570be20ee4407942ca7e3188c40188090fca1e5ca3f93f1188d54d61518c7a823304ec04682d52a1257ec95c8021255a041c18e81192cfe04ec364949f09760d0437a808d2aaa0f642ae95351d0d22d608a88b4aaab04ec364949f097615341a095fb038a4b0c37a808d272a5554ad585f10aba54d4a16555582761b2431186432aa959fe69283491d2d230637981cf298a230412042e3a8ba047401082e32bf559262cf880aac1f1b3418e86e0a8930cec1a69474849b0aac33b42418b4219dc120824d2892532aaaac341293e084425d95552995582e15383492cfd57363cc878f2d0d3556b0586210c4a188c6aa55c58066400aad7c5452bd5532e2d08600a98f4ba4a62549fa93e57eaa13c6e3255224d2974c76d0fe549de1a482a724ed0236a5f808c9edf15142a08f6ea5c7045427e52cd8692498615392592cfa0dfa7fdc11521f12b3e37286e31f992b361a48917854e51d43cc834d10265864976420b83d6082a485c2d52ce9123e41185a1299505461559150811b041c284808d02a24a24b0f81b105aa5b44b35890b159a04dc09985030c6e187c48b86b92c2204840958acf1ff61ae409586e52b9a0ee42474ffb95d637346a18c971f36045480095b4959f3aac75a855f284d2b3648582d50d9257ec1a08021004a070c08384d4922f5844b3c95ae9217) (q (ReplayFast.packedGroup 6 0x1b04a3b92670e3220ac1a687c3067a3d9c48c907f15ad241e35b9574900f57f448392e9011a201c08095cb1905201e37a95fd011a201c35d86cf0dae572c419882b106e1c6c3e1879718820a9c92c96870cee120c0c08645124236d47b28f7115aa41fe2ae84c3258d201eafe8133011a160cb3596752c7a1acca3e834d06da41fc1538719125e2464b2c856f0876201c0a68db50772259238cc6f50e3141feb1e86b302663a4c4b986bf12325964af2856f08760ee40a64907abfa0234b358d23197a1b049338a67105620d43e18745197a241c0998553121e348408a84f9024a15740c0891920fe0562974d6790d6e4f5489392e90d761b3c99e83491d354f5674f94771b714ba6046966b0b0659d4b1e947d06da0d3435981332cf21adc12086430e0a15bcab592e92cb2053440383b92cee5792974d47512e506c616a81b0a1930d8c1ca86810e0d41fe2a986fb089e24827dec56b285d3e8e322954a9d63190437d4aed839e2af255fd6a11049286e24d850c93df150c25e86c7022a13e44e8d5690f8926b69748256933302344c9c5530df522d6190839286c304ec19e835f06c20bc6b35808d027657ec9678017017a108c2b49530836354bc0d882f1116a232e7a185431e5522d6099952f0b0659acb0f8121011a1b242a986fb0c82587c37888b50a863c9c6878d9d135a3c7436389f10986157455d8c65022a073c27c88cb298922d6046850507ae587c78f8a151b423cb455f811522290bc60d881332a5e02342c1966b13260bc40ce92d506c657f41ca833b05164b0c11a8017004a06dcb5584d52a4a15742b7843b029a0ee44e886cf116a150c6978dbb190a3e340e795b885e31bac37886f50d6e26642a194491a5e3e4475085a113de1aec36886cf271e36ec7c682f11f2527be7c885a11d42277469781332a5e02342c1966b2cea58f49c7947d0d6624647c9834d06da15bc153837f2ad61e3c0a687eb283d2666a9786b71d723f3c7bb8d471f3e168425e89990d761b44367947f1ba23f2c178c2a70c8a19dc40988151036202c3f687970bba0bc41bf4999aa5e27cc099808d0b0659acafe96752c7a51f4359891906da15742b7956b029a0ee445a4993aa5e02342c1966b0d9259d4b1e89ef0a0a26642a1899293df1b24b5648b59eee3e7c6e888b515d926fe98d948682670dbc099833c923327bcb55814b12411f4e1de8ee68a430db4330870683630234b3585530a4206c40ce92d506c60e54099833b051608d400b86fb0c821a0496982478ade1c2a0d8c52126ba02342a981b10d921bec3208d1f0cde54bc36496470d9e1adc1238f590692208c3f7951918e906c62908a1b0362347c50d852103623d7450d852103625124a97808d2cd61adc2a98e91138e572437d96750fa6190409581331f7906c604685530df61904282961f2a5e59d4099812b2cd606c448789bf1232331c69c89f10d8e29c42ae8eb0937f243c9ae8d0f2bc233ea0d8d52f2cea04cc095966b036226fc25f84c31ecd26fe04685530df61904282961f0dca4d744df95d32956136c1a487bd18961fbc89749bf9ece276c6db89f10d8e15747588ad6836306c425f84c31e3906c604685530df61904282952f2cea04cc095961f0dca4d74b3586b703623e8c1a495c929561f4c4df8fbd8a3e15744f84fa3a6ba578473741b1836215744d689f08363147c3e995c91afa3a4c36381b1022a2a8a50dc5212a5e3d0ca978d132a5e26cca979675026602342a986fb0c8259ac4f8855d2a5e286c7d18f9b097a3dca7d1d52f1d0a569c25e8f2c94370234282961f26ba54bc35b8a1b0dda1a4c37196452d063e6c57587c5258d286e9ae952f14363ad47b995d3069252aa50dd52f1d0a0d249ae952f2b4e52ac50ac3bd1db527c62a994130e0927be1b6833b052e1c2a487c4bf2bd11486290890e900f023409996ab0b6a596c403856f2ad601140a648078e0a2484334819a8a431b94a97808d0b0659ac2a995fd271e14840ce92d506c60e4c1ca812b2c7a0cec190947d05160b14a2486cf13be15747de851f0f9e1eec26e8d2f1f22449c7c64521a71e1b944f786c90d9e51242908a1b123a287c8938a148a433e8c099812b0d9e1b2404692890c3e4e3cb3589f11a5e35846b18d5d0b421914aef85210772106c0a6836d0676084414b94cb0e16527440349f19f4604cc095808d2cd61b3c36492890c3e4e3c37286b720fe0cec10889f11fe63b54ae483490fa6208c28f87ff0aba4324a6549f18dca1adc4f88349054e1e64412878f0f960e1c28f81810aba1c2c490829727a9512625f84c31ed541fe36786c92512187c9c7834d06da1c0483f96ab24a306044904fa38d9e1b2404692890c3e4e3c372966b0aa60cf4afd8341069a0db41b78701002e0844b5589210302054c83f8d2f1ac212fc7d1507f8d6e49444f88ed493df0234944861f271e1b94a9785832cd61adcb3a963d13de51f41a69449131a247483f8349298d5126046966b0b0654bcb3a963d28fa0db4afe81050d6604cc09592890c3e4e3c37296ab2cb2596c0a589210aba15bcab5814d1f7a0ee4a248d2f199634f445a8a749f7b3e4c6f78b071f7a3ed2b2cc3ab076a0532a24c6b30d6e070c2da833b069a51d44f8ced3224e3b3a4f7c08d2512187c9c796d12d5a005c11a833b069a141400296b11206) (ReplayFast.packedGroup 6 0x1c6ca05867d053e5bf4b7a8394adfb37b46e1926d10661c6cb7e8d86a81736a42a8940aae171b3c3358706a8df51bc36b5707a7ae1c2ab82c9630cb21de49af8688ae0353543bc56fd9bd6496494b8cc6a6ef503c3bd87cd2df6166c2ae856b1b9a150c8d8851d07720ef420d8da926ee377ab7dc5511b51503e2c897010e0a1c2414e8947128a5c14a078ded0b2e16442808db70d725c1c6f596fb1b0e5c04384816f0e0a0a741ba834d015211ec0d095311b9a591437d85430c3e51d4b7e8cc6a81f2d54b838deb2e0216443848705053a5bec6c3834d0c8606044a38945033619a46f29307281e20cc379871b0cee5c261558c20ac2b0d14b688d72a81f5854a075707ae02251c4a285910e0a1c249dc829d2e0b066c5aa5703833e5bd2b80d6fb1b0e165c3678de50d9237b4b808deb0366331c0c09307106e1e5c9a18c20ae031b246f696fb1b0e1aec2cb81810dae20dc3cb83f12dff331c37d96fd8c7e36a21c1c349054e0e0aa08c65f28215bee0ce8b54adf30e44b7bc29129215bd61b4836701795bce1b3870705224ce2b78c19f07295bbe2b5859aaddb3d743108f5e807700ec03656ebacd60b12b27c07b00f2593ab74c07900fe1172b73c07b00fe14eab72c34f06fd034e0698096adc716b41e585caad9b5b3474256e18d5e1a9c18945e98bd21acab6fced70a8a3b720ecc5af03b2173216fc2df02915b762d796acacbf009c09b965eadb709cc13a82b504755ac60ac80ff2d615b66169945eadaf195cb35868aadab085c12856cd8a863a02b5dc6510c2d5ae6b2d868cad6301ec01356ad8c6a1732b27c0a10156593ab1ec07f2c795a860be833cad3733a42a28ceead0f15142c356838a8a3a02b3ac0a1015a0b0209cc13920fd59ce1458236acb702ecb2d566b85160a4430b5663851608ca98ec0b72639596e05482c0aa7300c4a9c565982ea0522b1ec3a7004d587e05d8232abfb31ec0f58f7aabd30aec13a55e1852a08ea1d9c3b30869179e18a85e70621575e1a49672ab730a640fc55b1884e1152ad3c54d09a604e4ac287630a7556162a692d50a6e10dc09c92aaaad75124aeb8f76aac704d429b519181fe4a3216ec6d305ba1aca8bec7f50c0141ae0c39342a09741ac825919122f9555618a80f981f21acaaa5c2cf0d6a5612a97c61b0cae08caa63c5cd0b5a16bca62c0ff004d52c616b82d9004d0b7616e94b0a8271ad4ab1506ba82641aaa58c2df004d12c623984b0a93b471c27a90e8a8ff40dc27a9082a8fb43e427a920ea8ef001446b541f853607e27cac4db236212f47ca5413840e080482d53ef869e0d149a053dfa0ee481410291d2a387077c13a509d81224272835d1c3232241aa9eac4bd1c7903c607880f30d654e4687b82f723854bae36585f4a5d315649e952d58a9a14d2963c8e31276215c4fd50c9833602f404387b8a0ff134c29b4f73890a3b6a7b2c1df0ba10d7e1af93909d6350bca988eab89a210da210c45b27be10849514abf897e150c55f4d799ce635e408a8a9e9d47361c55481151d55240e0028902959f08445674ad5827614ea567c41b0c091b6633f87048bff0e941fd4583893212b4a3d43618b4217fa0a6c107029906c61b1833a829b1b6456a8d55159e023436c81b10aa61bec320808d033a0d8c16a88e50b060d8496a963d28fa1aec1ca833b051604cc16280a30aa6277c11a8025254605341dc8ea30d9e1b744b2882d1f92150ca1d4ea39a5632040e7948295ab02340ce855315aa1aac86486fa959f0b545674dcf897e12f47ce4acf8db22b545674c87897a321a56ac08d11ca06742a9813306c60cec1ca82b7273a08d4a92801725d52b3ea9786d9011a154c37d81b10c82160c04688e5033a154c96a83632c7a0cec1ca947d05160b14b3186bb046a02a425195e5004a10ecaaa48058a86368236cc2d50db11c662a18f3e8db31b640d8952f011a154cafe86fb271e187c38c8805159e3cfc68d85430dca1adc56a4acf8aa61bec30f938f0d6e1b8c5678543097e2b54b5c8cba95ab0d24a3b881d27de1afc6cf4acfa71e19bc6898dcf0d82572c6344805a71e57f4793938f1a1e367436095cb18c91c669c78e8d271e339c9c795fd1af61b04ae58c3e8db335540d8808d0aa654bc7588719011a57f436c88050dea150c7e68dcd1a863ad43609267054e20ac41b95110f861e5c241968715d606044908f9b0aba12f496348058db257f438c86b7100a2b545678deb28ee357a56ad5fd15aa350cb5d8cc695ab1adc1a48ad52c8a55d256ad47724ce1a74a5848058db257f438c8eb52d76361a36cd5fd011a1c6436c8543100a2b540808d452b96326256ac5430daa2b5466086c1290a07246c0c32305d92b562a1857915aa36f4ae58c1895ab0a9c2a186f50b421b8c35b86c124ce572ca42882d106620d441b95e52a22074c38d87450f2e0ef426c867706fe202c32186470c8a0d3417990ff0e0e049c3678ae8900b150c6768d810d82572c62246d9abfa1c6436c88051982276e25f92530d7e32fa402c6e30d82494c99e84bf097a5a6a36cc6e32bfa1c6435b808d100a040436c808d02021c6475b8919897e494a402c6e30af224641a48805054e0844ad894c69233201c6bf9252900f12fc25e8ea28e331adcb3c88071f1e3a746958f73054e34ac74e89db2cd6023409995fd1b6e))))) (q (q (q (ReplayFast.packedGroup 6 0x11a41f754e98052018aa65c6290c4e3412a53c6c10d7e364284dc0a5017212ca197c2cf065d0ac60bb814082f705ec08f407580ea01cc84d41ad835a08fc15854899596511e79b81151b591dbe03a8277047e1dba90cd1cf05ee48623cfc79f0e614f1606f93c4a87f2f6451d81871701502e5a78b1b03d62f62149c1bd052607da9f9d5210072029c94d447781b6069a035c11f023a0294006806a875b11dc1d6822094672de40c38a32940718bc50153ab809a013c18053778c7209ba9abc42b27c94bae2a3856b0a6d4b1e14d81fc86bf0d7c9ff935707214a562af943ea48b1f043bd87970fbe0e1cad48586a42f11e421a4655ab26195430a51c7886614d2495c92b235b0c6c9db42a98b421fbc3ff82a90b81011e023963c92c31e644b0878f0aba5a541c0448f8d6e123a8c1c5d92451457693981a2a23305ac0a050e98c6e18fc161409f8096027a83ad30b03f5232603e807904da23227b2c469073e0fb2502c2370466071430a4a038b56185a4ffc6530d1127ee329861693ef15249d5467f8cfe5532065c0cb00c9278e2d8940693731aac354813b27e650ba4dbd10522ba41d24cec611086d25f605a80b30c6618e4336495d8366023249dc0b50166181c3364913859e0bf2471c4bd09ed21f69d0805900a61064220966490a3101492241e987a25402087c8e303d22814a75810f03d228144f185850aba24ec43e81150fba258ca7447dd80ae01548774567859e0d3c17e42f38c461fac400945705534aec0e4821104dd07a617989fb0d7a508c002899d021e07a42b382bb0551159e08787eb000a267417989fb00b2014c489951913ee551c4dc41e9821e00144ce80b3014607a416082a9908e26e20f4c2f313f61af436b88370f2e20cc3fd897d021e214402c805700aa014c02487dd0c86194c4ff85a50bba176ca7481e907461b444ae834505a60c641a6870306fe0e0415482050302422488c947f08da159a3eec10f0c720bcc4fd86bd0daa1b5c41b879712fa015c344829f0fba0c8c96347dd8746285c4ae834d28151ea631c82bb0d111a8e08a90ee89e7139435942f3917a043e50180b301460154279893b021e28144f18931064221f44be82c90fb9043e279893b000a267450187a913ee189c179864300b2014c36086d710661c6c33b8675090610641dc887d2906043c35144f394061ea44fb84f305e6190c02b805529d60b4c3698a05062a0c6c9bb897c8d470a7c0e482012305043e50182f30c86189c36086d710661c6c33a8677055a001427985d510a2118c0878399252a0fba087c2a1055a1b0436b882b0ee620b43f58627290616fc0e581d104021a8c2d1810f06011ea68d684f28baf16a402c805725d513ce2eb8a0500ae0154a75893b29d221f427990ee8baf280c4fd82f3016a02cc33686430d7a001436b899d10661c6c2eb897d055619dc30f86290c4e244c4dc89f7079e16ac7b245d785e627ec35e86d710661fec32191f729d21774415877312761a8c180887d127613ce08a89e2883f1ea420f42f3936e485c02b86b5288e27ec35e86d7105a20ac3b9951f127653a4a4482f305fa0b3c4ae836323ad0bce501864513fe485ca8f893b016a02c41a687072d6e1c2c35389e305e618cc37d85270c290bce50180b30146016402b8055058a244c15291c721d2403c2eb84f305e6202aa44d51f29d2015c8f654078c66501aa23c05700b217ca90bc05700b217cc501897d0556028c05982c9242e27ea4dbca05136e161290bc05900ae485c90785d92399503e1dc84830831502e1a2837ea3ef0c6c8fb53778c4e1b741559470a62f18d41e888e8a60b18b4b5d52e981224ba21b0c62306c12b562a68ad487cb152c1f252bb8c46532a8cfc555262d3736ae795e6957f1844aae49358c4624d2476c63111d904e62a6813883b318f40ec416d81da05b24a3c0252911044e0268112818b0144062410f809a043a4a2c6e3233d208635b94f88c9b01dc32642198432208222cc6cb288d115e22c86f908ad206e35b95e28e3b1adca5342b385720acc05e467b8e3a1372210c4211b6e041c5aa4421a81e19ec3ac8dcd0842370a3acc5472ddd10862a184bd09ba108438e8dec884319eca0784212df6166a210c4211b0e19ec40d85051b2e14046db8dc3097a4ddc3e287591506503c4a389450aba15c42b79305017a3794610805f18421b241908393072e1c0ca23829f0572377c10781cf198d1086b7d842106925bfa210cb55103614046db867b281e5bec2cd856b128e15c44a2856f017a36a4b228dcd0aba1ae404484210c3e4b3c0958abea4c3011495d810a9037206c3358de52e12370c2b58dcd0986157433d85050a02365c6db93770f8a4c1240dd7091b8615ac6e684c30aba02ec364867b25da0a6428285011b2e36dc9bb87c5260a37942f985f10b660fe233dcda9093612846cb8deb1b86502cb7e8d870cf6205440d87c70f2e4984b0a97090aba15ac6e684c3260a379433592ed18420d3499d57098d921c1414e9438a4c336a42508deb281625144a396ab0ae25bf46c3943906de35cc1a2834d090649846638b550c7e264a33dd6fd1b0e502c3648da9094237ac241858f0e0a190cb84867aadfb502c6d484a30922251c4a296f50b1e50e2a05cda91b8612846f584a309221544241940f128e25146f6926d1066) (ReplayFast.packedGroup 6 0x23be31c88eeaf5b008400681e4af5700e403649ad935a1702bd4d41d0b9d4996319822b04e5034e06986faa3db18dc939448f8c46123a8ded1ed237a080c84551bba4ca44ec8dd857b2371499693297a90406452c2bd91eaaf53410c2bd9088a4cb49948f457a78ca61c1a1e9c5a907a55e9636e97a3824a1d1441a567d8bd20c528c7c05f20ed139e16991ad06360e441c983110086139a1c1c2a7070659f433b50b3a31e42e4853823f21655e8624d81a8a2d305dc8b442df85b60b7abcfc6a90d620c4abcec0b703f15e6e0b98312896718e431f84b2accf1884b3357998c8a19d2bcbc63d0ba15e56319822b0c3559b621593b49f7f3efcb368f8088bb115422e80d90125427631f909caf271abc3538310a2fb18a432285a522f9524e14e9492a31f463c8f982492335463e1278243231d5e462cd850aaf1f0a4c9878272af1b4c2c0fc527188c6100c938578b8b561742bc4c63304e94c9e07293268bdb17942f686b28bd3178c2f4460f8dfe183c35957878e0a1a9c30a578588ce0a2499240cb840a032a993c291264d5e0e201938aaf030d14390577f838608eabbec0cd013d03e623f822081ef03dc07c577b80a6037405e440fa782103a07ac0f5269d5de60b7924088730a5c23d861129fe10dc21c80250a5606cc11a48ef8c6e23babbbc0bd28224ee4239868aa3171b8c8c557758086042a849c59f0bbd42368468249047e424a846d08d04864372ab1c54d2ac5462e37286e71c9909ee2ac845484ef09dc8c5827b231909de13b8281232512262b793b8883f122420f87aeaee704f4a8451a1a342474c1019076aee30d040ba833aaedf4f1490544b181b21134258576daed2288a8bbd0d722ee452abb5c54516295da658d8187161d03ee07d8140acd7037c03746578c5a59ac32b8688aecf0d145ae5765864239baabbc1872aee1602bb1c34916555d86203840321015d5606e806e8887110c2938a1cae5f18b485886532e5e56ac343855d0b1e1612a61c6350b52196436797550bdd4b8635a928ea3df0d14167834f2985231610b91ee917f0d1c10b82a70e410f5631d83d49177499c9709256916718d4a294013802601e400f800b003a14fcbad96b11176150445988c5117d0f562aa83d52dd126f637286e712b526d64de854113694e4e03c807d27255d7e080933caebb0c6c1b28312aeb753740098079003e006c005801d02161534b5854d7a9ae593abacc07900fa4da2ad6c6372b595d5e05680a124861beabaac0af003e196434384a707f13ec603f807d1f615d4e35586af0bdd45f6b6a821722fa1d9aa3ac62928e95d4610b8720a2a74cd492b50fda2a6048c87e56cf8d8e5b3a49ec46912795d3e9ad824aae9b02b4055813106e90f7627783dca6b701f403d935aae2b1b3c2d89714a06b40d420c574b8d560bb2b01c6cf2c054f965b3854516c10ac601184d127ca0ac429a5749977a15145ef57478a8a2ed2ba2cb650a862d82ba1cb650a822d9a211c4230ad214d2ba0c07d00fe4e0a39ac22b0e6a5cfe13980d701295826b048bdaae7b1b8c310933cae774ab40219730ae73189c33b5737a5660e5a4acc95902614d469a885f0a9071ff417d4ae58c4e520a3fec71f0ff913269fe808c86530ca428f42b385662b92003c4c9000d1e863d0879a8897112c9f054278c46509ab9ac4ab0d1d5cce31985b10c2d5cc6115823103c91f4636287d0ae5f18b4329972f0d0d57b631a95ed2e5f599434456f9a58e545c3445633a3a6441c17b921aa8e7169432294728c070c841b1860328725be4976433986724f44b1956f9adf2592ab96c5b12e57198c30b559d868a0d3c92b837f04225672b94c2ab2e4f0d3cb92c6e7068a4a3ab91c29f055106fe14c931103ee06fc1765721839e541ab8fc29914215556078802695830c4418a81792aaa046a43fc87f146e4a24560571d86c60e42b88c1c9255951969f2939b0a6921fe560863f14da18c4578887f15e65194b888aef14a2073c15295070fe61db4b6a8a93011a28dab6ac3472da95c6e4fc837eae331acc2fc830da6160c32b8bc22706815c5633185ee861b0a6418681f6ae2700f404d487f90fe043cb808637158144460e791112a0d5196b888aef10fe043c30f862b0c46189c5368ac115e22bcc2d886630ca227ec4b18779084a05f4a32935509495c4656085a90c76172c1ea95570a115c3e331951eae1b4cfc987970585ae0bb2b7fc2c32dfb18f40ef944eadf718f42e64459a5da1164ad556f7868a5b92b77c6590c6a5c14343448189025bdab5dc42b2a615a860bb96a0ad2b1b3c33185f0922707ac489520ba312482c82a5189a3120814101919aa313462410391cca06b0f7c27f83da8097012c026805120695996ad5935f25d9034e2a38553028500d601a80d2ac8b09741615481a902250296cd2bd097a4b628b3c2cf065914ce2998340867f18cc115833f06761abc07d91670c354c162d89304ac2b18ec2e9507f81de41fa9dfc4a1277d194632893daabcf109c1db473d82be033c39e55e38cda120438455cf852e08eaad4c6c503d6159a238c47107f91c8692b834f0e41564e8d092050402474aaaed6f50e1124e649c80bc80c700ac031430b83fa07e4185930aaa9b070c11954f982ea0cdc0a24a1d88f22872a75c1c32549432e0af90ca87df0bac136439f873e)) (q (ReplayFast.packedGroup 6 0x59486850c7a196431aaf4c58f095d4da61159368abb7576c2cd499d88f626729eed5e9121b4f749e7433580f209b448640fb82ea0cd407d44b7814a02e425b53f5a60e4fd4b33416982c205a486b5835809a013c877555580a600dcaaa58338d521a9c29b86f90c2d53ee91b918323a54d6621895609ecb132c269810a8ad3151c2b4853889031c1c2408708883b10749ac8f6488b723f41b2831b29f501062a884a10d1e116c06b804083c318f40f081d9078d115635586af0be1010622d804108a960c67a9862b1a3d286650c8d570c4a3faac17c6d10ad61c22114c229038d60b6bde85f8a5ef4bdc1c0582b8c4e44b29d9c34f276656a2c14c32f297656a2a13c6b7284d4f6e33193dab04f16943e840d981b209d2c12c16f22795e7e0fc94a5051a09b20f0c5cb283a07842e95225af3e0a649125823859209b2197c34f065d4b4607d92d1028160865bb854516f9607e636862718e560769e2845eb03712843475819830e2d9a6f5cde10c4637aac0ad81515f2188c581581782ea44f2c0ac6270c422bdac09cac30c4e2b22c08c4b917b5600e5168b73030e2e42291c5230a695fa635586b12efd5f7635786ab0d62070ca9d95cf0be15ebe3318302a8cf519c29d568f8c525a3abc1c5b12fb95d7607197e8aeaf4ebcc0156d586425d5a158c42705615a96368975cad2b1894b6a4603a6b6180a849c6bd2125164e0b885928cab18b432a400d804200320a6c5bd02995356a6a8778acc302dcb52441d88d21072af4c4632f0553a631f92f284b7096cb3052f984be4be2211c54708454d4e03c9352a77f18dc9df53a18b625a52060c0c129d14dde15d937692774e8449d49fb8c5a27eaa0cc6392bd1277e2a889dea74b1524a0c465182a65eba0b5c14b02d5112e31793a480eb18b4328407180e201d206cc0d90895251e00f8946aaf71ae4abd41138806044a062c201018954be316952eadb718e4b6d42418dc60902a01c6b52805577e31195deab4f1b2c2f8472f809a1cba006c00d2b4d449e3719126a9ab22f4a6a56a586ce5a92aedc5472bb556c62a595b0adaf18b4b6b55af8af256baae0c5752b8145a629891688f1b010c3c6550f866e03bcb2c52258d52543a4cac9952449603e14c81fcb01b258cbdc8778897328f40c38b8286fb0df425c580b8aaa4a5ac04c29f090619f24aec54d12b9601e31c93c6b00b0d3cbf75803a5160232c00d6690cd95ffe35886a92c5e14bc95a57fd822a5e92bfdc6c512255fe615f97358c6a5cd2bfbc62b26794ee62b993b8afeb1afc2a286d7105a5fce3bd9454896312c49fe49d3830e274abf8c1f3038d5fbe16792eeafdb1ae4a125471a8e21b5abf5c59f0fa15fa623a9492afcf1af492957e5868a4cf2ad9c5512b655f8e26597e180864dd287ec56b2b5541be87e906eafbf15d4bef85390a6a05d4354870caac302f42b986652ac25f7e37c9786aac314e429a81450d521ab4b1795610e1a516c30e57dd8cc64f6c30e863324fd162e36885e68963162c37d84b104e9519635b86b91dd9436e28584a70a1942461e7950091db10aca3284d30216011401e88ec87bb01141ee508da1b6423484857d781c2069abeac1eb2f1b04541804cb986264d3ca1c465dafb21972408c313062a0a64bc6465dafb61b7cbed83212fae20445318ce52fbe2044bed832119722fe44a5865d24164c7408f8a6305ce1accbea8d0703d643bc8338123229633ec31b938f22b95f565fc894b2416596c2d9865907f217ca32ed7d710225f6c1908ce50dbe298c17397df2fba17b450897d50cb95f7e67e84bb19f64e5431b91ed271e14fc681976309ba061c92257ddafaa5be2bedc2ed0d561b82b67c53f2729416e8a090eb0246416a408cd0b1022298cbec8ce51a162fe416182ab2d9d5f6618e93b6ad9f33fc65c936f1ff52046beb8321235a0bb41668a63064233fc28488110c3e1bec2a88cfa902332e467e84bd165650cc0ce834d072e0a7cb6787b7102213742a1867d1a02120c3ac57d7820e2caabeac63719f55f4e27486faaf170aac90244cf8c5e1334267928d09d65e2abe8c63b272d139e1b284e6af9f53ec38456198e36586297bd2f705f95f36317978aaf971b9c167880a8f3f00c41df879f01094d5eb3686ad26ad5f269698394959b2b34794467b897a19eabe3c6810df51a962cf86c30d495f16265842b28c94576070915caf871b3c2b786690e095f061e79614a9f70e4c1c884810e0d2d6e5ad8b29068a2c9a5adc349068e2d6aa20c6b92881519e0a0814702ee14d2878d46718d9436e040908d21b6093c8784737818e00a4a7d8736af7f00a40178031209d5ef69e083f8af77003c010810aaf730a649cc539f814e4e7abdbc10501fe4e029c4c0452711519ea338c64af6b117c2a5843b08ad5ece329951ea5631b3c384513da5621c2284fd137213e092489e577d9c1e061c6f8446f88de10d249ec28504065df203bc07712795b6610b96668ffb244c3fe87d08f0318043c0832cac0b0b4cb6c9604af6318e497a5797a83a077cbcb414381de050aacbc03d2b2d05ae077816b02855ebe06a9563807a0252a77d3c107f54df69be86e09ee73dcc7a052498ada558a89fc63129dd44e6012823304720a5c924503f88564e8a81dd03b227240fc101913ea273081c100903ca07744e481d8205226d) (q (ReplayFast.packedGroup 6 0x5641bc80830b162532041c34d047e24c44b989dd05f251543e087470f6e1f0c25e86b910a60154029915700ae416c02482ef0d8e0454a2d8ffd2066049484a84f921e651d406481830052020c236815486f30154029805720b60c3c837894d05ee3ff4092837910391e5617c8931047e02cc058805500a64edc956894d06ea259c1a7906e84d7020430f81c904d624741a482a704ad0be649882f913da24c44b982f913ba02c405181a102a61e5408a88d312991e5605880a3034e15e40c0896f080208fc02c805700aa014c880903321d6049484a93330e821d1401491030ef61e5423194550dea0e1c10290fe85f302c405181a10296069c2a98181047e02cc49986c10df61b5c4ab8835106e0b54956833d06821d143cb834d04c24fec09283850c5a045417c49578d821b5c41a8745024a04549f78956926702c405181a102a6069c0c0897312de08fc469890d126624bc36b84bd105a20dc3bd879709be0ee4494947323da23e41f8894892e725bc05880a312e613fc0d3497392de08fc27f810700aa043c0c390cf12e6234c44e4973822a22da4b7c93112d71434083953e9247016402b80552432442a47fd031080a4352469c6d1253d21ae241946e847f21ac11f80b30146015c02988d305924f7a435c86b117a260a452c49d0d1521ae11f886b00b2015ca7d486b90d6248c11f805500ae0c3c37f929e90d708fc02b885711a508fe11f898910d6421c087486b92ee08fc4c488bd130615e4452898d0b0a5cbc2ae898511a650e4ad585a510d5229611f898912d6016402988a512fe551c4b748a591a625dc936882d0fd608fc4c4896b00b2014ca8c88ff0c72229420c849d12dd22964bb86bf047e26244b583b9082657943438653130908fe11f88d2860b1884bcc423f860a42ec4b98305131a25dc35f805700aa0c8c36882d30632229438285530c861bec30f9471054a23fc11f85d512f925ce182897721a215ac4bc898d0d7e25ac27f86db12e5434618290bba176142a182c30512d614142c2486b869a190c18e892310d604543e881eb29050c16182898d12ee19bc05980a300b20154029886b063a234c164892328fa0454a3f82050fb942d602c80570b62198caad4305a16a260c367866f00b2015c02a8053274217cc90085f50c8625fc505859d12ee1afca3f927d28e2081c469423f93061b3c02c805712ee49b4416883310021c6c4528305124608fc35685f4860b1b5485f423f8cc626143108643002e0e8c18295cf0e7225fcb9c85a12cfe4aec14f896f047e233c47f50bf85de0c8a85dc107114942d62ea90b5114a25bc90e9288a16b1b542ae870521431b441915087a3da25ba489c6b1103208c41a0490d8d7e1b044994851868e2cfa3d6d6f52f9d1e9e1d0908710a2492a1aec6af0d561ac42fa835d2ea51e861a38b2a8f17185430d82972a991cce14a97e887430e84bb090828e63198c22c46d382f620fca1c45ef8f1619da296c5af036a1732245c34f122652d4983441780f6551220ac76d2d290e7e225973084fb00c4201839924e21e841e0410d921a49c207ec04d2f55037e35980738a5a11e41d9404d807206d420a883127e64a6c053949b05d20bac20892b30da6037c086831321a24d8c11e85d5017e02a4050806707fe105c20094b90af251cc07e9207217e190c2f785b3086e42ec02680730e6247fc9e790b480e71e9c907839f24210136233827d09161eb4026807302ba42848ac4073a7ce1ccc0399132a1770134901827d22b648b490f90bb02ba11ac9ec50a1a2aa428496e915aa40f1b4c02985b126d243349039554a17f037c08681b5082a00e494d80a729360bac9f986d3297220c4174841125660c4c868936307fe51cc11e80a90142019c2008053217e178c866955506d6481e8648946a17f17542f785b3086e48c4915839f0f461cb49119207279a42faa5cc039036a105441893f32536029ca4d82e905d6104495986d301be043418990d126c60ffca5c82712e2a0daca9d54b9807206d441893f32536029ca4d82e905d61b4c06f810d01420ffc02986e101fa53644a380270206142a868c6d30142105c47490d10e721be438184e50dc25e42a42d3e126c30a8c1558d62a6631adc35c8f88a5bb00c423084872662020a891c2ab054e2c221bdd0d7221a0dec87c51218d7e5212866c6b31033134c26880268bcb37bc76a834f1cd9037e89193f32c1e0bac06f80fda7e60b4c9f980392536029ca4d86d30142014c18980fd01de4e0207ec03925364fcc053949b0da6029405081b50d6603f4aaa84d12a1e586c0a440dfa7e600e494d80a729361b4c05083ff26c206d402980df0bc60b4c2f4925d01e2042c96e850a81bf17949f980392536029ca4d841529724d8c11e80392536037c05f83ff25664d8488a911d21f2425c86b90cd2242446c018815b08ce09f440c45e5a7e600e494d80a729361b4c05081b50bca0fd4aaa54738c7e5e82a16cb9d175a2e7ca72957aa7c332cc60682a7189d122e23386710915448e07680670235434636994b90b524f04aaa44eb89d64a8213fc61f06d6586ca168706835b1af4322930704fe56eca388833035a1c6c0688674a19711449f0427f8d7a51ca10fc0b9086906be0d7827f043d431e8368671210d0596a3f908882c705940b1815d02ce448a0b2d0c702b6) (ReplayFast.packedGroup 6 0x100402a8877106a1d14416877b0af2016402a89cb03de0444042910105ee08fa088c111220a058409240858af2000402a8053002a00240428083136d08fe000915712460e348fc41ef80b2015c02a90eb239e4744088808588da02120eac1d500023fd40f6c00103da166ca928551116107b624d887083ab224c933882d09fe21d408bc77b0ed502c68fb800081070674085402d85aa06c2001c55b0df5000602980a30166000400182c100ae020a001c0b3022e00040589241005a000c02b8053013f44ec8218203229500b611f802d030e043c04f8639002a0024a2989930215045e04f8639000a045c425899311550556175920a822f00b4000823f0162028c02b8053021e069c0c38fac813f015c02980010166028c16480838006482a016c001047e02d405980a300ae014c00c8009002e00b444180832486482c0e481e504c218e4319863f111e222c21b82ab157a48442fe91f28107020c43c809f021e16142af86fb10f6152c438409f90de1414041c08300020c8c169802d1106224c11f886f00ae01541d186d110ce0c643738345069a21e435f86d7106e1e5caeb837f10be0a7c155888f036618e429f933d0c46222c4388653114900b6016810f010621bc000823f0166028c02c805700aa21e404f855f10f6045c44985d7063a140c444815510be0b04151949c82ab0054004863d2792042a08bc879047e020c000805700aa014c36a926d064620dc16983a30da21e5c4338319068a0d341bf95d7053e217c0ef920a813f00b42c2912510a900b64378015001213fc08585530ee221c2000c00110b500a6322968e800351dc04f84ff11b600040c0851911ae51dc04f81d5105a1dec17a88e102aa2362000c8df11ae14640009477013e13fc47586bd047e075441a8745025220dc3cb882d0ef620ac0148005022a236c35a82f928aa12f414286f50dd6045c26f81ef070e00b4065c7530e46032a0eac6d724da1af44f3409f91ae019644a80498daa4492014c8d70daa225489280010162016402b80292666163c40f8123228a027c8a44029800200a4091881e8053000402488950af2020c002805700ca027c0ea8029228e0bac89b802b21fd00a62bc80570b22479c0a980292159075602b8053207a1644832409fa10a0002042c2f50ac61f5c3d2938b07da130426f40658af2016402b805323c2417c8a28153215200a601490fe8093016402b805300920194231846520be478c09185912289019602c805700a6418c8f0812308da451c2c891e6809302c402c80572666163c0248123228a11b48a4404980b2015c029906508da417a000c7dd0a3223ac02a8053206e51dc11f88e7030e043c27f8183030a060404188d700b2015400081d5009200ac03282eb21c501961f588de8093043c002805500ca1c94394872d0ea21ecc0428049013e07b423683eb13c215ac88f41ed8106016402a82eb292e438a04fd477021e235c11f86bd0dae20cc38d80050146016402a8009047a025c24d809f222e119cb47848c83ab1af436b882b0f861b6c4e583eb0ac213f204fc5d907d65a3c4f089e9094e1d62024c055212d000e17580828003043ca3b84ff11ae08fc35e86d7106e1e5c416877b013e0004001802d00920a1413c837f0dea138446d404991ae1b540418049264a1d5c85f81ee813f51dc08784ff11ae1af436b882b0f86001403287230e4a1f543a881d5013e21344279429097a159427c41d58106235c11f86bd0dae20dc3cb8055050a09e40f6837f06920754478c2eb21c9239e46b86bd2f461b5a46bc8f528ee141428194f10162028c0d3808300aa142c18e936b21ad22f649d85348a33001446b80830162028c02a88bd034e146418e936b10b652cc86b45198a3223d245ec5190a0a23d228cc8df000a235c02b80590be6190c93688330e3620b43f588bd216a1b3c91785f51416167447888e700b2014c2df940f0ce9001e28c8006923b1884942490d8d7a1884322947091470244429c63f04e91e5631e8992861f18944a2426b869a190cb594083810609ac43a8107061d0cbe1a2832e861f020c42a426b810624c4449808312de08fc135830f10aa043c43c926d105a1dec2a9876b0df6166c30f8483094e223cb5f885a8ed715ac17a887a861f020c11f80b1014606040d0830f05f221e2187c05700aa0d341878863069e219c0a5950885f349b441688370ef61e5c980945484d715e426b89310a15020e498897305f2020c135876b11a624ba3b5c76b22ae01544e584f5220d1dae02a805324ce20ac3e186c1136e142c4e5856b022a273c26184f884d7020c17c805500a625cc498805704d626dc3ca830f0ed51e5617c805300aa09ac4db808312e624c4380929f0ed7142c486856b0dae1b6c4f0882b126e12f408a88a286f30b54b4c426b802a25cc00482f9021624c428585530aba020c4b780570df62484253849b04d60b4c2c5426b816602c400c8009002e243436d826b13663ef4ac292d506ea181c385426b8162016402b8019002a1aa435684d5227a1c142fa953129fe54b2041c9731262142c17c893112e627744b780830a8627cc4e3815589361d62041c93112e60054004810b0aa61bec0418a1f23da271a041c61f126225cc4ee82f913da51543e087470f7a1dac3dd80150012042c2a9879505d21ae411f805704d6)))) (q (q (ReplayFast.packedGroup 6 0x9a232c5470ad61ab435385350c1a0be221cc0b10a8e15ac088944b0df6034c9ff86090e150e8e22386b28317042405883a30a02041c08885492b821b24a6e84cb05aa1acc081818b034a0444371811b088e2adc77b84391ff204546cb836b063a5b821d1c0b1099604441d1850f1f7a11943718b9688cb02c42a486fb0ad6512c30380d30e150e8e05883a32749111e00085b8887312e478543a38ad6143a069c11106de0dac0c580d31af2047c80040d381a604441b5818b0daa0c8c81340d3874604441b6836b0316034c35386cf0d921bfc0fe8f151b363c6c631940703d60aac161900e81a70e8c088836b069a1a7c34986ed01a6366c78d8c6305560dfc3c8877705fa079c0f593a11e29034e1d1811105aa02c40c581170872318406986630b6211644f186b31e1e0b0c68584cb159a0a8c1eb901c81a73184088836b1b320e8c16a836f069a1a7c34986ed1e2607ac17e92f70eee2ae43c881872bae034c685443981620e8c08b8aaf0162045c21c86ed069a0aac1bf87910eee04441b5869f1b1a4bbc76c40d3816204443199437027604fc0698b90887302c408b8c5087db198c4f143a382220dac1a6818b0dc61a7c3768e7b1b2e3c5c77b8c5f05560dfc3c8877725de2ada17cc56b0e0907b608280b4831f5e9c3b286ab0d4e0cf48b4861481631b943718f0101623c0c316818f03da3bec0c58e750dd61a4c37486ed13fe1a1cb97829f09063c14a0192bf0f2e1574aca837e81631b940c58e75031e02c4ad582f90dca1b8c7808111053e0a9c68086330456501c37d93690c3216dc223921685f31b94088818f01624bb41a6866f03da3bec0c58e750dd21bb41bf87930e3619f47b99757171d02c63728f050d261b5c41b87970dca062c73a899b132e1b9c37486ed05f23bfc62b82ab06fe0e1c81080b105de07aca8b901485f319bc0c786e5031639d43718f010222278c68082a7058640820c7c6e5031639d43718f010222190c33186531dfe3c0c0c78f0507460dac17c418f8dca1b8c0c78f0087471b943718f010ca63c0c3318eff0c86062c73a811107da0e8c0998b8e87db07b42e243a38dca044416d82f8831f190c329818f1e050d6e333870683db07b437286e31e0218c476d42f99b26315c11fc6e90d360aac2f787d083db1b944c98b8e83ab16dc90b418f8d261b940c58e750dd251c41558c568317000408886e30d261ba437283632cba063c0ea856b0ae215bc78081ed1e0a062c38397a70c86199c78180bd28e2067ca93418b831e07542b586e502221aac36886cf0362364c77f818b18ae07ac80a41efa8e21b5c14f8835072a1f8c0c0858083db0004301811083ab000408886030a1d06a60008602832318b44ff418f82221b940c7848303220594a928b8e832304441b194390a1d063e08883632872143c08883630e16190ca1c86e30d261ba437281651e023c143b296af1e050596b1786a906c64ac438595292b1e04fc09e85470a6a034ca7686370871044637386e31c2a1b947068111022f18c497941118dce381a087c2a706fe1e4c38d968e81ef4a2c66740b5800254b4a178227103102ce33189528163057ca38946f0512119c067835a814718ec0d4409d8c6e06a204bc6e5250d01961c6977880b313d49ee405780020414a62405381c2550200cc0f70235001619097da80030004002832112620012004c5a51f45001600288f50012019200bc6930d3a494a00ac1df0c7a47c2004c005001251dc24d88d88013001402c805312d6002400a841909fe0ee446d88df097a49b4416877b09bd0056002850b020e2252004c8f5000b00544d48015000a02c449386c1002e0064087953f0aa61bec00486330c7e18f44d287892bca268200cc0151076005e0028015002e002400c4017802a001400b8019a72e263a00bc005002a18fc4c740098c3e001400a80b1124e1b0402c8057120600644d39267054a20cca3887fb0c86002431789a51092557c4d140098166028c162805700a6002400b81e52415006600286350c5a2684b4989a4802b006400a84ed0a15015625e97ca8033015402b805327be46840048017218624b402a801907a24c8c05980a300ae014c16293de80ab006400a805700a6055402c80530df601542778418810706cc0f24055816a02cc051800908261a14a30887d058a4f4c25a40198a16005600a800913ca01548f6892d094e01640298019001240d202ac00100aa0c6c46980558106227404b8001033a0154945892880ab252449f80b30146015c02a80530012005c16288f903ca0a940e7903b21ba41240918862812f00040ce85530166028c00480170df618f431d862f058a23e404b8235072e0bac8594085832202740c74083822202144499267105a20cc38d84ff111e045c2ae81ed000200540048082822f1dec43c84ff10ea000408b82f510f6151c37d861f02ca166c1c5870925621c2c35488bc82cb016402b805500a6120c33e94af02c90446088855d09fe07543609267105a20ac3bd87c30ad607bc4e582f513c107be08a84f9098612f44e741d58aba27b44ee89ef0ad627ca088c0850222075424d89b083ab0004a9288b68223045402c805700aa014c8778165040623c2042c05503aa0444042887713d9044600080b30146015c02985910b120e5c37d82c504ce4682042d26709fe) (q (ReplayFast.packedGroup 6 0x7ba1bed4e9022e333c3a98e14853b37c47088e170c4e3864704807528ca02c4703837d1ace0a74707854510c65d9caba48639c1e15146f8862701622a2cbbe86dd2aea20b441a834928761f8c667885f877255b42c3429d80021b444a8856b05f21c24a748643053a0d341b98ccf10b70e0cb5581810eb10df63138e0901621b0436b882d106620dc38d879710b6383c2a2933d287651e4bb383b9199e510c241837d2a21216e2b594e9199e49641f88b5d10ab120c928407580ea1422427c6c928726094ad9484d836e27ea41dc6ab0d5e0b5cbd392a513f5207e2d289cc8b0b08ecae782950e0d10fe32986370bde10fc34340758b0a47b403a47dd80224a8a3ebc62b0c4634223eac543171d1e96a7a850c8f1318c4b9545858a1a53d42c2477f859a0bb22c2c50d0b0a3bc47388eed0c4e01d470487891dd251943bf8cfd054e1e9467e87890a823bac5c589930c623bbc10b87211b1e0b4c18e93b701fe04149b1858a8f4b1f5473845858a1a01d4a3285850f491f5605889168fa718c49ed4585822216143e98efd1e0639d468082a70faa364cba88f010c624a245c747d5854e0b4c18e8b8f25120bb431881c91e02105620a95068fa704443e987d51a1618ac2a184bf01625fb23eac0b10a86044431394ac8fa7150c08880b11e1e39e468294cb122d161611e875725162e4c5cc8627097e18fc37d853f022216123d2ce111c1a385c6f886270a8602c407b87a5122e333a3d2d28b16b903debb3834901ed1e261a38cfd0eff4a2c5c5476b8ade5492273c6d109cd1d5e680928b171d1d4eb498c288ea318fc04882728e471c6c31397230ced044621c863f022118361558c5a896302c48344111868a4a245b9407580ea53d403a811128ca3b6c7038ed71dbe39bc25f85430c1a3b8c31184b12c1e1c8a392d519039e0a8c20ac4150fe51c8e7378e070d9236343918ee10cb2603422a85f308fa5ef2258c0010c4616841a28543097e264405895ab2872258caa786431dc21c8c6c6837328365b141088217039212c467d4723868a1ba616789448c1b1b2432997a72b5605f40ea829506ea000436489910ca618b4ad597a702fa075414a84c10aca15dc0549777291a5f62301c1c92fb11596000848927da559a260c295140a0ecca7544b18c724d5413741d5a74607544fd4075822251940588edb1dce381c76b8edf0a8612fc2608e6f0c1a159432c89630ef201d4a8f855d069a3b8c6c685a10d824eec2d080b10e2a1fa43fc877f0c06541c2fe81c9065a0d1c67d8639057612c22b2c60d097e3b7c7738ee10b3e1af42b28ee30c06190ca8f85611b1918364c882cf08b63632301c0b10ff21c5440187e92576541c108821703924ddc67d45659dce3b8435e8edf0b3e12fcbd98d8d2f9656da260cedb0a863b7c7038ee7068a159403a8ee30c46130435f8ed880eb1de432c86cf0b62180c03a45659dce0d142a18edf1dc21af42b28ee30c4613022b2c0b11dce3b7c25f8ee10c1a36344c886530c5a06442b286868c1b1af42cf82cf2a15180e94883b32e3117be000862d0ca61a1c0c890b12f0e18549af86a72f4d159600086d1142e4d7c3824111a8ca0444a708edb1dae150c25f85650b0b02c4a1245658b0a381c2b289308baf274c55745b98b7219da2c2c11129c2519476d8ee71c0e3b8c76b85851dbd16e61558c508b0b02c42a184bf20d216844c883451cde116c6c686c12f96508a22dc0010da2116a2b0c2cf2825146600086cf12a65f0c3848643053a55944ec41118222519476d8e071dca3b5c76f85430b090c3601096c882230444b8a93a125225e0a088c11109763b6c7738e071dca3b5c76f8ee10d7a150c313830d0162158499e43b38d520ecc03993ac82231464088853f28ca381c7728edf0b0b314449897650aca189c05882ab251e0d3c18e8d8c8acb0d14bb2451982221be428c86cf0b62198c9ed87070ac74a44b8c451982223b6c7738ed71dc212fc186c6bd0a7e494a088d4650162044420d92910a321b24b348435076a1acc166830d1db6381c7728ed71dbe3b8425f85430c4e167ca688cfb068e158c73786fb0c0e56aca8f855d1b1a4b6c28e4563902e26ec04b430d8d921acc331957f061a4bb228cc11125223b6c7738e071dca3b5c76f86270a321af4b8a8ee08a3314642b0c34729a233ea28cc543098302c499e4111a8ca044481c94d11db6381c7728ed719f63b7c77086290a860d1c2608edf0c52519405888230fde546487844c1816246c43de87bb0fde17dc7098d07068e207221cc347068a3392088c11108724bb430486fa8873044419f80b129a23b6c7738e071dae33ec76f8ee10d7a150c1a397f6867f1b3c331870683170d1c35e933c82230a5437d86332a9a1b2428640d3800204eca178105122502c608880b108721b2419f80d303164bb4a1c856b12ba4ffca84852903660ce20c5c6e3067e062c08880b101a625745cb418b8dc60cfc088836b1b2e0dbc069818b1dde02c42b585472b22046c77b8ab7125a4e5408a8f0d07ae574c7ff40d3831610e405880d3287215ac284433f88725cbc26084390d9202c408882d501a65a6419e833b25da0cfc19c44fd8a9610acb3694f90a71130621c80d3287110e621c86e31e32062c77786eb002d12e677987d31e2110e60c584390a0d11b60008819238e) (ReplayFast.packedGroup 6 0x236e00096f491b30004b81435f80020d7a46bc0012821234e000965e917b0004a6348b7800258f2458c0012d6122ae0009190914b00044f8489d800252c244ac0012d55160e000858291270004864488f800255ba445c0012d3d22260009654878f00041e348838002251a43cc001292121d6000947a90e300049aa419b8002066a433c0012595218e0009364909f000496947d180024a3205ec00101791d5e000926e804f0004013460d800249722ebc00124d114ae29593a285e318e4a6a40d38fee1f4205ac0b500ea47b40698b890aa648fca25814c81a72e4c05a938f1dbd02d605a80d3171601d4bab8ed681a702d40698b8a81ef0b54364836b2899034e05a8eed0aa601d40878ed6816b02d45b980b501a601d4bab8e6e81a702d45b980751cf2154c0878e6e816b02d45cc80b505e203dc30686270bae1434a3280b13006034c3b695cd1655034e313823d29d22c443ab82ab05ea1ef43e0871b0f2e034a3eac2d506de5a84a1c460d816a2e4a1ecc11521ad0bc605a8b990a1a02d45c986c928ca03dc2a8929724e618c43eb82f10faa2cac5cb82f90c862bb458842f18c4e02c441e87bf28aa2e3207bcb89016b02d428440d387b20e1205ac0750a1a0bc405a8553021e3b9205ac50d0c1a01d42a982f1021e264c30f86c928ca0b549ad96d1016a190406980f7109e218c1b5831d2c3a03d418940d3a6b615ac069486380ea5b449ad8553021e264c30f9465016220f440e87bf0fca213c2ae856b10c6285476c8d8d13de2aba431d2bd19fe44bc62a484f800202c4ad586430cca534c4ec40b580ea4d6c2a9810f020a213c05a80f6909f01d42a9810f1326187ca3280b1107a1efca2a8ed88c1b01d42a982f1021e3b9403a86c905aa219c03a83490aa60bc40878cfb00ea0b54099811f0aa60bc40878d8d000201d416a81332da24d6c37a8553021e18342ae856b0ade3b640cd80bd097a1b1c043815909ba04ac3db87cb0f86147c27c81151561183603a8553021e264c30f95ab0c863b6455786f507ae12f408a911521e255a4155951a85e33c3c4278ef500ea1b2416a82f110ce3652178c07515660b5409996d11326187ca32886328720d3430685431dfa3b7cb5d94e905e11836058860d251d213e1a4884f1a09219e1b5831d2f365872431c55d0ad627bc77e484f932618fc76f47d7a52e1db23c0c6271dc91db6bb18b728ad318ac3138d0a887315aca18410fa52e4ebc0a640f78a863b6a05ac56b016901d603a8781087201d4087850d01ee14243ec90fd0ca61b249dc856b0ad21c244b1876d094903de07b8439171503de03a80f70f03151c28440f780ea043c286843901ee142400086c9277215ac3ec870912c61db42528637094256cca4a868e8edb05d40a084d325a112962b592eb1d5614e207bc0010eda03dc21c810f00ea18b4858837d094a5c043c081b310c51e062eb886f28ca02c40d988748edb2e4c21cc10f00ea143407b946508723bb43eb854d036633f43158879016239c43c0938f2dbe1bdc3b6944b1dde314c0e782a32d2910e6087807508721f5e43885088873043c28680750a9a03dca328781109e220c9c7878110ce15340d987d708721514058881d0f7654dc76c48838002519403a80f7021e14343c0854d109e219c2a281b3087202c431690b110fa5c04431887599f620743f28ee12a3243c42fb48678a9a06cc73b8d0310ea3c2c62c8001133e1c947848edd0c6e5c02427c1b3016239e47838d050a8a512c786862518b656d455947818002153436493b90ad61f641be870913e25c243c0817524922764427853909a25632252c0010c6e194c858842b207e219c43e97df044a4d54252956090fb18dc329842b207e44fc50286a710f70a54bd34879868e1bec31c8cfc90eb1534a254871800215342b587d92a4a1bec34284ad09325bd499c486f868a2dca433c001017602a405c935890c718ac67d485b8ca61d9438286a90d4e1b4429b945b13f51e0600086d10e120dcc4f8437d8ca615ac17c84650eca1aa436889fb28b64baa087c0750a1a0df408785090fb215a22ebc5451721043e08785088b73167c36189be821f1434498850d00ea0df408785b91731043e286807506fa043c07b4111842e1e02087c6c90ad61c241a690fd0c8604442dc8b73021e53a459545b9800215acb8486c90e121f642a59289063a44f405c817513b2110429c437d8a120df428685b900e905160a285388b731b242b5870906d21f6487e832117120004a92932726590df6772850d00ea0df4b6f856b2e121f643648b890b72583c89e45b9800202e484d89d886fb3b5c73780f71dbe01d42dc856b0aba5194058862706fa1e643ef85d71db916e673780f70a1a3b7cad5864328ca0df405886270f32204c2dc47538b425f2a33cc71b072a0a7cb9c437d868a39ba0f7c0010d9e5f0caae40f780ea0df40f7807501ee254470385090ad300042a586c90ad65c24a1c89df06d25574b5596690ad254940a240f79c22385c0f780751c0e14240008df101ee189c36489510ad643f4b8494390c860d345ae928b199e0a9c33c837310b519e60008df112a244f405c837f13b21e4c241867883df01d40f7837d9c0e0a7631b92f283df38647048e1100ea385c313829d1c0e0df46b3836511fa547c2ae856b0c86383c70585450d7e))) (q (ReplayFast.packedGroup 6 0x2a492148a98a861514724486f8df21a2232dc65b10430fdc2f9414781de051a40dc3ad08310fbe37383ee8687040c01342db85b60dacac583190ae205cc08d8343004245fa3ebc543179d1e8616d833d02e60c623cfc36b221d1e0623f88fc8edb151479145699032248a28dc6e31cbd0c5607683148a2b5d1c5eb44f781de042a264c203206d130631b981a8553188c15443ef868e206a03aca49022a3152034c06900ea57dc1f740f7838608e207ad58b06d603dc07a95088163194c31680b12f4d046608c951882230d3c088438392c60e0c3bc44b18aee44f20c7c6530c5a063a231c59f2a15075628d93ea816313040ea4069899201a42588781016214fc17786c903520c843698b8916ba4a5c421813112724c645168b8d16562e5c08a94fc816313dc35b84b100d20c843c080750a0206a423186c9099222bc5c88a2d171a2d7449c82cf069a02c45c78515165652845c48117172d1456a748b8881631b1c35b80b10abe130c96487c50f9a1e64be592550f4216842cf841b172e255c5ca44b189922e6428784b100d21db43c082ef294e14fc37d84c9145a2e34936811510561dcc3e18515171e05942b58b5d2fde0d3495885688a2b22bc2618b8909f218c42ae8515172e277c9fb81ef17291e0603484c9115e116c5a2476d89922e6a258c4b109922e62390d5e30e0d12c623184c9173612c426484f7115e2e6c034845b168a1b0436b882d0fd620043908363005a08443b686cf0e0e190c33192bb172d1db61088b952cce2e5c115891316211c86264807516ba1e84c058b888ad30b3c2648b9b0d822e5458881eb060204545c6446380ea187c9cb898286a7198c96b42af8aba4ac213fc90b2e4101a62648b7300ea0abc28084c9131e1b2427b806917322e345168b9130060d4c29f8b890a824a5c5c78b2b09960fc43c782d510021bec08b86b3172e527c2ce827f02e60f645a24353816215a45c485550fad0abe26484f700d201d42878a2d17361b7441b879710661c6c41687691732189c26b854f171a1afc1a982af08c60c8c3908b2b255a0a9c0e48ae524fa095c2d1879e8e43153c5cc86270df618cc5cb8655ae2249ea231c46316564a5c5c443538a9e1f5c5c442c78d9e24a4359406989922dcc03a82c706a61324034850130062e242aa8b99252e2cac15382c3229d15a631386b710425a5c41c44f789922e4a231c2a72d1e54741bf43538caa0c74163c50f0caa13245b980750a9e13241638b9316ba0d4c2b492970f010d4e2bc86d117362e6445688a9145a2e3436e86bf106620ac41b871b0f861e5c1578721069a0d4c1a887090e0e15742b58643171e19d426184f708c64a4a390c6dd106e1e5c1bf82ab1621195626480750caa14045b982c716ba2d145c88a2d12ba2e3232ac3ef00ea13245b982c70aaa4a5c5958b5d168a0b3c1a78655054e210c3908217172d195678d8ef92afa2ae21f7c4c917110e0e0be963706e90b1ebb3886f1be105b62cd909b227901a626481a5070613242c8939f02da0b1c1f7870925621b4403481fd27be2c421f7c4c900ea4e7c0b6859113360e0c0b786ff06ea0b4c17684e502124dd21c1c0750992263c0d2939f0b22266c0b6898509921db43218181069a1954a6583831cfe39cc67286bf28e20a9461e416d80ea602c26481a5099201d44c7816d0b224e7c163899713362644958816f03420dd406d82d307de13942f4499b8e1605bc927499180ea13244c7816d0b22265c9cf82c70302190c03483ef03fa1b44384834d1321265e264939f130a13240c0834d02de493c32189918eda260c32a83831cdd263e28081a482db13240b681a489eb1b3c331870c87df4f7c628416d87de16440b6870925621c2c368948f246a486c91484f526da441a0b6c4c900ea4e7c2cc859107de05bc92781a106ea13bc272865102da1bfc05480e1131e5dfc336826d05d259f24c7c23d0166523c4c6d229217a48d4919910700b248821f7c4c900ea06949cf854f0b220fbc958870b0df618cc3368989815202e40d043ef8992069403a84e50ca216442a7939f02de493c0d086ff01c25344bbf83ee930b428438449838f023b7a1b2c3652e9a236a4bfc57112fb19b43854979acb205244bbc5710e1125ce76c81151b1925bec04944292d756acb8498012749259e1b8970a92bb0d3c0c391f52fdd255e31993da831b120c0c647d388561f4a4a8c2172f01253606b82c892931ab4358982c89eb35e427a8e0b069e364232ace7d13d63c6a264c10700e90e0e4f583831a1902d605c866c80eb01d405a81a90a1911ce2b882472de2235a123c2bf048d06661b1965d072a066423981931372235c383447386c659741ca81990326235c4a396b70e161a9c23986550991091e42788d7048d251e1b196392c5d2516bff94ed0a6905962b5816492272e54a8c8b2a816b02d428440018002244a20bc001082d1eb600087ac927f00048664819800220623c6c0010f191206000848083c300040f044cf8002133a49dc0012eb924e600097ce926f0004bd4493380025e5a497c00113b124a60009380924f0004bdb49238002581248bc0012f91011e00080469207000499348fd8002524a159c00105650b7600082dc91f30004a0e48f580025572478c0012ddd23ae000966491cf0004af648e1800259ba46fc0011271) (q (ReplayFast.packedGroup 6 0x2cb26bfcb8306922cea6b6c6bf0d8235fc1a28d6c92ab154c09a8ef51de61bcc4aa8d6a9df33a341a28e269def38dc1a28e9c90d721ac5ba4ef59c720d1474f4ee58dae20b437a86f32bca23dc7728ef3868a3a02778c34516d921ae1a28b5e88bf18fc047804504ea117c14f886a9ddf41a400b96789ddb491c92684052111267e4cb8437017251444cf4e7d9cfa41a207dc6b101f64baa1efc3ab008a0f7a775d18b20d1263e367898e9dd319a43d64ee79b4a3cc408a8ac29dcb0ef470d4ee3814202ac0d380129dc322542cd4edb879a143a75ac6b50b42579426c87149c7b37642a28db8931f24a44c74e2d8a822f3a5a6cb490a862d32683c4c32f9506ae16797cb098e06aa676c8370f2e20cc38d82a72e365a3a547cdb30a8a374a4add5d11db50cc623a841883ab1b3c75586b50d821b5c416883310561c6c3b987c303aa150c403895b066233b4698980514d5256e7cd8aeb300a3ad2403ce3d1522256c25e8ee086631df43ed88070ea63aca0eac6c10dae20ac3e1877310661c6c41688010efa34844aa8d0703aa3a7456b98051ecd075616787db042e0cc40ea8e9492ab38b47178a8f12aa130c770c1152d7a1462690cce919a63484c028a669dbf49642be83f09b9338bc2a08e309b5f36bc2a28dc89dbb3dbc7bc4edbac223df276cc2a71a990ce636793ff2a124ac419c870690eb0dbc1b688749daf3d9c08a8ad69d630dbcb5092b09d5715ac3ac8e7fb04a1c2273ec6e70dc62db273ccacd069e2cc4bf78a249cef0bac1e396309ceb303c1a38bf29ce72fcc5ff969118012bb65768b0c9ce331e4b488c769cdf06742a980ef02b101363ab804c9c331bd4a154e17977651545e442af869a0abc27c4e158d821b5c416877b0dea3d8c26e86db09763ef47cb4e1396d20d1c59b475594de0d1c54a4711ab461aca2d3cea728aa3a62262c2f51f2d0a1604689b283e32dbc1a38b3c83571dcc08a92ef060206ac14281f10eaa1c442d384c50e290f0e2d983f507861344af34135af861b3c2b58eb1094a04d489e4e118d9e24fa4c1c98318c9366e3678d9a9c1b150c7a04e0b8ad65f0c4a9866b125d382626f84bd1e690ebe01283af0bad381e30f939729c1380e01184369c032d5c5f68b3d170a1f6c5b74dff97fa0a9c6204df18d9e1aca1e9c1e307a537161ae83f5113937069e886b29b3719ac2f846eb8dd61bd4a164d99ae0e0e526cbc4950952236c0f785712e161d5a6cacbbb0a8a2f726c9c6bf0d8237126c8c3d12d11363e1a28d089b1b16945f04d798d5223d20c9c0a506d2064c4778177072a1a043854cdd8ae61c2a4e6c9cd105926a64d48349068a33726b3c6e70dc630da1e7c635093a5f041e79091108e09942d697b49acb57547914abd957a36ca572c84f0d1926ce57289b29a1b3aec2a28e989a13342499e4d0b987a4cf2684c6c10d7a369a683cdb31f0a349c3ed8e9888e71c0c2394c3d8d7a30f2682c6af05ae0b64681c3c72a011db63b68f44936f26dc5bf43098c6e12742aa83cd233e117c1d6830896d72ce41a38b6a9a032c3c1a48b0897032ce41a48b8099ff05d4a284cfd868e37ea672cce51b4533ee6eb85451b6d33962a28d9c999f0bb4082889c98b74c3c2f94c5998b20d241a28cb498b335941a38cb68adb56fc5a44197832e15b262bcc57198a188c6634c578c4a18ac6ef4c5585aa4ab49fd833a8cb70bb4bd69774837f0d9c24b868d0712213c0df865a927721bc1c8868f12760e5a629d3f11a4e18947c24b8997125dac63d4c3d8d7e1b046e0419985760662291c5470a4500fe01f826e8a471a9c29140fb8ad603ec3844b9b87962e5e16b8342972b25e409a856b22792e4e5c98345069233825c9ccf7068e380a5c8c63b25e52e3e66483471ae92e3637386e31cd12e2e31294789713151458d4b5d8a8e519a5a2c347042e52ac350941a95db0d1c5844ae5868a0d2466d4acd842e22ea55ec5431b95036606c83e09567153c2874ab18dce1b8c66f4aaf8ad60be42a3881927d214d216fc17305be0c62291c6ad0ad6148c17c4a49ab5e57ac2a18d3e945b5114a6c4a1f81f24e1c3824a1584e609bc06b95629417280c9c1866508691e86368836b2c3652943d04a0981e2042a502cdcf09b927fe18381c685371b44390829b0e0d27ce37386e31c010a6e14d831893e30dc43308a1693db18a468c49e98dca51d24d8c9b11e8d279e79485451e9527968d88c6893c71d5c20c49e18c7a470a4eec0b7014a0b124e3c6a70d5e1ab440880ed023602dc0bc89c6937f223c4df841893b3328c2a28c82939f496c605404d809a173a25ad49925ce12d22cbc9890b3515b62b6859a81b303642e9417f8b12165c0bf49cd8ef61e642709684939703e434349c78b5e07e4bc949bf875a115a01fc03f04e100eebd5803b0ba50b6e368961b25860b6a4bbc6d106e625da4dbc349166d26ce67883471bf926c62a28f24935333cc1a38dfe934f21c434749a5804a00440f249a39f4a3f4ca9b8f828a371b9c28d49a1906210624cfc9f708f2265e26585491323519c077853a931f183435949858a8631a24c1c54518d5255ebe986b29247132c359404d809a106224bc497095602f22f6c3f509aa17b2489ca09083123f601e96da915f0d2466c44d389a2134c21b91190a71220e0088882868704241a148ad8d0e) (ReplayFast.packedGroup 6 0x33dc4808ce9199a333c42497cb19e612fc1e196c285830fbc5fb40958daa0c8c04a8d21058212342ef87288f6718d4a2983088bbf1b8c83586c10dae22dc3d988330ff62cac78c85de8f671b8c8358b088e530b0470c448d85821b5419180951a4218d45b98b0f1456017c81f4309af760b549568b392bf50b0636a8323012a348445b86350cde100418488a70af2129c425923326964c74b3a965b1e1e4b7c160977b22be02fc06b9077217a048c06087290f661232453c6d5064606948af88a70dc641bc0c38a31144a15145c5506f8dc62cd4835c3490c4a5084832c53f1259229ebb686d50646364498b951510ae50fa184c6d50646025469088b70c6a0c24253884b26964c74b3a965b1e1e4b7cbbd83cf22be41dc0918aa08613025436a83231a4222dc36081a522be5db418486350dc62df44538b2916ee3414312811316b647c495c8b3983c613da184cd91262e0c24a8a88571d1522de4e181df26464ab41768b9b116d177e59c8b310b4a177a81fc03b20ed177e0f583e70bbd386636a850e9a43025431a8993009126561a2834917e923f616797d48edf29145668a40813b156449640958daa0c8c04a809d0ede23f44ca8b7f16d22b3459b49958d821b5c41b8797255a47b402193c327fe0d347448b372bae31b247ec095013a1dbc4db86c10dae20dc3cb8f1311fa2dfc9f7838719b60a8c61a48fd9e2626dc36a8323255a2dfc02193412786548a3b7c09d012a1dbc0d98551174922debdd88fd27191dbe36a85dd8c72533c2854285a6220a4c9ff409d812a1b8c04e87dd050a17748f68e23159a345a2eec1070d821b5436b882d0ef63eec16a899923da4ae430f813b1aca51e469382f51a810a1636086d7106e1e5c416877d011a0a142ee876f19b630d48358e528fbb48fcc0389ae8807510c45b909c813b386404ac6c10dc61b5419186231a4202544ca92672bca588441683b9039220049568b5b2842100c81f90650c6e027425093bf08360d84321868b263a035ca34915d01261f7438550659626073c596503fa0924f92201c6d506461b04af283b9207e13fc03484031a42025436a83230d822654b1081c9255a499c41587731cf22d7a81fc6e30c46265469080950daa0c8c360962103924ab45ad94211dc64124ba1903f20bf0ac45cb8d80a093499c41b879710561dcc360834f27de159c1bf82012ed940fe61581cf19a1265604a8d210d821b5c41687eb206a541a3eec7590fb9100e04e84a1277e0ffc0ff89950806101483950359652073c58740959a421b0436a83230dae20b43f5950703920bb495682d72db600f49c69035012a15540d950358c72029c15e97e904dd348636086d5207e58840e481071b023eec166903500ab499c4158773105a1df436096210c461b8c02a94211d6a34843ed81cf185940fe36086d7206a20b43f59507271e40f661f903b839e339a81ac6d50d821b5c41687eb2a0e07246c08fbb05ae5b6c0ab81b292df25bc4515031968e53a45a6501d997a0bd46604fff9b72599c6da4ffd959e35ea76cc6c10dae20dc3cb808d1df63ffc80e8ffd1db20d3c3148a7113ea353280ecb031cd23f7c807c18727dd3ffe56b8d2b1f1e582c7be4ed99df61b047fe86e7069e044c76c837e9ffb337c54c960b1cad217e42f8e5e9feb12fcbe54e19a71e3a2210dc34506923342075cce7068e37ca003d26710561dcc416877d0d821ad4167832f1176086cbe593ab01d6001a3b7cacd069e27d46a445dd94de1f6c54a45dbacd6101483b41ad8c4606b21acc9c30c7a0342182d323077238620d6d6210b4257940e483b9159d034608288bc809f1b5c41987fb0b4a19142ee804f0e360c1448680d127ea1884325882b0ee658840d6876f06b25fba20ec41d0bb53eb61a28b409f4b0d245924fa3820e28aa325c5a50c960fac2ed4f119e222d0a7cbca3917862dfcc028b689ee72b0c79896911e753d165c2818717b924ce0818109126507664e1863d2dc607641a14e0b8fb2382a0cbc547032d25761a2895c86cb0d8c1b24f1b868a60a20f6d12903d9043e2ac810e866b01f419a448b8d7a122a07dc6ab01f513ae31385f6813b128404e43a9875213aa78cd4c311e10ac62a582b09e2f0b4cb52459381c6164a006c02300191cce35a933086670ccc39949ad8a8a55ca49ec6e3283523b6015893c8ffb1b143fe40778a9623b2028c05100ed0d7e31589ac8227151499e40c7a6b60d7a062c0c7022500be01780c4891f1b8c24746a58d6e1a926f5c54b2f891cd63198734899f5d042674933938624ca470d65d11c100263618008915722ac6674ddf9bd6189c3108dde9e2b0d34b594acf8ea22b3c9744f1396fe28e40c38bd69e232d3c0c38a269e1f4dbc8834f0da44248a420192329e0b01149c645bd8b7a3c140344f0b96c20d1c5974f0996760d1c5b64f07a9ee2d8a782c6f529021a5caee4f0386920d1452f4f019e0233a41a38df49e030d241a28cd29dff28ac1a28a2890bf0d1437a86f31cae3bdc54c943b030e217c7134efd868a2d045b18a2930325ff26b6cf7d1b6e2b5c0c397fc80ab35b436b882b0ee620b462c8b5b0dea16840838efd00aa0d1c6fa97f31bed015635a8d2119d601546664efd96b635b408386d710561dcc4168c590dea0d241a28d212fe6335277dc349068a337a779cb750692)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13e0038055077e025451c806b0d821b5c419871b0ff61b541918be50c422c7415588490cee2f84321895303562f0a003c055012a1b0436b882d0fd61b8c36a83230c46541c0e4804f000e28ac9568eff284214fc51f832707861dbc160c1cf1449001e02786c10dae20b43f595070392188c02a83bf012a20dc3cb86d506460b04956800708be5cf424682ab2d7e0e1c1bf848303020d3c3ac9744891b14fc95686c116260f0c5868acd1611001e36086d7105a1faca8381c9255a188c371926328421dfc00342c1809e1b0436b882d0fd6541c0e4862300aa0efc36a83230582117cb9e853f16ea0f0c81a445fa55a2d6c43585510787117c9c642c180aa06b604a8b84809f1b0436b882d0fd6541c0e4862300aa025441b879710661c6c3fd86d50646013c7d18a3f255a3bfc51182ab109219dc1bf8643069a0d3c38386cf152d013e1df86c10dae20b43f5854f2a0e072402a88370f2e1b5419182c1009e4ab40d683c3039e0aac1bf834f16be4a5c59343c38d821b5c4158773161a601458b41ab822a05ec883404f8d821b5c41687eb2a0e072436a8323255a0f0c36086d7105a1fac49a9507006620049fc85a110561b8c35a88d11886309c02781aa878713fc45b41ad8daa0c8c95681ad1e0d0b061df86c10dae20b43f595070392015404a882b0ee61b5419182c1255a2eac59081cf24ea39e467042c18daa0c8c0d68eac80ab0efc2bc80950d821b5c41b879710661c6c3fd882d0f9a0b0402a8107091a605457c8881110a221c5298ad305565afc424867715ea190c32486470d9e14641e187070aba2b9c1a68543097e0e1428f80cf02b61d32246c10700aa0b041df86c10dae20dc3cb882b0f8620cc38d87fb091a18842ef85bd12aa5cf44ba82ab2d7e21241c3837f090606041a787591c6639742a1880692eb31f461a8543159a324ca748c0492ab4a2c4d945bd8bbe0b042468621020e015436086d7106e1e5c36a8fbb0b7a03fc082973d12aa0aacb5f837f09060d349ff81b708064f0a4aac2d518fa150c64994e90e5304ec95c45df80aa1b541918ee71e1d16f636a8fbb050a0b549ad82c1091a18840838055077e1b0436b88330e361fec416877b0dea0d242de82ab109219dc32185df28aa38522efcd271f06075c36789272ab64f0402b45bd98fa5154645448d80aa025436a83231f4e06b69b78876826b1924323874c80ab0b0404a86c10dae20b440087eb10561b8c36a83230c46541c0e481071f760bb41668055026a0c9c0d6876f1e06073ca108eb514cd0c9e36086d7106e1e5c3948a4a826b296456481cf035a29ca02ac6c10dae20b43f5950703921b5419182ed059a3eec08382c1100201541608095064e188c36086d7105a1faca8381c90daa0c8c0838fbb05da0b3424682ab106e1e5c41586e3026a50841bf8eb5069e386a09ac09505820c9c36086d710661fec41687eb2a0e072436a8323020e3eec17682cd091a21241df85530ef60d142de82f51c4a04d470f45bd868a025436086d710561f0c419871b12aa38d2246c6230d821b5c41688010dc6001c99e8b93035a177a003c6c10dae20b43f589350d6a1b8c2d0880b073a541c019880127f220ac3b98eb5000e38e2193c6c10dae20b43f5950703921b5419182ed059a3eec0838801064e123402ac1ad00a9123636085bd091a5cf22dec6c10dae20b43f589350d6a1b8c2d0880b073a541c019880127f220ac3b98c2b1d6a001ec028006864f188c36b882b0dc6320c61c8eb52fc90b061df80950d821b5c419871b0ff620b437186b505823b2462489810c422124762806b1d320c9c3cc85431d660f0e2b58518864f1b0436b882d0ef61bd42d3406b954e312436a83231d4e13fc08a8069220e017c035907685831b0436b882d0fd624d41dc95070392168431183bf0aa6025441987fb100220ac37186d506461ad40838fbb05da0b3416081cf1656212419387991d6a33a474d8acf026a5b32193c6c10dae20b43f5950703921b5419181071f760bb416682c110661fec0e78b2b10920b5c35786ab0d6224d41dc85a10c4620041938acf078616f478043278dea1b0436b882d10561dcc3f58935077220047728069064e5fcc741432792ea37d474d805707ea0edc20d836127d6190c19393090bf12cae36b882d0fd624d41dc95070392168431188011d1e2b3c67b42c18dae20b43f589350772541c0e485a10c46200441586e3187e31046138acf1d6a0b021dfc6c10dae20b43f586d5064601241df8a2b1656541c51c4b2b83924ab477f904914510efe36a8323012a01240d283bf16563c4c8af4b2b8daa0c8c36086d7105a1faca8381c9255a229c41b879716560aac77e904930320e1a595d26320922dba1dfc04916fe1b5419180490d821b5c41687eb0dc6188ca8381c9255a0efcc10933d16b621acbdd863f271a00f43cdc2732af209d21dfc6d50646012445386c10dae20b43f5950703a2072c40093f9126a16843cd83bf116f01a44a5918e8f371b5419187eb2a0e072495686230dc61ad43cc8b752be6537482f43bf8802135c0e492ad0d821b5c4158773105a1b8c35a82ed059a4eac405839d077e1e6c78384c70e1d229e0d2976d22bd1ca615596f71519177e1a28e28891b0d1461543c3820e1b0436b88330ff620b43f586b50b42541cae581c9207a) (ReplayFast.packedGroup 6 0x1f7400380290d821b5c36a83230de60d1408380cf0122329c7f481131cbd024636a8323000e04d4048863f068a1bd437988350fc620b43f5943b11ee0ee403497a110be4ab40e4809d0b8104d63798c811dee3e3c089d2ad020a03fcb5f81d70906100a067c007020e3d3c37a86f3000e1b0436b882d0fd61b5419180cf1df24ab40e485c10d42494a067c0071e4d0276416877b000e1a8426e8d6d1ecd00a6003802919ea52fc16186d50646001c62583c31da1012631a89928053001c4c386d5064600a4024809d264622ac1e48e8c813b3b443608ec70c4e041c74e8e8d0c7e02544c98ebe812b044c34e89ac80931b0400386d5064601247638107060a3a72024c6f50de6001c0148ed10d821b5c419871b105a1fac0838e9d287623dc74683b91cf618fc048896f2f42072475f85c10d4226b2014d4bf000f001c0148a27000e00a453b8a430dba20dc3cb804914ba575c9a1815f0c4a1b8c1a4906910661c6c4328861012a2a14b5f968f019e15f409a4095800e00a45218a7702c20126003802914ee290c36a8323012a2a1451386dd10661c6c15586210cee190c4868a812d7e012453f863d1326102c53e848514f102560038029144e001c014804914fe027453d40498dba20b440087eb0c461684b3f893503920ee45678a7a8053001c02481ab012a3e940c18a0703da00a20c1c0950dba20dc3cb88330ff620b43b48007009206ac7d286d5064606b4585826b0c4a0a8c9a195d71e2206140c1889b1142227c3d98b41042e5a541a888f104aa07345a98b4b187a192c995426b800e01240d58b24835b2c2c592911116a1025604a81ab8092001c36a8323035a09ac0b082c303560ab228cd2ad27fe07249e542adaf1633220b0c1610c4a315c04e8cba82c31b8c0b086e3020e0ab41a4911120d22a3c8f68da4855b4e3c65d426b8dc62fcc1a4862520d200a429f892d17e6189446686dd105a1fac0838c1d182e1684b3f8935128215142a181c9077230546098c1b1832333c31b84a72b6106b602480070daa0c8c6088cb7035a362416183c2835b304465b86250dc644446c281618c6a266462c906520d100a636e88370f2e20cc38d8c2317e60a9cb47802906fe190c78a8c1e80931b54191804902c206b402480070daa0c8c1358ddf16160ab40f6426b8daa0c8c0038049035a0ab4371826b206241a43118b50855b1bcc7d6865516a109ae31c86d528a617720f6c6dd106e1e5c419871b16ae0aac486867706fe09ac5a941ad809202560038b4280931b541568049000e02540f68ddf035a041c28c89930c7e369228cc6dd105a20043bd87eb0b4259fc49a81c907722b3c6d58d9d05565afc17a890d090636847058da6835b1b541918107035907b636a83230c72264cc0381ad0c464e3c6d241ad8dba20d43f1882d0ef61b8c0d68a8f1b66374c83489d3068a15746b881ed05ea372a0d6c6dd105a20043f586e30b4259fc49a81c907724ab45678ce520d20d146b440958dba20b440087eb183a188c2d0967f126a07241dc8acf1829012600386d5064624940248d85264622ac1e48d7a8093168431186dd2cfe20b40e487eb100224d41dc8ffc800f025402480070a3228ac51f86210d821b5c41b879710661c6c8918a23144a243433b95d704d628ea003c049012a1b541918007035a146416191232409102e474944f2f16102c62d41ad800e012404a85190daa0c8c0d643098b22254a0d6c2c3161e0f0c59440078092001c04a86c10dae20b43be86d5064614640d683091c0106b62de81ad0092025428c80070d821b5c419875d105a1df436a832309fe177c5cc8b3d1c02017c15196a72559177e8d98c728b7b012404a8f450daa0c8c0d2915e835b01240d645198092001c36a845f864605860b0835783be3c1499141619386077c035d32317360bb2024c007012a1b54191804900d6058422f82c32f161b0436b88370f2e20cc38d885d0ede2164520808d06920fc4153968f24b215e41bf80cf0c92191c1ab874c88bf1b54156c63d0543264c892416180d6012404a86d50646291c0b082c3078629820b0c0070c7a264c024886d10d2291c0358621000e1b0436b88350fc620cc38d8aa508be19f433a82a1055a191c0b08107154505862a29687257e058498a445f890612145509571153d01ae0248007012a1b541918aab14b201ac1618a7303570a8c902406b95561b0436b88370f2e20b43be863d03be4ab4ace8a9a8093025436a832300d606ac02482c32f1601ac0d58049012a0b0c36a832326de481488382a7077f04545ff41ab8d821b5c416877d012a041c03581ab077e0b0c36a832308bd12361518d3a88bf4dbc90291070546045469d43bf8dc61b546418c0b139e1f6ca3c8c390a863eec16a8729193106ae0358107000e025436086d7106e1e5c416877b0efa1b54191863d1386077c99188ab255a56741dc83c91c1238e2035c007012a1b541918049058601ac1df81aa87870a9490243bfa6de481488382a5064f045467541ab800e1b5419188d51156008c36a8323023a21dc621406b8daa0c8c4c588ab00461b541918ead023a21da024c0490f2a001a02ac1db1b01014e1528cea809f228c0298750800f02541df8055000e013c36086d710661c6c3fd8b7f17ca188458e82ab109219dc5f08bb50c861b3c17c86db179d)) (q (ReplayFast.packedGroup 6 0x2976498850e940f040c174898e83471e942778a0703be1e941c8839702de068c51dc3970b32289a0d1c1dd03ae068c050885d0c1a0ba435986cb0a1d289e2048068940f1e94133894328a6143a124d0d921ce09248474a0183fe588c30e4061880a45c489a8061218927f607096ea93eb0a5c11949d78c2e186403f8446856f0adc1c482350675274e99f9463072926d60228a089367588ca4783a52be114f6216853c8d0b1a148d549af9e123baa4d6d30f26220e424c5c0230022042a4c3c04509ed1c46173871093033c2c40e4975814e02dc0d1496f8c8a19da4aac63b07924b924a0c58f27ae1c12492d35b05aa24fa48ac7a700d123ee3558ee908a923560d180b7058923469e092ab2f79233e44d88cd8b320e5a45bc249205922be828905720564114829904f0bb209f2453cab9156a298c8be8a8a91430e24385489faede603c1ca432b86364d6c19543e794b6323c61283e7022a446a1f3cc8f07ce32b244dc0e526e1221e320960108ad22162a79385291e166c1c5870a91035f0c1fc4877a18e422a204d23320ee1024910486d817602a4957891490d341dc9198407245121969ad82d510c3217427942419ae232d4ba1824090bf1abc1db485d8b6616d41a14859a70a523cad5481f822a323a406c1151bc5201e7b581151b751ff641f87e382f61c223eecc17022a31da3ebc2a50f67073c20a47ab842e2c223cace33042e349a3bfc2171a5d1dbe2a18bd48e9b17e4b8c930f0d620bb239ed537097a1ae436382cf103d1ca62d286f38c8a1ff236dc2ed00864a62350c2910cd919d657e8de5022a3eaa338cdb7190207ac7c546559706193ea7a8bee87bb01141ee80230215192e9eb88ea8c93187c9cb960c8b7f1ae441187ef077a16fc35094aa8c8f4424881867121ed177e0f5905a8bbb0c844a1441da7ee191420e45bd9c1a3ca229dcf3d0a823d1a227c9770da2151c227856b05f2051423d8437094a008c0a0451999ae150c669446b9632150c58a444f86d660ba205c6d105f1100e3eb8bb485bb517c49482dc87374fac95d839b08d61eaa1dac6bd0d7e3aa21aac759089e264a1a8c8051b390c1665e854519850b86b218da2855b3e945a14283977215145ed426b9e4e15147a4425580fa01e413940cf819e0d14457421d869e566c2b341ed8de21baa0eac5a91c21073676e8f6f0a863eda0d6d3f906c24fac141821c8357003440c8ad5137224fc1da8026830b53744da4183abae35220b0c54316f504d6170822702270d04bb88142819f33f46774095811a38c2048c62514c901261a48a2480530f444994007800e00a46108d8715061b7441b87970092331c9a181870842375a024c00700522d540038029251636a2014c0070daa0c8c36086d7106e1e5c0148aa914ae012453882a32bae0d341a78a99255a0a1462a93ff2a120a2ca2e88fa8093001c0148aa90daa0c8c51e86c10dae20dc3cb804915320d141a788bb06fe084414f88cf158d012644686c10dae20b43bd810715ae4ab40eb805705ea2bac563854d02761344213853a80531b0436b88370f2e001c01480911afe012404a834f16da001c36086d7106e1e5c01480911afe012404a834d0daa0c8c95682852a125174b19409d80864f0a04ac37f163e0a8c59d409180521b0436b88370f2e20ac3b980070092024458f809d012a26bc0679805178d033e8f68e26813b3bc45b6834f06fe0aac5f64095800e00a402480910c72514cc0893ef16d9024601486c1000e02445dc8ba90db653a45e840918daa0c8c003802900924ab40ef82850122025427f80692f56463a04ad27518e1024636086d7106e1e5c41a87453022069445397a50252450410282f7070901260148007170500a636086d7106e1e5c00380290122025404e8efb019e044c0248161069e46cc71341138d821b5c41b879702264d0caeb8187069e395a089ccdf201e3532067cefb0d821b5c41b8797186e04d41a7804913ea328204ec6d506460244083809500521b0436b88370f2e001c04682d5255a0a1495c804928ba04ec161809d0692033c0b082a32721033e64086db192d027669586db1a85025604880290d821b5c41b8797105a001c36a8323020e025404e80cf1aaa3b64089813502c20d3c73496bf0906397c66f87eb039e546438e81d51cc90586aeb89d706fd04d66048caf186e0a9cb724113829a0b5495692b902761b6c7e140cf8daa0c8c00386c10dae20b441b8797005202449c780950ed24d740678ca71aa60a8caeb834d069e146472f40cf829a31c468d8e27069e575a04ecf85190234ac0a695d7069e38da04acefb069205346a9409180521b0436b88370f2e20b43be80070daa0c8c048863d1386077c99188ab255a56741e48e268123001c01486c10daa0c8c3ee8091020e027431f80cf012a044c09a82ab0c4e4d240c38160826b001c3ee86d5064600a40488107013a18fc06792730c7e3f7c4d693c9097e3f32089cca70c4e32ba04ac63f0d820254089813502c349cc7ea41358d8218fc04a92730d821b5c41b8797105a1fac5008fdf13fa0aacb5f934906fe51c4241846706aa510c39e83b9101a17dc32741138c7e49cc65040cf8d8232047c782ab2692061c9398f7c813b1b0436b88370f2e31c47ad82ab26920dfc0c3834d069e3d2471385530df64ab413093fe8123) (q (ReplayFast.packedGroup 6 0x85c71a4b6d99c60d1467c4b579d2236b468f87db1eb91dfe7c8877f1c750ede35486a7076d217e358885e96a716dc89c84288f2b09cc0ab86fa84371adc3ca40eb843603aa308c61104712cee3a08126967312ecbf64b2b9e4618ac6874b2788660eda58cd73f04dd0ef659383bd1f111dbe3b78bbc82c305845bb47958d7240643ca8f84956b1a9c55a49c19cc6378c7f582cf163124164e0890493eb18c49da89f50c290ef61de8f52964f0ef47954b199cc652846ab4af58c3e4e5c47a4ae78a8e5642566c6b70d722b4a55cc349170d090e8fd92090486430255bcdef022a3ed2515c6b72b0101260248a2a956b18b4a9786149567517441f833c8ed7236c3ab876a954f541ca438fee95475764bf64573a8ae3d5a29ec9390f5a33fc2b9853c953f462c6aa88692c1258845f24a8b8866265a540cc3d14ff2eac36b8a63105a1bb437286e70e3a392a53ec6e50dce394253cc6e50dce392a53bc6e50dce393a532cff32d8a3fb248ac91510d1298e36b933d105a1fac5134a359462150c51a4a5da9321062214c429276928ee30f8d552dd2111a513ce13290e2daa500c5b70c39271e3f5948692831adc35c8f86926f3e1c17a8fc4922b1454b10828292075884a2b8afc91f741dc8af8123220d23d647a86290c4e345a47acf510c563472467c8b314e52336314862b1fd922ce314862b15f1229e35786ab0cca1c1423c861c9143342c0f88f0927ee2daa44fc26d04ea18ccbbf457ba2a248542bd8b349137484c8f482012371221666781d700ad0cce319833290a321445b8486982d24cf240fca7b03d62b123d2c0ff020a0b9c47c86b28b5b13bc93044ada69e1c22146c28d1421128e09190ee880f45d420391708933482c8789081222a45ac0918a4a88fb45ac8bc9080880b0a6418543cba9ea001418dc1070a1907fe2d489c680c3173c016c5af0b5a015a007c635020e264c28440059296003c00240098b1e1b62002c00505d61e94002832b001200b403480090f4a0014190850f06560184a2584e505ce07fc1a1831b093212b42cc858f2c0600ba18dc7a7114e0fe41c7847d0b3507fe002800900c2512c3d283210a1e0cac0ff8869093212b42cc858f005d07fe081802502120b9c195898e82d33c24b108e1280c300143d28321156500b6030802c8147296c40f8c2480c318d42d785d0805b18d42e885ad06850026004800f89de1e92004c009005a003c0ed8068801f0014010800f065624dc0344009800a0bac3d284ef0f4a0014190850f00125054016832b05ae0f2c43485990b1e128c248802f91b63662004c005064200b4007832b004224dc01281ff0a1e0c6c08e837711660fec43485990b1e426c77681690012228444f4009804a0fec010811d07ce30f436b88330ff600bc3198c6f18e6319c0048c70805f30f436b909b2b2e00941fd8021023a190444d8885046206f4051945100c240bc82a908320ce00bc836406180c21014a8248b3805a22cc3d2488591362212459c2d707971394b01402d8f4a13bc01640a3905a1fac30f8c6d0bee31ba016c00506561e940168103099a01a400283210f4a0cac051826511660d0c0ff850f10d20f2c25184910b1e1a9c47a48b3800a0c843d2832b005a0c6c051850f0a9e1bec434909b2b2e16642c788b31143240c45048b383f6482c1ca836706c622cc13686332bc122ce1198885a1662fea434c0050f4a22143d344cd821224da1cbd03705ee419a051c0050f4a0cac08180a284cb13341a141ffa99e1e92051c10905ce263a016c2eb000b252c01687a50f021e9427780a3235a0e5c956802d000a544c03482ed05ae1abc35586b10a1e505446782650f4e07fc9d0948f07fa587c30e40a381461e94016878189da512a051c7a509de1e94434802d089622cc0d180a32f5a2694287941502124f0c2238a010f0122ce016844b0f4a140437094db095e1a9c08484ed29a24f0c4d28a01122921a61cb84e68f03233c48a4397805a1e940d1c633299d00b63d284ef0f4a21a4016854f034646b405188b3072e0e440cf8599119a24b4034868d0f021e9a466c8690f4a00b417688b3072e16640d193130d5e153c46648b38f4a21a42a781a3116623ec4968a2691f7068c434802d235a1e9417688b30d5e1aac051854f12720d9c16280d7119b173c52e48b38d0a166447d4265ae1a5c7c1c8402d8f4a13bc01688690f4a09944598068914f1e9c204d6230d1909962048685119900b63d284ef0059028e9ad8130805b25043d28a3b26de21a42a784e50a02068c13282e9039226b452e81db0146031c5318409005a229c6318bf918c230a462e8c5f12e7085c9fa48a7a7be0a7c4b988a7156d25ce4b9910694c7068c43487a50a9e29742d48df0818f08d411c80a7016e02ec0634a5d8df6190422b81ff122928ee0d184e69283068c4348599072e23ee1c980e5051e0b12132c265266d0f2e2388441076d0e361e5834283471e940d182ed0d5623ec51d854f24ea53cc034833309de0e32199c39106660e5a1c6c38d07261664204438d871a25042cd93850f4d28ee002850e91f7068c17682d7255a46b443492752fba23ec1cb865104d923ee35786ab05724cfcb12801f11f50cce328833304d921a6a7a850e8bff319c2af8c6883471e9452e81a303be514c1338397147617fc2cc886900d1) (ReplayFast.packedGroup 6 0x29f46dd8f771ed63e347c48e3b1bae512416787850d49375e6dd8f911a5e1f6c71d4ce98d723caa09cc56b02721ac43558dd6866f0cdc37f861c900b0cec2c195da89a7332c6748d5086fb0df426990db0eb1134e2b585471312134c25285351c0644622f7c5ef0162201435389fa9c5f2d645e58b7112ba2f7a70fcf4d1c5636b44ae8f36816b047c38580b7016920364068fa89c332d645e5980516e11eee3dd8e9098c706cc31c815704e91eee46596470e6638ac1a2881d0f76318c7954e119c223faa70ac6a925d538467c48fc71fce0bd4a3696669c1b511c0924e098ae20dd2700c6e70dc639aa6fcd28126321c1a6f9c0a7155b0dd43904a87953a2c1c53a8a87155a22fc5824cdf99be3b2a6f8c34516e137961c692609bbf182c0e34dd7972a4baa132c2d526b609926e5d475167d36de7368b071daa37bc7da895d1fc50d6e11992a506b5369ea3a8da71b1d36a695292c50e0d369e6578d429b3359640a481770e15363e37b88390f2e0fc4671834f1995337e66f8fd89a93087c38547e3a69a1f8a10fd2a5052a0dd4012821e9a872a741a78a869a5718a47af4d2185aa50dc0a79264885f10bc33286148e6b1cd401e9264943b4e64382446f88de166a3c5cd1d14164a9411986670e150eae1d59162874f1ac4355878b074e03ec21a8a1d017244f268ec6fd242e185259bd069174a2ea459b853a970b03cc2a38b8499fb436c20c4b65a31621a45b2840299e70f8c8494b278b76554255ac819164d12863168653156a02c434586a72cc627ea249c6530942124c67689fb0d4e5e9c9b9870499db522c95280b719b715dc3b24ab5816211bc55a44c5a8aa1312545ca8b0685333e2bb912a98bb111c62e830d0d6531762238027141e185430d86670465315e0c38b3497772eac5ba8b2d19da1b72349c6dd0d6a1a4a5ccd4dd18b92d9636b9621105a1faca2b8fc90a863e2a59ecf250a863cf2557c7d9155d05860b086dc966f1af4b10416196b61a4c0b0846519da2a465dd854317a529de36e8b5b0daa1ad447a86eb0d2720bc40e86e50dce29dc6fc8ced19ad0406c1789770ad6102c2a3837127d20512075c10101d515b633186cf01665ee438342459b9a13f45ad856d1a561b5c99e882d106e33f43be8b3d0f2e0914349456d96b641a459e856c81d330f48138b5b0d6a1b5c416882b106e1df43b9879701d237343cc8cfd167a15b45a88245869e495c1bf8245166d03a63be8b5b000e1ad428980e90f3233f459e856d0d2628de1978ccf24ad15b666d86291cc103a600385fb27ca60842b680e91b291d2e7eb86291a91118e61e84630e9522ee37286e71c3d21562658549020e2642402c62d0ca606443439663004a11ba097cba516b623d435a88050dae04bc41695f31a3a1e62402c6bd0a763482097cb2d17562d7c0978b4688c730f436b88370f2e20ac3b988330e36350c5ad88052be6118c83486e51bf1201640290690dca1b9c53b8a9119ae582c7244805ae8620142a08b331dbe2f4a402cbc1169e601451b474b8dae20ac3b98b988d2733143148de088c730f435a86e7120e362475b8ecd1d5a0b3c261846289fb1b943738b6488731b9c6c740b18ca602c4382415b8b3e33ca075c0eb1c463b9c6d28e89059e0d3ca5e40eb81d6001c318928908722da420186e720d2315c5f2412f869e560a080c8f501d6040409786e728061e5c5af8e290dce37cc34986d710661c6c37386e5002e056c669412f920e5d7a080c4fd020235a43608e290dae20cc41b871b0f2e37cc0978e1a82b749641f8815b1c5d04be2a18cd1025e387a0adc56b10a9040600381012d9a35ec2b580b32ca220b436086b51d063a0425e8d6d1d15040600385fb02b6040436b882b0ee636ac56498051e69056e36e882d106620ac41b871b0ee61e5c0ad8d9d0d820d3cac18d0e82b71df42a180e9100a32ec097c56b24b221541f840e98d824fbc16788bb069e0cbc2b394bd2b06056c074812f0e9606ba27ecb7517562d1c5af86c1069e560c5964465965e150c59944398ad6119421c84fd26cd03ae003941501d5361e2a28e529aff39642a28e389adb167cbe54d539bf615146fa4d43916633f43138b8b0c56061c67093ef199134ae35e86c11bba348634986bd0d82241c6f3446d8ad6151c573846c94d71b3c2d89550919f29ac17a8a66916722cc4674d1d8dca3a1267eccfd0c5218ac7644cfd99ee189c6784cf38d6a12fca864ce999c629d44ae8d3c99bf2bec6f18e6312ba3ea2667c21102564d5a663cb87195f061c5ef4ca7ab323d72631c2f51e8531863158ce6838b044c0e28c5fabf6316c0a14c5d888e248a132c103021209941d14ab995722cfa62dc0b7046a5dc24e3d5bb0a7526de36b933d105a497c4db89c71701315e3148b36902f0d2440b4c55808a106261bd1ab09361902614d72516e130867288e3b13de391a60fc3c50685302e091910c97f313bc1ee4bb9854e5e025cccf9716a12ade55b8b0696ef46ac2c784410a6923364668d630c4e355a5b6cb7716d92e2e31586271a9d2e1683f87631321165e9c284710b2e0ff2537c543177d22ce459862714dd2e0e73182171aad2cf6313862b16792d5e5ab8e2a96f74f0495596c691ff23fc8694a2d8b3228b25bbc347069238125b9cf93209a3ed25b7cf930a863f4233ac6751a52)))) (q (q (ReplayFast.packedGroup 6 0x3b1e6aa846b121a320cbf98c8c92e71194486897317a52d767098403267925fe21b83230656050477881ed0d531aa463a8d1f1e56576426e87bd0fde2f9c4bed5191eb105062b5854720fe0502354c43712fe07b445d88f50dba20b43bd86a920d2384c78581cf28aa0bd4698497385ea34b2354c1ed117623d45769068886f10dc354850a91bb51449cd897c8d530bac19183cb086e5f446c883d12f9a1924354864f18ea20567af8f591a3e1e2e15286450cee204c40a88010fda5b644248d768d5330f435481f116d63c2457686d70c8a20cc1c587fb109232ea354c4a510aa106c36e882d10022eac5d488dd174d14e608a81eb049112968c5906917562cb45af8ba912e614ea21bc2eb26de46cc191832b07963bc43c584370c6a24b4bfc8197094e051c1f0871316ba0e240bf4437931602e4a28843708f73b1c5d644378ad6151c21b84a50a721aa423d82f88f175eec4c591b30b5618bcbe694170f1626d2778c4ff079528de39980071c02375c72797491cf615cc50c8ef08ae73bfc67c40e98e6607242b980e9119a5d2450e9027146d15ce39981c911ea567c7878e911c561b9c41187ef18ea3c1c2b98fec9e1f567c47a8c3d204e26da786c3cf0a0d3ba61558ee89e0f0aac695959f1dd13c16155901a891727b43148cbb19a2122c6734ced99da31ca773cee719653bfe6c58ecf1d5e381416786c50b3e570ca8c41c183f60a4c0e089fa8c2b194c31693a30c2a1a9c43d4d0391f2340a32bc6530b56280c32b8efe8ecb1d9459f4e4f800e359c6588c4f181a5d243128e4e9dff522cb6e82329dfb18d497a4efb8546338277cc0071b163b3c76a88491da53bde2158e792a253bc600395ff167e2c8c1518ee899b718dc4a8c65303221a1cb2d931d01ca51a466d421f843e001c7488b3f18ea1d961518950843f18b432980b10d4e27ec30a821f0eca11e490b8577004a02dc11943cf8c6a1c4c1e7495196e22d644a88bee9d73156c4964e4f996232146128c3b042e1ae47274e8b94fa3ae47658c4f19f2362c7678eaf1c0a3b5426186b7039e3a2a776c8bb26793ba65de8b7116b21ae4b934ee7996232b46068c3b27c245f21c5c2a528e1065e2b58547094e166c0cb819f0716235c3854ee5a91652341b38edc9dbf18d46bcd4170a152d7646b884f10dd05062b5941716ba02e4320814107ca277c6bc92ea96bb2d742b5860b0c0e0be4385983306d205025aec5470ad62d740a286a906d21c2276ec97507293b661628394909b26940e4884d02d13b4664d8dd11f9639446a38fcf03d6085c8e04b6596e20a9420a4a7f987a35545b2497f987a23d40f68a7e817302dc05c836912fd3b1e0f6960d135d34ae6958d1e9d6f18bc501948b291a4a94053870b0b1a0e52716cb2d0c522eaa0b4d35d138e05a45658f531e9a2c8c5f78e2d0fd2541a716c7731c5a37447e58e511f3e0b3c36297d49c5b1f0c6d696911e6d05a69ae918b187a05a46854a9fa31630f436b8a9f105a298c3f596092a0e20fe7168bd6816b20fc0bd80b492fb02dc05c836912f926be5d5890d987a1b5c41987fb231638bc68589af16d6243442482a51649271e5d689c717492a0647a8a809d6b3f5c755cfdb2a32353a717caed1a161b943738c3099db18a45fd4493acc2522a217c65303b616ac5018493085e33b2426c0b109421a9c4264041864601a4bd583fb20ee0104b4095028927128424989fb2dae522a704c36f2ee516fe2df806894371b3c50d8d43970e38043b78d4317e137c66f88b86844b198cb9980b32d6608947044b6faf861b3c71748bf8efe2dbc2a18dd11ca222fc75c4e1f9d22387c5654e998d9e5accbdc85f09cff132ca6e9603068515b62b693a09437286c7554e2f8ad6151c252981725611d2e5c5874a9c336044322943e95f3378457c81151f4d283650686232a85384616a9509028602e4b50897c9c073fb45c18e109773286c4c848bf9a8e22fc7e7477f9c7636ec7508d2f1f261dfc5dc4deb8e3e1a92593ca7d1f7e2a8a553c045007a5e82532caa714c9266e4c597bb164d010631b899b0081375e50c87331c025d2471d8dbb1d421dfc727499ba54610ecad980bb0cbe266a6e5ce7f1d95287653e88230fde28721d5c3ab0ba128de39988cd16b6208c3f78a371d963b3ca438ed4946f1ccc4668b5b10461fbc6e586f70f0a28dc6eb94571fe1375ea438bea946f378c51b8e7a9b97399c73194871cd9369e5de8bcb2a6e2f7a50ecbeb28ae2f9a412c73314fa2f9c3b792a928ae2faa2edd2292442176c78647f59c0218a435c88250fea41347d78e472db23eca269c4d319f121ee6fc887b1439350e5ad8dcb104a350c3b98e1899bf233427f8cdf1b6e1adc6d38deb150e38bc5c34da796b629f4aff8b3f1b4e2e1a5abd7090cd9264670187588ec7232c7488dd72bb213743db933516ad12e635c8e98866f0d0419b833a886f264421b87630172514429b43bd877a12e250ec653143a5e9a759d04d1e6d3aa67d48f892a6e3f62745c2cf0b7139fe731834f1bc539ee7658feb1cc6378c8f78d5697072e0c7f54e798c361854333948a941f267c50789969cd31b4425683129cc32d1c1a78b5e9c9f37c48a988249b1f148c3ec893e90735eec62f45e596da20e46c785e49c9305ec89e4e15aa260d640464e038ad6052c70a8e7e9baf) (q (ReplayFast.packedGroup 6 0x87e3808cff0a6d07065768a6329521b9c61a417f81d2010402c886d096a0bb47728103008604c41e581db11f20f4430686b3025e19240a088dd10aa27dc1d68701083220c41c94141894a1bd44d7412f8c5e280c37f839113fa0e4a074c04100b204bc0a0817f01d2070410f843910fa11ea21cc14102fe0164020812f01d2070470f421f8e663b2c6278e051d421b9c2b941c196b6001c43e959f038230f436b882d0ef6169c630871d0392087a0e0c0070c2a0eb4acf81c10ca630f45ad84d31a1210e481490112046176400b8e3489a72cac36b882d0ef65154688862b1e6103a60bf814116b6010402c80e905d905fe0a0812f008201640bf8657091711ec0038e011d86362c7678eaf1c0a3a8439e8ed288f7001c21bc7651c9d0f9e0ed8d0282ff05fc1f384372c26393c3b28ecf19f23b543c58ed2886f18ec2d58ef687cf05fcba48b5b1a560f9c7618eaf1c0a3a8435c94df2a6d0f9e0bf8b231e0e2fc21edc62f0a5a07ea0bfc0070b5618bc77b8c3d16b6567c0bf83db267a1b9c00b8df487b70b0c1ed933d0dce406c7828efa87b71b5c99e882d0dce1a743bd84dd185905fe61e8ced09163a3c24586d7105620dc3b98797086e3984aeb4141825e010402c814102fe57dc70f43c3834a5db405190ce82ff0164020812f02823bf4a6e85490212040c003887d0ca618b442d8a8b088e27ec2878575045a125c345829f02fe2dd210fd33d0dce40346138dfd039e33320bfcc3d16b61b5c41688370fd61e5c1c3976d1e2650fca8c8c571449050616181411b6e134c1e18b2282830b0c42a800708562dd49029123175504be020812f02fe05044be821e828305fc0978b5b00820f6c1f3800708c62cfc312814088c7001c5f743e78b56424428343db808205fc75c812e82ff04bc02095f7043d051e31d974116a631743e8974a82832c9c5de412f825e0104285412f80820504287812f08c6337a097c12f17590506be884ed281a0f92020c14100b2196c778814100b201040bf81470a8e15ac83f837d0216143431b8aa6828f151c27f84ef0b2e176c0344041828201640a389a50cb6514c0bf862d09fe01020bfc0590282196c27f81410586051c02c89a52a2a010c9b7806912960fec9ef83e7000e50541ed85da828f0164176414180b205041e582ed008613fc27b810b028e03cc9754147828e05041e5813100b20bb40ed84ff23664dbc4c5853908f618d437d97f912761c4c46d817f109d14e62d5862f1d6e39e44ce8a0a886f33dc6708d5b2b5233220a0d1b302820f960038bac828318bca0b862f0b56016417680431cf2514c4c58a091416347455f8d4880b310dc0a08323053201641f2829d0d5224d4285935d2e260bac9b78855133e106c012823918ea280459f81cf1eba168429c82170c0a200c3f295068a73399c6bb8a9d0a72391a500cfe71f52378c57d8b8303d6045487349ddab3e4d745768d671a1124d61f2829d0d5230f458988fd974a20fe41f8b2c914329b46a58d33198623f466c483f8dae20b43f58781839e5464a838be88de7146c83446a98c5a131697a850a87cb0f94afb850a880b462c6e68e13098a3d8c62996a287cb142c1f2878102d32cfc7a98c75039e05a20cbd35d032d0f9661e84ed0df6512c30f81690dae20ac3e18197174a0cae0e781d3966a28945998b25038f5a445984197a3162bb463595f5267901660a0850b080a10dc0a082eb06460164158811711ba0f941108d5525e60a641e5832b079a21541a1841b0882112420c805b10624ea41ca834d263242cc0e3859d1612226c0cb8d630c9e332c6ae86f319c5065e55886dd106a1d144508a25164a049c09481150afa34ca02cc50b06460a641e582eb26de135c08494db15ea0f343548059167e2fc45f38b23054a065a02ccc3d2316100436e8a9f105a1fac40081d30736482cbb7889b039e0ffc418929b0822019c054857700b11aa6b2683890d422774b5b439b9c2620fc83441d3a3162bb4584933d2e86582441f8b1b042e24d40e985410735101621b814106460bac14c832b080a142c081810910aa4bd43208a8b088e377a202c43702821014acf86a88533545c0fe82991db91016084843702820c8c081832b09de13b427286fb0c82111c3598405175915ee89d90e502464152202c8f52e260c8c1e582eb26de1b7441687eb12fe280441893a9278a4a6c2088067072a02a42bb840511362e944e381cf00b315ec10090ef215e47748f2805923d5271e47a89c71501280635d88f507960e3c51b829f2c9a5264a8b8419075a088401296631402190c37e947123763ad251bc395080a482a1c7c38f12ea07f4905497f9c5e2c6c2a08c6892fb336c51b4973a32a4604102904e832f073c8cd4141886e0c8c19583cb028247b40cb897313165eec0f684a113361aec4bf8c751ea63cac70187bd0fde25f468f4e03a8aa3cda4bfc1ed0e661b5c41687eb0ef625fc7018f0f1a3640742d08d13121e0bd4be58cd29e1f073ca8c95071ea9380e2628f2292ff07b4633945518c925ce7788322828310dc19183cb06560ddc9b7814112fe505427f97bb0e66266c0fd82390d7625cc701865517e23b442d0944916ba2d9477fcccb1aba338cbe587f710912d960e78b6496bb028c6068c3b042e43d24b9ca7f2316355436e882d0ef625cc76381cf16b9) (ReplayFast.packedGroup 6 0x5f2c5a797f5169510b625f84bd177d10165ec97f5178903ee5d88b49175e03ec5db43cf976a2f5cbfa8bc2874f051c0b48017036610fc2ad4393828e05a416ccb6116ce5fd45b142bf897e4f520a3d415028e2eb2122cadb00823e347b58c85100e1a940f5871f0601051e122941502d230f415f82d9168e0b3c37386d7105a051c36b882d0d6a2e845d384bf2c91051e16786e70d6a2ec45d78147176d0e4635a8f571eea03ec7b442d9a82a2e92166cbe117865f5451c42bfa82a2d7a122c0170473077ca89421f83d61a8a0e9c2ed03ae0d0a0ddc7c92d21068e5b88b5914fa065e1678bd516462e1c5e58beb098637acad441698346005a0a3c4c32c9103ee2cf8d0681d30d9c1b4849727f903767258e412d222a5203fc6d710561dcc17e81eb17c101060208dc70d8637a2020c6c50d8e3eba00bc01700fe04c4074804101b6142c35595f7172e0b9c10f82b1014e02940cb40dba9b6142a020c0e90a16005c16b80dd037608e402080fb00fe04c435886ab20ea0b64bf1854925ea0474a33864105ce5c4c4cf842d127214f41b482bf1116036c8258c0d0146423206ec0fb01d20374020816881bb03ec03f81310082005c35886ab20ea0b5c1ad88a718ea051c06e40fb81d2005c35886ab20ea010403f80fb0376074cacf935d187a277441f8e130de5074e09882d90d561ac4bf1854925ea519c32082e7133e10b449c87ad06d20afc445883120962c4a0ddc0e900fe04c400b812f0a15065e4368cce81f703ec0208c3d01d223f40cb40dd8f5a0ba48d080dd2b2503ee07480171076010447a897f138e2e940e786dd10561f0c0e940e980fe0f2c02080170d621aac83a82d701f613fc074941523da08e40dd8ed128920b6408e8bf117ce0b5c11c87330c9e16845ae8b6503d3332c6ae86c51dfd06ee020807f01d247b4939861f282a0f2c00b84ff0e6603ec1668a7f0dba20b44158ec70376073c232890d1a5a5fcc69d41bb987a462c2018141121a3e1a074c0e91759051e16c82e5023a2f9c5658c75028e05fe0e78d1e828f511c87240e9802e03ec03f804101d230f41e584ff0e660b34589918b0dae20b441587eb028e1e04689890f0e2a16846ac4147a3163c8c0a0cbcf097e1c546c68be281d330f403f83cb002e13fc07d8041059a20ec47a873303da03a40a08eed0dae1bb47858b6b105a167cadd880b039e12fc25e8d30828323d47098a79267903a60f688f515da3bb203fc017008203a403f8141000e1ac45c381470a960ac4b738b97086d051e0038be70d6e28645ad95ff167e28740e78b22828303a48f6801700fe001c16182d704721ac4355907506460ba4ac9936f16ba2fba03fc0e90082005c16b86af0d5620ec5a989f500fe10ac2128b9706b60c0c3998643028237341228a7d119a3a2c5f88817167d0506a0a80e8825f0b5c54540e9808203a40038f531d2231d459f84630546073c20a8e2a81d3005c41d82c305ae1aac1ad82e92e2601668598b2c8083005c174801705b201041e582d702620f1c35785ce8083005c02082e90c761abc2e64041802e0104074812f000e01640a08507118e34120a0c63505b21abc35592f503d22724ad087d11736217c4d993850e0904be00b86af0c5e03a416c82d71cf2011c2e540e98082005ca89848b000e1abc02c86350ba227245cd4059800e31d41c984628083005c174801707ca1abc31783a72f99005e02c804101d20f2c17681c9008604bc0a095f7272a0a7429f8493028e1cccbd689a503ca13540dd92a713f61aec8c5801710a228645f38bef0b42560200bc01718a61b5c416877b080a0bd4a2c41478c6e10bc1e74141825e01641768043039201040a0959f028e4f0c0f281bb13f64d740bf88511c021ccc41e88230f7e1fbc75494571eb105fe61e935d2b3e005a0a3c92d1dbe156a0a0c05901d20bb41e58131008604bc08183e7134a010477281e5037627ec4cf884c825f01640bf812f0cb5005e00b8914825f05040bf805901d20bb41e5840100822e44249812f028e3734428849f0383584c8c58aa316e634bc7c6878b1f21051e61e86b52316373436b882d106620bc3bd87fb028e4cf44c081f116d63c2417a94550871051eb1582f5299104be5c882ed008616ac0a3812f01e105060bf805901d20bb40e489ad0082567c0a081c110a238ac37388f51d663caa0e0c8f52b3e30f40e08c3d11ea567c36b882d0fd60e4451381f0872330f436b882d0ef652a468489a30dce215c6b441c195da52a40e08ca8828305fc020959f01d2016417680430282214423d8391093e380469584a51f6641347c844a59c0234ac5b98d1f0f161fd47c6449f996630343fa8c8488f734ac428855b0df618bc63a8393164e3e421c9cd2b102905060bf80412b3e016407482ed00860f2c2008c3d0282144c1c8960d0dae20cc3fd839303e23c2c5b58f090cf610e62d2841c87274cf400bc6e70dc6005c71b439185da076c09885ab0c5e24fc37d8e79025e149c30892a50e1505060bf80410ab61bec30f862f028105fe02c80e905da04c41e5804110da0e440bf97d1079a269410f8221093e10620bfc17f17590e464189736843f21b446d839111aa0e4a0bfc0e900b2010443682ed00860724098817f134a07940dd89c70996152442a92f51246267c303821f07220e4c385897510f1))) (q (ReplayFast.packedGroup 6 0x10543f88e471c761efcaa440e9abba3a82037c029002e01bc14c80e91c9e1d945c340218b621b3cbd7835b045a553401084d4853315b400341c78c52189c602412f96b613f4834406f805201bc00b40d39c0251d45c3406f8ada001cb09877f0d72286c5b78d428053005c01489630ef21964ba6817d00de0f2c1b384970d1a0e24427970d10ba0fdcaad406f81a600a400b87792e9a23c44b1817d0d9e5ee41ba80bb051e01bc2bb97e3064605ecac983c280df00a400b86cf12c61de40be8375051e02ec05397b92e9a23c432c80d3064613fc4a4806f1646412c4d297ad0f1900a606980291c02214400b9613038e04bc1bb83cb02620aa415d8be72bfe2c8c59f8655048316840e78a2a838f3bc4097c0170d9e00a40698df916460b0c1918bf1240a04bc1528ce2825f2fc490282ab19f23b4c15288c48053005c3678029025d034e00b86cf0532001c1e5813101a61de432c836906ce125c3468389109e21741fb874c81a7005c0698299000e0f2c09882a90d9e0ac415d81c70c861c14383834d06d215dc1fb82fd059a1b5c41587c304810b3635f8b4a84830b34179824085fb1b0400381c70c8604c436b882b0ee61f0c12082cf05fa079c42e85f884830b346aa974323160cac43441c7859a071c12082f30d7e58ec6c98dbd197e370c4608541042e123a179c6d7105a0bcc59295cb2c110bce1f78b24848335d41208d72838f1b0416686d7105a20ac3e182f30d820e4c0e385412c12572c59941c787de28940e38b328727200436086b5072658242d095cb06c25f2c28b8d3e87270fbc59a42f3ae861b048c58d5510d2073c5b18a5f166a5a4466b42cd9aaa146c1cd42bba5ea21543208109084e227473f42b1802e0a643678aed0562190c383834d161a2c2c36082cf0dae20b43be832d0f562c7a158cb0b002e034c14c8007079604c41548d5515da359c58e86c128421b5c589882d10022c3415d82b1172e39fa15dd609163616843008541042e3002154c3d307a258c40ed8a068533005c06986cf025f16c43318fb101d20f2c382870706d204bc2bb814187ee11e4bc1955a825f04bc49140fba4ce3072074c56d002d034e01480c39de2001a014c5b10cc602cc7788e98802f005c07d80e904960bcc0d98639057610bc035864300522c8c5f3829916b100a6074824b002e0bcc0d982bb00d6190c2178639005203ec61e83a7059a034c36b883301860a740a0839316a9050661e86d710561dcc41987fb0dce1ad41678405055205045da4405859e30f419483cf2fd61012061cc3d01850e4e1548b5081a730f412581b3057601ac321842f0a7e18e41e5843701a60e4c14e82bf24a5034e0d9842f057618e47198d6b1c6a034c32187a8886f397c7328d730dae389c419849d0ff64ff432197ea885f0aec31c83cb03be5fe44f090cb0ba50e9e00b82f301d20aec31c884b07950e4e6b486d710661fec71382a9304e3972179c39305e6074c00b439d859e07ac2d287872f9619143ba8ab706010bce01482f30a150e4e014850a85e70bcc07d801724ea2d1c5d48ba717560d5e93395bd10910ca63388ed706010bce59182cd8052005c61e86d7105a2c4c94b853f162a5fcc58b421d897e321a0cbcc8118f231fc63b84c3282503a607d800716b2005c07d80071c020f94a7480e917ce065c5b840e9802e03ec01480e9059a3c341f241d3a4ea2eb2074c0fb000e01047008df10052005c17997490652074c3998a0d01d21e643fb88131df208746f48ded1bde0aac4b7421d800e5d247008df1043a2dc2194c0411c0232c46568c251876323c6428cb30b4a0b3c25e86b912390bce07d8017059b49d41f241a3800e323c64284bd0345074e19183568347001c6588cad184a1ba461d402981f6005c002802903a618e4afb81a304960aec0358be70c862c8c6d6829997de034c5f541a3802e074c0d98549005200140d18be683a703ec0148017059a074cc058299016a31d46d68acb1eb207aca2390ee83a7001402082f316b203a46f88e0116e208745d695ff29ba0ac45cb832303a5087635b8a0d0f3220743ba878f0fee1f9477c821d14c903a60748e6285e732946128c3b191e313c4ae8a5a859b3bc400b9275005231d46d683230472474c0f58f58847307eca8a970482d307ac5f540e99fd63fb47f38de31b961ca2014c017000a03ec0038c3d0496602c77880290c725ec415d806b0c8603a40b480c384720b345aa82a901850b3636b88330ff60aa4bf58be881a7168417980d2847330f46d282cf0dae20ac3b982cc82d32c7436b8833055231c2074cb6916823884933883310560aa43e18e4d1c865a4454c406b8c720f2c9fe80e9095650242c6870a8053005c07d8007000a3bc414c980b0796100461e86b509ae538405a9835005201ac5898bab168e2ea493385a12bca20b4419927d2f9620043fd81d103960e749fc88491e66131c960406b987a1b5c41987fb17c62d4458e8be110922f92014d80b16bd00164e1802903be0014191806a81d303a41e541478d6a1b5c6338c6f105a12f4b2440fb802e05a43198d7902d2005c0a383a7047203ec5f3873316e255ac6e6804114fa2f545918bdf17962fac5ac8bf10abe167c16797cb0ff260ac3ba87cf06525fea07dc01702d2051c11c8393079e30f435a86d7105a03ec202859f085a) (q (ReplayFast.packedGroup 6 0x1af448c8d1284533ca43148d0e83e307c42f782291c4a17bcae38e1b057e08b472297f51cb108b6983882d10661dec38d84db07725f342498a030c8619dc1528cd0845333443148e28802b16ac1e5801501fe077cbe682e704520f1a0f8cc2b0dce17bc67695c720d20d1c5fd41c180460f2c00b89930c5e18d427f81c1167a0d442de81f106ae1c6479341f1930a31920e0c01700460f2c27f89930c5e462c61e86350c7a187c0e081f1045a0a6683483471a310a561a39068845b0a541168421197636ac322838a845b07ac11683571b9e158214acd9d1e520d5c793422d859e499c99e882b068e1dcc69c8301022a29c20f8c9930c3e18bc31e8635038238946b48e2706ae38a20f7c77b05ea39320e9ce371c720d5c6b541c1a3161ad4615819f182a31945fd8c71059e08741a3830e833f301c1a38d0a816b1ae4a3a4023816a07041c1819f002e001c05a938f0046329c083918b1d2238ac63a83450e66232c3cc87751b5a56a47ac41c1802e02d408381c112c61de432c857106ea0a3ca99850c8383067c00b8007016a041c9c78023247e1d8a011c017064602d4083819f000e18d44c994d71156009401180111a06144205ac017020e142c00b819f016a07040839275000e22fc3bf8a0d23162db455141c1802e041c8d9850a816b067c0038e1f033e001c748819f002e001c08381c118ea1ccc46596ed016a28844b49729129d02d60cf80b50382005c4c98641020e1b3c0038323110a16cc1d786b306ba0fd41d283bd2441070600b81070a16005c0cf8007020e5bb48c5855329e61dfc5b681a391962a8a05ac017224a074c19181c1002e067c0039025141a264c93a80b521d23a2c0838b6d220e481445f81a305562ada0e9c323033e001c05a9489220d070600b819f000e462c1918107002a22fc3bf9613150e2db435c81c10ab246ccb2788ab0f3225543fb81c91dce3be42f281871fc63f747f088491bb5070600b8323020e067c003801518ea001c5b688bf0381067e00b8107033e512c2a9850a833f15b400b81070a160c8c00b8993282a18bc3198107058603ac74594852409030e0e18584812f0d9cb85406f99ae2464669406b87121c8201fcb8d284100a61a28b0c802f005c014806f12c61de432c81b302fa00fc1ba895900d500fe31c80a7056a0a5401f8271089a1a2a037c02900de025ca748bac812f030c0378029002e57fc53e819f2ad62dc404b86ef1be22f2c5ac8bbd03de0b3c36396fd17de2f9c2d096cb0f69025e00b802900de030c0cf8b7103a65bf43998be703de28345f8956b03de2fbc2d08a7d2bfe1b3c5d6863f03e21bdc41187850e46190c38287070aba0d3404b8b590bfa459a0f8cf9f1ba20b3cad241ef8d9e18cc33193db01661c1c23c83690aed074e00b802900de030c0cf95ff17e25bf45f38627170e3ba4591419f80de00a4c058bac818701bc0e9802880df005c01496fd018607bca74819f00de2d1c3608ba503e20ac45ce84bd173d07c6acf822d1c3907be00b80292dfa067c03780c3079e07bc5a78b4b2fea2d220f7d18b0d6a1b0436b882b0f860b6416782a90e2a16845ed8a3d178e5a445e840c3802e030c014419f8052005c0f783cb03e21f646cb819e83e3005c01481f124ea5bf4a70806f0dd600a400b81f12dfa01bc93a8ba505320aa45a382b18d6a1b0436b8ba90ea620b2154c42d175e130c5d84299a4ea387435f822d8dae20b4112d7f31c3507c693a86cf0b6218cc33180b327b6505cb5980730ac507be112800680df00a400b80050186001c03781ef018601bc2658e070392030cc0586cf174a07c45aa9121169507c60e486c124fa167417486b283df4bd4a6e84cb30161b3c507899f05ce0ccc15c853c80df030c703980b00de07bc6c986d710561f0c5a38bdd147e2f4cb488bc883df2c4c5d28b47173e1afc36b882b0f8607bc5179691174107be35f86d710561f0c3b988330e3621fc5e68115098613e42ae89532562190c1a686772fde0bec72b82012c4106fe2d08d06818716c431986630c2e0a4c9d0406fa8a618cc0614029802e01bc1e581310052258c3bc865902fa06fa0a0c3d31b8900a60a080290a15050600b806f028204c41e58d97033e07c40f78b230c9e2fc45f38b65167d07be00b806f02620f2c6cb819f03e246cc5d6419f8ad61d640cf81ee83e3005c0a080290d9e08b40f88707069a0a642358b4d08061194ba28a35059e52f4b498ed7022a29ba14cc14100520a647098f0b15da3c2415486bf0d822d2a154c6d72b9620b4bf98b308533050414c41f1828208b46aa806f0262005cbe180290c8619ac15482991c262bb478481f111820ac4381836513be2cb2158d7c3256215c405e86dd033e19e441942a988d62d342328a910d820e2a14ccd551dd508b600b806f079600a436785a907a628220a0c06f0052005c010850a81d3198c2d8814080431b3c3318707016616c409883cb2f8623642b58021004a0fd44e9955a80df00a400b86cf16b601bc4b187790cb221ecba6817d2f724c144788375000e0a3c07483831c9e375cba4822d2b5a21bc34685f10be61154ac4840f0d5a482cbd69466845b1ccc0038e7b143238042df40e98ef2258c0be8375051e1b3c43d9305000e5d3447886590ad62f9c5918bef2a6655ac3b7806901d22cfc0e782a32a0e) (ReplayFast.packedGroup 6 0x1ef43db87ef0f86238c7d78d3d2a32323a074c0e91bc506ee6dd8f89059e091207dc0fb1aed065e36381ba8327077c1ac418b8d8a0b3c25f931a82b739b4733878b1cd500860108147a24a005a01fc0ff0239008600a80230796005c472802118ea00fc04b97c31b2e224c2b89524807f008c00b89930c6648fc2a9819d0172062a010c0151b5a005c01183cb011215c42b788e5004211cc42795328043005c00a80230796239477880890aba03ec06e899314fa00843208ce9028e1b3c2d4803e828f55ac0208f2b028e056c0c985a52f961fdc4248f5e83273ebc4f78b0082b72c144f78fb2828f01047e5839d1f9d008600b801500460f2c77880890aba03ec16780dd2ad6264c53e862f00421ccc07482451596051c0e78d4713de34f20a3d56b1ebe051c4f78f36828f3e7c2dc8fca81f7308454e40e995f63f1c7c489ef1f5103766428a5b193627bc647408991ca0674a928d970952129c24a802f06ca4ce43858667058901be0448140802b008c00b80150ab2210c8c58841271e4a2c6aa83cb01ba01bc07480fb01a236bc36e9069105a1fac0a383471982276c65e4147996a5c846b940fb9846306c60c8e750a82241a074c4ff08421b7493d882d0ef640740e78c1705ea3062037c017020e142c0118017002a0f2c0ce849b2a4a15bc2b881c10046005c00a855910864e3c1e5849b09fe1b7441587c30ee620b43bd95250ade157436080dd25124a2c42086b501d201bc07d82f503e20d3499c86a10282114c1ff841907c6238c7cc8f9d06ae3e6a07dc2cf0fd60784b90832880df1fac0e9806f2e4207ba074c0e9059e065c17a821d192a504c64b40e9985a0bd461840dd8046005c00a85591086462c420938f251635541e580dd1ae233141a380e92bf241a2074c4ff157a41a206ec023002e00542ac884310824e3c94583cb028e03a408381cd0dba20ac3e18d5501ba064c7758755068e0892074c6c12316355407d86dd105a20ac40087730f86056c06e82290a8203a47e24147833a13fc24d95250dba15bc2b8882d0ef620040a381c1812e06fe34c8866828f021c17a8fc51c9603a66a08fc12db23f0a043cf831f0a31f41ab8f86802b021c00b8023002a051c08395c7079603a436e882d038206fc6ce97f31b3d06fe36e882b0f8620b4ae386c1037e08b4bfa89191e5908b655d8f1d2d223c7a0dfc6c12b8e1ad471081bf2fe63cba0dfcf611eda06fc7be41c18dba20ac3e18da51ee6064a074c6cf0cc602cc38380e926e5064e360887f1f42394c7db86d7022a130c41594b70f860aba07dc0fb193a294c41587c30325056e06e82cf0459051e0a3801501a2021c45d81c102b6368c6ce97f51b3d056e61e86d710561dcc12582cf04d20a5416797f51e66056c796429595763c743e18773022a5a4418081eb1ee109a61348f4702b63ce2134cad11ec257f4bc6424b987a3694167822d1e465fd4798422d9f423f4cbea8aee845330f483483470eaa2284112cd412d2234d20e0cc3d0dae20b4ae381c081bb037472941c1844a38720a3c08701a2005445d8c2b182a0b3c60a8c3d0dae20ac3e18c6b1496064c0a38e708327324cb488c8a81a3041c00b4087802a008c1e58017132623947788087012e365cbe195250ae2224c01086410cb22b92043c0170046264c2a9819d010e034491f8633017231cc0c5c7b926f609a41ff920b26720d9c0fe40d1802e008c00a8ef1010e03441e588e5187a154c4c9819d0d6a062c2538193289654942b78917069a1b5c416882b0ef61dcc0cf81c105ea36840f8c2cf2ff60bfc57481151f3107063be87eb0382078465e41c1868e070421097211b65070616797fb05fe19d4196419f98ca0bd4634418b802e008c00a8ef1010e03442de86dd105a1dec5028c3d1f0e0e446dc40d1987a154c714944b1c4e1b5c41687eb1856388cb90806f8a3201ba043c023002e23944c9819d079619bc068863301721ee4043826926720d9c3b540d1802a008c00b8ef11326187c0c586e7033e0d440688d08833f067c61e86b524ce20b43f581c103c2346468b8d130b3e3fd20f0cd271a4634a44878d6c83830d1c7768b3d2a3235920cfcc3d17f60d1c60a86b50dae3bb44168b3d1aca167c4b297cb09b231920c5cd690cde30ac3208cd10cde239461e861f033a0a941c5946f0c86120ca92817b0ade15c40a083ff03165bcc0fe80bd01ae473487c915110ee07ac0918a96831715bc35387012672096c1658011060505060ce8e6f1b32536200ac023079600542d480170d9e5bf4098803f82821acc1d7803e81a30d1c65d403f8d66041c07884d4802b008c1e580170496005407f81e0802b00540e080170046092c08395c703160344b06819f03e2356c6f38347007d07c635e81f1068e2e3c6af8d2d2a9635120f8d60d2316571c99e419f849603440c58e2881a30f2c31a80d1020a03fc1f3418ba316571c337960d03e2062c14c866f2c1a571c0cf8cbb06ae346a0cfc6bd1389062e0cf818b17e62ff4600954b181107c66158e251ad20d5c71341d383a638d200ac1c1002e008c125810707b6005411685ef03e208a4ae382951976344c93396b510590a563738294845b005c01181c10496041c1ed80150bde07c411496772b8e27146874229ab8e08a41168f5704524c1c416877b05ea3d02116c62913da))))) (q (q (q (ReplayFast.packedGroup 6 0x56c97a80dd050a07249d082c32b3e005c63a40dd80aa000c00a941702b65eb404b803925ea0a149d088f50586567c0e48c3d1de626dca5480b918d9025e00a82d526b65cc4223833b0c36275c37f853280ab000c00a82d526b6056c0ef81e300aa4ae409f87d1012e152c31d84270792117204bc3e500ab00540ad81e303b6000c9ad846d0c5e1312001c055224a000a036d3af0119015602a801505aa000c6c0813326b6154c036923f2896269495c8107020a015c950814b27864a9c19d870106da160c2cd406d802a000c4c9805505aa3604099806d2516043ca0a90e92f5a001c0908d571fda32ac15282eb15f6203487b406d802a000c4c982d51b0201b43198267000e0bac63a8e912f163d7a036c0150006264c2a9805505aa36049ad97ad134a1904083810500ae4a849e1844703724a9c19d833702961c042374055802a0b540018d8103be015449686350aa625444cc40558006210400a82d50006041402a935b01fe015c47c806d0d9e0ebc359406d8006041c285801505aa000c6c082eb0266047c08381df0586041402a828526b6264c31780072c8e232c06e833b069a0db405a80eb27be4d84036929b21ee1d5c0548ab70cda025a05acc0d190a32cc05a8c4e81bb08d495b80a7052e4a6c38593df0aba036e06e8c24813b0d2412892772bad000e04e801505aa044c149800301b618fc1159273000e3eec17592f904b22c8c9ef850b0aaa3b6cc0e40db813a005416a811301b6051c0db8fba81b70054191973a813b0054001845f05aa044c7dd81b718be46cc06d40218cd22082002cc7d2362324a001c01505aa4d6c001809d022604d41118141000a06cc3bc89631d6204e42ad4005802a0b54089809d02b6096412f826105d6010c00183ed000e04d40a086cf000a088c149823d0216008419e850b002a0dbc4c5936f05aa1b3c1ef935b2f8605a43ab818b0bc2025c5f8418b8be61c0c4c6416980d20fe42ed414185aa4d6c0848103131d001631e81df0b52001407883aa813b000c00a82d50226050404e815b9f7600520a0c01502823eea0a3c2d518bd050600a82850d9e0b542d481db0d664e84afd8c5b24d504e631c87010e061592098cd5d03d6332a07dc6d7106620dc3ae879706fe082415681eb170103ae0038e9081a30b5408940b9a02a40841028ff681471e9c20c8068802f34ac74880171ac637bc7f882a303d6473200bcab9055640848e6901f24f205a46654003802a0b549ad8323255a08e40898003002e088c115826104b2001c3478021067a0dbc2c184970a1d008600a832326de4ab4021814309ee019ca2993df0785005e00a8323255a0b5408981b700864f0c62f86350ca650d41cf843d0d0d000e00a832326de0b540898239255a000c1158259000e481488391d301462adc0b496408007005419192ad05aa044c0db80432786317c2d580031412133c3594003802a0c8c95682d5022606dc62f8043278618bc00b8003002a0c8c95682d5022606dc02193c318be18bca674017802a0b541918113255a010c9e186bb036e317c00b822f0c5e0b0c9b7823926b6514c37d898b09ee14fc19e836f0dfe1d5ca1a84350152262494d802118ea025c5838def0bbe3fc204bd4890c8d008616180210dba38b4416877b0172025c70b40b9855a01242ef8b80812f4cf47828b7480432c5410e9252802f06dc021935b1bca0e7a00ac021002a53a400b801500424e3c04b80b907962e44892856b186e549205cc017004200540838bb90a15025e0108117002901be33386650179015616b8054805f075c0ee82e5127d00860a3802100de005400b87d9005e382c5b78d97079500be00a87d90ad600840378017012e0f2c0ce9525095212540174097802e00542a680210366264c037800d023a0c8c09c80071b02099c88392051d223d7c15580a280df005c00a8633279100860108015002e025c068806e812f005401086cf0cc60be40a3406f8a161f645b7850d1b2e382a020c5451a1d00fe7f28de115f20b8a010c017020e008428540238c5e4f22010c015002e15ac01080890795008600b8015064600fc08382391322143425393c505864f7c01093e1014643da010c015002e041c2868991094e264c003862f01d5005600a80230796005c010938f0ab221049458843008201bc068956b0e663efc367961314fa025c05c8131028216840ad80fb199635446a38a751a7a0b3c0cb415b984a30341678347042e52844fc893c82833efcb098fcf1ac212fc1a397ec817330ec71d8e5119c639acb9087f10f7e0bd204bd6131cc632ac6ab89c11fda0d1c152834d10465864383406f812e067404497c30ae206fa020c015002e0084945855910864e3cb09884114fa041c39980411f7e01bc05c8131028216840ad81bb1ac63f446f78ff103165c820ddc5a114fa03ec6a384bf03d1056e6068cb3224e32b20a0d6131fde37b47e78d61059e1b1425f8347225904c6b098c851a5e3e4407dc347048102e6b098c3b02b6338a037d61319563f9c6ab8feb0f163fb2020c023002e008494581310ab2210c944938f0796022405c856f00825bcc05e866d00dd010600b8015004215640118841271e041c1e5928b011215740748a7d2ad603ec0dd856f0082126c42180b925121bf438081412672114c1ff93532ce6106476883e305ea) (q (ReplayFast.packedGroup 6 0x3bc4b4c90fb0d9e088437e86bb0516053412d82c5017e4ad4431977b0aba51740958293042200fc019956b11963cac26e87bd0f6e1ffc3e5851f1f9e599c7e5403380960f2c04496a928660bac99c829f0aba264c30f819d0af210041bb86dd28e251bc4168833106a119c3b4877b0eba1d140238057119e021401988af062e094a019c033103e018a042c085103e4602042c121022e428c8a1904122ca176439b40578ef6012c99c829f033a15e402b8097041202146d082f51b3902160f58b3d010a3cf43c18f32812f119c019806304060a1c094812702ba0214243892b0e2d02160f581151e65018e24387b10f5e1e7439683c12a720e64854405780ae0214031918121c20bdc8d14085841a049c17b907880c703ec1019142808f15e41dc805722ee011c042874f0e4e025c03180c1214d011e023857a80af20043bd842106a213847ff403f81b61b7441680278ef6067a002c01500060d8c00b943305aa04cc99c935b048e06c4175819d1de20f2c14592b5011215bcbbd855d1326187cb4c945d052608c4317860b0c12015c19f8707000a292c56586dd105a20cc3bd87fb119e009c1dc83b7103e2b0c6798ac4800b1aec2bd800507720edc1f1803f008e044c36e882b0f8636744718d9e807f31d436e882b0f86319c4718c64800b00147af86dd18e620b401f87eb0bee3d5a002c005008e32ec01381cf105a1b740744047a2ee011c04bc39720f5011e10184a2804f1fac3bd912f1aca13847914005800a20b436e80da800b1fac3bd800513ca13ac63f4017802a000c013801724ea602c285401786c60b5400b95f723da0a740c78838802f0b541e58047002e142a03fd16929d9011e1b1833905aa4ad40d883cb26b6536cbe884ff079a4e5c2aa8109008e02dc09e8e10808f0d8c0a189450a62011c1ca828b10c6221a023d313106225d44df4027802a000c013804705aa06c412c82eb2e39011e013801500060d8c02394090ca25062023c003002a009c0238165255a0b540d8822706c6142c97a814104ba0e54418838f1625011e16a81b1044608ac1b192b502863ac47084027802a000c16a92b50362009c0db804305d64f0c27b964b018e18bc97a816a804f0054001836305aa06c41e592ad002e009c0c780472f760adc76e8234808f0054001802706c64d6c0778e090a92011c42797c719b9011e00a84ef0006009c04b80ef2ffe144c26b836305aa0f2c00b818f0cde0ce495a945d03620a4c200839503024abc4ba8831082e038c11a80bf2a5600940e193a504421aec37e804718ea347c7a981cf1eba541c3f887451c1a2b2a02ecb3f039e2f9a023c04b26ba1b5c41688350fd61d14589804700ba43748c99197233a46648bd828902ce1764326405d80fe0b045d24047808e25cc02e890317490176094805d040a4614801918681df0d8c16a92b5028605acb5083950e1613b4be3409785aa0f2c00b8363036224b4b568d910ab64b1404b4027802a0b5400183cb002e142c00a82d500060f2c00b8363067206c401380ef0c824bd4b308e1081df005416a800307964ad4077935b07a21332090c121103e4172090c06304061c9c85591d523b6477c0af9784822f41f410191d881f7048c10190ec80ff011c094820300ba47148e490032395011e100820720c24174ae29062804f005408484d705aa000c1e59713256a03bc1b181b108024d6c223822f04620994a898027183e1aec02385130a9210cc55a894507c61034208855d01f601fc63a811382fe3d4a03fc6dd10561f0c03f8b1281f746e485391af236e5efc801407f974a073c5178b3125c62c9202ad20b1625011e0a1816b014a3b6200bc363256a05940a1816b016e0294b5083950e160b1432984ff1071000e00a82d526b6000c00b8d81027626e41a081b9008624fc40c8fbd15aa184cbab81aa802f011c285807f3016011c00b8007064606948af8cc71595011e00a935b00fe056c0ee800303ae206400b80550ad6151ca748ae70a6a011c085801526b615ac2a388190a6a562427f80690646176a05cc76104e6022c164407f80aa005416a80b900fd03ae161920a817302e402a80150006382416a8fbb02125f8cbd693c30d9e048419d870125ea4e948748441088a11241d682eb1172263206ec733251e3a4205cc01505aa015403f80150006382402a815b2f5a04844d28285002e001c16a81092fc60c8c9e186cf06760db438092f5274a190483880a92cb6262494d880507862b2c82d8e91195e581c0984097aa1214a4385401780aa000c00a82d5002e50dc319813f022e1cd40ee8096802f000c08b801505aa015400b807f8646196a00bc017002a000c02a815b2f5a0a1416a935b02125f8cb98844727420cdc2188607075a01fc19181a5246e474c8af9183287d01fe02a89a505d613bc27f8168802f0054001805502b6072416a935b282e4bd4acf80172896063c1a694d503220a7c03f983118ea02e4295834081732ae41a68211170e0dfc04e878f0e3a355a03fc191053e567c61e8ef301721b5c07d88330eba082406e94a91a12361434f807e81bb31846bd81eb1d8902e677986d7106e1e5c0c8829f06fe30fa00bc01502b6000c02a97ad012e00e4a0b92f52b3e0a1416a80dd157231d400b821106760d3447a82c30e663a4405c9361251d005e0018015282e) (ReplayFast.packedGroup 6 0xd3401992730c76187c2a88967000a4e848d680730fb215ac770800312ee00cc2a886d1000a46b41698025274249cc30f863b0e7e0c641a680730ad6051420d840b0c862d6c0c0808517de2f9c1b088090f2e0e045c3408596b61b744f5882d10022dfc5bc83610d7e33d40778bec80e71ccc0b0876f018100ce00191ad004a00144c586d105a600cc03980f7276e1ccc183808529c20374acf886b1cfa380441e87bf1b4d037622796b3254217a2042c5b12f06037c27a4073800a142c00182d30da20094019927f00c600144c5844f254217a498f96b280c716c403986b28067000c8d68025000a1b44169806300660214acf80f729c203ec1a6886b1cfa31d47008e9116e60aac06e40fb8da20c6407684ac81ef18f4074c5a9136a1742042c00305a61b44002803300c646b40128977089e5bf439f8319069a03a4a7081ed231602146f88bf11d223cdc155904d190903a6a70873303da462c0428c291d2100ce0018063235a02fc002803280c7000c8d68025000a0b4c9d0850b16b6262c22792a10e72018a012c00500061b44169802500860bac08586db01e6204202bc63f00ad00960018025000a03a428586d105a60404939863b133503a601280050c62015e939850a804b0014bdd802500ae07e4bcf80a72ac5015e0018025000a0b4c02b80d30a15025eaf0823b012e0c62069d7bb0da2113c2c2899b0c7a285202bc003235a02fc019c98b05a618cc368850b12ee1beca0b873f0b124a8418c87050c1e01bc13780d704e5009600180052f76009400191ad000a034c02b960d16b6262c2858b850065015e00186d101a603cc16980ed063253ac0789713235a0b0c5ad80052f76262c2d590b3161203acbb7850b10621d6402b40d3800646b4002810b006e03ac58940c197e2034c59f4033a31607b47778aa31e550016002980b006502fe03e8079014202b4c11403380660014084810300061b4416984e5058e01e405080ab015a4a6c08d8f1703420b2444f82eb11f621ca019c0053016040c00186d105a6139401982eb0b162044a4d8097816e1cfa019c0030206139400284ed29a2025c019805987fe4ea4136403380060b4c36881030212001406084ed09de143c27294d1012e2c64090811b05360dc48d680332486554c05496c08067000c00293b705a61b4408180c109da1394a6880970242046c14d830706e20d348d681a5047a0bbc44f920b2ac65db463a8033185602fc8a69151229601641a28218812f1b4416981c3294a5784ae780970e19030600281d90006514c31982d3020625dc08d829b06e23c5c36884ef09ca13fc40880c3129653bc03482eb0f4e565caa9826c80b327ac5ba40058006139c161810902061b4416984e50d66001402c85b12c061ce4a2f898f01ee07949558079014202aca6e929b0aee1c142f48093a166482c4644059800a000c16986d109ca1acc27784ed09ce0b0c084810301d24dd402c8a3b018203ec09780930263007400f85ba825f000c36880f709ce0b0c02d83ff10524f1485980a716120c2c44d8b3f15622d6c83486dd144a20d43a2812918ae15f467740938006139407482d30206042427382c3000a1b449ba805909da13bc35980c10a1e1b44090811b05360dc444789bf0832024c05496c681f71b440849375276d030622386312dd10166b8986d1018203dc02c40c191ea1b443598b5b088e2e640c289bd018103a600184e7000a0b4c36884e50d66042408188f929ba0f5407d400580060b4c36884e50d6613bc27382c30212040c27f894b000a16c4b018739131e37e46aa88d103ca01a403c83a12166232448d89012d7e247a002c4ff1296040c0018977023613bc27386d105a653bc00294db23660a6c03483710f4e163c248866d249d001627280030da20b4c081897702362044a2982eb0d6613bc27382c302125c4c0748641000a111c859889881d3000c27386d101d21332090c6d1016e0dcc39041178036007c26a41138cb217c2063c905018d02ce31a884a80e702cc039903881f724140c2812f139103be1c58c4a81b72d6c06d40e996b62eec4e440e38d5a0b4c560922503f1018e227806281b7036c7a98d1f1eb23d7463a8e910e4a38aa06dcb2d23164d7459b8b13039e2e92063d18b1dc6030683489c8812f4d3c18c408986e20c6203fc3ff00fd015e00186d100ad021e8c594e103da1ccc0428df12b022f9a042c86b20d101fe959827080af128402b40638da24d748c581ed0e6629dc5f38bef16464aa4b908b2c80af23d453b882500ba31d2025c0a52cad011e36884ad063100ce0d2976d229645349a2932f035d0096a0f95b9142d005e8598a40802b16c46e084f4800b1b4435981c31b51000e00a82d526b6000c1e581b106c6005c0999699000a041411182270566234c1f98025128e066416a92b5079601fc1db83c50a1500964c9825d2671001600a82d500064ad400b813706c65a640d88211079600149c78841275e5d5c0a68ef101124ce424d855d0ade096cb1f80e9004a1b7426a843b105a580c22b877b077224dc01980872b0e137a019c42127ea3772002c017224a005416a8003002e0d8cb4c813326b63bc499c8247000a3d04019803f8ef60bd47944033a08e3d7a002c017002a000c1e580890ade0d8c99c82d503620014b1f802502664d6c12389930c82))) (q (ReplayFast.packedGroup 6 0x144c9862f00061b4431e8df905a600642d480f10e720bb4bf8807d1cee58c43ec83a880fb0c6c0024019800a01f494580030da2020c00c8005020a0bac169805781fe015a03ec0190006001436882d300fa27c4a4d80ff05d6179a03ec005020e142c041807d0032000c00282d3132619040eb80ff05d6162cadc8e6881070014892801903b6001400186d105a6264c4bb85c70d660bac39f80e280fb000c0028019020e142c02ec6d105a6264c319862f2f5a04141758057a6c6179a00cc0030f42001400181070da2015c0438019036618e43ca854d0b0a016618680c2803301740028019010a015c00191ad017e0b4c08386d112ee49d4291840b305e0f7c359850d06e213443ab80f913421d6200cc085010e015c0028003020e46b404194e10032167402c87bb2b8e53848c590692b8e538436e882d10661dec3fd871b00fa515426e82f50d2e538479d8f411e7a3cfc47b841c80b3001400191ad00ae021c04180190d5a021416986d1020e0f7c05f80ff12ee030c08d805905360dc4449856f0e0a143423f83308107228c3a8828b0592554caac909c8033000c8d6801905a61b440428087000a0bb408394e10f765384ae3918b20d2571c36e882d10661dec38d871100fb3bd4041807d05563a0200cc00305a61b44359808500ae46b405f8087000a041407f810712ee49d400c83df061a2dec14d858506e201644f1850c810f001402b86330541021602b83590009020e33b8f271c3619141a28e9a80fb30ac1a28c4080ef353c2a28d2c80e7300c2a28bfc80af015c02e40258156009202ed1250009015e002800305a6041c368855300ae0174a2580730fb204c408b86b280e7015c002800305a61b44083805d271e0f7c2a989f1091225dc07f88a503365b1c2b5814902b214341ff8cfc80bb015c0018977000a264c169810501fe0bb48d686d10586009402e8df90c82046c14d8371060e2254039856b155e24bc8df842280e700144c9805700060b4c0828977235a0b0c012805d0c8203fc08d829b06e2225417683070da237e430f8149259e4a6c05e80eb0ade1c1449096d302a6115c85983b9180e30344b28c04804b01f405080ad015e26ac012405d93260b4c08280ff05da111c02e80638da2102cc17893f250627fa02ec97705a603fc08d86d1020a111c35985531086264c0838149061a0d6c1d9861d0cce1994a0f83190e0628b4497405780061b4400289930c5e37e48d68635058625dc169810501fe0bb408d829b060e015c0508025a536009202bc0030da200144c986350c5e0b4c4bb80ff02360a6c1b881051bf20bb41839653155e462c1a68841020e46b43d284bb00ae017437a8b6d1e025f9c4d4405d800a264c317800305a60414368863512ee03fc08d829b06e237e417683072ca62abc8c5834d1082187c08391ad00ba068c795405d8dba20dc3cb86932d9a4cec2de4057800a000c08391ad004e20b436e88cb0169011e2d8878900c500ce03e802580f2024a00ad1512296080489d4013888e02841649758800b000c36882d3000a4d6c3d0836b2c3a586c4418173063207d40f98343002a08d4009927501b9004e00186d1000a4d6c16987a111060dacb0e8173063207cc1a1850a800b000c36882d3000a004c02182eb004a042c50486db003603cc0ff937505e22042012c2eb008627c436882d3020657dc2f38e69004a526c0da8373141e258c44192ab0aee153c78c80828027000c00289f105a6004cbdd803303f24c7c3bc40338026142c0028033008e18e400280131316000c36882d312ee1cfc01991ed235a0df45358319069a5a2c4b1865906fa07b428685912a660a7c9d48057159631d402e857a80af4d745ad918b25c230fc5d2903b0af62a82023d1b512c500ce00191ad000a004c36882d312ee47b41be848913e200cc4cd90b1032202c415e80bc8067001400186d112ee004c8d682d30e7e0c641a691ed06fa262c95086b30b56034c496859d16b618d41be81ed0a1a16240598705053e174c32183b9006658a4ab58bef1e56136c3de87ff0c0238ac10b8b3e8067462c35a94c1076a273436b4013800a57dc001800505a600cc3bc931f00060014019877906e65a2c16986d1004a283c8c58109020646b40898929014201cc0d08b5b26ba272400990688067000c368800513e200cc0fc84e5261500ce00186d1000a0b4c0128103008e01cc0198a0f235a015c06d4073821206cc31c8b1909d2070caf0405780060b4c3688025141e042408191ad125a13a427886b3126623e45ad80c68067000c16986d1000a1224a2996c7006613fc4a5403380061b4431a84ef09fe01a4004c0090f4d00960848103216218b42238956800b000c36882d3000a0094019804305d6042c50486db01e616742d885a91e2e4dd402b81c90a16113c0434033804a001400186d105a646b4019808503ea01dca9d80730c7e02e2039c0050a1602140198025000a000c4bb945100e625dc0fa97bb13161b4420587d925d63d9428685e30bd6555444a8c5480e7000c01982d30da2001401280770112355404291ad13164a842f496b3069a01ca044c63b01d101de4c585b100ee5542042c033000646b401280052f761b4416993a1012e021431f876104e6023c045810b059203b40444085800a142c012800305a625dc39f86d10632) (q (ReplayFast.packedGroup 6 0x3922077d2710f461cb49e781cf04f9039e07380ef14c102de0b781712871023e05b808e81df0aac1518a7281cf0a941518aaa81cb4f0450f40bb94662b7204ed46b051e023e05282c880a7039c0298eac803b0a8c04e401ba5da5ee4ad5400987960c8c00486cb05ce0bac4a5801b020e03fc28489930aa6023c14980bb0d660ebc9508e0b21fa15ac2cc86592a5a05b41aa801c81771ab449380ad1421023e1e5808f124e0114019408f8d660ebcb12401d972a53640ca85932279006e4a582eb07960c8c047801d0016006c056810b03ee13b4b6a8032811f4dbc17582e707960c8c00486cb01de21845fc894b0d965eec4c5850900d2023c05d80e526fe16642c785952356175c35985b101f62ddc07c9463256103e6905846b01f103ee36597bb13164dfc2eb86b30b62252cacb864104da0a4c24c40f985522c5458e95dd163d03964c5894b11021e9a05dc3cb01ea0fe43d380e52355023e284898b17f2252c05d808f0b1e258a047c409011d02ee1e586850f4e0fe4b1180bb115903be17580ef2c610396161955301ca03ea07ac0bb265100261e5800905d60094022c0ad014259d49c982c880130bac00481070089005e00b90b301d7300c5ff8bf317ee25745fa40459296011202ac68311d5011602283cb06461b7c00480eb09da1394afb939d20ea0152022c3cb06461b7c07c804505ce2fe4a7787a68013142402280eb01ea0f2c191938f129603e44c9923f0dbe00241fe948f08e25ae2004c3d700110406a3592ec81eb14241e5832301d603e402283dd13160fec4a586df0f4e163c36c91aa81d703d402280eb07960c8c17381070dbe4e22075c0f5008a0bac07540e1afae02dc07040eb87960c8c083894b01d503ee05d84b281eb01145fc80f481f3011403440f585d603d402280f881d7142442c80750da603aa07cc50907960c8c36f82e726de252cbdd94ef03f603aa07bc6b70d7231f2075c3cb00d21e9c241858f0b3216548d595ab28725c2423a834d2aa603749058633108643c423e80ea81eb0bac1e583230a021b7c02282e726de042427284ed020613cc37d83a320ea53bc4a583cb034a01a43d38483095e12dc220980b21d2482cbb688ff01ea2ab489e89972c6d03d6bb68d0100ca0714390896b069a157451180e9260603ce60d81151911038607082c881df13bc2d691b30a1101161e5832300ea0112076c28f25d903ae5208a47259a2962073c2ab091901d6c0792c725d901161e58323129601d4022844b05d65854b4495e901ce0372074cc11022a310a03ac3cb06461b243f18859008a112c3d380e905ce0bac03085d30b9e5854b44863d0d5a148c0e2971305861974061920b211a01d460940e98a120bac08184cc808b01142778508808b0f2c19186c90a020b9c02291b32779039e23a95aa81c7038c15192fa81c730141538ca881bf296452082a7148d02ce36682d30166076c9db40b585a61b3405a810301724eda06ecb572b55036e372855f0f32203a069c9cf0c521884604409383e6024a05ac2d3016a02cc0eb93b6818f031c63d85431921031e2a0967a81833b042a28e9e817b31042a28c468113022459a40b585a6015c05a40b98bce4c34a4d8313016e046a02bc2d3276e041402b40b5af7602ce05995b9062a179a059c31306225e7439f40b195ae151457840978dce1b8c54c40938d9a1ab43588ac0811f13041eb87a68117510434d869d2132170a020c0411a2902262a28b2e80f359c403c40879d3a151475f4083903609ea03cce950a823a5a037c63104564994047808b010601e444488e12ee221d403784250c31011e3678046810b03d400140838b6e10a203ec7d5000501ee0d4800280cb5b4400140638d722d1202ec377287d016e1478064804b002c012400185aa041409d800107450136387834a807f1b9c3718e42804f08045fd401f8ca6280a00cc6d50005001652b8a4114aa2964b6c8a4480070014083850b0032000c00286d105a6154c4c9897712ce5f0c00f935b06d658743cf961b2b16116c0cd80bd0ef25acc16f812b026e0844b228e690aba190c33181e70bd2178c0de82db0976041493a94f304c6263c026805b004e232c79587110f7a1edc3ff87cb1ea6147c95d8fce804f1b7441688330ef6009c3ae820d00ba0aac2de803f0e223dd202ec7cd0ef65b34388851f1d2901362c780e6803f000c36882d3009a49d402e81dd03ae363c026800500ba154c9bd80192f86000c4b3897705a6224c3dc801b003e041c17584d50b1617a4184405d800a013491f80192f86000c4b38977235a041c05f819b11261d643ab850c809b013400c97c30006259c4bb800500ba018cbd6807d00f6052444a8e0a80fb010c96781e5003a02f2031c003000a264c00c82d305da03fc082807d0fb224a4031407d800600144bb80ff020e1b444c98019009a01743188df909ce43a4be1896712f24b3c05e80792166244448f8909066a150c33d405d93261b4403e805d134a5eb4083864112c615ac26a97e080fb264c2a986d105a60bb4083810500fa19043bc8963060e044c2da89270b6601e42c888b080fb259c36885b10cc6011c359840b061a08ca026c019000a264c00186d105a6041408385a901e201f40ed85c905d6020c39c896712ee162c026850c81071f640ea404d8b52045c2f6804c80fb) (ReplayFast.packedGroup 6 0x284202bd1a1237a04d4148806a8083029c148935080631414001402d8a06000a011c1151685007600c8a5a801b00b4b564007803a001c0b0800d011201e401180c0803b00c40208057042e001c00e9781054627640068637008200c400e8057042e5e0415180892792031a02bc00700ae0034044895b004604e2018c0070112010411e8057011a00340a18d7f004718dc9e440078112010411e8057011a00741778161000e003437886f50046354c09e8073054e0504420827f00ed008e0b08057001a010404480310046210405e87d71a1900c600e8057059e003402080890de21bd4153834f2f020dfc10b821504261e3c3c887930fd61da43be875b0eee1c6c420832f028a05740e788c3225e083c96685c12d1e00c406684670d2a168c39782fe80af00349d78088803b0034020823d011200746d7806d021a021c0498e3d054e054c0a38a8f039e1ecc0408cfb0fa6015a0a3c08910820032040c041010e00740498e3d054e0224006823d1b5e01b408686f10dea521c2cf917d0fd60d7c67d8813010218c4215818d0cf9024e044938f0019021e00e816102b5015e00e8db50a8a3752011c161010d0076006808910821b44020823d0112000c18e8056801b000c02081610296260c15195c701121bd400681c9039e1db4bec8ce5029a0dfc3c7877d00460592006c04102c2052c4c182a32b8e08f404486f101260234135800d0292085cb4a8767266a059467286cd003a0d3418e82d31971024e02081610296260c15195c7047a022429f86f10dea03fcb27809319ca05341bf801d0f1e08443b4877d04ae0204a1e814927660cbc4d8812b260a0564161816701f6051a0b3d19305d647f2049c6cd063a0b4c9db8043012505960b0814b008208f4044808d04d61f6c0a44161a9ea000a08cc2a5039e04620aecfd50a8a3e120a2cca10a8a32020a0cc330a8a30b209ec089008208f40468e370a8a395a09ccf8f0a8a3f7a086cd6b0a8a35ba03bcd871c650106001893106420102039ce3b0a8a396a020c003021a5a6c0a28305028201dc03986f5011201040368139069e4cec15593b3027a14fc3c9871b0de2593c33b86430036249cad34145828a022429f86cd2c9e5f64169831d020a03fc049c0b9063a0b4c16e80930ad104360a2814101124a2c086415b9afa15146c14153982e151460d410d8a7e1bc437a89e713065344a79826b0eda16840a582ab02a63394485810c82a7279c4c1814b055614fc04494d104d61b2437886f505de593c0a6933b0f221e4c3f6871b109219dc4d886432b564bb408289270aea04ec00d8d9b06e904ee09d82d52e2e24920a6c089069a0d3c1bc814882975a0c74341499c42151470d4147816e069a0a2c0892b8e4a2c52441418a7e06cc0a04143915237220a0c089271e010209ecd4b0a8a34a209cccd30a8a3362044d59f0a7e02243b8851481132e246e6959f000653a404481cf0272365415286f10dea50143188283082a541c9f2890b00f6608209cd6cf2b3d04d68de8135241502c67a28a3e814b18a4a3a961724f1022e1ff920a810724c404183211551020e4468083028e029432c86610cbe022c57b83e10c6a5dec05883b9083204241d895008163029432f888d0106051c0458af707c221c453883490c6a141457883770a062b5c57080b1257a04e492285c527926042045c0a50cb2020c44688d70cbe1984282850315ae02c4563884710e25dec06b8a7114ae26fc3158349039e0ee404540a5ab5a2b1a041c6c90a0a140c56b8ae10162029405b813d010605f40ba836f06e656ac4b18a99012e2a0c57e81470d8e0b3c1a686b9097a04e40a083b90f1e1e5cbe586a50b3a540457b4083827a029457087790e1215740bb857515d605140a381430105051e24e8ac6828b23bc51e408395c22bf43618af106ee12f433784010d1e0a7c1c381893022020c95e92d90f6e1dec1f583e90f961f7c28e841f0afd020e1dc811301062b1a0a1c6e50d7212f43c7877b0f9a1e6495e851d0c3e0ee420d8ac704f628f20a0c37707020dfcc08829f11de1a3a09ec34500fa2a6209cc65915fa4af43e087970f6e1dcc3de87ef069a04e41b7837315322a0cad48a568273196457e865f111a235c09c868f2e6a187c2fb8af68273223414f887106fe0d24538413581ea1a82099c003023e04c618e8008823f24c400141118c4a0442086c6030b81042eb0780090dc1038e0718ec918920a9467840fd880e410a062c2790402444a01cd0b70e760312013c0032436009c2ea86cb021a00e407e97ab082248ec90085f502161ab411e9374821b009c2ea83ff218246a49d49209049e042c91d8411244d042e1ff90c1278a405c91e810d2471009e1ff8181023e1b7c9e29017063a0474098894b08220bac01b88292752019c17380ff0142029c0fe85c50a9a0de40ac943922d2284c22b83a3113e042c06291d72412090c013411f823e04c6282894a825f1be413982750516528a08fc181116a047a062d1a7231a469485290df234609dc85b80c4823f5da418e82eb10524ea48d480a7241208040fe91d6823b047c08e80a5274d03e6364817b01f250e2090c18712c1046e2088008822f0d24af74113a78a4ea4347410b811a08da084c9cb0831040e31186b7284e5b1441183b903921ffc56740fb814e02941ba40f982f2)))) (q (q (ReplayFast.packedGroup 6 0x47c08382e7023104c606f8059020204e4905813502334e3c00186c907be0414316861f0216016408f831d00f604c408c855d12c650e4ad580e501f619fa09cc003023e0c74364807b00ea196400d41018006047c18e86c900f64c74080413585ce047a080c68102010466003800f01ee03ac61f8d67023232240528c1b0102328208cc9952d3901ce001811f063a01cc9e4899300b2037c364807b2e5e044c04681192416048698e946b0b89046600193c92e5e01644c9808d23164e3c9ae86fb0aae14fc364807b001e03dc61f8995024231aa02cc0df000618e40d993c704aa4f240ab879518c6015415e80df0c72095400186c92e5e1a1c46b807d00b25b6a088d72714f5043e087846122d9043e8b7846922e5040e0018b0f1a02258458d40df85d6047a065c6b71089031e0998003018e141405240c79452031c54c93af1519031e06380df152d031e0638a950af258b4aab8a8c818f1b8c2bc80030d6e188c546928b14be031c3f781330a06001c49880cb1045037e08180df1529040e54685790006040c00385030265040e9458a5f224e4e3c54d40df90822a32065ca5f00060d241908a88818f5c84007402d8c721b249768705018e06cc03292ed0d921c140be80090df2125c38989a68033077cbec400f800a294c51180cb0172292c087801914b6003c9d785dd14ae2954945802c801f288c00c8a5b02225f64521810f019602e406f8a4b000a294c313800f0d6e291c08c8a570dc6168408186f7148202343c287db1489046651193af149504460878a4b000a294c511800f03925b149d8410f81be288c083800681bf032c088800301be292c0028a531446043c5228a570d9249cc9458df921d22904060821723e50446a0a8a4a8197288c9c78a4a80f70c843704047a7420a4c023402da24e290200ec02d0261003e0078a4106920d1c00e400f801e288a00eca4500f6291a007d28b1495001652591b31496288c9d88a4b14464a2c520800f023218ec528866f0222293435c8007003a17ec371808d148a0d1c41187ff000a555c47480cb0772121403189bb104d003e00e800f149d04663148a4b25162902088d7d1149502d618e80b4801f583c05c8111001e24c431a94f503260464209868f2cea0bac00641198c6a0bac2e94111a9ea0694bb68a2316161b4c1ec40b99642042c0888c4d1946296405c8c23191a257461c975718e5044600c94f5196502e600c8cb3063e31346468b210216328c00c8cb30d9a0c7416988f3020e4edc641800714b2041407f818728aa179c05c877b036a1f7c2b49295193104362d496fa80c71b8c0314001a6b60002085c003019b24c408580cd0005042e18e800281bf14141e540cf863a03362828008819701a4062cb1110823142015c02b01960312063c70302fa51ac344405f869e36fa01dc40100be00ec83340c181ce037a052c003014a37ec61985dd0642395418f8d6f0472215a052cc3306ee022405280c11ca502960448d6f18660ddc00c8e5b014a395471f81eb0d9224c403a87e30d462a4a060c0c1017b02f406640c19c4218dc4af94d51ade30cc00c8e5b1c7e2a4c08a863701823954b7c81eb01f243ba060cc331ade17741908e552df2215a05ec0c1019e029405e8e52814b37ec0528e5905562a4cb7e82c3018e383c4a5805f20d9031eaab8e20817b000c72c8dfb0556031c05e8a931ade140c71f8e0f022a017c07c90332eaa43da063cdfb1cb20aac31380071216042c2e081cf018d042e31386b70d36168494783531cad033672c8d6f1caa0464063ccd9018338849458b66817b140c00440a592be23c2018c635282e000c01896ad017a0ea4364937c8063000c01880a4817b000c01886350b960296353810a812b08d4b1f953c8127439410390f8810f40244b0401f803e34945d9928b1e4101e683d8c0b22c101deb859520803f001c00f8e9700f23dfc314808700ee01ec71886e7068e024c7c0933d0d7a5c3c7bd4077803e3a5c03b8347014901de03c8f7f0c52007c74b800700ee025440e86e7014b01ec7184095803e3a5c6d880870d6a1adc7c08f790bba0f6cafe901280ef007c74b8db1105e499c7c085dd064257f411c8076810f01e47bf8629000e3df4371808701263e0404a94211b61025600f8e9713aa116a043c23d010d024e00f94f51d2d021e1a3808680f3000c00f8e9700f20f2a00fc0bd011236c40498e31069e001c37380951ef21adc00f80a4817b007c0448db1012638c41a786e7000e3e0435a80a5822e31ea04ac0891b62024c718834f0dce0d240039535012a3dfca3a978106fe1a4410882170f223df43bb862f2e5a57f42b34095811236c40498e31059e0d244ea972f11e2239c7be8f7b0c861694088401f8c523dfc3128f7d0c563de404980892a6a36c471897810422007a049c003012a3dfc11e972f0125025604a8c7b0d3e02246d88349014a4bb41a68f6126761e443bb92ef15a102963718f7d0c86198c11f8f7a812b001c1a48c7b0cde0ddc11e82c3054e025405e901f014902f60e481cf2a263de204ac23d012702345d94089ac1e000a043c095176501e603c8f7b0cb256b47904081b00a52ec3ed40798baa1b245688f611262583c6d887e300ea57f4351406f80de348439a40778642474a039d4d500e901b6b138d4d0c523f7a035c1fd0d9e) (q (ReplayFast.packedGroup 6 0x452c0098f12802f0b5402c834126b601941bb800500061b24038806f03ba005c001805900e201bc00e801f06ee004c0e494d10a7e18cc03f93ff069a0b541a0803726b6019403e80050d9249ac359859d0ab600d444780e501460ee42288f9526d21ef43e0829f0fde1e5c2e183850c4e02c2009c06f03ba0b541a0935b00ca001400186c92eae50f409b801307460eccbca40718d6e4ffc1a68065010a00dc0fe800b06ee0014161874b00e601c4bab943d00f240848e681eb1bb2330c170947480f33f6c6a5853b13d23ee2038c005001601cc1bb82c3006e02140d2807880b30194042803703fa002c1bb800504560b0c3a58059034a01c4039807980223f6c02e815080e70aac1518d4e8023002c1bb81a5000a0b0c0019151016200cc0e7801080e306941618dd31fa63c4c07192fc80b30014115874b06ee0b0c118800300ca021401b81fd26b601f416a800b0d92041c07f810505d6001c00f8447127e482c38885c510521ef43e0834d00961fbc38d87972b56190c0c1824d1d5500de04282d5008e00da02ac0030d921ab402c403780aa1ab400186c9006e023402cc105008704ec00186c9010a21941d792a0806f015435680030d920214432806505aa002c1bb8005006e528c5598a092f76010c0fb803a806f1ab400186c9010a21940328a092f76010c01b81f72415015600186c9010a002c43f935b00ca0b541bb80050d6601ac08f87fd05d6249c0d2803b2752005405882ab169e3fec5e0403b90fe2d3c5e081150073439426490ee806b0214004403189ae001c35c8117166900be1bb81a50dc63f7cc0882ab200d002e00186c90016327c0188007003e1ae4498802f0b525bf43988c03194257243df8710805f022400280b9001e306c0188007003e327401780a5006a2c6a017c6270d721b9c1a2802f103900c6044800b193e000c28180091285002e00185d50016306c18e80b30169002e00580a5006200d6bab8c6a80630ddcbb681a5001e0bbc00186c90ffa03cc86b400b801e0ddc1a2834f00165db4018838080170d3c1a28377000a02e4018837f00164a2c63540318f2200be3bb98051911005e017813f00250046a8c87f30ebe08240f58d830692242a006c0b708ed002eb1a8c02800b001400580df0006047c18e86c900f6033c00681a5003a00444b186590ef25eec0bd946329c617cca6a81330c6e104400b809f1e2600cc0e7857b145d005e00280030d92047c00e80f700f6033c005976d00220034a7194d50c3e001cb9781030dc62c7a008c0170266000c1ff800d00161b2403d8011108e56b4330934680231b2444b8099013610640088a1e802f000c08f831d0012000c00b93950df6002c08f86c9003a5eec006972f000a00c429082d500fa4d6cafd849701ca0f7c27b8037083100c630f8003023e0c7403a86c900f6002c06781a5001a5cbc06f8df9020200c400a90b3006701cc512403180061b24b97800d1bf2002c03d8b5b023e0c743fe80cf003a001c00280df001e359c075976d01ee4234079896101d100b636484b0802f002c001811f0d920074bdd800d019e5cbc18e807b0df20254099802d002e156c0908846802f000c005811f003a5eec00280032e5e00342a5800b0d9201ec37c8095026600b408f831d00ea007406781a501be0b9cbad811313160f7c08480552ede005a016c0030d92047c00e80050016148416a807d26b6034407284970226262c14e8912801b000cb97800b01be047c18e86c900f618e40d98255005a197c006887100fa00c4139879b0186138cbdd40318c72000c06f825529aa06ccb97800500161b24276803d2f76262c2dd8a08801b18e4347937904e9001600580df0c6a001406c8003000a037c31a825511ce197c0d996ad0b5e174ca00800b057a21c4865807d0f350016001811f01be18d42e9831d2d1601d4b5685af0d5e1b2403d800b28020254006829f2cea4c74473805511ae190c06b803301f251ac89e86350ba64f8c2ae96ad0d5e16bc01990170b3a01ec01881a52d16500418e838d273624b4038816308860014be08035018a5db407e4035800e2d6c2e983b9034a027cc088035007200ec02c865c806b001c0638a3109c21ef43ff8a250c4a539a002c031000e18d42e9901707725ab42ce81a52d1650042d68401006a001404180c7013e024405d8a31257a1ef43ff8601042e289201acb5b034a00d404f803900b201ce62b8b2880b309240919059116e411201cd43f03d62d0cabb940a806b0694bb680eb021e427c2bd807922ea23b4821403386820e344c3400d8006047c18e80df0c6a174c34784130011002e06f80030d9201ec02c800b001a5a2cb3a80248017016406f8003023e0c74364807b006a01cc00580a1015602b405796752536237c0194035821601649c780df0006047c18e86c900f6187c37c862d020e02340988df901f204049e2894b082200d480b868d0cb2046409a88311052019c0ac80fb227a04ac509855d0d66167404b8039018e0b3c53d40978d1a190c00380390106031c04b94cd154229a402fca671e06413201cc03900be3a0c08a8d7a80bf4234673403f8d6e12e201cc00700721adc35c821b1b660d3c7194039807242cc558837b022a3164b4e8cc2807300fc01c8cbf19aa3c6c69b4039ab6a00e402f80a482330164316810b011a) (ReplayFast.packedGroup 6 0x1b24003800901b63114587904d0dce1b8c6138c4b01fe000200ac0df00060224364811f0ffa00740038321001200140c38015003e0b0c01a8029034a3404015803712c100a6014801f002a000c08f801d000e022400486c9011a5d5c07f8001005900de7fc9007054e0efc5f94035838e544c069402b8d7237fc80240298006047c1908005003e0b0c00a8009030e022436487fd003a001c07589950c520a9cabb855d227a02dc020900512c1007e00a802901be0014001811f0642038405b81a701aa5e240d2804f0326607c00e80f7003e11dc05f8009030e001c04486c905ce041407f83df014603941638055227a359c2ae89610b020d1401b8c2e8053005406f800301121b2408f87fd003a001c190800900560a4c01a826d00520b9c01e8341029e13da015c0150012037c0018089023e04cc200801d000e00ac58b928b18cd00ae0c38003006e160494a855d28720d3401d95370f821e5c3a383850252049408a914b005644ea01dcc6529d231e201bc7df0fc21dec3a195370fba0492014c187000600ec01b87df0fc21f9c3e3879700520e041a694390aba01040658045069e30740c98b0a808b303c61792f1185901063738ff9181e045461740378006161c339900b010e00a60148345006d00ee0c39150806f4a2c6154017800a005a00ac009030e037c001811f003a0c840448005002a00bc0a88035013e005e00b8065294500d6002808f0526001400186c901ea0a3499f93532f760c34bc7943d29b2284c89e402f81be000c08f83210112001405b847701c2069c90580d5052609b200ac2ab0012061c06f8003023e007400383210112001436482c3001a01d41739151016e0694023808d227a1574abb83491e020d1497f8cd4801b482c0068014805b061c01685ff0b0100b60c387e10fce1f1c3cb83f11ce5009e7668ec91b12082c67b402382a2061c517401f816e4cca00cc0b125162b22009c023146500469458c3e8017022400280030d92016c070974f09010026001960f02c2000c004807500161b245528c471b063af40f58ea50ffa1a8a004c0090016000c2ee887f1d76004408f801d2742001c00f8ebf0dc6168400981c92a0e1fa47528005188e1adc6c186c7097a1c547438b7d059e5d5c05e4013800617746238d8326de3a9408a84bd21de4394ab482031675004600189310526079c00185dd188e360c75d86b712f600740138007003e0b9c9b780471d7e1b8c2d08ea5022a1b1c25e945521ca43d4aef95690f7a1edc0e881cf03960eec3a087750f8a1ffc38a8125024e0bec27d82cf05a203240af828100a206b2004c0110006250c04480090022058400595571d0d00460b080890022002c002800300ea3b046238d831d7a07ac01791cd2c6a33ba008c0050006004c044801080271774b7f40118016001400186c900ea047c19082c303be3af41618c471d824a74a8990171d7e191402b400b800a000c1bb80130022002c16180f50032077c04e810d25da544c350400b81120044009800b06ee000c016807512620554018d0170896001400186c900ce37cc414402d8006004c00880a50016250c00e8007003e00b400184590cd6001439896fd00da16a41a286e72a4201ac2e784bb2d1900b600189430d92480408d8154804f000c18e932100ee01d2008c11f05d6004200bc0050006528c04e829125d90046001811f063a002408f82e700060c7400b8075003a004c0058377000a1b24072801101fe041401083ff001a4ea40338829004a44f405380a90aee2ab49e494d914260e8a010d20b058603d494583df14b9004608f82e7002e000c36480e5063a01d400e800b2f76538c4c580110b7626d4aaa84190c96482a008c377023e000c18e801700ea004c00580050022482c16180f5011e5344016854b174500461bb81a50006047c18e801700ea002c00283ff27520054bc4805d1e2601cc5c58010802f000c08f831d0026029400583770d9221fc00b811b001a4ea441480a101f600d42fa8015124e009c1a78b4e802f047c001831d05ce007400f8007002602941a286e706ee1b240188003023e0ddc0058013002e01a418e82e701f20014364803b2416008402280ff020a249c070808f00820b1c89e802d129a14bc2928158806b000c18e82e7003a007c0038013014a0d1437383770d9200c600d866b0bc617a40fb80f109760ebc26a97bb2792187cbf6401780060c7420080088027000c4988065010a00dc0fe800b06ee001400186c90026005c018803501c2528c02c819303be015c70c809e80b30b5401b8003002600141bb803501ea016403294a32aa6005c00e807d0d92028c1ef94e9199d016600186c901c900d600580310556005c11e8065006e001400186c900261c84042832506ee00d49e2901707fe0474909920d217243e49e7872b0e920bac096826d28b644c201ac065010a07f40aa4031800a002c0328085006e07f40018fdb1bb207ac018837702aa00348a580b12eae3d2a018c037000a3f6c00580851bb207ac5798013000601940fe837701c203d4a5180dd02f643bc8a5812320cd00be4f081df0115005e001801d003e019401b80050d92004c390834d00160ddc161808d00da00bc018401380260baca89401380ca021401b81fd00160ddc0028059002e374c7eb8fd303d60aac8e680e10586))) (q (ReplayFast.packedGroup 5 0x64c9458acd30262a8415582e70222031c032806f003e01d4072872100420ffc00b812f04da516c0ac401f80061b240008089023e00740038013002a4a2c0c98acd000a604c190800f15420aac08880c701fe041417380df017e249c00dc043058d0056009800101be001408280150c3e22cc944887311790056001811f06420004007800501ce0b0c00980df026600740038089002a5f0470a801b15410056001811f064200141618001001e039c06f919b20420b9c009801d000e007cbab8015039e29a402f8a60803f000c08f8321000a0b0c000800f01ce037c8cd8013003a001c04486c915420f7c906801b011a011c03a8a7b01ca482cbb791cd241e0ffc44d81eb01de42e200dd01f0222031a00ac0c70dce2b4c56f87552099004e000800f0012037c001811f003a001c1908089000a00440098017001a28cc51884bd002a039c02480330c524084bf640158112000c08f83210026005c1ff81a50002003c06f800910a6008c55040138112000c08f801d01be0044000800f2416004c14880ec8027000c08f832100120694000800f01be022400e8011000a482c1619553059246ec02594e9145d004600180752f7600aa000c0df0006047c00e83210112002400a80010022069400f97bb0036004c014809f00ea00ae0fb94632e1500a606f8003023e0c8404483ff002e09b4149800c8037000c08f801d0022037cbdd83210002022436487fd00364cfc00b80388037000406f8089003604ca00fc003023e0c8400881a50002005406f80890266002400282c300360b0c014801322a10046000801501be000c08f813306420224002801f0586004400d80292336073c1938cb68053014c1528115196d006e00186c90ffa439487c8093040240dc87793c5202e0ffc2088075223a445484b911b0baa03ba008c0110006047c1908005003e005404486c90ffa00aa008c003023e0c84002801f05860054008800101be022436487fd003a001ca898e15005a482c03a801b2c62190c1dc802913e63a8c0188ceb1bee018c7494031822a35f462c904c805b405cb18803080570b0c7538d8501c63fea00fc003023e0c8400a80110002002406f80890d921ff400e800703264a2c00f4029812640da00fc03f047a3a047418d7b12e225b474484bd022a1b1c80090e50396074400f8e85279218cc74685a12bbe0eec26e97ed0f6e1c5416782d10099007e25e89d12d21004630f86290c4e4a2467381931d11000600a8003023e0c840008011161d0006001811f0642005406f8005006a2fdc0008d01068e309cbab8c3e8003000c08f83211886022460886c7003a310425e86b901d2) (q (ReplayFast.packedGroup 4 0x1d4006802f001e061c014809e801f3ab46c4821f1d9900360018089000e01d4008800b000a000405c80df023e0c8400482c3004a482c0069189202e061c0308026800f004400580050002037c001811f02660074003832101120b9c023800f2dfa5f0470a96312c1a2e345c983b9288234b46dc8e9f1ed23e3c0408e388023001400080b901be000c08f801d064202240d280110162027c00b800c801f0014001811f003a00044a0808901be0b9c023800b0172001c1908009020a03fc007808d1aaa2e345c98013002a1564b278b39058d00560468b93171a355432093c91b9e5fb2009cd2d2b6a3a7a007c0ff020a0b9c02380030642001436480bf2516249c16384bb075e4a8409d800f1b723a7c7b4895d1c71003e38887c10e8e3cd45c694e11d1e061cbf68125068a04546ba400b8002000c08f801d000e0c840448009000a1b2456c8aab15c6224435c800b05ce54dc02387bf16061b8cae48a732dfa605441e8345018e28fc082892701fe006a005c0050002022405c80df0006047c19080750016482c00783ff0182214c564400b80020014001808900ea047c05c80df0642002c16180170032027a007c0890002001454280b915fe07ac00180752399000606f8003023e04cc00e80070642022400286c90002003c0098015005e) (ReplayFast.packedGroup 0 0x180cd000a000c36480090112047c19087fd01be000405c800b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39440 : (runProg 6 (evenMask 217) (s39440,get4 s39440 0) p39440).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 23] [57] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h28 h38 h52 h64 h74 h76 h84 h90 h94 h107 h108 h116 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s39440 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3803,(R (R Z6227 u52 52) u116 116),(R u1 Z4 1)⟩,⟨Z971,Z4659,(R Z7690 u28 28),Z971⟩,⟨Z1818,(R Z5065 u84 84),Z1818,Z1818⟩,⟨Z2741,Z5517,Z2741,Z2741⟩⟩,⟨⟨Z247,(R Z4025 u76 76),(R (R Z6861 u52 52) u116 116),Z247⟩,⟨(R u7 Z1143 7),(R Z4808 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),(R Z5153 u84 84),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2908,(R Z5598 u38 38),Z2908,Z2908⟩⟩,⟨⟨(R u74 Z473 74),Z4204,(R Z7250 u28 28),(R u74 Z473 74)⟩,⟨(R Z1365 u28 28),(R Z4896 u76 76),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2280 108),Z5250,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3256 127),Z5683,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z758,Z4448,Z7493,Z758⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z4986 u14 14),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R (R Z2477 u44 44) u64 64),Z5435,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3594,Z5772,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3837,(R (R Z6527 u52 52) u116 116),(R u65 Z31 65)⟩,⟨Z1049,Z4724,(R (R (R Z7746 u28 28) u52 52) u116 116),Z1049⟩,⟨Z1898,(R Z5098 u84 84),Z1898,Z1898⟩,⟨(R u62 Z2774 62),(R Z5535 u38 38),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4064 u14 14),(R Z6936 u28 28),(R u71 Z318 71)⟩,⟨Z1189,(R (R Z4827 u38 38) u76 76),Z1189,Z1189⟩,⟨Z2070,(R Z5174 u84 84),Z2070,Z2070⟩,⟨(R u57 Z2945 57),Z5615,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z545 u107 107),Z4316,(R (R Z7292 u52 52) u116 116),(R Z545 u107 107)⟩,⟨(R u90 Z1433 90),(R (R Z4918 u14 14) u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2320,(R Z5268 u107 107),Z2320,Z2320⟩,⟨Z3341,(R Z5710 u38 38),Z3341,Z3341⟩⟩,⟨⟨(R Z805 u76 76),Z4490,(R (R (R Z7529 u28 28) u52 52) u116 116),(R Z805 u76 76)⟩,⟨(R u1 Z1674 1),(R (R Z5004 u14 14) u38 38),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2512 57),(R Z5456 u38 38),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3642,(R Z5796 u107 107),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,Z6785,(R u65 Z68 65)⟩,⟨Z1078,(R (R Z4751 u76 76) u84 84),(R (R Z7801 u52 52) u116 116),Z1078⟩,⟨Z1953,(R Z5117 u84 84),Z1953,Z1953⟩,⟨Z2821,(R Z5553 u107 107),Z2821,Z2821⟩⟩,⟨⟨(R u7 Z335 7),(R Z4100 u14 14),(R (R Z7007 u52 52) u116 116),(R u7 Z335 7)⟩,⟨(R Z1229 u84 84),(R (R Z4852 u38 38) u76 76),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2091 57),Z5214,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3022 57),Z5635,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z646,Z4348,(R Z7413 u28 28),Z646⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z4952 u14 14),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u62 Z2351 62),Z5286,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3433,(R Z5729 u38 38),Z3433,Z3433⟩⟩,⟨⟨(R u65 Z853 65),(R Z4532 u38 38),(R (R Z7576 u52 52) u116 116),(R u65 Z853 65)⟩,⟨(R Z1735 u38 38),(R (R Z5022 u14 14) u107 107),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2582 u52 52),(R Z5476 u107 107),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3715,Z5823,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z162,(R Z3989 u76 76),Z6812,Z162⟩,⟨Z1109,(R Z4771 u76 76),Z1109,Z1109⟩,⟨(R u7 Z1981 7),(R Z5135 u84 84),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z2860 127),Z5574,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4158 u84 84),Z7207,(R u71 Z368 71)⟩,⟨(R u121 Z1279 121),(R (R Z4872 u76 76) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2162 u10 10) u44 44),Z5232,(R (R Z2162 u10 10) u44 44),(R (R Z2162 u10 10) u44 44)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z5658 u38 38),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),Z4400,(R (R Z7459 u52 52) u116 116),(R u7 Z714 7)⟩,⟨Z1582,(R Z4969 u14 14),Z1582,Z1582⟩,⟨Z2412,Z5308,Z2412,Z2412⟩,⟨Z3519,(R Z5754 u107 107),Z3519,Z3519⟩⟩,⟨⟨Z909,(R Z4590 u107 107),Z7613,Z909⟩,⟨Z1764,(R Z5042 u14 14),Z1764,Z1764⟩,⟨Z2651,Z5496,Z2651,Z2651⟩,⟨Z3760,Z5848,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3809,(R (R Z6341 u52 52) u116 116),(R u65 Z19 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z4676,(R (R Z7703 u52 52) u116 116),(R (R Z992 u28 28) u52 52)⟩,⟨Z1831,(R Z5069 u84 84),Z1831,Z1831⟩,⟨Z2749,Z5522,Z2749,Z2749⟩⟩,⟨⟨Z288,(R Z4030 u76 76),(R (R Z6881 u52 52) u116 116),Z288⟩,⟨(R u7 Z1149 7),(R Z4813 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2053 u38 38),(R (R Z5158 u84 84) u107 107),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z5602 u38 38),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4216,(R Z7256 u28 28),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1373,(R (R Z4904 u14 14) u84 84),Z1373,Z1373⟩,⟨(R u108 (R (R Z2290 u76 76) u107 107) 108),Z5254,(R u108 (R (R Z2290 u76 76) u107 107) 108),(R u108 (R (R Z2290 u76 76) u107 107) 108)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z5688,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z778,Z4458,(R (R Z7499 u52 52) u116 116),Z778⟩,⟨Z1637,(R (R Z4991 u14 14) u38 38),Z1637,Z1637⟩,⟨(R u108 Z2481 108),Z5440,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3610,Z5777,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R Z6567 u28 28),(R u1 Z36 1)⟩,⟨Z1056,(R (R Z4737 u14 14) u76 76),(R (R (R Z7752 u28 28) u52 52) u116 116),Z1056⟩,⟨Z1903,(R Z5103 u84 84),Z1903,Z1903⟩,⟨(R u62 Z2787 62),(R Z5539 u38 38),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4073 u14 14),Z6964,(R u71 Z322 71)⟩,⟨Z1199,(R Z4834 u76 76),Z1199,Z1199⟩,⟨Z2074,(R Z5180 u84 84),Z2074,Z2074⟩,⟨(R u121 Z2956 121),(R Z5620 u107 107),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R Z4326 u38 38),Z7320,(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨Z1450,(R Z4924 u14 14),Z1450,Z1450⟩,⟨Z2325,Z5272,Z2325,Z2325⟩,⟨Z3359,(R Z5714 u38 38),Z3359,Z3359⟩⟩,⟨⟨(R Z810 u76 76),Z4506,(R (R Z7537 u52 52) u116 116),(R Z810 u76 76)⟩,⟨(R u65 Z1694 65),(R (R Z5008 u14 14) u38 38),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),(R Z5460 u38 38),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3663,(R Z5805 u107 107),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z6795,Z88⟩,⟨Z1082,(R (R Z4756 u76 76) u84 84),Z7824,Z1082⟩,⟨Z1960,(R Z5121 u84 84),Z1960,Z1960⟩,⟨Z2829,Z5559,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z339 7),(R Z4124 u84 84),Z7176,(R u7 Z339 7)⟩,⟨(R Z1233 u84 84),(R (R Z4856 u38 38) u76 76),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2105,Z5219,Z2105,Z2105⟩,⟨(R u127 (R u121 Z3045 121) 127),Z5640,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z651,Z4358,Z7420,Z651⟩,⟨(R u62 Z1515 62),(R Z4956 u14 14),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2380 126),Z5292,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3441,(R Z5734 u38 38),Z3441,Z3441⟩⟩,⟨⟨Z864,(R Z4548 u38 38),Z7582,Z864⟩,⟨Z1744,(R (R Z5026 u14 14) u107 107),Z1744,Z1744⟩,⟨Z2605,Z5481,Z2605,Z2605⟩,⟨Z3722,Z5828,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z3997 u76 76),Z6818,(R Z189 u76 76)⟩,⟨Z1118,(R (R Z4775 u76 76) u107 107),Z1118,Z1118⟩,⟨(R u7 Z1990 7),(R (R Z5140 u38 38) u84 84),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z2868 127),Z5581,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4168 u84 84),Z7216,(R u1 Z398 1)⟩,⟨(R u90 (R u74 Z1322 74) 90),(R Z4878 u76 76),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u74 Z2169 74),Z5237,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u62 Z3181 62),Z5664,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z723 7),Z4416,Z7465,(R u7 Z723 7)⟩,⟨(R u127 Z1589 127),(R Z4973 u14 14),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2429,(R Z5420 u38 38),Z2429,Z2429⟩,⟨Z3528,(R Z5758 u107 107),Z3528,Z3528⟩⟩,⟨⟨Z924,(R Z4610 u107 107),(R (R Z7625 u52 52) u116 116),Z924⟩,⟨Z1779,(R Z5047 u14 14),Z1779,Z1779⟩,⟨Z2657,Z5501,Z2657,Z2657⟩,⟨Z3775,Z5857,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R Z6411 u28 28),(R u65 Z23 65)⟩,⟨Z1023,Z4696,(R (R Z7721 u52 52) u116 116),Z1023⟩,⟨(R u108 Z1853 108),(R Z5089 u84 84),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2761,Z5526,Z2761,Z2761⟩⟩,⟨⟨Z293,(R Z4040 u76 76),Z6905,Z293⟩,⟨(R u71 Z1165 71),(R Z4818 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2058,(R Z5165 u84 84),Z2058,Z2058⟩,⟨(R u57 Z2933 57),(R Z5606 u38 38),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z499,Z4224,Z7267,Z499⟩,⟨Z1389,(R (R Z4909 u14 14) u84 84),Z1389,Z1389⟩,⟨(R u108 (R Z2294 u76 76) 108),(R (R Z5259 u38 38) u107 107),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3319,Z5696,Z3319,Z3319⟩⟩,⟨⟨(R Z784 u14 14),(R Z4472 u38 38),(R Z7512 u28 28),(R Z784 u14 14)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z4995 u14 14),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u108 Z2487 108),(R Z5445 u107 107),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3616,Z5784,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,Z6749,(R u1 Z42 1)⟩,⟨Z1067,(R (R Z4741 u14 14) u76 76),(R Z7758 u28 28),Z1067⟩,⟨Z1911,(R Z5107 u84 84),Z1911,Z1911⟩,⟨(R u126 Z2806 126),Z5544,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4078 u14 14) u38 38),Z6973,(R u71 Z327 71)⟩,⟨Z1203,(R Z4841 u76 76),Z1203,Z1203⟩,⟨Z2078,(R Z5188 u84 84),Z2078,Z2078⟩,⟨(R u121 Z2963 121),Z5625,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z625,Z4332,(R (R Z7351 u52 52) u116 116),Z625⟩,⟨Z1472,(R (R Z4928 u14 14) u107 107),Z1472,Z1472⟩,⟨Z2336,(R Z5277 u107 107),Z2336,Z2336⟩,⟨Z3380,(R (R Z5719 u38 38) u107 107),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4518 u38 38) u107 107),Z7547,(R u1 Z825 1)⟩,⟨(R u65 Z1701 65),(R Z5013 u14 14),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2544 121),Z5466,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3691,(R Z5811 u107 107),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3947,Z6799,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1098,(R (R Z4761 u76 76) u84 84),Z1098,Z1098⟩,⟨Z1968,(R (R Z5127 u38 38) u84 84),Z1968,Z1968⟩,⟨Z2852,Z5564,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z344 7),(R Z4137 u84 84),Z7193,(R u7 Z344 7)⟩,⟨(R u57 Z1251 57),(R Z4861 u76 76),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2126 121),(R Z5224 u38 38),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z5647,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u74 Z685 74),Z4376,(R (R Z7442 u52 52) u116 116),(R u74 Z685 74)⟩,⟨Z1555,(R Z4960 u14 14),Z1555,Z1555⟩,⟨(R u126 Z2388 126),Z5296,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3489,(R Z5740 u38 38),Z3489,Z3489⟩⟩,⟨⟨Z880,Z4560,(R Z7594 u28 28),Z880⟩,⟨Z1752,(R Z5032 u14 14),Z1752,Z1752⟩,⟨(R Z2611 u122 122),Z5486,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3738,Z5835,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4006 u38 38) u76 76),(R Z6841 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1126 u94 94),(R Z4780 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2010 71),(R (R Z5144 u38 38) u84 84),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2888,Z5588,Z2888,Z2888⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4178 u84 84),Z7227,(R u74 (R u65 Z421 65) 74)⟩,⟨Z1352,(R Z4885 u76 76),Z1352,Z1352⟩,⟨(R u74 Z2180 74),Z5241,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u62 Z3191 62),Z5669,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4427 u38 38),(R (R Z7472 u52 52) u116 116),(R u71 Z740 71)⟩,⟨(R u127 Z1597 127),(R Z4977 u14 14),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2437 127),Z5425,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3546,Z5763,Z3546,Z3546⟩⟩,⟨⟨Z940,Z4638,Z7634,Z940⟩,⟨Z1791,(R Z5054 u14 14),Z1791,Z1791⟩,⟨(R Z2661 u116 116),Z5509,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3782,Z5866,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,Z6457,(R u65 Z27 65)⟩,⟨Z1038,Z4710,(R Z7734 u28 28),Z1038⟩,⟨(R Z1867 u116 116),(R Z5094 u84 84),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2769 u125 125),Z5530,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z297,(R Z4056 u14 14),Z6918,Z297⟩,⟨(R u71 Z1172 71),(R Z4822 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2064,(R Z5169 u84 84),Z2064,Z2064⟩,⟨(R u57 Z2941 57),Z5611,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4238,Z7275,(R Z540 u76 76)⟩,⟨Z1393,(R (R Z4913 u14 14) u84 84),Z1393,Z1393⟩,⟨Z2302,(R Z5263 u38 38),Z2302,Z2302⟩,⟨Z3333,Z5703,Z3333,Z3333⟩⟩,⟨⟨Z798,Z4482,Z7516,Z798⟩,⟨(R u1 Z1663 1),(R Z4999 u14 14),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u108 Z2498 108),Z5451,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3620,(R Z5791 u107 107),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,Z6767,(R u65 Z64 65)⟩,⟨Z1074,(R (R Z4745 u14 14) u76 76),(R (R Z7774 u52 52) u116 116),Z1074⟩,⟨Z1921,(R Z5112 u84 84),Z1921,Z1921⟩,⟨(R u126 Z2813 126),Z5548,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4088 u14 14) u107 107),(R (R Z6990 u52 52) u116 116),(R u71 Z331 71)⟩,⟨Z1222,(R Z4846 u76 76),Z1222,Z1222⟩,⟨Z2082,Z5210,Z2082,Z2082⟩,⟨(R u62 (R u57 Z2971 57) 62),Z5630,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z632,Z4340,Z7400,Z632⟩,⟨Z1490,(R Z4932 u14 14),Z1490,Z1490⟩,⟨(R Z2345 u125 125),(R Z5281 u107 107),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3386,(R Z5725 u38 38),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z845 65),(R Z4526 u38 38),(R (R Z7559 u52 52) u116 116),(R u65 Z845 65)⟩,⟨Z1712,(R Z5017 u14 14),Z1712,Z1712⟩,⟨(R u121 Z2551 121),Z5470,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3708,Z5818,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3977 u76 76) u84 84),Z6806,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,(R (R Z4765 u76 76) u84 84),Z1103,Z1103⟩,⟨Z1973,(R Z5131 u84 84),Z1973,Z1973⟩,⟨(R u127 Z2856 127),Z5569,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4146 u38 38) u84 84),Z7202,(R u71 Z364 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4865 u76 76),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2141,Z5228,Z2141,Z2141⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z5654 u38 38) u107 107),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4388 u107 107),(R Z7447 u28 28),(R Z702 u94 94)⟩,⟨Z1565,(R Z4964 u14 14),Z1565,Z1565⟩,⟨(R u126 Z2394 126),Z5303,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3509,(R Z5745 u38 38),Z3509,Z3509⟩⟩,⟨⟨Z897,Z4568,Z7605,Z897⟩,⟨Z1760,(R Z5037 u14 14),Z1760,Z1760⟩,⟨Z2632,Z5491,Z2632,Z2632⟩,⟨Z3756,Z5841,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4014 u76 76) u107 107),Z6848,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R Z4801 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),(R Z5149 u84 84),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2902 u64 64),Z5592,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4194,(R (R Z7246 u52 52) u116 116),(R u65 Z428 65)⟩,⟨Z1361,(R Z4891 u76 76),Z1361,Z1361⟩,⟨(R Z2212 u44 44),Z5245,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3207 126),(R Z5677 u107 107),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4438,Z7489,(R u71 Z748 71)⟩,⟨Z1609,(R (R Z4982 u14 14) u107 107),Z1609,Z1609⟩,⟨Z2454,Z5431,Z2454,Z2454⟩,⟨Z3579,Z5768,Z3579,Z3579⟩⟩,⟨⟨(R Z966 u84 84),Z4652,(R (R (R Z7650 u28 28) u52 52) u116 116),(R Z966 u84 84)⟩,⟨(R Z1813 u107 107),(R Z5061 u84 84),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2665,Z5513,Z2665,Z2665⟩,⟨Z3787,Z6175,Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3805,(R Z6255 u28 28),(R u1 Z6 1)⟩,⟨Z973,Z4662,(R Z7692 u28 28),Z973⟩,⟨Z1819,(R Z5066 u84 84),Z1819,Z1819⟩,⟨Z2743,Z5518,Z2743,Z2743⟩⟩,⟨⟨(R Z268 u14 14),(R Z4026 u76 76),(R (R Z6867 u52 52) u116 116),(R Z268 u14 14)⟩,⟨(R u7 Z1145 7),(R Z4809 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2030,(R Z5154 u84 84),Z2030,Z2030⟩,⟨Z2914,(R (R Z5599 u38 38) u107 107),Z2914,Z2914⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4206,(R Z7252 u28 28),(R u90 (R u74 Z476 74) 90)⟩,⟨(R Z1366 u28 28),(R Z4898 u76 76),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 Z2282 108),Z5251,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u127 Z3257 127),Z5684,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z764,Z4450,Z7494,Z764⟩,⟨(R Z1630 u64 64),(R Z4987 u14 14),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R Z2478 u64 64),Z5436,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3595,Z5774,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3839,(R Z6543 u28 28),(R u65 Z32 65)⟩,⟨Z1051,(R (R (R Z4733 u14 14) u76 76) u84 84),(R Z7747 u28 28),Z1051⟩,⟨Z1899,(R Z5099 u84 84),Z1899,Z1899⟩,⟨(R u62 Z2777 62),(R Z5536 u38 38),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4068 u14 14),Z6938,(R u71 Z319 71)⟩,⟨Z1193,(R Z4828 u76 76),Z1193,Z1193⟩,⟨Z2071,(R Z5175 u84 84),Z2071,Z2071⟩,⟨(R u57 Z2946 57),(R Z5617 u107 107),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z551,Z4318,Z7298,Z551⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z4919 u14 14) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2321,Z5269,Z2321,Z2321⟩,⟨Z3351,(R Z5711 u38 38),Z3351,Z3351⟩⟩,⟨⟨(R Z806 u76 76),Z4494,Z7531,(R Z806 u76 76)⟩,⟨(R u1 Z1675 1),(R (R Z5005 u14 14) u38 38),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2515 57),(R Z5457 u38 38),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3644,(R Z5798 u107 107),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3876,(R (R Z6791 u52 52) u116 116),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1079,(R (R Z4753 u76 76) u84 84),Z7809,Z1079⟩,⟨Z1955,(R (R Z5118 u84 84) u107 107),Z1955,Z1955⟩,⟨Z2825,(R Z5555 u107 107),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z336 7),(R Z4108 u14 14),Z7011,(R u7 Z336 7)⟩,⟨(R Z1230 u84 84),(R (R Z4853 u38 38) u76 76),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u57 Z2095 57),Z5215,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3032 57),Z5636,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z647,Z4352,Z7415,Z647⟩,⟨(R Z1499 u125 125),(R Z4953 u14 14),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2354 62),Z5288,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3434,(R Z5730 u38 38),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z854 65),(R Z4540 u38 38),(R Z7578 u28 28),(R u65 Z854 65)⟩,⟨Z1739,(R (R Z5023 u14 14) u107 107),Z1739,Z1739⟩,⟨Z2585,(R Z5477 u107 107),Z2585,Z2585⟩,⟨Z3716,Z5824,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z163,(R Z3990 u76 76),Z6813,Z163⟩,⟨Z1112,(R Z4772 u76 76),Z1112,Z1112⟩,⟨(R u7 Z1984 7),(R Z5136 u84 84),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z2862 127),Z5575,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4162 u84 84),Z7208,(R u71 Z369 71)⟩,⟨(R u121 Z1280 121),(R (R Z4873 u76 76) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2163 108),Z5233,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z5659 u38 38),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z716 7),Z4408,Z7461,(R u7 Z716 7)⟩,⟨(R u127 Z1583 127),(R (R Z4970 u14 14) u107 107),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2423,Z5310,Z2423,Z2423⟩,⟨Z3521,(R Z5755 u107 107),Z3521,Z3521⟩⟩,⟨⟨(R u90 Z910 90),(R Z4594 u107 107),Z7615,(R u90 Z910 90)⟩,⟨Z1765,(R Z5043 u14 14),Z1765,Z1765⟩,⟨Z2652,Z5497,Z2652,Z2652⟩,⟨Z3762,Z5850,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R (R Z6343 u52 52) u116 116),(R u65 Z20 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z4678,Z7707,(R (R Z994 u28 28) u52 52)⟩,⟨(R u108 Z1846 108),(R Z5070 u84 84),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2755,(R Z5523 u107 107),Z2755,Z2755⟩⟩,⟨⟨Z289,(R Z4034 u76 76),(R (R Z6883 u52 52) u116 116),Z289⟩,⟨(R u71 Z1158 71),(R Z4814 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2055,(R (R Z5159 u84 84) u107 107),Z2055,Z2055⟩,⟨(R Z2928 u128 128),(R Z5603 u38 38),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z4218 u107 107),Z7258,(R (R u74 Z488 74) u76 76)⟩,⟨Z1376,(R (R Z4906 u14 14) u84 84),Z1376,Z1376⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z5255,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z5689,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z779 u14 14),Z4460,Z7501,(R Z779 u14 14)⟩,⟨Z1638,(R Z4992 u14 14),Z1638,Z1638⟩,⟨Z2482,Z5441,Z2482,Z2482⟩,⟨Z3613,Z5779,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,Z6717,(R u1 Z38 1)⟩,⟨Z1058,(R (R Z4738 u14 14) u76 76),(R Z7753 u28 28),Z1058⟩,⟨Z1905,(R (R Z5104 u38 38) u84 84),Z1905,Z1905⟩,⟨(R u62 Z2790 62),(R Z5540 u38 38),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4074 u14 14),Z6965,(R u71 Z324 71)⟩,⟨Z1200,(R Z4835 u76 76),Z1200,Z1200⟩,⟨Z2075,(R Z5181 u84 84),Z2075,Z2075⟩,⟨(R u121 Z2957 121),(R Z5621 u107 107),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z599,(R Z4327 u38 38),Z7332,Z599⟩,⟨Z1461,(R Z4925 u14 14),Z1461,Z1461⟩,⟨Z2330,Z5273,Z2330,Z2330⟩,⟨Z3372,(R Z5715 u38 38),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z814 1),Z4508,Z7539,(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),(R (R Z5009 u14 14) u38 38),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2538 121),(R Z5461 u38 38),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3665,(R Z5807 u107 107),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3881,(R Z6796 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1084,(R (R (R Z4757 u38 38) u76 76) u84 84),(R (R Z7825 u52 52) u116 116),Z1084⟩,⟨Z1963,(R Z5123 u84 84),Z1963,Z1963⟩,⟨Z2837,Z5560,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z340 7),(R Z4130 u84 84),Z7179,(R u7 Z340 7)⟩,⟨(R Z1234 u84 84),(R (R Z4857 u38 38) u76 76),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u121 Z2115 121),Z5220,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3046 121),Z5641,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u74 Z679 74),Z4360,(R (R Z7421 u52 52) u116 116),(R u74 Z679 74)⟩,⟨(R (R Z1521 u14 14) u26 26),(R (R Z4957 u14 14) u107 107),(R (R Z1521 u14 14) u26 26),(R (R Z1521 u14 14) u26 26)⟩,⟨(R u126 Z2382 126),Z5293,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3446,(R Z5735 u38 38),Z3446,Z3446⟩⟩,⟨⟨Z868,(R Z4554 u107 107),Z7583,Z868⟩,⟨Z1746,(R (R Z5027 u14 14) u107 107),Z1746,Z1746⟩,⟨(R (R Z2607 u116 116) u122 122),Z5482,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3733,Z5830,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z3998 u76 76),(R Z6829 u28 28),(R Z190 u84 84)⟩,⟨Z1121,(R Z4776 u76 76),Z1121,Z1121⟩,⟨(R u7 Z1993 7),(R (R Z5141 u38 38) u84 84),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z2869 127),Z5582,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4170 u84 84),(R Z7217 u28 28),(R u1 Z405 1)⟩,⟨(R u90 (R u74 Z1328 74) 90),(R Z4879 u76 76),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R u74 Z2171 74),(R Z5238 u107 107),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u62 Z3182 62),Z5665,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z733 71),Z4422,(R (R Z7466 u52 52) u116 116),(R u71 Z733 71)⟩,⟨(R u127 Z1592 127),(R Z4974 u14 14),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 Z2430 127),Z5421,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3531,(R Z5759 u107 107),Z3531,Z3531⟩⟩,⟨⟨Z926,(R Z4612 u107 107),(R (R Z7630 u52 52) u116 116),Z926⟩,⟨Z1782,(R Z5049 u14 14),Z1782,Z1782⟩,⟨Z2658,Z5503,Z2658,Z2658⟩,⟨Z3776,Z5858,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3827,(R (R Z6441 u52 52) u116 116),(R u65 Z24 65)⟩,⟨Z1025,Z4700,(R (R Z7725 u52 52) u116 116),Z1025⟩,⟨(R u108 Z1855 108),(R Z5090 u84 84),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2764,Z5527,Z2764,Z2764⟩⟩,⟨⟨Z294,(R Z4042 u76 76),Z6906,Z294⟩,⟨(R u71 Z1167 71),(R Z4819 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2059,(R Z5166 u84 84),Z2059,Z2059⟩,⟨(R u57 Z2938 57),(R Z5608 u107 107),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z500,Z4226,Z7269,Z500⟩,⟨Z1390,(R (R (R Z4910 u14 14) u38 38) u84 84),Z1390,Z1390⟩,⟨Z2295,(R Z5260 u38 38),Z2295,Z2295⟩,⟨Z3321,Z5699,Z3321,Z3321⟩⟩,⟨⟨Z787,Z4474,Z7513,Z787⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z4996 u14 14),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2489,Z5446,Z2489,Z2489⟩,⟨Z3617,Z5786,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3862,(R Z6754 u28 28),(R u1 Z45 1)⟩,⟨Z1070,(R (R (R Z4742 u14 14) u76 76) u107 107),(R (R (R Z7761 u28 28) u52 52) u116 116),Z1070⟩,⟨Z1914,(R Z5108 u84 84),Z1914,Z1914⟩,⟨(R u126 Z2807 126),Z5545,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4080 u14 14) u38 38),(R (R Z6980 u52 52) u116 116),(R u71 Z328 71)⟩,⟨Z1210,(R Z4843 u76 76),Z1210,Z1210⟩,⟨Z2079,(R Z5190 u84 84),Z2079,Z2079⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z5626,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z628,(R Z4334 u107 107),(R Z7356 u28 28),Z628⟩,⟨Z1484,(R Z4929 u14 14),Z1484,Z1484⟩,⟨Z2339,(R Z5278 u107 107),Z2339,Z2339⟩,⟨Z3382,(R (R Z5720 u38 38) u107 107),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z827 1),(R Z4522 u38 38),Z7549,(R u1 Z827 1)⟩,⟨(R u65 Z1703 65),(R Z5014 u14 14),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),Z5467,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3696,(R Z5812 u107 107),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3967,Z6801,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1099,(R (R Z4762 u76 76) u84 84),Z1099,Z1099⟩,⟨Z1969,(R Z5128 u84 84),Z1969,Z1969⟩,⟨(R u127 Z2853 127),Z5566,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4138 u84 84),Z7194,(R u71 Z361 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z4862 u76 76),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2128 121),Z5225,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),Z5648,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u74 Z689 74),(R Z4380 u38 38),(R Z7444 u28 28),(R u74 Z689 74)⟩,⟨Z1556,(R Z4961 u14 14),Z1556,Z1556⟩,⟨(R u126 Z2390 126),Z5299,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3498,(R Z5741 u38 38),Z3498,Z3498⟩⟩,⟨⟨Z883,Z4562,(R (R (R Z7595 u28 28) u52 52) u116 116),Z883⟩,⟨Z1754,(R Z5033 u14 14),Z1754,Z1754⟩,⟨(R (R Z2612 u116 116) u122 122),Z5488,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3739,Z5838,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4008 u38 38) u76 76),(R Z6843 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1127 u94 94),(R Z4781 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2012 71),(R (R Z5145 u38 38) u84 84),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2894,(R Z5589 u107 107),Z2894,Z2894⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4180 u84 84),(R Z7228 u28 28),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1353,(R Z4886 u76 76),Z1353,Z1353⟩,⟨Z2204,Z5242,Z2204,Z2204⟩,⟨(R u62 Z3192 62),Z5670,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z742 71),Z4430,Z7474,(R u71 Z742 71)⟩,⟨(R u127 Z1598 127),(R Z4979 u14 14),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2441 127),Z5427,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3572,Z5764,Z3572,Z3572⟩⟩,⟨⟨Z958,Z4642,(R (R Z7641 u52 52) u116 116),Z958⟩,⟨Z1792,(R Z5058 u84 84),Z1792,Z1792⟩,⟨(R Z2662 u116 116),(R Z5510 u38 38),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3783,Z5869,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3832,(R Z6495 u28 28),(R u65 Z28 65)⟩,⟨Z1041,Z4714,(R (R (R Z7739 u28 28) u52 52) u116 116),Z1041⟩,⟨Z1871,(R Z5095 u84 84),Z1871,Z1871⟩,⟨(R Z2770 u125 125),(R Z5532 u38 38),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z298,(R Z4061 u14 14),Z6920,Z298⟩,⟨(R u71 Z1174 71),(R Z4823 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2067,(R Z5170 u84 84),Z2067,Z2067⟩,⟨(R u57 Z2942 57),Z5612,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4244,(R (R Z7276 u52 52) u116 116),(R (R Z541 u76 76) u107 107)⟩,⟨(R u90 Z1421 90),(R (R Z4914 u14 14) u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2304,(R Z5264 u38 38),Z2304,Z2304⟩,⟨Z3335,Z5705,Z3335,Z3335⟩⟩,⟨⟨Z799,Z4483,(R (R Z7520 u52 52) u116 116),Z799⟩,⟨(R u1 Z1666 1),(R Z5000 u14 14),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2504 u128 128),Z5452,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3632,(R Z5792 u107 107),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,Z6779,(R u65 Z65 65)⟩,⟨Z1075,(R (R Z4746 u14 14) u76 76),(R (R Z7780 u52 52) u116 116),Z1075⟩,⟨Z1923,(R Z5113 u84 84),Z1923,Z1923⟩,⟨(R u126 Z2815 126),Z5549,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4092 u14 14),(R Z6996 u28 28),(R u71 Z332 71)⟩,⟨Z1223,(R (R Z4849 u38 38) u76 76),Z1223,Z1223⟩,⟨Z2083,(R Z5211 u38 38),Z2083,Z2083⟩,⟨Z3018,Z5632,Z3018,Z3018⟩⟩,⟨⟨Z635,Z4342,(R (R Z7409 u52 52) u116 116),Z635⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z4933 u14 14),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2346 u125 125),(R Z5282 u107 107),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3388,(R Z5726 u38 38),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z847 65),(R Z4527 u38 38),(R (R Z7564 u52 52) u116 116),(R u65 Z847 65)⟩,⟨Z1720,(R Z5018 u14 14),Z1720,Z1720⟩,⟨Z2556,Z5471,Z2556,Z2556⟩,⟨Z3710,Z5819,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3978 u76 76) u84 84),(R Z6808 u28 28),Z141⟩,⟨Z1105,(R (R Z4766 u76 76) u84 84),Z1105,Z1105⟩,⟨Z1974,(R Z5132 u84 84),Z1974,Z1974⟩,⟨Z2857,Z5570,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z365 71),(R Z4150 u84 84),Z7203,(R u71 Z365 71)⟩,⟨(R u121 Z1274 121),(R Z4866 u76 76),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2157 u44 44),Z5229,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z5655 u38 38),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4392,(R Z7448 u28 28),(R u7 Z707 7)⟩,⟨(R Z1579 u63 63),(R Z4966 u14 14),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2396,Z5304,Z2396,Z2396⟩,⟨Z3510,(R Z5747 u38 38),Z3510,Z3510⟩⟩,⟨⟨(R u90 Z899 90),Z4574,Z7607,(R u90 Z899 90)⟩,⟨Z1761,(R Z5038 u14 14),Z1761,Z1761⟩,⟨(R Z2634 u52 52),Z5492,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3757,Z5844,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4018 u76 76),(R (R Z6854 u52 52) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z4802 u38 38) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),(R Z5150 u84 84),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2903 u52 52) u64 64),Z5594,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4196,Z7247,(R u65 Z430 65)⟩,⟨(R Z1362 u28 28),(R Z4892 u76 76),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2213 u44 44),(R Z5247 u38 38),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z5680,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z749 71),Z4441,Z7490,(R u71 Z749 71)⟩,⟨Z1614,(R Z4983 u14 14),Z1614,Z1614⟩,⟨Z2463,(R Z5432 u38 38),Z2463,Z2463⟩,⟨Z3589,Z5769,Z3589,Z3589⟩⟩,⟨⟨(R Z967 u84 84),Z4654,(R (R Z7658 u52 52) u116 116),(R Z967 u84 84)⟩,⟨(R Z1815 u107 107),(R (R Z5062 u38 38) u84 84),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2719,Z5514,Z2719,Z2719⟩,⟨Z3789,Z6189,Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3806,Z6305,(R u1 Z16 1)⟩,⟨Z976,Z4666,(R (R (R Z7695 u28 28) u52 52) u116 116),Z976⟩,⟨Z1822,(R Z5067 u84 84),Z1822,Z1822⟩,⟨Z2744,Z5519,Z2744,Z2744⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4027 u76 76),Z6875,(R (R Z269 u14 14) u38 38)⟩,⟨(R u7 Z1146 7),(R Z4810 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2047,(R Z5155 u84 84),Z2047,Z2047⟩,⟨Z2920,(R Z5600 u38 38),Z2920,Z2920⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R Z4212 u38 38),(R Z7254 u28 28),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1368,(R Z4899 u76 76),Z1368,Z1368⟩,⟨(R u108 Z2285 108),Z5252,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z5685,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z775,Z4454,Z7495,Z775⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z4988 u14 14),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2479 u44 44) u64 64),Z5437,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3596,Z5775,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3840,(R (R (R Z6561 u28 28) u52 52) u116 116),(R u65 Z33 65)⟩,⟨Z1053,(R (R Z4734 u14 14) u76 76),(R Z7749 u28 28),Z1053⟩,⟨Z1900,(R Z5100 u84 84),Z1900,Z1900⟩,⟨(R u62 Z2781 62),(R Z5537 u38 38),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4070 u14 14),Z6950,(R u71 Z320 71)⟩,⟨Z1195,(R Z4831 u76 76),Z1195,Z1195⟩,⟨Z2072,(R Z5176 u84 84),Z2072,Z2072⟩,⟨(R u57 Z2948 57),(R Z5618 u107 107),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z4320,Z7308,(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨Z1447,(R Z4922 u14 14),Z1447,Z1447⟩,⟨Z2322,Z5270,Z2322,Z2322⟩,⟨Z3352,(R Z5712 u38 38),Z3352,Z3352⟩⟩,⟨⟨(R Z807 u76 76),Z4498,Z7532,(R Z807 u76 76)⟩,⟨(R u65 Z1689 65),(R (R Z5006 u14 14) u38 38),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2518 57),(R Z5458 u38 38),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3645,(R Z5802 u107 107),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3877,Z6793,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1080,(R (R Z4754 u76 76) u84 84),(R (R Z7810 u52 52) u116 116),Z1080⟩,⟨Z1956,(R Z5119 u84 84),Z1956,Z1956⟩,⟨Z2826,(R Z5556 u107 107),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z337 7),(R Z4112 u14 14),(R (R Z7020 u52 52) u116 116),(R u7 Z337 7)⟩,⟨(R Z1231 u84 84),(R (R Z4854 u38 38) u76 76),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u57 Z2097 57),Z5216,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3033 57),Z5638,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z649,Z4354,Z7416,Z649⟩,⟨(R u62 Z1504 62),(R Z4954 u14 14),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2360 62),Z5289,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3437,(R Z5732 u38 38),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z856 65),(R Z4544 u38 38),Z7580,(R u65 Z856 65)⟩,⟨Z1740,(R (R Z5024 u14 14) u107 107),Z1740,Z1740⟩,⟨(R Z2586 u52 52),(R Z5478 u107 107),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3718,Z5825,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z164,(R Z3991 u76 76),Z6815,Z164⟩,⟨Z1114,(R (R Z4773 u38 38) u76 76),Z1114,Z1114⟩,⟨(R u7 Z1986 7),(R (R Z5138 u38 38) u84 84),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z2865 127),Z5577,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4164 u84 84),(R (R Z7213 u52 52) u116 116),(R u71 Z370 71)⟩,⟨(R u90 Z1316 90),(R Z4876 u76 76),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 (R u74 Z2166 74) 108),Z5235,(R u108 (R u74 Z2166 74) 108),(R u108 (R u74 Z2166 74) 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z5660 u38 38),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z719 7),Z4412,Z7462,(R u7 Z719 7)⟩,⟨(R u127 Z1586 127),(R Z4971 u14 14),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2425 u63 63),Z5418,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3522,(R Z5756 u107 107),Z3522,Z3522⟩⟩,⟨⟨(R Z913 u84 84),(R Z4598 u107 107),(R (R Z7616 u52 52) u116 116),(R Z913 u84 84)⟩,⟨Z1771,(R Z5044 u14 14),Z1771,Z1771⟩,⟨Z2655,Z5499,Z2655,Z2655⟩,⟨Z3763,Z5854,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R Z6363 u28 28),(R u65 Z21 65)⟩,⟨(R (R Z995 u28 28) u52 52),Z4682,(R (R Z7710 u52 52) u116 116),(R (R Z995 u28 28) u52 52)⟩,⟨(R u108 Z1849 108),(R Z5071 u84 84),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2757,Z5524,Z2757,Z2757⟩⟩,⟨⟨Z291,(R Z4036 u76 76),Z6903,Z291⟩,⟨(R u71 Z1161 71),(R (R Z4815 u38 38) u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2056 u38 38),(R (R Z5162 u84 84) u107 107),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z5604 u38 38),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z493,(R Z4220 u107 107),(R (R Z7263 u52 52) u116 116),Z493⟩,⟨Z1378,(R (R Z4907 u14 14) u84 84),Z1378,Z1378⟩,⟨(R u108 (R (R Z2292 u76 76) u107 107) 108),Z5256,(R u108 (R (R Z2292 u76 76) u107 107) 108),(R u108 (R (R Z2292 u76 76) u107 107) 108)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z5694,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R Z780 u14 14),Z4462,Z7503,(R Z780 u14 14)⟩,⟨Z1640,(R (R Z4993 u14 14) u107 107),Z1640,Z1640⟩,⟨Z2484,(R Z5443 u38 38),Z2484,Z2484⟩,⟨Z3614,Z5781,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,Z6718,(R u1 Z39 1)⟩,⟨Z1062,(R (R Z4739 u14 14) u76 76),(R Z7754 u28 28),Z1062⟩,⟨Z1908,(R Z5105 u84 84),Z1908,Z1908⟩,⟨(R u126 Z2800 126),(R Z5542 u107 107),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4075 u14 14),Z6968,(R u71 Z325 71)⟩,⟨Z1201,(R Z4836 u76 76),Z1201,Z1201⟩,⟨Z2076,(R Z5185 u84 84),Z2076,Z2076⟩,⟨(R u121 Z2961 121),(R Z5622 u107 107),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4328 u38 38),(R Z7333 u28 28),(R Z620 u14 14)⟩,⟨Z1469,(R (R Z4926 u14 14) u38 38),Z1469,Z1469⟩,⟨Z2332,Z5274,Z2332,Z2332⟩,⟨Z3373,(R (R Z5717 u38 38) u107 107),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z817 1),(R Z4514 u38 38),Z7541,(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),(R (R Z5010 u14 14) u38 38),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),(R Z5462 u38 38),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3689,(R Z5808 u107 107),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3935,Z6797,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1087,(R (R Z4758 u76 76) u84 84),(R (R Z7830 u52 52) u116 116),Z1087⟩,⟨Z1965,(R Z5124 u84 84),Z1965,Z1965⟩,⟨(R Z2850 u63 63),Z5562,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4132 u84 84),(R (R Z7186 u52 52) u116 116),(R u7 Z341 7)⟩,⟨Z1235,(R (R Z4859 u76 76) u107 107),Z1235,Z1235⟩,⟨(R u121 Z2117 121),Z5222,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),Z5644,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z680,Z4362,(R (R Z7432 u52 52) u116 116),Z680⟩,⟨Z1553,(R Z4958 u14 14),Z1553,Z1553⟩,⟨(R u126 Z2384 126),Z5294,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3469,(R Z5736 u38 38),Z3469,Z3469⟩⟩,⟨⟨Z876,(R Z4556 u107 107),(R (R Z7586 u52 52) u116 116),Z876⟩,⟨Z1749,(R Z5029 u14 14),Z1749,Z1749⟩,⟨(R (R Z2608 u116 116) u122 122),Z5484,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3735,Z5832,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z3999 u76 76),(R (R Z6837 u52 52) u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1123 u94 94),(R Z4777 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1995 7),(R (R Z5142 u38 38) u84 84),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2874,Z5584,Z2874,Z2874⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4172 u84 84),Z7219,(R u74 (R u65 Z415 65) 74)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z4881 u76 76),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u108 (R u74 Z2175 74) 108),Z5239,(R u108 (R u74 Z2175 74) 108),(R u108 (R u74 Z2175 74) 108)⟩,⟨(R u62 Z3183 62),Z5666,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4425 u38 38),Z7468,(R u71 Z736 71)⟩,⟨(R u127 Z1594 127),(R Z4975 u14 14),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2431,(R Z5422 u107 107),Z2431,Z2431⟩,⟨Z3534,Z5761,Z3534,Z3534⟩⟩,⟨⟨Z930,(R Z4614 u107 107),(R (R Z7632 u52 52) u116 116),Z930⟩,⟨Z1787,(R Z5051 u14 14),Z1787,Z1787⟩,⟨Z2659,Z5504,Z2659,Z2659⟩,⟨Z3778,Z5860,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R (R Z6443 u52 52) u116 116),(R u65 Z25 65)⟩,⟨Z1028,Z4702,(R (R Z7730 u52 52) u116 116),Z1028⟩,⟨(R u108 Z1859 108),(R (R Z5091 u38 38) u84 84),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2766 u125 125),Z5528,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z295,(R (R Z4050 u14 14) u84 84),(R Z6907 u28 28),Z295⟩,⟨(R u71 Z1169 71),(R Z4820 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2061,(R Z5167 u84 84),Z2061,Z2061⟩,⟨(R u57 Z2939 57),Z5609,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z503,Z4228,(R (R Z7270 u52 52) u116 116),Z503⟩,⟨Z1391,(R (R Z4911 u14 14) u84 84),Z1391,Z1391⟩,⟨Z2297,(R Z5261 u38 38),Z2297,Z2297⟩,⟨Z3327,Z5700,Z3327,Z3327⟩⟩,⟨⟨Z788,(R Z4478 u107 107),Z7514,Z788⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z4997 u14 14),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u108 Z2491 108),Z5448,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3618,(R Z5789 u107 107),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,Z6757,(R u65 Z62 65)⟩,⟨Z1072,(R (R Z4743 u14 14) u76 76),(R (R (R Z7766 u28 28) u52 52) u116 116),Z1072⟩,⟨Z1919,(R Z5109 u84 84),Z1919,Z1919⟩,⟨(R u126 Z2809 126),Z5546,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4084 u14 14),(R Z6982 u28 28),(R u71 Z329 71)⟩,⟨Z1212,(R Z4844 u76 76),Z1212,Z1212⟩,⟨Z2080,Z5208,Z2080,Z2080⟩,⟨(R u62 (R u57 Z2966 57) 62),Z5628,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z629,(R Z4336 u107 107),(R (R Z7381 u52 52) u116 116),Z629⟩,⟨Z1485,(R Z4930 u14 14),Z1485,Z1485⟩,⟨(R Z2342 u125 125),(R Z5279 u107 107),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3384,(R (R Z5722 u38 38) u107 107),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z840 65),(R Z4524 u38 38),(R (R Z7550 u52 52) u116 116),(R u65 Z840 65)⟩,⟨(R u65 Z1704 65),(R Z5015 u14 14),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),Z5468,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3706,(R Z5814 u107 107),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3974 u14 14) u76 76),(R (R Z6804 u52 52) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1100,(R (R Z4763 u76 76) u84 84),Z1100,Z1100⟩,⟨Z1971,(R (R Z5129 u84 84) u107 107),Z1971,Z1971⟩,⟨Z2854,Z5567,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z362 71),(R Z4140 u84 84),Z7195,(R u71 Z362 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z4863 u76 76),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2131 u107 107),(R Z5226 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3071,Z5650,Z3071,Z3071⟩⟩,⟨⟨(R u74 Z691 74),Z4384,(R Z7445 u28 28),(R u74 Z691 74)⟩,⟨Z1558,(R Z4962 u14 14),Z1558,Z1558⟩,⟨(R u126 Z2391 126),Z5300,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3500,(R Z5743 u38 38),Z3500,Z3500⟩⟩,⟨⟨(R Z885 u26 26),Z4564,Z7597,(R Z885 u26 26)⟩,⟨Z1755,(R Z5034 u14 14),Z1755,Z1755⟩,⟨Z2613,Z5489,Z2613,Z2613⟩,⟨Z3750,Z5839,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4010 u76 76),(R Z6845 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1128 u94 94),(R Z4782 u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2013 71),(R (R Z5146 u38 38) u84 84),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2899 u52 52) u64 64),Z5590,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4182 u84 84),(R (R Z7236 u52 52) u116 116),(R u65 Z424 65)⟩,⟨Z1355,(R Z4889 u76 76),Z1355,Z1355⟩,⟨Z2207,Z5243,Z2207,Z2207⟩,⟨(R u62 Z3193 62),(R Z5674 u107 107),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z745 71),Z4432,(R (R Z7481 u52 52) u116 116),(R u71 Z745 71)⟩,⟨Z1600,(R (R Z4980 u14 14) u38 38),Z1600,Z1600⟩,⟨(R u127 Z2443 127),Z5428,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3574,Z5765,Z3574,Z3574⟩⟩,⟨⟨Z961,Z4644,(R Z7646 u28 28),Z961⟩,⟨Z1794,(R Z5059 u84 84),Z1794,Z1794⟩,⟨(R Z2663 u116 116),Z5511,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3784,(R (R Z6021 u52 52) u116 116),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3833,Z6503,(R u65 Z29 65)⟩,⟨Z1044,Z4716,(R Z7741 u28 28),Z1044⟩,⟨(R Z1893 u38 38),(R Z5096 u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2771 u125 125),(R (R Z5533 u38 38) u107 107),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4062 u14 14),Z6921,(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),(R Z4824 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2068,(R Z5172 u84 84),Z2068,Z2068⟩,⟨(R u57 Z2943 57),Z5613,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4246,(R (R Z7285 u52 52) u116 116),(R (R Z543 u76 76) u107 107)⟩,⟨(R u90 Z1424 90),(R (R Z4915 u14 14) u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2316,(R Z5265 u38 38),Z2316,Z2316⟩,⟨Z3337,(R (R Z5708 u38 38) u107 107),Z3337,Z3337⟩⟩,⟨⟨Z800,Z4486,Z7521,Z800⟩,⟨(R u1 Z1668 1),(R (R Z5002 u14 14) u38 38),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2507,(R Z5454 u38 38),Z2507,Z2507⟩,⟨Z3635,(R Z5793 u107 107),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3873,Z6780,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1076,(R (R Z4747 u14 14) u76 76),(R (R Z7789 u52 52) u116 116),Z1076⟩,⟨Z1951,(R Z5115 u84 84),Z1951,Z1951⟩,⟨(R u126 Z2816 126),(R Z5551 u107 107),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4094 u14 14),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u71 Z333 71)⟩,⟨Z1224,(R (R (R Z4850 u38 38) u76 76) u107 107),Z1224,Z1224⟩,⟨(R u57 Z2086 57),Z5212,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3020 57),Z5633,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z641,Z4344,Z7411,Z641⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z4934 u14 14),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2347 u125 125),(R Z5283 u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3390,(R Z5727 u38 38),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z849 65),(R Z4528 u38 38),(R (R Z7566 u52 52) u116 116),(R u65 Z849 65)⟩,⟨Z1726,(R Z5019 u14 14),Z1726,Z1726⟩,⟨Z2560,(R Z5473 u107 107),Z2560,Z2560⟩,⟨Z3712,Z5820,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z155,(R (R Z3979 u76 76) u84 84),Z6810,Z155⟩,⟨Z1106,(R Z4769 u76 76),Z1106,Z1106⟩,⟨Z1975,(R Z5133 u84 84),Z1975,Z1975⟩,⟨Z2858,Z5572,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z366 71),(R Z4152 u84 84),Z7204,(R u71 Z366 71)⟩,⟨(R u121 Z1276 121),(R (R Z4869 u76 76) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2159 u10 10) u44 44),Z5230,(R (R Z2159 u10 10) u44 44),(R (R Z2159 u10 10) u44 44)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z5656 u38 38),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4394,(R Z7450 u28 28),(R u7 Z710 7)⟩,⟨Z1580,(R Z4967 u14 14),Z1580,Z1580⟩,⟨Z2401,Z5305,Z2401,Z2401⟩,⟨Z3512,(R Z5748 u38 38),Z3512,Z3512⟩⟩,⟨⟨(R u90 Z907 90),Z4582,(R (R Z7610 u52 52) u116 116),(R u90 Z907 90)⟩,⟨Z1762,(R Z5039 u14 14),Z1762,Z1762⟩,⟨(R Z2635 u52 52),Z5494,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3758,Z5845,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4022 u76 76),Z6856,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R Z4806 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),(R Z5151 u84 84),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2904 u52 52) u64 64),Z5595,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4200,(R Z7248 u28 28),(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),(R Z4894 u76 76),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2214 u44 44),Z5248,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3254 127),Z5681,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u71 Z751 71),Z4442,(R Z7491 u28 28),(R u71 Z751 71)⟩,⟨Z1620,(R Z4984 u14 14),Z1620,Z1620⟩,⟨Z2469,Z5433,Z2469,Z2469⟩,⟨Z3591,Z5770,Z3591,Z3591⟩⟩,⟨⟨(R Z968 u84 84),Z4657,(R Z7688 u28 28),(R Z968 u84 84)⟩,⟨(R Z1816 u107 107),(R Z5063 u84 84),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2735,Z5515,Z2735,Z2735⟩,⟨Z3792,(R Z6195 u28 28),Z3792,Z3792⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3808,Z6307,(R u1 Z18 1)⟩,⟨Z982,Z4668,(R Z7696 u28 28),Z982⟩,⟨Z1825,(R Z5068 u84 84),Z1825,Z1825⟩,⟨Z2748,(R Z5521 u38 38),Z2748,Z2748⟩⟩,⟨⟨Z287,(R Z4028 u76 76),(R (R Z6876 u52 52) u116 116),Z287⟩,⟨(R u7 Z1148 7),(R Z4811 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2052 u38 38),(R (R Z5157 u84 84) u107 107),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z5601 u38 38),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4214,(R (R (R Z7255 u28 28) u52 52) u116 116),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1372,(R Z4901 u76 76),Z1372,Z1372⟩,⟨(R u108 (R Z2289 u107 107) 108),Z5253,(R u108 (R Z2289 u107 107) 108),(R u108 (R Z2289 u107 107) 108)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z5687,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z777,Z4456,Z7496,Z777⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z4989 u14 14),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R Z2480 u44 44) u64 64),Z5439,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3598,Z5776,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3841,(R (R (R Z6563 u28 28) u52 52) u116 116),(R u65 Z34 65)⟩,⟨Z1054,(R (R Z4736 u14 14) u76 76),(R Z7751 u28 28),Z1054⟩,⟨Z1902,(R Z5102 u84 84),Z1902,Z1902⟩,⟨(R u62 Z2783 62),(R Z5538 u38 38),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4072 u14 14),(R (R Z6957 u52 52) u116 116),(R u71 Z321 71)⟩,⟨Z1197,(R Z4832 u76 76),Z1197,Z1197⟩,⟨Z2073,(R Z5179 u84 84),Z2073,Z2073⟩,⟨(R u121 Z2955 121),(R Z5619 u107 107),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4322,Z7309,(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨Z1449,(R Z4923 u14 14),Z1449,Z1449⟩,⟨Z2323,Z5271,Z2323,Z2323⟩,⟨Z3353,(R Z5713 u38 38),Z3353,Z3353⟩⟩,⟨⟨(R Z809 u76 76),Z4502,Z7534,(R Z809 u76 76)⟩,⟨(R u65 Z1692 65),(R (R Z5007 u14 14) u38 38),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2524 57),(R Z5459 u38 38),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3651,(R Z5804 u107 107),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,Z6794,(R u65 Z71 65)⟩,⟨Z1081,(R (R Z4755 u76 76) u84 84),(R (R Z7815 u52 52) u116 116),Z1081⟩,⟨Z1959,(R Z5120 u84 84),Z1959,Z1959⟩,⟨Z2828,(R Z5557 u107 107),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z338 7),(R Z4116 u14 14),Z7173,(R u7 Z338 7)⟩,⟨Z1232,(R (R Z4855 u38 38) u76 76),Z1232,Z1232⟩,⟨(R u57 Z2099 57),Z5218,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3034 57),Z5639,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z650,Z4356,Z7418,Z650⟩,⟨(R u62 Z1509 62),(R (R Z4955 u14 14) u38 38),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2377 126),Z5290,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3439,(R Z5733 u38 38),Z3439,Z3439⟩⟩,⟨⟨Z859,(R Z4546 u38 38),Z7581,Z859⟩,⟨Z1741,(R (R Z5025 u14 14) u107 107),Z1741,Z1741⟩,⟨Z2593,(R Z5479 u107 107),Z2593,Z2593⟩,⟨Z3719,Z5826,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z3994 u76 76),(R (R Z6816 u52 52) u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨Z1115,(R Z4774 u76 76),Z1115,Z1115⟩,⟨(R u7 Z1987 7),(R (R (R Z5139 u38 38) u84 84) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z2866 127),Z5579,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z386,(R Z4166 u84 84),Z7215,Z386⟩,⟨(R u90 (R u74 Z1317 74) 90),(R Z4877 u76 76),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨Z2167,(R Z5236 u38 38),Z2167,Z2167⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z5661 u38 38),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z722 7),Z4414,Z7463,(R u7 Z722 7)⟩,⟨(R u127 Z1588 127),(R Z4972 u14 14),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2426 u63 63),Z5419,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3527,(R Z5757 u107 107),Z3527,Z3527⟩⟩,⟨⟨Z917,(R Z4602 u107 107),Z7624,Z917⟩,⟨Z1773,(R Z5045 u14 14),Z1773,Z1773⟩,⟨Z2656,Z5500,Z2656,Z2656⟩,⟨Z3764,Z5855,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,Z6407,(R u65 Z22 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z4688,(R (R Z7716 u52 52) u116 116),(R (R Z996 u28 28) u52 52)⟩,⟨Z1851,(R Z5088 u84 84),Z1851,Z1851⟩,⟨Z2758,Z5525,Z2758,Z2758⟩⟩,⟨⟨Z292,(R Z4038 u76 76),Z6904,Z292⟩,⟨(R u71 Z1163 71),(R Z4816 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2057,(R (R Z5163 u84 84) u107 107),Z2057,Z2057⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z5605 u38 38),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z496,Z4222,Z7265,Z496⟩,⟨Z1388,(R (R Z4908 u14 14) u84 84),Z1388,Z1388⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),(R Z5258 u38 38),(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,⟨Z3317,Z5695,Z3317,Z3317⟩⟩,⟨⟨(R Z781 u14 14),(R Z4470 u38 38),(R (R Z7510 u52 52) u116 116),(R Z781 u14 14)⟩,⟨Z1649,(R Z4994 u14 14),Z1649,Z1649⟩,⟨(R u108 Z2485 108),Z5444,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3615,Z5783,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R (R Z6729 u52 52) u116 116),(R u1 Z41 1)⟩,⟨Z1064,(R (R (R Z4740 u14 14) u38 38) u76 76),(R (R (R Z7757 u28 28) u52 52) u116 116),Z1064⟩,⟨Z1909,(R (R Z5106 u84 84) u107 107),Z1909,Z1909⟩,⟨(R u126 Z2803 126),Z5543,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4076 u14 14),(R (R Z6969 u52 52) u116 116),(R u71 Z326 71)⟩,⟨Z1202,(R (R Z4838 u38 38) u76 76),Z1202,Z1202⟩,⟨Z2077,(R Z5187 u84 84),Z2077,Z2077⟩,⟨(R u121 Z2962 121),(R Z5623 u107 107),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4330,Z7334,(R Z621 u14 14)⟩,⟨Z1470,(R Z4927 u14 14),Z1470,Z1470⟩,⟨Z2334,Z5275,Z2334,Z2334⟩,⟨Z3375,(R (R Z5718 u38 38) u107 107),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z823 1),(R Z4516 u38 38),(R (R Z7544 u52 52) u116 116),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),(R (R Z5012 u14 14) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),Z5465,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3690,(R Z5809 u107 107),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3939 u107 107),Z6798,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R (R (R Z4759 u76 76) u84 84) u107 107),(R (R Z7846 u52 52) u116 116),Z1088⟩,⟨Z1966,(R Z5125 u84 84),Z1966,Z1966⟩,⟨(R Z2851 u63 63),Z5563,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4136 u84 84),(R Z7192 u28 28),(R u7 Z343 7)⟩,⟨(R u57 Z1248 57),(R Z4860 u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2119 121),Z5223,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z5645,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u74 Z683 74),Z4364,(R Z7434 u28 28),(R u74 Z683 74)⟩,⟨Z1554,(R Z4959 u14 14),Z1554,Z1554⟩,⟨(R u126 Z2386 126),Z5295,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3471,(R Z5739 u38 38),Z3471,Z3471⟩⟩,⟨⟨Z877,Z4558,(R Z7590 u28 28),Z877⟩,⟨Z1750,(R Z5030 u14 14),Z1750,Z1750⟩,⟨(R (R Z2610 u116 116) u122 122),Z5485,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3737,Z5833,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4002 u76 76),(R Z6839 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1124 u94 94),(R Z4778 u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2007 71),(R (R Z5143 u38 38) u84 84),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2878,(R Z5587 u38 38),Z2878,Z2878⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4176 u84 84),(R (R Z7225 u52 52) u116 116),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1341,(R Z4883 u76 76),Z1341,Z1341⟩,⟨(R u108 (R u74 Z2177 74) 108),Z5240,(R u108 (R u74 Z2177 74) 108),(R u108 (R u74 Z2177 74) 108)⟩,⟨(R u62 Z3190 62),Z5668,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4426 u38 38),Z7469,(R u71 Z739 71)⟩,⟨(R u127 Z1595 127),(R Z4976 u14 14),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 Z2435 127),Z5424,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3545,Z5762,Z3545,Z3545⟩⟩,⟨⟨Z938,Z4634,(R Z7633 u28 28),Z938⟩,⟨Z1788,(R Z5052 u14 14),Z1788,Z1788⟩,⟨(R Z2660 u116 116),Z5506,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3780,Z5864,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R Z6455 u28 28),(R u65 Z26 65)⟩,⟨Z1032,Z4704,(R (R Z7732 u52 52) u116 116),Z1032⟩,⟨(R u108 Z1862 108),(R Z5092 u84 84),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2767 u125 125),Z5529,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z296,(R (R Z4052 u14 14) u84 84),(R (R Z6915 u52 52) u116 116),Z296⟩,⟨(R u71 Z1171 71),(R Z4821 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2062,(R Z5168 u84 84),Z2062,Z2062⟩,⟨(R u57 Z2940 57),Z5610,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z519,Z4230,Z7273,Z519⟩,⟨Z1392,(R (R (R Z4912 u14 14) u84 84) u107 107),Z1392,Z1392⟩,⟨Z2300,(R Z5262 u38 38),Z2300,Z2300⟩,⟨Z3328,Z5702,Z3328,Z3328⟩⟩,⟨⟨Z794,Z4481,Z7515,Z794⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z4998 u14 14),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u108 Z2493 108),Z5450,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3619,(R Z5790 u107 107),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3864,(R (R Z6762 u52 52) u116 116),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1073,(R (R Z4744 u14 14) u76 76),(R (R (R Z7768 u28 28) u52 52) u116 116),Z1073⟩,⟨Z1920,(R Z5111 u84 84),Z1920,Z1920⟩,⟨(R u126 Z2812 126),Z5547,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4086 u14 14) u107 107),Z6983,(R u71 Z330 71)⟩,⟨Z1217,(R Z4845 u76 76),Z1217,Z1217⟩,⟨Z2081,Z5209,Z2081,Z2081⟩,⟨(R u62 (R u57 Z2970 57) 62),Z5629,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z631,Z4338,Z7398,Z631⟩,⟨Z1487,(R Z4931 u14 14),Z1487,Z1487⟩,⟨(R Z2344 u125 125),(R Z5280 u107 107),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3385,(R (R Z5723 u38 38) u107 107),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z843 65),(R Z4525 u38 38),(R (R Z7555 u52 52) u116 116),(R u65 Z843 65)⟩,⟨Z1706,(R Z5016 u14 14),Z1706,Z1706⟩,⟨(R u121 Z2550 121),Z5469,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3707,Z5817,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3976 u14 14) u76 76),Z6805,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1102,(R (R Z4764 u76 76) u84 84),Z1102,Z1102⟩,⟨Z1972,(R Z5130 u84 84),Z1972,Z1972⟩,⟨Z2855,Z5568,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z363 71),(R Z4142 u84 84),(R (R Z7200 u52 52) u116 116),(R u71 Z363 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4864 u76 76),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2136,Z5227,Z2136,Z2136⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z5653 u38 38),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u74 Z696 74),(R Z4386 u107 107),(R Z7446 u28 28),(R u74 Z696 74)⟩,⟨Z1559,(R Z4963 u14 14),Z1559,Z1559⟩,⟨(R u126 Z2393 126),Z5301,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3501,(R Z5744 u38 38),Z3501,Z3501⟩⟩,⟨⟨(R u90 Z895 90),Z4566,(R (R Z7603 u52 52) u116 116),(R u90 Z895 90)⟩,⟨Z1759,(R Z5036 u14 14),Z1759,Z1759⟩,⟨Z2625,Z5490,Z2625,Z2625⟩,⟨Z3753,Z5840,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4012 u76 76),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R Z4800 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),(R (R Z5148 u84 84) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2900 u52 52) u64 64),Z5591,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4184 u84 84),(R Z7238 u28 28),(R u65 Z427 65)⟩,⟨Z1358,(R Z4890 u76 76),Z1358,Z1358⟩,⟨(R Z2210 u44 44),Z5244,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z5676 u107 107),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4434 u107 107),(R (R Z7486 u52 52) u116 116),(R u71 Z746 71)⟩,⟨Z1606,(R Z4981 u14 14),Z1606,Z1606⟩,⟨(R Z2449 u107 107),Z5429,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3575,Z5766,Z3575,Z3575⟩⟩,⟨⟨(R Z964 u84 84),Z4650,(R Z7647 u28 28),(R Z964 u84 84)⟩,⟨Z1797,(R Z5060 u84 84),Z1797,Z1797⟩,⟨(R Z2664 u116 116),(R Z5512 u107 107),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3786,(R (R Z6023 u52 52) u116 116),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3835,(R (R Z6525 u52 52) u116 116),(R u65 Z30 65)⟩,⟨Z1046,Z4722,(R Z7743 u28 28),Z1046⟩,⟨(R Z1894 u38 38),(R Z5097 u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2772,(R Z5534 u38 38),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z317 7),(R Z4063 u14 14),Z6933,(R u7 Z317 7)⟩,⟨Z1182,(R Z4826 u76 76),Z1182,Z1182⟩,⟨Z2069,(R Z5173 u84 84),Z2069,Z2069⟩,⟨(R u57 Z2944 57),Z5614,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4248,(R (R Z7290 u52 52) u116 116),(R (R Z544 u76 76) u107 107)⟩,⟨Z1427,(R (R Z4917 u14 14) u84 84),Z1427,Z1427⟩,⟨Z2318,(R Z5266 u38 38),Z2318,Z2318⟩,⟨Z3339,(R Z5709 u38 38),Z3339,Z3339⟩⟩,⟨⟨Z804,Z4488,(R Z7523 u28 28),Z804⟩,⟨(R u1 Z1672 1),(R (R (R Z5003 u14 14) u38 38) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),(R (R Z5455 u38 38) u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3641,(R Z5794 u107 107),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,Z6782,(R u65 Z67 65)⟩,⟨Z1077,(R (R Z4748 u14 14) u76 76),Z7800,Z1077⟩,⟨Z1952,(R (R Z5116 u38 38) u84 84),Z1952,Z1952⟩,⟨(R u126 Z2818 126),(R Z5552 u107 107),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z334,(R Z4096 u14 14),(R Z7000 u28 28),Z334⟩,⟨Z1228,(R (R Z4851 u38 38) u76 76),Z1228,Z1228⟩,⟨(R u57 Z2089 57),(R Z5213 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3021 57),Z5634,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z644,Z4346,Z7412,Z644⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z4935 u14 14),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2348,Z5285,Z2348,Z2348⟩,⟨Z3425,(R Z5728 u38 38),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z851 65),(R Z4530 u38 38),Z7567,(R u65 Z851 65)⟩,⟨(R Z1734 u38 38),(R (R Z5021 u14 14) u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2581 u52 52),(R Z5474 u107 107),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3713,Z5821,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z161,(R Z3982 u76 76),Z6811,Z161⟩,⟨Z1108,(R Z4770 u76 76),Z1108,Z1108⟩,⟨Z1976,(R Z5134 u84 84),Z1976,Z1976⟩,⟨(R u127 Z2859 127),Z5573,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4154 u84 84) u107 107),Z7206,(R u71 Z367 71)⟩,⟨(R u121 Z1277 121),(R (R Z4870 u76 76) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2160 u10 10) u44 44),Z5231,(R (R Z2160 u10 10) u44 44),(R (R Z2160 u10 10) u44 44)⟩,⟨(R u108 Z3107 108),(R Z5657 u38 38),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u7 Z713 7),Z4396,(R (R (R Z7451 u28 28) u52 52) u116 116),(R u7 Z713 7)⟩,⟨Z1581,(R (R Z4968 u14 14) u38 38),Z1581,Z1581⟩,⟨Z2402,Z5307,Z2402,Z2402⟩,⟨Z3515,(R Z5750 u38 38),Z3515,Z3515⟩⟩,⟨⟨(R u90 Z908 90),Z4584,Z7611,(R u90 Z908 90)⟩,⟨Z1763,(R Z5040 u14 14),Z1763,Z1763⟩,⟨(R Z2637 u52 52),Z5495,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3759,Z5847,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4024 u76 76),Z6860,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),(R Z4807 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),(R Z5152 u84 84),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2907,Z5596,Z2907,Z2907⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4202,(R Z7249 u28 28),(R u90 (R u74 Z472 74) 90)⟩,⟨(R Z1364 u28 28),(R Z4895 u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2279 108),(R Z5249 u107 107),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u127 Z3255 127),Z5682,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z754,Z4446,Z7492,Z754⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z4985 u14 14),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z5434 u107 107),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3593,Z5771,Z3593,Z3593⟩⟩,⟨⟨Z969,Z4658,(R Z7689 u28 28),Z969⟩,⟨(R Z1817 u107 107),(R (R Z5064 u84 84) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2740,Z5516,Z2740,Z2740⟩,⟨Z3801,Z6203,Z3801,Z3801⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39440 ok39440)
