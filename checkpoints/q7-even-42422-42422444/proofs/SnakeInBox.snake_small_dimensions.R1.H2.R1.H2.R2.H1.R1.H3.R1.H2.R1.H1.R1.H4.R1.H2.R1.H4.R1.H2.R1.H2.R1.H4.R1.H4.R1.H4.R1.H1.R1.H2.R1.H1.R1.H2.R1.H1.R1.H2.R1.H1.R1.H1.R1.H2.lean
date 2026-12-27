import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s12855 : Store4 := (node (node (node (node (node (lf 1106053) (lf 450613) (lf 3473717) (lf 9150593966940080570422)) (node (lf 12013723795) (lf 48933703852103) (lf 7084360458003596869660) (lf 116554273030216)) (node (lf 1008894837821505680) (lf 6510288983) (lf 92366090862632) (lf 1117018059967332442)) (node (lf 102266259726498) (lf 15503777959) (lf 918833286070501428) (lf 7674566193072293806102))) (node (node (lf 10000375941) (lf 1414164371814629418) (lf 3359083) (lf 963872580879171642)) (node (lf 954862087519248516) (lf 1671371) (lf 7896071240443822080028) (lf 1080989262411497544)) (node (lf 99517413499043) (lf 136354006221012) (lf 9150395803058917769260) (lf 5534689829625983565832)) (node (lf 35737416605737) (lf 66528037642313) (lf 1008905279691817012) (lf 747687705076613156))) (node (node (lf 112710479126669) (lf 15235326147) (lf 819747500218302504) (lf 918839883140268096)) (node (lf 729097) (lf 123709085556881) (lf 1080949679992815644) (lf 9150611993433217990732)) (node (lf 8412526040113757855876) (lf 1761439) (lf 9150611975841031946284) (lf 738665112659066888)) (node (lf 8855234388183685070992) (lf 16108011694) (lf 8486367065097252634678) (lf 972885278631592004))) (node (node (lf 1187857) (lf 1026937276964839618) (lf 136348502523976) (lf 1080969471202115648)) (node (lf 87971467575436) (lf 1098997070630109380) (lf 819747495990444072) (lf 1117009263874359380)) (node (lf 57727649128457) (lf 1876069) (lf 8265006135112823734324) (lf 666609714825691148)) (node (lf 1482805) (lf 2007253) (lf 954863182601158710) (lf 1482805)))) (node (node (node (lf 1204359) (lf 450601) (lf 3547567) (lf 9150611981338590085174)) (node (lf 7748434236364146507923) (lf 48933166964745) (lf 8264952078723155656732) (lf 117653784674376)) (node (lf 11208532131) (lf 53332287332425) (lf 963862685274521640) (lf 1117024657037197402)) (node (lf 130303739076749) (lf 57731273498697) (lf 8265096207105371308084) (lf 747680008495218710))) (node (node (lf 13221666949) (lf 12550750362) (lf 3441009) (lf 9150593969139103825978)) (node (lf 963857191810515078) (lf 130305886822541) (lf 9150449837458353291292) (lf 131948912394312)) (node (lf 95119098552453) (lf 794715) (lf 1080958476085690412) (lf 5903633718300100444168)) (node (lf 97318524526761) (lf 199018786078762) (lf 9150611980239078457396) (lf 7969876238833885413418))) (node (node (lf 112711552966797) (lf 15235375299) (lf 1116991672695062580) (lf 8265096213702441074752)) (node (lf 102814874558611) (lf 131955422757008) (lf 9150666010240467468316) (lf 9150548947436481200212)) (node (lf 8486285992611741450374) (lf 123709622460577) (lf 7822239241346715402292) (lf 792708308187611144)) (node (lf 1466419) (lf 1657386792259289136) (lf 963870381587365942) (lf 972891875701358672))) (node (node (lf 14026940557) (lf 8412670172895966150788) (lf 1080981567373705302) (lf 8486529200181396406336)) (node (lf 10805829783) (lf 12618104419557713788950) (lf 837761894499958824) (lf 1080981565830021206)) (node (lf 97318121824393) (lf 1603338648727093284) (lf 8855301945472603127860) (lf 936825695286984716)) (node (lf 1098977826827436180) (lf 8121147447) (lf 8855392018564662329398) (lf 1098977826827436180)))) (node (node (node (lf 1597587) (lf 8120705077) (lf 3514795) (lf 7822284280641524072506)) (node (lf 117110136283283) (lf 44535120437257) (lf 7084369465202851627036) (lf 125351037190216)) (node (lf 11476983971) (lf 66526963769417) (lf 9150593959243499175976) (lf 1117015860944126048)) (node (lf 1062946280693858444) (lf 66527500755017) (lf 963869282344288308) (lf 7305793441184017317910))) (node (node (lf 1122439) (lf 1581232) (lf 3506547) (lf 954868679756546112)) (node (lf 270359) (lf 1062962225558880396) (lf 1008892084880998428) (lf 8265096220299510841420)) (node (lf 125905424130181) (lf 794709) (lf 8265096202707324796972) (lf 7305586267904576503816)) (node (lf 97318390276241) (lf 16175177901) (lf 9150666023434607001652) (lf 882802290967740464))) (node (node (lf 918828892453707908) (lf 55530505183301) (lf 963870384875814966) (lf 9150539929242110165056)) (node (lf 102265185853586) (lf 6107619411) (lf 7084360464600666636328) (lf 1117009263874228308)) (node (lf 2751782949) (lf 7181475939) (lf 9150404814656219037748) (lf 7969876220142187741192)) (node (lf 12550840499) (lf 1666396739890462770) (lf 1080963973643829302) (lf 12550840499))) (node (node (lf 11879587985) (lf 127008023044291) (lf 1080989263955099748) (lf 1116998268758081600)) (node (lf 1302679) (lf 14430036119) (lf 864783493472190504) (lf 8855473100950141190230)) (node (lf 92919873962120) (lf 1099008066820260036) (lf 963869282075738164) (lf 7969669061156398088212)) (node (lf 3691307031) (lf 1693419988264484952) (lf 8486466144289054965814) (lf 3691307031)))) (node (node (node (lf 9463472261) (lf 532521) (lf 3457381) (lf 9150503897146556252218)) (node (lf 117110136283269) (lf 57730333810761) (lf 9150422815860589019164) (lf 136347495645256)) (node (lf 1351717) (lf 136903762043093) (lf 8855473075661373751336) (lf 9150666049822886068324)) (node (lf 11745452199) (lf 62129454227497) (lf 1026919677798596660) (lf 6493974574551758274586))) (node (node (lf 79791760605864921497911300) (lf 5033746499) (lf 3473785) (lf 1026926274868215872)) (node (lf 172041) (lf 53331750395977) (lf 9150503880653881835548) (lf 1008918473160212556)) (node (lf 6641602578041397330052) (lf 696349) (lf 1008900880974168108) (lf 7305631303900850290696)) (node (lf 132504104607913) (lf 1080994217999302828) (lf 7896071254737473241142) (lf 7969885260326791331908))) (node (node (lf 1302663) (lf 125908377182403) (lf 100064618692662) (lf 9150548936441364922432)) (node (lf 18143888187405) (lf 14430134467) (lf 8486313014205142695976) (lf 1026937270387376212)) (node (lf 2751766537) (lf 15369789603) (lf 7527136372163099492404) (lf 891787499989942280)) (node (lf 12282388643) (lf 1728691) (lf 8412634131997808754742) (lf 12282388643))) (node (node (lf 10403094675) (lf 44535120453701) (lf 1117024658043895920) (lf 1008918473160097864)) (node (lf 123705863954589) (lf 48934106603593) (lf 9150449844055423057960) (lf 1035951066443415642)) (node (lf 58827831877675) (lf 1099008066820014244) (lf 1035926877187407924) (lf 81370840285204)) (node (lf 100617260679318) (lf 3482023) (lf 1026920777310224438) (lf 100617260679318))))) (node (node (node (node (lf 1204357) (lf 8120623157) (lf 3359035) (lf 8486529194683838267446)) (node (lf 14161207443) (lf 57729796874311) (lf 7527082315773431414812) (lf 1008922871206674504)) (node (lf 1008911880453079196) (lf 66526426882121) (lf 1080956277062434856) (lf 126450951569498)) (node (lf 26941055131661) (lf 127008761233574) (lf 8265060178308352278580) (lf 7969714098252183502870))) (node (node (lf 11074117765) (lf 1414162721943142426) (lf 3391851) (lf 8855401027962940342330)) (node (lf 5838921751) (lf 1663170) (lf 864776896402423836) (lf 1117018059967332424)) (node (lf 125905692565667) (lf 136354476007638) (lf 8412535047308448284716) (lf 5903624711100845686792)) (node (lf 62125695672361) (lf 66528037642281) (lf 8855446060660679245876) (lf 792724800862027814))) (node (node (lf 112711552868493) (lf 14161600707) (lf 1116985075625295912) (lf 8855355995265201438784)) (node (lf 1269787) (lf 132505178579089) (lf 1116978477548650524) (lf 1117004865827848268)) (node (lf 100617059377319) (lf 15034138782) (lf 9150666019036560490540) (lf 6494001586253917896712)) (node (lf 8855301943827497320592) (lf 1974385) (lf 864791191127326774) (lf 7969930297422576746566))) (node (node (lf 9731940489) (lf 954875284410613892) (lf 1117004866834595916) (lf 1116998268757950528)) (node (lf 86321998758028) (lf 1098997070630109332) (lf 8412535045109425029160) (lf 9150666041026793046100)) (node (lf 7046766601) (lf 1603338648727339076) (lf 8412580087702768582708) (lf 693631312589963276)) (node (lf 1387137825643986964) (lf 2007221) (lf 8265096208204882935862) (lf 1387137825643986964)))) (node (node (node (lf 1335431) (lf 8120623145) (lf 3162439) (lf 8855473083357955145782)) (node (lf 1220629) (lf 57729259986953) (lf 8412526031313100505116) (lf 1008923970718318664)) (node (lf 11476967587) (lf 66526963769429) (lf 1008898681950912552) (lf 9150612004428334268512)) (node (lf 792728653582860428) (lf 66528037642343) (lf 8412670159695316156468) (lf 891795194289569814))) (node (node (lf 13221798021) (lf 35738356244535) (lf 3457393) (lf 9150611983537613340730)) (node (lf 963870386419851398) (lf 1062963875027697860) (lf 918820090991411228) (lf 136347495776328)) (node (lf 125905692598437) (lf 745557) (lf 1116987273641525292) (lf 6124994647185017716744)) (node (lf 132503030849705) (lf 1630361895557480490) (lf 8855473082258443518004) (lf 7969885246033140170794))) (node (node (lf 774704907479523460) (lf 8338874188302428700867) (lf 864791193073483830) (lf 8412670166292385923136)) (node (lf 86871888846994) (lf 131956429430928) (lf 774711499716657192) (lf 1008922871206723668)) (node (lf 8486322024707362447494) (lf 123709555343520) (lf 819754094268170292) (lf 74773770518536)) (node (lf 3959857203) (lf 132506990543024) (lf 100061598515254) (lf 3959857203))) (node (node (lf 10805715081) (lf 1026937276964839556) (lf 1117010364392734806) (lf 9150611986836148224064)) (node (lf 1319071) (lf 103367511405016791359471638) (lf 8855274917277769089064) (lf 1117010363385856086)) (node (lf 97318121808009) (lf 130307497681093) (lf 9150449850652492824628) (lf 5903633724897170210836)) (node (lf 134152566636692) (lf 7986798679) (lf 9150539923744552026166) (lf 134152566636692)))) (node (node (node (lf 1597603) (lf 434217) (lf 3375461) (lf 9150449853951027707962)) (node (lf 99516339626117) (lf 57730333745221) (lf 7822239228152575868956) (lf 126450683035720)) (node (lf 15235080355) (lf 8120967257) (lf 8486529186987256873000) (lf 8855473108646722584676)) (node (lf 11879702699) (lf 66527500754985) (lf 8265105214304626065460) (lf 7674728322658879438870))) (node (node (lf 1237127) (lf 1581216) (lf 3375481) (lf 963875879145504832)) (node (lf 188425) (lf 1062963875027648652) (lf 1116978477548503068) (lf 8855392030659290234956)) (node (lf 99517413499013) (lf 794701) (lf 8412670155297269645356) (lf 7674521149379438624776)) (node (lf 132503030833321) (lf 15906676941) (lf 864791188845625398) (lf 891809490222497840))) (node (node (lf 1187975) (lf 55531042054213) (lf 1008906381149601846) (lf 963875879414054976)) (node (lf 18143888236565) (lf 14430150867) (lf 810740296735686696) (lf 1008922871877861460)) (node (lf 3288670247) (lf 7181492323) (lf 7084387492795500675124) (lf 882780300735184904)) (node (lf 12148170915) (lf 2007219) (lf 1116992771199664182) (lf 12148170915))) (node (node (lf 14027071633) (lf 117661100425350) (lf 1117018060974129252) (lf 9150666030031676768320)) (node (lf 1318945) (lf 972895731106496662) (lf 8412580081105698816040) (lf 1080981565830152278)) (node (lf 96768366002312) (lf 1099008066820260004) (lf 98962086887476) (lf 693635710636474388)) (node (lf 100617327796375) (lf 2040052) (lf 963870382929657910) (lf 100617327796375)))) (node (node (node (lf 10000343173) (lf 8120705065) (lf 3539301) (lf 7896161328929044070458)) (node (lf 810733704834072708) (lf 48933703852041) (lf 864776895194464284) (lf 1080987063388209224)) (node (lf 95119098552483) (lf 136904298930389) (lf 1080956277062713384) (lf 1117019159479009382)) (node (lf 1433771) (lf 66527500738633) (lf 98963160776756) (lf 720660606935629850))) (node (node (lf 79174032212100) (lf 13356277955) (lf 3187075) (lf 1035933474257174592)) (node (lf 729109) (lf 62127843418185) (lf 8265096193911231774748) (lf 1117004865827717196)) (node (lf 8412526040113757855906) (lf 630813) (lf 1026915279752085548) (lf 7674566185375712411656)) (node (lf 132503030800529) (lf 1974503) (lf 864791190053584950) (lf 891820485338775620))) (node (node (lf 1433735) (lf 125908377247941) (lf 1080963975187660854) (lf 1008911876090445888)) (node (lf 88521223397525) (lf 14430134419) (lf 8855247895680004816936) (lf 9150611997831264501844)) (node (lf 7046766629) (lf 15504007363) (lf 7822284277342989189172) (lf 7969930263337716285448)) (node (lf 12282388627) (lf 134155586912434) (lf 918834386655871030) (lf 12282388627))) (node (node (lf 12013707411) (lf 48933166964805) (lf 7084306414808068325404) (lf 1080976068271767624)) (node (lf 123705863938193) (lf 66526426882133) (lf 1008898681950765096) (lf 123152416637018)) (node (lf 102815948431523) (lf 1892455) (lf 1080962874132201524) (lf 972858890352525332)) (node (lf 12282282134) (lf 3178761) (lf 100062672404534) (lf 12282282134))))) (node (node (node (node (lf 1335429) (lf 532535) (lf 3391803) (lf 1026920777712959542)) (node (lf 12013756563) (lf 44535120453641) (lf 7822230220953321111580) (lf 1035944469373550664)) (node (lf 1008911880453079184) (lf 5973401673) (lf 1116985074618269736) (lf 1117019159478976602)) (node (lf 1351106279510458404) (lf 62129454243941) (lf 9150503893848021368884) (lf 7305658333195195957270))) (node (node (lf 13221601413) (lf 12550815914) (lf 3457387) (lf 1008908577555562554)) (node (lf 118209782145171) (lf 130306155323589) (lf 8265006121918684200988) (lf 1080990361923141704)) (node (lf 125906229436579) (lf 136354476007636) (lf 7822284272944942678060) (lf 7674512142180183867400)) (node (lf 62126769446957) (lf 62129453998121) (lf 9150593965840568942644) (lf 891803990382592038))) (node (node (lf 95118293049477) (lf 15235342531) (lf 819754097288069172) (lf 9150503900445091135552)) (node (lf 50031738724379) (lf 132506252353681) (lf 9150593952646429409308) (lf 963886874530332756)) (node (lf 127005875314855) (lf 15101272273) (lf 7084369478396991160372) (lf 747672311913824264)) (node (lf 8855301943827497287824) (lf 202317723664464) (lf 9150449851752004452406) (lf 936857581124190278))) (node (node (lf 10805715085) (lf 1026932878448541828) (lf 1117009264881107028) (lf 8412724209487914467392)) (node (lf 87971467526284) (lf 1098995421161226388) (lf 8855256902879259574312) (lf 1008923970718351446)) (node (lf 97318121824421) (lf 1603338648727339044) (lf 8486367063997741006900) (lf 6493974566855176880140)) (node (lf 134152566751396) (lf 8121147495) (lf 8412670160794827784246) (lf 134152566751396)))) (node (node (node (lf 1597575) (lf 991287) (lf 3359063) (lf 1080963973644107830)) (node (lf 99516339626131) (lf 48933703852101) (lf 810733701947621404) (lf 1117010363385823304)) (node (lf 12013838499) (lf 66526426865737) (lf 1116985074618417192) (lf 8855473106447699329120)) (node (lf 1062946280693907620) (lf 62129454243913) (lf 954862084163272756) (lf 972859988790198294))) (node (node (lf 73735) (lf 4362592305) (lf 3482023) (lf 9150666026733141884986)) (node (lf 1543675913) (lf 936861435992506508) (lf 954848888547246108) (lf 1117024657037197384)) (node (lf 99517145063557) (lf 745549) (lf 9150503889449974857772) (lf 675614715057192968)) (node (lf 132504104607919) (lf 16175177957) (lf 9150620987438333214772) (lf 7969903260431649685546))) (node (node (lf 918820095555379332) (lf 1613893) (lf 100064618414134) (lf 8486457142587358347328)) (node (lf 102265185861787) (lf 5839167571) (lf 8855211866882985787432) (lf 1035944469373599828)) (node (lf 8486322024707295297670) (lf 1859683) (lf 8264961099116549947444) (lf 7305793433487435923464)) (node (lf 3959873587) (lf 974947) (lf 1035927976699035702) (lf 3959873587))) (node (node (lf 11879456905) (lf 56630687899719) (lf 1117015861950873696) (lf 8855473088855513284672)) (node (lf 10671579287) (lf 14430134423) (lf 864783492264230952) (lf 9150593984532266614870)) (node (lf 792726454291169416) (lf 125909316706469) (lf 918833285130944564) (lf 675621312126959636)) (node (lf 4228309031) (lf 7986798647) (lf 963870381855916086) (lf 4228309031)))) (node (node (node (lf 873787397950718084) (lf 8120606761) (lf 3391845) (lf 1080966172667084858)) (node (lf 117108525670533) (lf 48933166948361) (lf 8264961085922410414108) (lf 7114276936)) (node (lf 12013887651) (lf 8120901705) (lf 8855464068462118993960) (lf 9150621013826612281444)) (node (lf 11879702695) (lf 66528037642341) (lf 9150548929844295155764) (lf 7674737329858134196246))) (node (node (lf 1368199) (lf 12953452704) (lf 3408249) (lf 105559156654144)) (node (lf 729111) (lf 5302214727) (lf 7822338307344378200092) (lf 9150539935839179931724)) (node (lf 125906229502117) (lf 794653) (lf 9150539918246993887276) (lf 7969669054559328321544)) (node (lf 106114751766673) (lf 15906676909) (lf 7527136373262611120182) (lf 936845486496284720))) (node (node (lf 1302673) (lf 55531042086981) (lf 1026920779659116598) (lf 8265105220901695832128)) (node (lf 18143888236557) (lf 14295916739) (lf 8264952085320225423400) (lf 8855446078252865290324)) (node (lf 2751782921) (lf 15504023779) (lf 9150422829054728552500) (lf 7674737322161552801800)) (node (lf 12148170899) (lf 1859795) (lf 7822338321638029361206) (lf 12148170899))) (node (node (lf 14027202705) (lf 126458200121478) (lf 1080990363466727526) (lf 954875276826345544)) (node (lf 6509830173) (lf 1777753) (lf 8486367057400671240232) (lf 9150666042126304673878)) (node (lf 96768365985928) (lf 1099004218327990436) (lf 1008905279020531764) (lf 6493974571253223391252)) (node (lf 12282380454) (lf 16712106200) (lf 8855401025763917086774) (lf 12282380454)))) (node (node (node (lf 11074084997) (lf 991297) (lf 3408231) (lf 954865381624414266)) (node (lf 954848892909928580) (lf 57729796874249) (lf 7527136358968959959068) (lf 1117015860944044104)) (node (lf 99517145063587) (lf 1117015867454570708) (lf 9150666016837537234984) (lf 9150666050922397696102)) (node (lf 1433767) (lf 66527500738601) (lf 1080962874132348980) (lf 891797395594592282))) (node (node (lf 92368171745412) (lf 13624713411) (lf 3416479) (lf 1080969471201968192)) (node (lf 270345) (lf 62128917192777) (lf 9150539909450900865052) (lf 8855446073854818779212)) (node (lf 8412490009117514285188) (lf 1843415) (lf 1116987273641672748) (lf 7969714090555602108424)) (node (lf 132504104607889) (lf 1974447) (lf 8265006136212335362102) (lf 7969930296323065118788))) (node (node (lf 1433759) (lf 117111747289221) (lf 1116992772206690358) (lf 1026926274868363328)) (node (lf 88521223348365) (lf 963886882651390098) (lf 9150395800859894513704) (lf 1035944469642133588)) (node (lf 3288670217) (lf 15504007331) (lf 7896071253637961613364) (lf 936823496263729160)) (node (lf 12550824099) (lf 2040053) (lf 8855355989767643299894) (lf 12550824099))) (node (node (lf 14161191059) (lf 57729259987013) (lf 9150341751067296202780) (lf 1117004865827602504)) (node (lf 123708011454621) (lf 5973401685) (lf 1026913080728682536) (lf 1080987063388209242)) (node (lf 95669055742114) (lf 13208400238713586335814) (lf 1116991671688036404) (lf 720658407912374294)) (node (lf 100617260679318) (lf 3375405) (lf 1080963973643976758) (lf 100617260679318))))) (node (node (node (node (lf 1597573) (lf 8120705079) (lf 3473723) (lf 8855464076158700388406)) (node (lf 14161240211) (lf 57730333745223) (lf 810733700873879580) (lf 1117009263874179144)) (node (lf 1008911880453062800) (lf 8120901719) (lf 8855392010868080934952) (lf 136347495776346)) (node (lf 130304007577765) (lf 66527500755045) (lf 954862083089530932) (lf 7969741119849947774998))) (node (node (lf 11074183301) (lf 12550815898) (lf 3408241) (lf 1116994970223067194)) (node (lf 819742003734659206) (lf 130306155323533) (lf 8412580074508629049372) (lf 1117019159478976584)) (node (lf 99517413531813) (lf 6107521051) (lf 9150449846254446313516) (lf 7969660047360073564168)) (node (lf 62126769446953) (lf 66527500509225) (lf 8855464075059188760628) (lf 7969786166841337839658))) (node (node (lf 112711552835717) (lf 14161633475) (lf 1008905281637974068) (lf 954868680159297600)) (node (lf 102815008792731) (lf 131956429430988) (lf 9150611967044938924060) (lf 8265105231896812109908)) (node (lf 127005875298467) (lf 15101272225) (lf 819754093060210740) (lf 7969759126551875895304)) (node (lf 8855301943827363070096) (lf 202317723664432) (lf 954863182198407222) (lf 972886378143219782))) (node (node (lf 11879456909) (lf 1026937276495052932) (lf 117656804606038) (lf 9150593972437638709312)) (node (lf 10805829787) (lf 1098997070629994644) (lf 9150404808059149271080) (lf 1035945568885227606)) (node (lf 92919941079177) (lf 1603336999258325028) (lf 864790091615698996) (lf 720652910354235404)) (node (lf 134152566751380) (lf 8121147479) (lf 954863183674900534) (lf 134152566751380)))) (node (node (node (lf 1335443) (lf 532533) (lf 3490135) (lf 1116992771199942710)) (node (lf 117108525670547) (lf 57729796874309) (lf 9150395794262824747036) (lf 123151745499208)) (node (lf 15235063971) (lf 8120901717) (lf 8855446054063609479208) (lf 9150621011627589025888)) (node (lf 1062944631225090188) (lf 62129454243881) (lf 9150539922645040398388) (lf 82470351912982))) (node (node (lf 581639) (lf 4362592289) (lf 3391859) (lf 918839882200711232)) (node (lf 188437) (lf 1062963875027697804) (lf 85767947354140) (lf 954875277229064268)) (node (lf 125906229469349) (lf 745501) (lf 954857685043019820) (lf 7231799291609604079624)) (node (lf 106114751766697) (lf 16175177933) (lf 1116991671688314932) (lf 936842187961401386))) (node (node (lf 918828891648401540) (lf 46734412161093) (lf 954863185621057590) (lf 954868681233039424)) (node (lf 102265051635858) (lf 6107603027) (lf 9150359772062875484200) (lf 116555346821204)) (node (lf 1384489) (lf 6913040483) (lf 8855256909476329340980) (lf 7674728314962298044424)) (node (lf 12282405043) (lf 974899) (lf 100062672257078) (lf 12282405043))) (node (node (lf 14026940553) (lf 98531217785703672605851654) (lf 1035953267681312868) (lf 9150620994035402981440)) (node (lf 1302683) (lf 118211661586583) (lf 7822284270745919422504) (lf 9150611998930776129622)) (node (lf 96768366002340) (lf 130307497435301) (lf 954862082686779444) (lf 7674521155976508391444)) (node (lf 4228309015) (lf 2039929) (lf 8412679167994082541622) (lf 4228309015)))) (node (node (node (lf 4630585349) (lf 991285) (lf 3424613) (lf 1116994970222919738)) (node (lf 117110136348821) (lf 57729259970569) (lf 9150404801462079504412) (lf 131948912263240)) (node (lf 15235113123) (lf 123709622509781) (lf 9150611973642008690728) (lf 1117018059967381604)) (node (lf 1450159) (lf 62129454227529) (lf 1008905279020679220) (lf 972859989864153110))) (node (node (lf 1630343) (lf 12953452704) (lf 3449251) (lf 1008911876090298432)) (node (lf 270357) (lf 1712209) (lf 8265060165114212745244) (lf 8855401037858544992332)) (node (lf 125906229436549) (lf 696397) (lf 8855401020266358947884) (lf 7231844327605877866504)) (node (lf 132504104607917) (lf 15906480301) (lf 7822284278442500816950) (lf 7674737355146901635140))) (node (node (lf 1433745) (lf 117111747289283) (lf 1035927978913873974) (lf 8486466149786613104704)) (node (lf 15944730714125) (lf 14295916691) (lf 8412526037910170271784) (lf 9150593983432754987092)) (node (lf 7046766631) (lf 15369789635) (lf 864790089333997620) (lf 7969885227341442498568)) (node (lf 12550856883) (lf 1859763) (lf 918834385582129206) (lf 12550856883))) (node (node (lf 10134659219) (lf 1035945575395639430) (lf 1117019160485757030) (lf 112156226453576)) (node (lf 6510092321) (lf 53332287348821) (lf 8855301938875533361192) (lf 1026943867054456922)) (node (lf 1400875) (lf 9003074083391570215076) (lf 1026919677798449204) (lf 720657308400746516)) (node (lf 12282380438) (lf 1999084) (lf 1008906378532306998) (lf 12282380438)))) (node (node (node (lf 13221568645) (lf 991273) (lf 3457383) (lf 9150539925943575281722)) (node (lf 954862087049461892) (lf 57730333745161) (lf 7822284264148849655836) (lf 1035953265466703944)) (node (lf 125905424130211) (lf 1117015867454570708) (lf 7084360466799689891884) (lf 134704670769240)) (node (lf 1450033) (lf 57731139051561) (lf 1116991671688183860) (lf 972865487422292000))) (node (node (lf 95118293082253) (lf 14161584323) (lf 3383707) (lf 1116998268757803072)) (node (lf 729121) (lf 132506252353741) (lf 8855401011470265925660) (lf 9150593979034708475980)) (node (lf 8412526037914533249156) (lf 1843359) (lf 9150593961442522431532) (lf 6125057697579801018376)) (node (lf 8855301943827497320616) (lf 1892527) (lf 8412580088802280210486) (lf 936856481612562500))) (node (node (lf 95668115996806) (lf 125908377182341) (lf 1116998269764829248) (lf 105560230543424)) (node (lf 87971467575444) (lf 119311307415701) (lf 7084369471799921393704) (lf 9150621005030519259220)) (node (lf 7046832169) (lf 1035953273856082082) (lf 864790090541957172) (lf 972852293282758664)) (node (lf 12550824083) (lf 2007269) (lf 9150503894947532996662) (lf 12550824083))) (node (node (lf 10403111059) (lf 40136939708425) (lf 9150359765465805717532) (lf 963886874261880904)) (node (lf 123708011454609) (lf 66526963769431) (lf 1035920280117641256) (lf 1117015860944044122)) (node (lf 102266125508770) (lf 15504007335) (lf 7822338320538517733428) (lf 7231844335302459260950)) (node (lf 4362526773) (lf 3522861) (lf 1116992771199811638) (lf 4362526773))))))
set_option maxRecDepth 524288 in
private def p12855 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1f4a184c19f032106de0db823085ef1dd41168776856b0c2418582f70d1900b615a802c84df01bc13746a7856e1a9a149c28b05250a7e41b829e855f0874157480f87c2203a415c387105521161c2881c9087075c0fa484187ae0e0a390c1d1044d02ee05d8720874b0e5c1d247d9872e0e341d087148d4f0a1414b438f871e0e2c1d184fe871f14141c786a68e771cec3ec482f843a085c2ab40398e761d7401c875e8e771cec417483f874a1a8c1d184fc874b0e941d08516907b0e141cb83950d4d20a635188290d3d20ee1ed823f0fc30d7400a411182221f823b8c10902991c9e39380b30ee10c0617e830110270c1c36b47bb8066204c13f82850f250a7616e83da852f0a7414882970f890a763db829d0f7520e61ea82e4902700cc018872f04f21cca149c283102508860bc8220850f0a1c149874c853f20e43dc829f0f7520e614a82970f8d20de13f828b05121f0239dc289050a0a2c3e442a580a60a9439d82c8906b1d6413d87529067002400083e307c2027a418c00d0002099c1d98262905f20bc14d829d0f8d20be3e1829f0f89204e13e874e8f030d541b9476b85a6204a39dc00d00020ebc1d682648e471c8c229472d875a0dc235bc03300621ada394c033006207b40f8872c8e470af422d413f885204fa379c03700660b4c17946f1816a1ca235bc5f50d6e02dc374c0b10e411ade01985f50062188e39480af0e4517d605e80b901661daa29bc3b31015137601a8033039e07e225fc033006212fc39980b10e7512fe05e80b30f0111a61aa8382884700d401981fa879f075c113424984920f6a157c219041e137206ac3e30f95030e070842301c9010e19e83e70dd20f9c1e683cf07d20f9437884690bea0cfc1df805f0186188c0eb8469044a010c19686b68087017c16080d502fa010c1db802e81ab051c0fa40c38de60cb435b82af076e14dc06180d4855f0b0437980c301aa14dc021802f805e0aba061c0c3018a1f9425f482d87ca0fc2407c2d307b51e8e129879b86a20d8a3b9c25107360d8a3b3c1d5012207a2214c3b507ed102620484288ec7049c0c5476186361f4a203c317101d03661a8836481ab05e411183a9084a101a069c0d501a61ddc06b876681ab1e6c3b980d90ec5034e06980d50ec106660cc81110291059603881650212065409e81c1022f0eb41fb4115822a045c1ed474980e203ac02f415d8022071c319809c82a7054c3a481550f45054e0af815302ba1d12415c39b072a1a92414c38b07220e1c3504161862e0b4c0b0482786a20d9a412c3f90871208e04280d0904300ac00a41c786b60f6a0dfc1c700ae06fa40fc1d7044920761a7836480e701cc082481b82320792135c3ad07950986130800704d52066034804e902f07440f4481583a2079a409c25b05c9204609781ea901f0b4c171480d84b60dda405c3e307ed202607e8232900f049c21b4805812a0b92401c35906ae005207dc3bd00bd03e607d80f900bd200604b81e88fff0c1c1f847fd83a208923fdc10b02f90fee04b81ea875706bc118423d858a017a11cc3510755058604b82e2805f0a8411e82a2805b058411c828b005e0fec01647f987c60f7c09f42eb876e0ac2153c2d1054e0baa21fc35f07b50916122824307b510de0e781e4814f03c405340a1813a028403d81e4886301b401d442d875e0fda20bc23f04cd0a6603282988823004c132440f821a04f21e8c3dd07ed0a9e20783d0848308ec133423f848208fc1ed418983120fda00ec01d00750a6615382c884df006c01d403985360a62016c02d007100be017826e881310dc20b43ff88120ffa207c411081d10962168424883f10b420f4419885a1062210c43f08410f4621883d086e70f7c1b941e987c607a20a6c0350299052601a8148829700d40a542e387c20b8a053c033014d02ae01980aa815300cc054437187be0dc21bcc3df06f10dd61ef837486ef0f7c1bb42e787c20b9a170c3e105c10b961f082e483cf0f8c0f341eb87c607aa13ac03704e9043e1f1810e854f0a9c1fb47d5803a1f523fbc0eb068e040213bc03704ed1fd6084813c88170d1c17943fb88160fea3f9c01302fd1fc60cd8180887b06e411a442f887a10bc1e84405887a10122d0c3290b41146e0a181f489d705140fa442380f20342031c423046d006600c80630075108e0328422807b007401e440380c613aa159c43f080508f611e82b289d70064025443b80361f52215c51b02f213aa211c0dd0855102e21d840a828310f4211413b827600140a0442b8042012a01ec03100790fe61fc842a8fdf001c009813887eb04bc0f2431987c20c641fa47ed87c20fda3f5c3e507220fc23f4c3e3039e079a3f3c10d00290fce1ee83f2881b10fc20641bd844e08a40ee817c835b08d40de81ad00bd1f9602080fb01c11f8e08b819b02f91f860cc817c8fbf0ecc12d82aa8fbb0f7c17047db8006004413141e587c607923ecc7d90eb60a0c3ab47d985321d74143875485330a641408758821f07440f2410d821a043c1ed4273806e09ca3ebc07d05b91f56035803b806200ea083c0770139040e083805502051f4e1ee83f48fa30f8c09783788f9f04dc09280148f9b10d420ac43d08291f2e1db83f68cab01f404380de8c670b5416b801484430734115822085ff18cc17f83030c6d18ce31983110ca9) (ReplayFast.packedGroup 6 0xf0c12a81d703a2152400643c3801a087425d886284ab111c00683c3097609542a4c32b10b10f0e25d800d088e152412ac2550b3a175419583e307860cdc10385d68bab09541f1842d0bc20cb410285d48b3b095443183e3065610b419b86408b1f0cac2ce4447888e00342c7866104220cac25d884e8cc308441f784bb10a1163e00684470b1e0cac2af8203097616ea2c7c55b040612ec2db4447888e00322c4c86903c9111e22382550b120cac42e458984aa036c223832b0b12163c10385fc8b1f0cac2c7833d1115163e1ca881a8b130cac33085890b750b3e16782cd0ca5111e454825581b60cf443f41ff84aa111a006c00d07e618040eb81d10b1e07fc195885e8b1f167c195858e8cfb0cac2cd400d8cfa0032365c32b0cc51b1e107858e8cfb0cf406d42ad855a1122300c80901b5003600685eb87e615362a6832b10e5153643286d0801b036c2a68809001a0cac32884bb0b0708142f5400d81b6222425d885f0b3e0f8c006454d81b622241ee800d844e00343f1454b818e089a223c2530cf90ab63ba845e801b031c16e800d047e091c156819b83360892156c2c1055a010402f42c18582017a0efc3310c9507760ef82e481b7036c10b86c681b715340e8854b0d8e18040eb81dd07b2212406d858305ca201412b84468d8f0fcc2a5854d03a2216c2d246018d8e152c2a681d70c02080c45785e28c03152c2a681d10d95152e30082170a9a07440eb86010652152a300c8470a9a075c1f98600908f15340e883f3108d180619488568a9b229c45083f30a9a12ec30048b187b61f861ad87e0914f085c2a64589872a0fa440d454d914e22842c4888f09761532455c25705c9229e45083f30b4a223c36348a1865222822a2c21d0a8922864508217114d228625d88a10a96229a2a8c2b10aa1229e19483f31142167c10084bb0bfd2206440859e9143223c2c4488b87ce0fa42f64869823a04b400a4863841a16da40dc81b1159216e0eb86008d8f22ac36346d785b2071a363c3f310e1162636386d70b12222c25d832b10d2218a2c4c6d70d8e222c2c484bb10b51b5e36383f310ce1b5a363c3310d8d216642c8211109d216642c855e8baf17f421685d68d8f1b1c44584bb1142080c453464f840e193a454c20d115122be19585f68d8f0fcc36348ad87e21f3406c48ab87e6219a2f0c2070bc122a610e85b68a6314e419585308b17083c2c548a7866221d2297c329066214ba452c20f0cb9206640c80e091470cc4194868083bf201412b81de91430cc445046cd86521b32450c3290b0d092612482a2913f004c16e489d847e099244dc24504ed22661dc83f6912f0b643e7488b8ffa066c0be810b021d17a610685e890c304bc0874813825e0dd2376c093026e07a2365c5890656165a35fc68b004a038a35ec1a5078d1ac619b86bc8aff0cc4199857e8d5f1abc19883330d691abe36b83370d7d1a761aa83748afb21842be468b81be038c032804e8afb15f419983290d5d15f6358832d0d950de61ef835507b50c4e33a83330d050c06098837885f320bc2be820f0c7d0ad617c82b506260c0436442f98d3a1a2c17c46c786521b4234ec8130d8d1a2e17d830d0d150be634e82f90dd9111e223888a912b023c172454b841a152a2a6c20d0a99224e1a983a88aa31544102856a91230744447c09703cd164e18983070b252236446858289b7136c1d083a309a5136e26d83a70af515e61d085788b4715d41d085a2911b0ccc19485809117077c00a88898192089a43fc3cf01920f3c43f80c70151077e0ee81df002906f61f483e70b71036e06d81bc910f198c19686448563083c10b82010b89041606f80e300ca0412114c2a3056106f60de819b045121fe0eb887f03f91f8e11287e307b5045e1ef8116910b080422e460184021802441c1470da709cc1c146cf8d9e1b4a436c3df11051b3e19883290d9d1b4e43686d2907700540ee883a91070ecc1fb45a18b42166a440c20f0cc51bfe37f832d06521afa37fc6ff06661aea06dc0db04650d761ae83da80cf0084033804a90bf217c33144c591021bfc19784c491030ca419a84c28b07160c19685968acb08742b2487f82220892244c87f09120cbc2cb487f86520cd4243487d8f9a0fc243dc4a30652129243cc359023e0dca2b1c21d0ac51516106854490ef21dc25c8333098921de19d83350d7d21d62f083290bc521ce19686b490e31b4419486d690df06cc0c843d1875e0f422b3c21d0acd21b619583310df521ae195870090d3080c2fb4843828a210a433c33106561bfa432c3370d75218e19583310b2d2186195833706621ae2292c2070a491256198849490b7080c2f147a3837208c225dc4bb103d06ae0dd81ab00bd12ee0888842896f0e6c3d1405180460142124c247049112d625b885b096a0ccc25d485b866a0cec35844b7866e0cc419c84b683ff07fc328454990b615220ffc1ff0bd5217e0ff85fe8a270e9c1c8851290bb197c10385fa8ce3083c338480584ba201242dc211040616da42cc2030b75215e10085fe90ab0b6400a4853908e1692428c58f0a93156c1038548909321242b0484f840e152a426c38b105919b6108866c90970e841f84849840e1532423c3290b3d0c2608c83088e770b6c1ed40398e7600e241bc02b04cd1dd60ff845c8d1b09b41be430b85ea)) (q (ReplayFast.packedGroup 6 0x4ce12e82e481ff073c0f281f70266029400a40438d121b9c1dd804301fe1a3c37d83e90bee0f9c37283bf079a0d041198165078e109c0a083a902ee1ff431281790a72202c1da83b70dee0aec35c4165836a14e40b281a50cb506d621b81270a16069c0da865a84671b9c07f823288cf0edc0c84233842e165a0b2c3e3039e10dc3f48231046607d40138164836b114c02f81b50461086e099881681ff0cf410d83e70ca60efc1f38467067e017c07f823284370cf41f483e70bda084410d859108221422373c3e707ca1b9a344c3e707ca1a2402183bb0dcd1a261d0868f07420f9c34446fd866e1a02344c33d0d111be619c84ae8dcf1be419e86e68087010c37e47258022001c04d40b381661dbc05c8732816702bc05987248de303bc068467f87b207da1e2c05d02910b2e2c282910ead058e01a86f080eb01d416540bf817e058a1c6c38d07890ff6099809903d104ae433887081830d4c1fe40bb876a04ac3c040b58cfe02d406080ba8e7b20a4415883d0d591bc608481ba86ff0dfc1ed4623822a06022fac055059507ce01a81f307b608fc041863305b915ae0ce83c0810302042b541bb847e2082078c0f1015101be0dd83cb00de05d22c2c5850ea20a143de458584f209fc3ad4559804e02721cbc397042e083c32243978ab208742c2415b876206cc1cb414b82b6052a0b1c1630e7a02cc3c1416381821bc20adc77102e902f605e80b30efd05660ac87a102c61cfa0acc15902b61d12079c5f501e6188a210c28504f21d4a1fec18502f210841fe4297828a05ca145c28b052d035e3b280d70f3120e60a28383104b0f5c0fa473981621ce240dc3b306e1192612d8839057d127e3248335093d20361cd830c8fff21ec19a832f0cb5048e1ac8123057d10a61ef8428872f049c0c642bb872e0aea3e6c7cd108910460e784ea800b001420847ef876a1fba3d2c3b5026a1e023a4c25b05c11cd607782268d1b0e34346430d896e0c3443e46e9828a05ba2e1c25106c50e7e1cf8718817f02c405e80bf0e69128600181f084cb03c405540f3816e03cc2fa86e883e30044132413b83e2170a076c06d032a0712074c10501d2037a03fc07f01d903de09d87f5039e009c0f340f581ee03d4250467986b609c41c1460f812e1fa2204c119086d071e1f181c685770aec12883c508120d8a306c14503f517ce09784368bcf179c2f98423088917ce2f3820d07e611222f3c423042e08041f9845c8bb70af425f45cf83f611122e1c1ef0f4911b613f87be88b32214224445387e611b401a8033041a07ec22942eb80920baa180c3ad06010afe1d9880c82bb004c0ae42358e9208d4307821d0466170a15bc0290fb6027211ac2350e920d2c18d85fa846b1e4c22c85db0b9e0cf42f982bf0c1a0adc3a4860f07421f8c21c83f90792067c11a86790b85116619e84590bce0b1419f80fa8bcf18342f982b70b9e1ffc307881b06360cdc2f3481b8c1a173c3ff87d30c1d1ffe1d083c5104a1f8e1f387fe8f270d143e94791824e07923bac02904c51d2622c8749032e170a3a4c679068e1f4a2fdc5e7065617ea3a1c3ad06e51c9e10e85c28de7049c0874679843a183a0cbc2330462065c3a4427d853e1d4413e875e8acb02940fc45518722151610b856489a30514369435f86ae09641b842b18aa20ac42a2431386260cc419b8678855f097c1af40e781ce0342088c111055e134227ac13709e91bae10f86c9841a137a0e3c1cf038d06160bc81848d8b096416a82e481db03b4054417f841a16ca085c10b02fd19fe39380b9015e1cd2338c09705ca19861ec81e68c030f7c2ea83df0e76225a2f0c465066211b2268c217043e13422ebc1cf03e917560e783da84fb09f43ab44fb866213ea27ac7cf09b213d22e4c44707b5108621083a88ae307e42b5c08307b513d604681e689cf023400a44d983a6075400a435f84b20d7a223c1d903b60052203c19d02910d7e04b835e8187030c082435f8ece07a40e9801486170b6c0ed83da860718cc00a808f05c5086627a839109d9082626c839109a5044608882af042613e20afc15f040a0864273415f8b8a082427c415382a6058c0af81570e8501ee03d807d07b503ae0ed81f4818703ac06f403f81f2017c01f80c285fb0cac278400d8c0212ec17e800d01b60c2c19e8303062a0d7a181c303105d0d7e2e482030ae10c2e0e8888f01b60cf417dc2fb06560c54183867e85f70c2c18682fb0d110c2e36283030d010bf618582fd0aa10c2e06d833d1122003417e82f385e60cac36483050d0d0bf6185800c85e71b4417e86ea855b1e4c39782850f210036300800c814f029c179400d801a085c006844709761512063c2170a890036063800d07c2036c15681d7111215ac20382d3101e025417086f3047e20ec1af81150449167633885ae8ad721fc156c4470aa21f4c063c447001a0f8406d831b018e10b40eec1dd041e221a0eec59f065a1612088c2af0ad5031e00683e11132175400680db0636111c06381d7055a0772063c0db001a0c5c4448227044a031c08880a903f616722eac00d01b60c6c22385d501b6003418d8227062e023c06380a9044a044422381fb0aa117560eb85508b3b003406d831b088e15422a4c0f9069507761ec81dc888f224400643c387121c7212ac39b073a0e54281400d8c02) (ReplayFast.packedGroup 6 0x1a1c10e86308277202c108856e82030cac34886970d3218d434a8395040e172c1988043042215cc18784091159039e1db8049031d02f610885728173061420d40b3824e06bc0f58175087608da007c00f113d027e00081968103020433b832b0ce9026e19d832f0ced020619686fc80eb1a1c0ff86a280e300042c4405b81ce039202cc25705c1014e000809309cd00de0388193038900d601a817f0c7d00d610e82050ba500ce28b821709ad00c603b80a880170204054400187e60002004c3530d19000602c800110120ffa000c18707fe002c0dc80750002026c02c8035006600c40048217041a07ec2228723012e02ca004c13f0135000604d818707fe002c0dc8037006a00cc018800100ea0c9405a883303f60fdc418827b00b5000602c809b07fe03f40c3800b0372002400086b71066027c1fb84dd106202f4029820d089a113c05c8253059214dc22a409b80b20ffc0198031013604ec08080970bc20c8407e80be8203026c02c83ff006600c405a86b701fa0c8a05cc0bd006e00c425f82ad04f20a4439c409b806a00cc04d81fb08b1026e230805907fe026c23285e101fa202c41880bd049e094c231853708e5026e2308059030e0ffc00581b902c2025c03a815280b3061c1ff800b037200cc01880090002026c05c847903da0164230809d017e0c5c22980750bb502e600583ff0172026c26e8187037200cc0188009000207b404e8059017e0c5c03a805b041a053a02cc09b001200040f6809d05a6016402980370066102c08040b98276085c01a8033041a173a04dc001001202e404d81ed8d6e00cc01880b500a61fda0a8c217079904ee2248035006607ec44240b9830e0ffc00581b9006e00d4019813b0fd220440f38841017211e4235845d08e6028c23681ef0f1d02e60c3800b07fe04ec0f58035006e079c420811910221fa40dc8349017207bc22d845508ae1f3415c40b980621d2c05c8778827700d401981fb027608342288307030e0ffc00581b908b60e7c0cf844d0742212c21c83f9078d04ee0048001013a00dc01a803308d61174051846102a20c144058423027607b43c3827f0f0904ee2118033027609fc3c64423806a00cc01887290e55002e0058443006a00cc10681fb08810d2609783ff0372108c1a4846f08470e1c1ca847486930ffc0dc812f08e10ae610687e308a10ab601b803300621eec15685050f29061e11883fe82a7114c019803101660af415c84790786118a0a8c05900a600cc01885e7012e0404225414f8e4612fa09fc42300b70834226400b806a00c40a9814f00b6014c01a80310002002c09f880b030e054209fc14f006a00c409f8150850b11dc0f441c1812e11dc4004187830e0a140e0413f8002002c09f8138854b0ebc405413f8002002c3fc813e850b045c09e427f806609fc14280b906920b7c152876e8a0b0a443984349806e00cc01880bd06920ab227cc09705c911de1ec82e488df0e2c237446d872a0e1423b44678092119a1ffc035006607ec1f983ff043a081422e413b806e00d4019813b0f1502f60198031017a1cbc058873688bf0ec440541ef806a00cc0f781ed0f11112e19180be87ff00d401981fb07fe083422543ff87e6117a1d2c34f070a0d8a1cfc3e707d211420b4c1690eba11b43e241698d4e05a43ac4399810e1a2a133c3e1056a1c7a0c2c3ff030909561338255107e1a841d3851484cf099c356839f0a39099e1d2883f07321412131c26704c6069e1d9878081af0cc436640d381ae034a0b3c167007906860d081a70a85126631982e4848f073c0fb422b845612620e3c247038d133e28e84cf034a13e20e5c5a5039618a2117c22f0c79155610e82170ad114e6339820f0b610bde37a826d0e3908be35682110af508b609381ea81af08bc11680d705ed144e19d83370959060e3d7876903061ed2285c3d905aa0b5c434880087130e241a785c2857f1d241ea82be8a13085c2af4481843a1202279c39d074e18e2268c4f3073613b2254c4a9065e198a252c32f0921127e08d81290029120610785548843127c19c833109490f4e1e9848f043a12021e9c217041e12a21c0c21d0cd10d7625082e485f70a0c179c2170ac501ae035827a850719ac10785a8822b0f4c1ec8622819f0f6408a87f0810b0214067416985061082006c361001903b61c0856a81bb05a4076402181ba008215dc1db0ae10a6e1f185d4852b0bec179428d83b20d72144c39b0a25090e11d824305c90a0601387e684f70a342c28289050209ec3a7428d85760a6c14a828d0ea90a6e3db829b0e990aee15d87b8891b0ec43f6442d8f96036a1e6c5a1091a16bc3c983cd0696123421685ae879b0d1c1e6848d891a159a0a1c143028a0f02246c59b10120cbc24642cb84f20b2a216c31b0cfa16321e6c7d30b5d0f0e1f0842c86fb0b5439288aa85970d3c1c4837c85770b2c3e141e380520b7c3ed809e8397072c0f14273839e18020abc1cd085d05460ab815084bb09141394159812602343f040cb8052105a03ec0270046038a03cc1791125019603e8854809b01e4065402180ca0084026415782ae05620aac73d0fb205541cd83910e2505563ec825d0e3105460ac815502a21d0212ec3610fb20f0a119c00f000604f210dc093043506d61d8812910dd05de16982d509a105961ba83d703d1))) (q (q (ReplayFast.packedGroup 6 0xcc2f9803306aa00ac19f83df003e002c3068016805700cc1dd8017028a11a4015835507be0aec1c3823b1036027c01682110afe168a016c30707420cca015c0170066051400f802b0d39005e0dc80b500de0efc1ac80330f4a0fbc00f84370ff6073c19f805f00c206e404f81bf06f60f7c05e84690492059c041836f103e0dd414a83210e8e1eac3d487a70f5a005c0164083817a11a40e78137024a0d541ef837103e607da037c1b9016a15f40198359039e0de41aa801f07be0fbc1d9881b063a00ac3c081670106058a015c35508d208ec369401f827200ac019801f00de0b4c1ef8355051a0c2c14d82ee803f04e400f8033005601be03785f3071d04e6019802b00de0eb41a081b703560954446401f806600ac1ef8355028a0c2c00f402b827200cc1ef8143042a0db4139802b03b2042408682ed03f9085605a83bd00660eb41448370828704e405a83bd00660a243a1413980de00cc1ef835507760c2c26d8201086d01be01983030272085412f825903da203c1b68143042a00cc09c825f04b207b4407836b06da0c0c1a083bd00de017a10ac33d042906ae07d81ab058a09aa10ac215045e0dca0a1c14301d108be18181b70af904e60198303013e085409c81e183c20844117838b074218ea09cc72d06020f5c052827e805700cc015842902710c0e10a81e1041108560f0803307be0d54185821505a60a34177c2c30d3a0c0c17781450cf10b0e12c82c285df0d5434e83710fde0c0a131c25b1035085601983df06aa0c2c10a8145003f19e41c3869d04c6007c0b842158776084410a809f05dd0e3e1c7838b0af10596097816487270b5c1c3438f8b560e442bd4333871e1b5419986b2871f0cc4358437386e60e2c1d0868506561a4a1b9c3730722228c34d437381ae1c32117c3ef045e0e441b943878262047c00a437586ea0e841d184cb0a0205e4274437586ea0e9c354861502f214a21bac42b09990d660dc821709b50bbe17783a109ed05961ba816506ae0d640eb438187ae07dc03b80a900ba0a221b9c66d0b550d2628783310a0d02d605a83ef071e140c1c986a4816b0e9c1d083910a31020e03d808301690c5e0c2837885230d5434e825f04b2220c148430387be0e7a177c4ed074618f2161c35504be0a4214bc217052d082610f821704110a5e10e855a814b02940fb428986b20524412425590f2073c09787d106e607a41ab81d70ee9086610e821f043108c610f847a8403061c1ab82728373045c01940f785de07e2019c20101ee00cc0dc83ef07020e4418b420187360e1c07b8033043a18ea0dcc669072218e20dbc3af077a0d040d5805f05860f2a009c013000e04f207bc255046206e4019828906060a2410084fc80670a5c12a83c7036e00cc0e7843701ee07d2019c03307360e7410b84d280670fbc10f803285230f840c2829082bb001c0ae41d781320d220b0c1d702c10f1e14b821d09e61342177c3d505de0e0a1cfc28105c90a5e12a829708220e7a14bc1b90dd20a5c3ea843c873f0fbc17c839b05e50e563fa81f484ab09541a1c39b004909561f7815506860fbc12a8145042e175c2d34349812200521a1c34307de09541d08145042e175c2bb434387de0552032c06507b50b8616c82ac81fb061402c409b813603f4257413f827e0b82193c2c105c505de04b817705c50c6e10685c684730cac2e5420187261a7a0f8c3270471009604f80248103083410f84e0804b020401281f0810302043e98025043a080425940fd865a12aa040c08101fa0c6c0128343066a0cbc347434389620ca42574317843a1a8a07ec02501fa07c410e8201865e1a6207ec02501fa12ca044c089026600520f8c49b065e18d2061c33f01a1016e02d80e2804b027c0408025062e030c18c81f1068616cc44882010aad0d0e0eb854b068507c604083e1004a030c21681f1004a224404040c381860c5e012808111220be2012c3f3004907c610781f081871d84040402585f2020404b802503ce030c0778822860f18bc19986368487090c42041f18aea0ccc2b6416f82e210c40b740e982e205bc00f843080ff01fc0744177812e1982012c02505f1037e1ea8176804b02041f0809707ee0cfc33082e305ca0d1c07280df055200940f880d086070e741c384fe85c3144c33a400180021262140c00105010b06000850a8573000424f41ab800206aa07fc00101fd01960008064855f00043f042ad800222c20acc00102b106ee00081ba852300042e4427f8002200a07dc00101f509ee00084f484e70004139423d80020c0a0ffc00109b107ee00082ae83df000416041ed8002111a01fc001007d06b6000886882bb00040ae40f9800203e20cbc0010479061e00087ce80bf000402f4015800200520c2c0010c6505fe0a0841c82c30f3c03f81f682af011c0c74153800215220a7c7cb001904fe19c8337095504061a8815681fb087424d40d9866e19ea05ec3e3039e0972040c0bd01020f4408040bd8102040405e8687075e202c10b856e817b036408080bd01fa0cac198868e81fb000407e833f035904ee10b820d0a8d02f60408101075e02f4343813b0c6102f60808081054a0cac34c80bd0c6904061f9810081b30cac37c40b981720362080c101027e1a04194832f0d062024256413f82020cac19883390d1e202425741018202) (ReplayFast.packedGroup 6 0x29e053848706561212053c339065e161a019c0330c9502561f283e70cad023e19d832d0945020e241832d090d0016053821d041a001410f84de806f119c01b80e6806b19c412c80ba805709640ff401f812a023c13f4005841a1c9c106818d006a0cf41068005043a16f419885b6800b08340638005003e0184041824d015a009401580b50fd6058a05ac435087210541fc879b016a16fa056c0c7091a036c04b83fb027202b409680110de21a2a076c2170a3d00d601a820d0e4d00d610e8034816b181c35e8522816706540a64035837a00d400f83f1086a10540de801f018e001410685b70b7217041668353085e07240f28119025e20742df4083858213e201ac3ef006a031c10680b50166020c00f83f10872107c21a841507de0b0404b806105ca0b8c1268323046a1e6c07683c30bb20cb42fc4061825e018205ac0b5041a087419785ba81db181c3018605001217ba06ec2cb071903661ec81de80c307ec03040cf85aa22aa004c3eb001102ee13d813e8167001406340a1865e1602023c30f062a18c2015c12707f500160158127021e0012010c3b7024e08b43c881d30166028402381910042063a059c0e708ce00860d48180800b00ac09383e3000a08b40f281af026e033c3b18021046d00a611f802904d10016002802b024e0f8c059822d0f22033c05d80e7000e028205dc3b707c6033c0ab81fe816700ac4038149000b00ac059802b07c61f2c01580bb004a049c1f1801f0776001411687910132033c0b7811f0362037416480ed02d1001601580bb004a0f8c06c80cf017600141dd81270ece08b4074813105be08ec08f81b101ba0b2401c411f824e047c3b140d987c60ff444e402b813e00ac09787810be60ecc1aa881307ea074c0a4876704b2097c00a40cb87b20b5c16a81ad03d102b616088ab0271029e18a80d880570eec015406b815a1e5a015c411013e029c01581a703a2066c39a805f07c6097401283ef07ee0ee40f7806b041a063404b80f900820392035c321019601ac1a541a781b60762080c3d91156077a016c13904ae19c2015c0a7004a007c18a802d020217ec015821d037a0c342db4101803e0fa41f88435086610340d3832b036a06dc40681010a7500b6053802d07c608340c68097058205dc1fb82e507720aa41a380e4831b087425285ba82e7129c197865c805b00941f78315064607c400f8173005a0fa41f88435082a10140a081ab0d9e12dc0dc818c83e3076404b8326814f027c053413183ae06b40f540cb83a20f8c20b80cb025a205a053c1f1067a0fbc19281310272004413880a683e30b4c1f181e1012e0b9409c82571131078619e81d883bf074c0eb813303fd076610e87fe836f081432f41b58c420b340da4101880a088416781010cb9069e00f83e907e210cc20684350282101429281b7034e193c0dcc1cd044205e411181f10c8d06de30d861d05a206d605182e8831b081c308417390ea0cc4457407b87b601ec1cc4137876e05ca030c09703820b9409b806082e70f8c09381af0de61e44067818c808b01140da414b829605ca0d5c20703be19920d3c5e50db214cc110864a81070f94041416587aa225413f4163843a17020a4c20d043a16dc19b85b4827304fc096811d0271029e16c80a6827f07940f5809303fd04e60ff805303cd04c621082070272178c19a8492816b083410e8490810307940f382330ab1007e00f8131016a083404040b58262007c1d0839100160834305408387ce0fa42f84081801617341c585d080c304940c2401f816a007c005802500c20524040406180c2007e00f83a1010602d41d3800b027e052410684e48293059440883f5028709640e981d6827f0e8400f800b041a085c2a74083803e020a09dc28b05261d341478754822f087436440bd83fe075c0f3401f822e007c1cd80bc816b02d409d800b063504ee05a81310742002c2f440b5828602d400580d987de00d205ac143027602d406c83a3027e0524097880909f5052609f8143016a1e041d98809062504fe0a180d9074604ec05a813f025e002c10684e0827f050c05a8781076604fa06cc00b0262050c2e8813b016a0364097820b0a0503660988143016a1e041d980d8828704ec09880b500160e9c1d081430292050c05a81310742002c3c083b3066e17741038642829304bc27b820709c9050e0a4880907420e9c09d8131016a0ccc0a18348829304c41d08339065613020a1c12f034d04ee09d8143065615ca0a1c00b040608e209dc1310742002c2c78203065617f209cc339092904c608b80b481070e841cd800b010502d60058131004a0e6c05a4131868602f400fc7a3003d00ae01585e4823f00640ba40bd8016083410e85be816b0e84041c20d0c0d0186005813a80670cac32e402b865617e200fc21f041a002c270839b09c5005e08481488017002c015803303720182005c03306aa0f7c00f801707de00ac041811f0262061416187dd06460cfc005860c810706e40198017003e0a4401580618be6027c030402b8056005c0198083016a0d640e78125026e0c5a041c02b002e00cc1ef83ad06be020c0e78125026e075c0c283db06da0002041c3bb041100ae0198017003e0a4404f8218802f005c01985f3005501be10e864c805700ac04f8551105d01860f0838e805b14bc298402b802e)) (q (ReplayFast.packedGroup 6 0x1e0068021039e015c02a806d021201a401d804d000e03fa034c1cf014a080202ac057001a00840e7880f05a6044c02a4043807a010a006c021039e003403440578bae0082006c3e30042073c026806f02ba015c04c800d00d901be0268021039e001403681f503ee005c02e803080af013404c8021039e001402b839500d9015e010804d0122073c1f1805702ba01ba02bc04d012200840e783e300ae0f6c16a806f830e01b621b802080af008402b804c80c300141f1840e80af00141c04055800a0f8c1bf8406809b1fa4010403b800a0202019c15f043a1baa00ec1a10ce6068400e402d821a10fa015c07d0d15008604f8020804b1a2c35f802303810086002815f043e001408b401d8346149a00cc2b5063a1aac30b81790f4d003609080bc800b0fcc00284110019001600c801d005a001404f80210cc60cac328402180320074016809f000a00ac09c401d813e00142548205092e0cbc2ff4019800a006409380af02c5006600683bb000a0f8c00c83f7077201842a64019800a027c042400d87e6006400e85f3100e0014010860f001a03ba00ec01903a21e4400c8021003a001404f800d027d008600c81d10f2200640e88025023a02c401040258032205c0e887210e6a0132010c815003100764308019803a00640108019054a0074002809f006617cc21b8119004a1b2c0a4832b0e0a189c29e8707034a0302019c005003a027c09c86cb00570cac10285fe804b187c36f80250ca1007600c802d003a0a9400c401d803a0f8c3e58018804b14d436d86e30dc206941c280b8803b00140158005098a001401d812f023200740e7851b013e0f8c19f8033004a055444d805500da015c12681f502ce0364063406d899218b438482f701ad015e1b48415084e12a435e80b680ab18ac26387150e021bbc062826d0f3900ee21b801d803a0014015c33d0989007600e80050989007600280a10076047400c8057000a027c01281550056007402a809103ae01bc09180b700e21fcc13a81a5068a031c201816b0f661ec413c818280ab032c080806c803b015400e813680db033c05580cd011100ee08f80990076079202bc86d003100ae32c83050cd6171433786590c26198c1f6834f014609b40e682a680330fcc01580191122056a00cc057100e049c3c8807507b2074c00c80fd02da06a41e0405787e6015c00286af011e01b4096812f0056025c3388157009e1afa047c0570056001419181770d5d01b602b800500560fec35740578056015c0e785f30c1e10dc19e81f502ce02d202bc02b000a027c059812f025a02ec04b833d02160464130829500da0c843d480ad011e053420982b3066e015a05dc1e70d16075406140b3800a00ac057c3fb0a9901d608a8790805700ac40a810f023a07443c880b080db04ec03a402b815e12d4057802b000a01b2057c33d0055023e059871680a303c40fb402b80560fcc002887680570fcc002854d00560f8c05d802500a2023c0e781f50a360cfc44d843702ce065c083408f813e00143b08085811e04c419d80fa80a31fa404f80050176117c3b0808f023e01440f383d9010a0b8c132834701e605ac05780d30456125a05dc0bb024e1e441168099007502ee01580ba823f07a414281d301fa03a2015c02b000a17aa015c02b0122026413f83f507b2050c08f81fe805704bc0f4802b050900ee0e781d30075058e002813106760cb4261415b800a15320abc2d306b904560ad83bd022905361b38827069e1c6a05ac321004a098413a80b481fb06740a640fb840a125a077c86b0db502de23f832f0a7900ce07780cc800b00cc2f98004813708fc14e406f813203f40eb4047867e03ea021c0b5004900ce021812d023a00cc00280470c1e0bd40c287e903ae016418a809a808f027c019821d008d00ce00281cf09d60014019860f0016073c04f83e30086046408e812d030a0f6c1a680b703c201ba06bc0c50f3902de10e817280df0d9420c8439012a0fc2021c437000900ce00281cf09d600140e781e50232027c0058043043a00ca021c0b707ca035c021832b00dd02de1f888ad086a105440e870306561b7204ac21d0129001604f80048163089c026805d02fa0892057c0af016e02c43b640af8eee02bc3be402b84be00aa09fc609040a19aa059c62b02f2150202bc13f0c31013e027805a807702cc0b780570075013e027814b80aa03420a4c6e306561c2209fc6450bbe14b411086c2815b1b84056861e827704ec09f86da81430284368832f097902ce0ba80b302e104fe12782530d8104ee12882530d6904e62c18650826f017409c814a80e3095c038411f84ea04da036c31910ed015e02b814c80330f8c01d801900da015c08f413980ba01540e141378542092a098c4b9065e1aea091c4c9065e1c2201dc01d0076006c0f5411f8c46062a083c0c7020e00e2034c06903ed01ae3bd806b0ebd041e16f82b6816b09f414f82870169005639d82e10029027628883290a19009e013810d07b60a041ab813c800f0044003809c81b30fdc0f783b8818f04ec0b440bb8772202a05ac29f106901c606c8070801300240bf8078815b05e429a40a186720cac261406983ca079c01381068097096c0b240018c92096c1d986c50452008c0008123009601a415187de8107020c19d80a0811f023c320832f0939) (q (ReplayFast.packedGroup 6 0x41f7800b00260e5a005c0090002002c004800700020bcc006825b001e098a006c00100120fbc1e9832f0041000600a88090012003400a88090022002401283b304b60df4114800100ce018a008c009002a2024003821709160cbc2cc4009813e0fcc008801500121d8404f886d03b9002604f8017000e006419580088033162c3254017800e027c00a87610505005600a821f002a0fcc00d801506520fcc00e401587e6006400a8511042e135200ac019002a027c00f401580320fcc003870b002e04ac00a84bb0e1e18a4169853f098a1bfc40283b304b61dac0258377011604640e587110802109403c401780320fcc003870b064604ac00b86fe8033027c194801900430874284401987e6009a00bc017057e0e4c3a44009914a1662003c00700070fcc00140078042006400383f300120444404848f065e167a00cc21300120fcc08880070032202423e832f0a1900861f980070032006c194801d8426167a00dc2130b4900661f98009000e027200ac60d10720bc400c4009813e0fcc003800500120046016801a8013002419e802080130024003800507c22204197832d07a6053c1cb4009800e00140148021067e005400483bd00be2204197832d07a600441cb40098b3a008c01583e10a72220419683970f960be4004801c802b001c19f83bf00be0014440832f065a0f4c1cb80f9008203940708015018500b619588808057120430940298b2a083c32c4023804619ba013c3291101008e10785ac8043001c0028853000e083c33383290cc50076290820f0a4d006e3638650802b076c03b8014800f027c0034015828a07e2003c21d000e001410f80150042007200ac007000a183c10e821f05fa13ba008c2c5075e0104017400b852e0874005400780220cf4003400b86561422003c007043a03b40058161042e15742a987e3086a05040a8835102f20ea2009c21d065a1422008c01f043a0ca42844007800e027c009833d0021004e00883ef0222007c0098145004604a40b8801b06620a5c06f81330029008e0a2867902de07b42b282b8802b004c1f7811101be0f84417801f0016051418883bb0aaa0af41b08397058e09443e487bf051a128407481e30069004e1f7882f0a8a007c18887eb086a10541c48397076e10e41fc83e50222002c0138049002615540d9802d08cd004e15e884506120f22008c3ef0222002c1b08015028a20bc18a8011052e0c8412987c101d204a441b824106b60e0a008c3ef0222004400a80290062004a00ac011002a0fbc08883b103660f2c1628046802b20bc18a8545012a155442684350872105420f83f901ba0e92008c3ef0016007c008802307761554191882f002a0af43e487cb058d008e005802b07de007c2a28011105a10d420a834f105e1dcc1cb832308720fe4088801704ee1f1c13680370aaa06cc01c80450046046c2334039820603d43cf4037869e0af442283630f920f2408c824d033e05d413782e6806b0f8415c8243037500c61f087ca805700ac00f402d823222b40a8402b86620a5a014c33f10860efc01f40278ffe08442444025842e029a00fc21d003d008e00b823c80430cbc278401f842e158200ec21d046100660a2860d01d603c200bc2d500b100561ee826680270fbc1e9833b072d004617f82110b25003e1ea801f05c9003610b8082800f0fbc001c3e30042073c00380110026000c1e7881f0192036c10d817b055e00540b04003800e003415280110042001404f800300920134046800f006e119c07380e10326052c0e2400f811a073c1f1812100a606ec0e382ea8007001c0108011039e0f8c00786d7000601340498053055a051c07b400f8026001c00682a50042027c00881cf000a0f8c00b808d012e024c0ac831f055a026c00787d7038e01b409e81f50766059c15585f50059005e010809f000e004c0e7800503d601fc00b823300b6008c3fa81fc802f001c0108013001a027c03f800503d60a940df8011039e0f8c01a8379024a0c7c15a803d002e021c32a80e3020a0a6402e825d02fa00e4035800b003a00642954017876600d40e783e3004e061c01d85f5038e0aaa006c0170022008400685d6802f005c0098021000e073c1f1806d026a0484012831f009a00a40158052805b02a403980be80570f8c122800500850096010860f000d000e0108011000e073c001808d05b601540f540178042073c0038017002615f200bc005012e200401a82330055004e0108007039e004c1e7833d01920142009c013000e00441df833f007d004e00b801100420efc19f8007000a004c036823301a21f9402f4013800a10dc0098233004a0cf416e80c300fa018200bc011000e0f8c1fb8021039e1bb401a8355076a21b403d806d024a00ac03283b5077e0c8406180f91032054a008c021039e0014008881f033207d2008c06d009a001c0498017002200840e7800501aa0e5200bc86d002300840368011000a0ef400b85d68023001c0268097002215f2013c0d102090046013806d0042001c0e783e307ee0ee40c48011011a0cf4028401181c6030c00880870059009e0368021000e01340468125026a073c00283e30402009c0fa83c5006219fa015c02b00b6008c0274025800a08cc04b805b0186009200ec01d099d01561bc806080770db404d400d839e0f8c12382ed06fd) (ReplayFast.packedGroup 1 0x1f9809f00060014000803280070ac4000c00300020fcc04f81108003001c2148000800f001c00483f305f500261d580018012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12855 : (runProg 6 (evenMask 217) (s12855,get4 s12855 0) p12855).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h69 h76 h94 h95 h100 h103 h109 h116 h117 h123 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u119 := (R (R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127) u128 128)
  have u111 := (R (R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127) u128 128)
  have u47 := (R u111 Z2401 111)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s12855 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u28 (R u12 Z1397 12) 28),Z3568,Z5492⟩,⟨(R u65 Z427 65),Z1823,Z4939,(R (R Z5664 u100 100) u109 109)⟩,⟨(R Z806 u76 76),(R u12 Z2249 12),(R (R Z5134 u100 100) u117 117),(R Z5826 u109 109)⟩,⟨(R (R Z1075 u69 69) u117 117),(R u119 Z2658 119),(R Z5365 u109 109),Z7197⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1469 u30 30) u61 61),Z3801,(R Z5551 u109 109)⟩,⟨(R Z492 u76 76),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),Z4982,(R Z5695 u100 100)⟩,⟨Z895,(R (R Z2292 u76 76) u100 100),Z5206,Z6731⟩,⟨Z1193,Z2683,(R Z5399 u117 117),(R Z7499 u116 116)⟩⟩,⟨⟨Z288,(R u65 Z1695 65),Z4130,(R Z5600 u109 109)⟩,⟨(R u28 (R u12 Z566 12) 28),Z2071,(R Z5033 u109 109),Z5741⟩,⟨Z916,(R u127 (R u111 Z2446 111) 127),Z5301,(R Z6804 u116 116)⟩,⟨Z1231,(R u119 (R (R Z2874 u103 103) u117 117) 119),Z5438,(R Z7813 u116 116)⟩⟩,⟨⟨Z334,(R Z1759 u100 100),(R Z4506 u100 100),(R Z5629 u109 109)⟩,⟨(R (R Z702 u94 94) u110 110),(R Z2183 u110 110),(R Z5090 u100 100),(R Z5784 u117 117)⟩,⟨Z989,Z2560,Z5345,(R Z6892 u95 95)⟩,⟨Z1288,(R u126 (R u121 Z2997 121) 126),(R Z5465 u109 109),Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u28 (R u12 Z1402 12) 28),Z3620,Z5497⟩,⟨Z436,Z1827,Z4945,(R (R Z5672 u100 100) u109 109)⟩,⟨(R u65 Z840 65),Z2253,(R Z5157 u109 109),(R Z5835 u109 109)⟩,⟨Z1121,Z2669,Z5375,(R Z7225 u116 116)⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1497 u94 94) u95 95) u125 125),Z3828,Z5570⟩,⟨(R Z541 u76 76),Z1969,Z4989,(R (R Z5702 u100 100) u117 117)⟩,⟨Z902,(R u62 (R u46 Z2351 46) 62),(R Z5255 u100 100),Z6749⟩,⟨Z1209,(R (R (R Z2741 u54 54) u55 55) u61 61),Z5406,Z7663⟩⟩,⟨⟨Z293,(R u65 Z1704 65),Z4306,Z5610⟩,⟨Z631,(R (R Z2079 u100 100) u103 103),Z5054,Z5759⟩,⟨Z966,Z2498,Z5317,(R Z6837 u116 116)⟩,⟨Z1235,(R (R Z2904 u54 54) u64 64),(R Z5445 u100 100),(R Z7844 u116 116)⟩⟩,⟨⟨(R u71 Z364 71),Z1763,Z4610,Z5638⟩,⟨(R u71 Z736 71),(R Z2212 u47 47),(R Z5103 u100 100),(R Z5793 u109 109)⟩,⟨Z1002,(R (R Z2586 u54 54) u58 58),Z5349,(R Z7029 u116 116)⟩,⟨(R Z1339 u94 94),(R u57 Z3022 57),Z5470,(R Z1339 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u28 Z1407 28),Z3763,Z5511⟩,⟨Z476,Z1831,Z4953,(R (R Z5681 u100 100) u109 109)⟩,⟨(R u65 Z849 65),Z2259,Z5176,(R Z5848 u117 117)⟩,⟨(R Z1128 u94 94),Z2674,(R Z5382 u109 109),Z7265⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z3840,(R Z5588 u100 100)⟩,⟨(R u28 (R u12 Z552 12) 28),(R Z1975 u110 110),(R Z4995 u100 100),Z5710⟩,⟨Z906,(R u62 (R u46 Z2360 46) 62),Z5270,Z6757⟩,⟨Z1220,(R u126 Z2813 126),Z5415,(R Z7710 u116 116)⟩⟩,⟨⟨(R Z298 u69 69),Z1724,Z4334,Z5615⟩,⟨(R (R Z651 u69 69) u109 109),(R u57 Z2095 57),Z5075,(R Z5766 u109 109)⟩,⟨(R u28 Z972 28),(R u57 Z2512 57),Z5325,Z6859⟩,⟨(R u121 Z1268 121),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5451 u100 100),(R u121 Z1268 121)⟩⟩,⟨⟨(R u71 Z368 71),Z1805,Z4682,(R Z5648 u117 117)⟩,⟨(R u111 (R u71 Z749 71) 111),(R u111 Z2233 111),(R Z5119 u109 109),Z5808⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z2607 u116 116),(R Z5354 u100 100),Z7049⟩,⟨(R u28 Z1349 28),(R (R Z3092 u58 58) u64 64),Z5476,(R u28 Z1349 28)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u28 (R u12 Z1411 12) 28),Z3780,Z5540⟩,⟨Z486,Z1835,Z4977,(R (R Z5685 u100 100) u109 109)⟩,⟨Z864,Z2271,Z5184,Z5860⟩,⟨(R u71 Z1167 71),Z2679,(R Z5391 u109 109),Z7296⟩⟩,⟨⟨Z164,(R u1 Z1672 1),Z3862,(R Z5592 u100 100)⟩,⟨(R u28 (R u12 Z560 12) 28),Z2041,Z5010,(R Z5725 u109 109)⟩,⟨Z911,(R u62 (R u46 Z2367 46) 62),(R Z5285 u109 109),Z6786⟩,⟨Z1226,(R Z2821 u117 117),Z5434,Z7799⟩⟩,⟨⟨(R u71 Z327 71),Z1746,(R Z4354 u117 117),Z5623⟩,⟨Z663,(R u121 Z2123 121),Z5083,(R Z5775 u117 117)⟩,⟨(R u28 Z984 28),(R u121 Z2542 121),Z5341,(R Z6867 u116 116)⟩,⟨(R u121 Z1276 121),(R u121 Z2963 121),Z5458,(R u121 Z1276 121)⟩⟩,⟨⟨(R u65 Z418 65),Z1819,Z4722,(R Z5656 u100 100)⟩,⟨Z788,Z2244,Z5125,(R Z5818 u109 109)⟩,⟨Z1032,(R Z2612 u116 116),(R Z5358 u100 100),(R (R Z7143 u95 95) u116 116)⟩,⟨(R (R Z1391 u92 92) u123 123),Z3335,(R Z5482 u109 109),(R (R Z1391 u92 92) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u28 Z1398 28),Z3589,Z5494⟩,⟨(R u65 Z428 65),Z1824,Z4941,(R Z5665 u100 100)⟩,⟨(R Z807 u76 76),Z2250,(R Z5135 u100 100),(R (R Z5828 u109 109) u117 117)⟩,⟨Z1079,(R (R Z2663 u116 116) u123 123),Z5366,Z7198⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1472 u30 30) u61 61),Z3803,Z5556⟩,⟨(R u12 Z503 12),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R Z4983 u109 109),(R Z5696 u100 100)⟩,⟨Z897,(R (R Z2293 u76 76) u100 100),Z5216,Z6733⟩,⟨Z1195,Z2684,Z5400,(R Z7586 u116 116)⟩⟩,⟨⟨Z289,(R u65 Z1700 65),Z4182,Z5605⟩,⟨Z599,Z2072,(R Z5034 u109 109),(R Z5748 u117 117)⟩,⟨Z948,(R u111 (R (R Z2449 u103 103) u109 109) 111),Z5310,Z6807⟩,⟨Z1232,Z2878,(R Z5439 u117 117),Z7823⟩⟩,⟨⟨(R u71 Z361 71),(R Z1760 u100 100),Z4546,(R Z5630 u109 109)⟩,⟨(R (R Z703 u94 94) u110 110),(R Z2185 u110 110),Z5096,Z5786⟩,⟨(R u28 Z990 28),(R (R Z2581 u54 54) u58 58),Z5346,(R Z6923 u95 95)⟩,⟨(R (R Z1313 u30 30) u58 58),(R u126 (R u121 Z2998 121) 126),Z5466,(R (R Z1313 u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u28 Z1403 28),Z3642,Z5500⟩,⟨Z440,Z1828,Z4946,(R Z5673 u100 100)⟩,⟨(R u65 Z843 65),Z2254,(R Z5165 u109 109),Z5841⟩,⟨(R Z1123 u94 94),Z2671,Z5376,(R Z7258 u95 95)⟩⟩,⟨⟨(R u65 Z71 65),Z1554,Z3829,Z5575⟩,⟨(R Z544 u76 76),(R Z1971 u110 110),(R Z4991 u100 100),(R (R Z5703 u100 100) u117 117)⟩,⟨Z903,(R u62 (R u46 Z2354 46) 62),(R Z5256 u100 100),Z6751⟩,⟨Z1215,(R (R Z2744 u54 54) u61 61),Z5409,Z7669⟩⟩,⟨⟨(R Z294 u69 69),Z1706,Z4318,Z5611⟩,⟨(R (R Z647 u69 69) u109 109),(R (R Z2081 u100 100) u103 103),(R Z5061 u100 100),(R Z5761 u109 109)⟩,⟨Z968,(R (R Z2506 u110 110) u128 128),(R Z5319 u109 109),(R (R Z6854 u95 95) u116 116)⟩,⟨(R u57 Z1242 57),(R (R Z2930 u116 116) u128 128),(R (R Z5446 u100 100) u109 109),(R u57 Z1242 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z1764 u100 100),Z4614,Z5641⟩,⟨(R u111 (R u71 Z740 71) 111),Z2213,Z5112,(R Z5794 u109 109)⟩,⟨Z1008,Z2592,Z5350,Z7038⟩,⟨(R (R Z1340 u92 92) u94 94),(R u57 Z3032 57),Z5471,(R (R Z1340 u92 92) u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u28 (R u12 Z1408 12) 28),Z3775,Z5519⟩,⟨Z483,Z1832,Z4956,(R (R Z5682 u100 100) u109 109)⟩,⟨(R u65 Z853 65),(R u12 Z2261 12),Z5178,Z5854⟩,⟨(R u71 Z1158 71),Z2675,Z5383,Z7267⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z3858,(R Z5589 u100 100)⟩,⟨(R u28 (R u12 Z554 12) 28),(R Z1976 u110 110),(R Z5000 u100 100),Z5714⟩,⟨Z907,(R u62 (R u46 Z2362 46) 62),Z5271,Z6759⟩,⟨Z1221,(R u126 Z2815 126),(R Z5431 u100 100),(R Z7716 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z1726,Z4342,(R Z5617 u109 109)⟩,⟨Z653,(R u121 Z2112 121),(R Z5076 u100 100),(R Z5770 u117 117)⟩,⟨(R u28 Z975 28),(R u57 Z2518 57),Z5327,(R Z6861 u116 116)⟩,⟨(R u121 Z1270 121),(R u121 Z2953 121),(R Z5452 u100 100),(R u121 Z1270 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1813 u100 100) u103 103),Z4686,Z5650⟩,⟨Z758,(R Z2239 u123 123),Z5121,(R Z5811 u117 117)⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z2608 u116 116),(R (R Z5355 u100 100) u109 109),(R Z7059 u95 95)⟩,⟨Z1381,(R (R (R (R Z3119 u92 92) u116 116) u123 123) u128 128),(R Z5477 u117 117),Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u28 Z1412 28),Z3783,Z5542⟩,⟨(R Z487 u76 76),Z1836,(R Z4979 u100 100),(R Z5690 u100 100)⟩,⟨Z891,Z2280,(R Z5187 u117 117),(R Z5864 u117 117)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z2680,(R (R Z5393 u109 109) u117 117),(R Z7298 u95 95)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u65 Z1689 65),Z3866,(R Z5593 u100 100)⟩,⟨(R u28 (R u12 Z562 12) 28),Z2042,Z5014,(R Z5730 u109 109)⟩,⟨Z912,(R u62 (R u46 Z2368 46) 62),(R Z5286 u109 109),Z6788⟩,⟨Z1227,(R u127 (R u119 Z2856 119) 127),(R Z5435 u109 109),(R Z7801 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),Z1755,Z4358,(R Z5625 u109 109)⟩,⟨Z679,(R u121 Z2125 121),Z5085,Z5777⟩,⟨(R u28 Z985 28),(R u121 Z2547 121),Z5342,Z6874⟩,⟨(R u121 Z1277 121),(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z5460 u117 117),(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z421 65),Z1820,Z4908,(R Z5660 u100 100)⟩,⟨Z799,Z2245,(R Z5131 u100 100),(R (R Z5819 u109 109) u117 117)⟩,⟨Z1054,Z2613,(R Z5360 u100 100),(R Z7168 u116 116)⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),Z3351,(R (R Z5484 u109 109) u117 117),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u28 (R u12 Z1400 12) 28),Z3591,(R Z5495 u117 117)⟩,⟨(R u65 Z430 65),Z1825,Z4942,(R Z5667 u100 100)⟩,⟨(R Z809 u76 76),(R u12 Z2251 12),(R Z5136 u100 100),(R Z5830 u109 109)⟩,⟨(R (R Z1098 u30 30) u54 54),Z2667,Z5371,Z7220⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1495 u94 94) u95 95) u125 125),Z3806,(R Z5559 u109 109)⟩,⟨Z535,Z1962,Z4984,(R Z5699 u100 100)⟩,⟨Z899,(R (R Z2294 u76 76) u100 100),Z5237,Z6743⟩,⟨Z1197,Z2685,Z5401,(R Z7598 u95 95)⟩⟩,⟨⟨Z290,(R u65 Z1701 65),Z4254,Z5606⟩,⟨Z609,Z2076,Z5040,(R Z5753 u109 109)⟩,⟨Z952,(R u111 Z2485 111),Z5314,(R Z6816 u116 116)⟩,⟨Z1233,(R (R (R Z2899 u54 54) u55 55) u64 64),Z5441,(R Z7825 u116 116)⟩⟩,⟨⟨(R u71 Z362 71),(R Z1761 u100 100),Z4582,Z5632⟩,⟨(R (R Z704 u94 94) u110 110),(R Z2187 u110 110),Z5099,(R Z5789 u109 109)⟩,⟨Z997,(R (R Z2582 u54 54) u58 58),Z5347,Z6935⟩,⟨(R (R Z1336 u92 92) u94 94),(R u57 Z3020 57),Z5467,(R (R Z1336 u92 92) u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u28 (R u12 Z1404 12) 28),Z3716,(R Z5503 u117 117)⟩,⟨Z472,Z1829,(R Z4948 u117 117),(R Z5678 u100 100)⟩,⟨(R u65 Z845 65),Z2256,(R Z5170 u109 109),Z5844⟩,⟨(R Z1124 u94 94),Z2672,(R Z5378 u117 117),(R Z7261 u95 95)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u28 Z1611 28),Z3830,Z5584⟩,⟨(R u12 Z548 12),(R Z1972 u110 110),(R Z4992 u100 100),(R Z5705 u100 100)⟩,⟨Z904,(R u62 (R u46 Z2356 46) 62),Z5266,(R Z6755 u95 95)⟩,⟨Z1217,(R u126 Z2809 126),Z5410,Z7674⟩⟩,⟨⟨(R Z295 u69 69),Z1712,(R Z4322 u100 100),Z5612⟩,⟨(R (R Z649 u69 69) u109 109),(R u57 Z2086 57),Z5070,(R Z5763 u109 109)⟩,⟨Z969,Z2507,Z5320,Z6856⟩,⟨(R u57 Z1248 57),(R u57 Z2939 57),(R Z5449 u100 100),(R u57 Z1248 57)⟩⟩,⟨⟨(R u71 Z366 71),Z1773,Z4666,Z5644⟩,⟨(R u71 Z742 71),(R u111 Z2228 111),(R Z5115 u100 100),Z5800⟩,⟨(R Z1017 u92 92),Z2596,(R Z5352 u100 100),(R Z7044 u95 95)⟩,⟨(R u28 Z1346 28),(R u57 Z3033 57),(R Z5473 u109 109),(R u28 Z1346 28)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u28 Z1409 28),Z3776,(R Z5529 u100 100)⟩,⟨Z484,Z1833,Z4959,(R (R (R Z5683 u100 100) u109 109) u117 117)⟩,⟨(R u65 Z854 65),(R u12 Z2262 12),Z5180,Z5855⟩,⟨(R u71 Z1161 71),Z2677,Z5388,Z7273⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z1656 u94 94) u95 95) u128 128),Z3859,(R (R Z5590 u100 100) u109 109)⟩,⟨(R u28 (R u12 Z556 12) 28),(R u7 Z1990 7),Z5002,Z5715⟩,⟨Z908,(R u62 (R u46 Z2364 46) 62),Z5275,Z6760⟩,⟨Z1222,(R u126 Z2816 126),Z5432,(R Z7725 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),Z1729,Z4346,Z5618⟩,⟨Z654,(R u121 Z2117 121),Z5081,Z5771⟩,⟨(R u28 Z978 28),(R u121 Z2535 121),Z5338,Z6864⟩,⟨(R u121 Z1271 121),(R u121 Z2961 121),Z5454,(R u121 Z1271 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z1816 u100 100) u103 103),Z4698,(R Z5653 u100 100)⟩,⟨(R u12 Z771 12),Z2242,Z5122,Z5814⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z2610 u116 116),(R Z5356 u100 100),Z7071⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z3120 u92 92) u123 123) u128 128),Z5478,(R (R (R Z1389 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u28 (R u12 Z1413 12) 28),Z3786,(R Z5543 u109 109)⟩,⟨(R Z488 u76 76),Z1837,Z4980,(R Z5691 u100 100)⟩,⟨Z892,(R Z2289 u100 100),Z5190,Z5866⟩,⟨(R u119 (R u71 Z1174 71) 119),Z2681,(R Z5394 u109 109),(R Z7381 u116 116)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u65 Z1692 65),Z3875,(R Z5595 u100 100)⟩,⟨(R u28 (R u12 Z563 12) 28),Z2047,Z5019,Z5735⟩,⟨Z913,(R u127 (R u111 Z2433 111) 127),(R Z5290 u109 109),Z6789⟩,⟨Z1228,(R u127 (R u119 Z2860 119) 127),Z5436,Z7808⟩⟩,⟨⟨(R u71 Z330 71),Z1756,Z4362,(R Z5626 u109 109)⟩,⟨Z689,(R Z2131 u109 109),Z5086,(R Z5779 u117 117)⟩,⟨(R u28 Z987 28),(R u121 Z2548 121),Z5343,(R Z6876 u116 116)⟩,⟨(R u121 Z1279 121),(R u126 (R u121 Z2992 121) 126),Z5461,(R u121 Z1279 121)⟩⟩,⟨⟨(R u65 Z422 65),Z1821,Z4919,(R Z5661 u100 100)⟩,⟨Z800,(R u12 Z2246 12),(R Z5132 u100 100),(R Z5820 u109 109)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z2634 u55 55),(R Z5361 u100 100),(R Z7193 u95 95)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3527,(R Z5485 u109 109),(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u28 Z1401 28),Z3594,Z5496⟩,⟨(R u65 Z431 65),Z1826,(R Z4944 u109 109),(R Z5670 u100 100)⟩,⟨(R Z810 u76 76),(R u12 Z2252 12),Z5154,(R (R Z5833 u109 109) u117 117)⟩,⟨Z1115,Z2668,(R Z5374 u109 109),Z7223⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1496 u94 94) u95 95) u125 125),Z3827,(R Z5564 u109 109)⟩,⟨(R Z540 u76 76),Z1966,Z4985,(R Z5700 u100 100)⟩,⟨Z901,(R u46 Z2304 46),Z5245,Z6744⟩,⟨Z1200,Z2686,Z5405,Z7639⟩⟩,⟨⟨Z292,(R u65 Z1703 65),Z4286,(R Z5609 u109 109)⟩,⟨Z628,(R (R Z2077 u100 100) u103 103),Z5045,Z5754⟩,⟨Z958,(R u111 Z2487 111),(R Z5315 u100 100),Z6825⟩,⟨Z1234,(R (R (R Z2900 u54 54) u55 55) u64 64),(R Z5444 u100 100),(R Z7828 u116 116)⟩⟩,⟨⟨(R u71 Z363 71),(R Z1762 u100 100),(R Z4590 u109 109),Z5636⟩,⟨(R u71 Z733 71),(R Z2188 u110 110),Z5100,(R Z5791 u109 109)⟩,⟨Z999,(R (R Z2585 u54 54) u58 58),(R Z5348 u117 117),(R Z6937 u95 95)⟩,⟨(R (R Z1337 u92 92) u94 94),(R u57 Z3021 57),(R Z5469 u117 117),(R (R Z1337 u92 92) u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u28 (R u12 Z1406 12) 28),Z3722,(R Z5504 u117 117)⟩,⟨Z473,Z1830,Z4950,(R (R Z5680 u100 100) u109 109)⟩,⟨(R u65 Z847 65),(R u12 Z2258 12),Z5175,Z5845⟩,⟨(R Z1127 u94 94),Z2673,Z5380,(R (R Z7263 u95 95) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u28 Z1612 28),Z3835,(R Z5587 u100 100)⟩,⟨(R u28 (R u12 Z549 12) 28),(R Z1974 u110 110),(R (R Z4994 u100 100) u109 109),(R Z5709 u109 109)⟩,⟨Z905,(R u62 (R u46 Z2358 46) 62),(R Z5269 u109 109),Z6756⟩,⟨Z1219,(R u126 Z2812 126),(R Z5413 u117 117),(R Z7680 u116 116)⟩⟩,⟨⟨(R Z296 u69 69),Z1723,Z4330,(R Z5613 u117 117)⟩,⟨(R (R Z650 u69 69) u109 109),(R u57 Z2089 57),Z5071,(R (R Z5764 u109 109) u117 117)⟩,⟨Z970,(R u57 Z2509 57),Z5324,Z6858⟩,⟨(R u121 Z1265 121),(R u57 Z2941 57),(R (R Z5450 u100 100) u117 117),(R u121 Z1265 121)⟩⟩,⟨⟨(R u71 Z367 71),Z1788,Z4674,Z5645⟩,⟨(R u111 (R u71 Z746 71) 111),Z2230,Z5117,Z5805⟩,⟨(R (R Z1018 u92 92) u116 116),Z2605,(R Z5353 u100 100),Z7048⟩,⟨(R u28 Z1347 28),Z3071,Z5475,(R u28 Z1347 28)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u28 (R u12 Z1410 12) 28),Z3778,(R Z5530 u100 100)⟩,⟨Z485,Z1834,Z4964,(R (R Z5684 u100 100) u109 109)⟩,⟨(R u65 Z856 65),Z2269,Z5181,(R Z5858 u117 117)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z2678,(R Z5390 u109 109),(R Z7288 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z1658 u92 92) u94 94) u128 128),Z3861,(R Z5591 u100 100)⟩,⟨(R u28 (R u12 Z558 12) 28),Z2030,Z5005,Z5722⟩,⟨Z910,(R u62 (R u46 Z2365 46) 62),Z5282,Z6785⟩,⟨Z1223,(R u126 Z2818 126),Z5433,Z7798⟩⟩,⟨⟨(R u71 Z321 71),Z1743,Z4350,Z5620⟩,⟨Z657,(R u121 Z2119 121),Z5082,Z5772⟩,⟨(R u28 Z979 28),(R u121 Z2541 121),(R Z5340 u100 100),Z6865⟩,⟨(R u121 Z1274 121),(R u121 Z2962 121),(R Z5456 u109 109),(R u121 Z1274 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z1817 u103 103),Z4702,(R (R Z5655 u100 100) u109 109)⟩,⟨(R u12 Z777 12),Z2243,Z5124,(R Z5817 u109 109)⟩,⟨Z1023,Z2611,(R Z5357 u100 100),(R Z7073 u95 95)⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R Z5481 u109 109),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u28 (R u12 Z1414 12) 28),Z3789,Z5549⟩,⟨(R Z490 u76 76),Z1838,Z4981,(R Z5693 u100 100)⟩,⟨Z894,(R Z2291 u76 76),Z5195,(R Z6694 u116 116)⟩,⟨Z1182,Z2682,(R Z5395 u109 109),(R Z7484 u116 116)⟩⟩,⟨⟨Z287,(R u65 Z1694 65),Z3881,(R Z5596 u100 100)⟩,⟨(R u28 (R u12 Z565 12) 28),Z2070,Z5026,Z5736⟩,⟨Z914,(R u127 (R u111 Z2437 111) 127),Z5296,Z6793⟩,⟨Z1230,(R u127 (R u119 Z2869 119) 127),Z5437,(R Z7810 u116 116)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z1758,Z4462,(R (R Z5628 u109 109) u117 117)⟩,⟨(R (R Z701 u94 94) u110 110),Z2177,Z5089,Z5781⟩,⟨(R u28 Z988 28),(R Z2556 u117 117),(R Z5344 u109 109),(R Z6879 u116 116)⟩,⟨(R u121 Z1280 121),(R u126 (R u121 Z2996 121) 126),Z5462,(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z424 65),Z1822,Z4935,(R Z5663 u100 100)⟩,⟨Z804,Z2248,(R Z5133 u100 100),(R Z5821 u109 109)⟩,⟨(R (R Z1074 u69 69) u117 117),(R u119 Z2652 119),Z5363,Z7194⟩,⟨(R u28 Z1395 28),Z3534,(R Z5486 u109 109),(R u28 Z1395 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12855 ok12855)
