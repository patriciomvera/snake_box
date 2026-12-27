import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s20391 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080980466318344232) (lf 90117) (lf 90117)) (node (lf 131954281685164) (lf 8855491107652069310536) (lf 131954281685164) (lf 131954281685164)) (lf 129757741859012) (lf 3375481)) (node (node (lf 3288604689) (lf 8412697176895033917484) (lf 3288604689) (lf 3288604689)) (node (lf 1613893) (lf 9150621006130030886998) (lf 1613893) (lf 1613893)) (lf 7449960551) (lf 136347495383051)) (node (node (lf 85232590831888008332066826) (lf 9150611981338590085174) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6107603027) (lf 1130488178931875862) (lf 6107603027) (lf 6107603027)) (lf 2105595) (lf 6715389547731715719196)) (node (node (lf 15369281669) (lf 8265096213702441074752) (lf 15369281669) (lf 15369281669)) (node (lf 16711885001) (lf 16845094992) (lf 16711885001) (lf 16711885001)) (lf 3244331) (lf 963864884028997672))) (node (node (node (lf 106663500726404) (lf 1117015860944044072) (lf 106663500726404) (lf 106663500726404)) (node (lf 3691405351) (lf 1026940568519524428) (lf 3691405351) (lf 3691405351)) (lf 7584145449) (lf 3441023)) (node (node (lf 10182981046450943836164) (lf 954863182198292534) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 954873085387358340) (lf 9150612004428334268512) (lf 954873085387358340) (lf 954873085387358340)) (lf 958563) (lf 119852807847947)) (node (node (lf 85837127663781805736280076) (lf 1080969471201902650) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 102762974726248130400632900) (lf 1130500273828397082) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3162371) (lf 1026906483658801180)) (node (node (lf 2751782921) (lf 9150566950839874437184) (lf 2751782921) (lf 2751782921)) (node (lf 6241869901) (lf 6272586616372495335436) (lf 6241869901) (lf 6241869901)) (lf 3506497) (lf 1035927976698888232))) (node (node (node (lf 11074183301) (lf 864785690750566444) (lf 11074183301) (lf 11074183301)) (node (lf 2039993) (lf 1117024657037197388) (lf 2039993) (lf 2039993)) (lf 61030076604459) (lf 125351036780555)) (node (node (lf 10256632915856606773254) (lf 8633941017687197483062) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 44535120437257) (lf 16845283422) (lf 44535120437257) (lf 44535120437257)) (lf 1859763) (lf 1035947767908483083)) (node (node (lf 1318945) (lf 1035945568885194810) (lf 1318945) (lf 1318945)) (node (lf 14564384979) (lf 1130494776941264932) (lf 14564384979) (lf 14564384979)) (lf 3162383) (lf 954848888547278876)) (node (node (lf 59926672416805) (lf 1117002666804346952) (lf 59926672416805) (lf 59926672416805)) (node (lf 6510338139) (lf 101165405290522) (lf 6510338139) (lf 6510338139)) (lf 3359063) (lf 105558217064488))) (node (node (node (lf 80999653353768227677749252) (lf 8855337969871575646252) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4362575921) (lf 9150611997831264501844) (lf 4362575921) (lf 4362575921)) (lf 7584194661) (lf 864791188308672523)) (node (node (lf 10805747849) (lf 9150539923744552026166) (lf 10805747849) (lf 10805747849)) (node (lf 12175328519691862294538) (lf 1130485979237498892) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16577781943) (lf 1117021358502264843)) (node (node (lf 11208532131) (lf 1117021358502264890) (lf 11208532131) (lf 11208532131)) (node (lf 123709622509781) (lf 138000118693930) (lf 123709622509781) (lf 123709622509781)) (lf 3195163) (lf 8855419025868775440412)) (node (node (lf 401455) (lf 8265123239698251857992) (lf 401455) (lf 401455)) (node (lf 1153045214430691488) (lf 118759604551760) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3424613) (lf 1053952271081603112)))) (node (node (node (node (lf 155659) (lf 1026938369496236072) (lf 155659) (lf 155659)) (node (lf 1466531) (lf 981901273039798348) (lf 1466531) (lf 1466531)) (lf 129757741613220) (lf 3506553)) (node (node (lf 1543675923) (lf 8412724198492798189612) (lf 1543675923) (lf 1543675923)) (node (lf 55531042054213) (lf 8412724223781565628506) (lf 55531042054213) (lf 55531042054213)) (lf 62129856946257) (lf 981890277923356683)) (node (node (lf 10470252690) (lf 8855491097756464660534) (lf 10470252690) (lf 10470252690)) (node (lf 14698586323) (lf 1130496975025029142) (lf 14698586323) (lf 14698586323)) (lf 2105565) (lf 8412490002516081475612)) (node (node (lf 88859811084653856798556166) (lf 9150539929242110165056) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50033349713947) (lf 16845226078) (lf 50033349713947) (lf 50033349713947)) (lf 3457325) (lf 1053936877918584872))) (node (node (node (lf 2483101701) (lf 1117018059967332392) (lf 2483101701) (lf 2483101701)) (node (lf 1107986675685277846) (lf 1117012562409111628) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 8121098341) (lf 864776894657298443)) (node (node (lf 14295408787) (lf 1026920777309962294) (lf 14295408787) (lf 14295408787)) (node (lf 1646787) (lf 9150666047623862812768) (lf 1646787) (lf 1646787)) (lf 974931) (lf 136347495530507)) (node (node (lf 88521223397517) (lf 1026930672914726970) (lf 88521223397517) (lf 88521223397517)) (node (lf 117112149942421) (lf 137999044706330) (lf 117112149942421) (lf 117112149942421)) (lf 3285391) (lf 8043645193033766928412)) (node (node (lf 58827831877675) (lf 9150611986836148224064) (lf 58827831877675) (lf 58827831877675)) (node (lf 6510321693) (lf 76972122783756) (lf 6510321693) (lf 6510321693)) (lf 3195211) (lf 105557411708968))) (node (node (node (lf 188423) (lf 1116987273641410604) (lf 188423) (lf 188423)) (node (lf 4362575931) (lf 8634040113371674230868) (lf 4362575931) (lf 4362575931)) (lf 13355938164705535279146) (lf 819749693805658123)) (node (node (lf 14429905047) (lf 8855337975369133785142) (lf 14429905047) (lf 14429905047)) (node (lf 5973352521) (lf 1130488177992351752) (lf 5973352521) (lf 5973352521)) (lf 958565) (lf 1035951066443415563)) (node (node (lf 10625756967207516225552) (lf 1035947767908483130) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1777753) (lf 1130496976098770982) (lf 1777753) (lf 1777753)) (lf 3293455) (lf 1035913683047907356)) (node (node (lf 90673421238059478307651596) (lf 8412670170690432434248) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53332690018337) (lf 972878685319921696) (lf 53332690018337) (lf 53332690018337)) (lf 3227993) (lf 1008911876090232872))) (node (node (node (lf 10470137988) (lf 981879282807177260) (lf 10470137988) (lf 10470137988)) (node (lf 106115221553312) (lf 8412697199984778100822) (lf 106115221553312) (lf 106115221553312)) (lf 7315693613) (lf 1035927976698888203)) (node (node (lf 14564139157) (lf 9150548930943806783542) (lf 14564139157) (lf 14564139157)) (node (lf 100344827939109294114947140) (lf 1130496974353940492) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1693419988264583256) (lf 85765799608348)) (node (node (lf 11476983971) (lf 8412616123096857378880) (lf 11476983971) (lf 11476983971)) (node (lf 123709622509769) (lf 138000521216048) (lf 123709622509769) (lf 123709622509769)) (lf 3375389) (lf 9150593952646429409308)) (node (node (lf 1450033) (lf 9150566955237920948296) (lf 1450033) (lf 1450033)) (node (lf 15504023779) (lf 107759522267204) (lf 15504023779) (lf 15504023779)) (lf 3457387) (lf 117653516156968)))) (node (node (node (node (lf 548899) (lf 1008926169741606952) (lf 548899) (lf 548899)) (node (lf 12013838485) (lf 1080980466318344268) (lf 12013838485) (lf 12013838485)) (lf 16577781927) (lf 3391869)) (node (node (lf 10134659219) (lf 8634112148975479734316) (lf 10134659219) (lf 10134659219)) (node (lf 117111478853827) (lf 9150612001129799385178) (lf 117111478853827) (lf 117111478853827)) (lf 7584194641) (lf 1053947873035026439)) (node (node (lf 14631002258) (lf 105558217064506) (lf 14631002258) (lf 14631002258)) (node (lf 14430134467) (lf 137998776270870) (lf 14430134467) (lf 14430134467)) (lf 909407) (lf 819740897981153308)) (node (node (lf 12215181474) (lf 8486466149786613104704) (lf 12215181474) (lf 12215181474)) (node (lf 12765561280206010400794) (lf 101164197216264) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3359035) (lf 864791188308672552))) (node (node (node (lf 4630683653) (lf 1080992560946429992) (lf 4630683653) (lf 4630683653)) (node (lf 12953526455) (lf 1053967664244621388) (lf 12953526455) (lf 12953526455)) (lf 8120999977) (lf 94560953106443)) (node (node (lf 14295474325) (lf 7379562420672666271798) (lf 14295474325) (lf 14295474325)) (node (lf 1892553) (lf 9150639028225121796196) (lf 1892553) (lf 1892553)) (lf 2056439) (lf 1053958868151468043)) (node (node (lf 990878240020267148) (lf 116553870311482) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 990910679573217428) (lf 1130494776672829472) (lf 990910679573217428) (lf 990910679573217428)) (lf 3211529) (lf 9150449837458353291292)) (node (node (lf 90068884532267569981440010) (lf 9150639008433912496192) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15101305051) (lf 81370169294868) (lf 15101305051) (lf 15101305051)) (lf 3440973) (lf 117653516009512))) (node (node (node (lf 79791760605864921497911300) (lf 8412580083304722071596) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4362575901) (lf 9150566961834990714964) (lf 4362575901) (lf 4362575901)) (lf 137454793089194) (lf 954857684640038923)) (node (node (lf 10134659209) (lf 1008906378532192310) (lf 10134659209) (lf 10134659209)) (node (lf 13490495625) (lf 1130496974085505032) (lf 13490495625) (lf 13490495625)) (lf 8121147447) (lf 1053967664244621323)) (node (node (lf 15101075617) (lf 1026943867054456890) (lf 15101075617) (lf 15101075617)) (node (lf 53332287348809) (lf 137999850012710) (lf 53332287348809) (lf 53332287348809)) (lf 3227925) (lf 8412670146501176623132)) (node (node (lf 97318390292621) (lf 9150539933640156676168) (lf 97318390292621) (lf 97318390292621)) (node (lf 12986944728738600517664) (lf 101166210727974) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3473755) (lf 1116998268757737512))) (node (node (node (lf 9961448981879765155846) (lf 1053936877918847020) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 1153027619828400288) (lf 8634085150467459645526) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 15906726061) (lf 5100748811)) (node (node (lf 828750302433935496) (lf 8855419040162426601526) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 100344827939107644646129676) (lf 137998105296908) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 136905708208312) (lf 954848888546983964)) (node (node (lf 1351717) (lf 954868679756578880) (lf 1351717) (lf 1351717)) (node (lf 136904298930389) (lf 16845832286) (lf 136904298930389) (lf 136904298930389)) (lf 3522845) (lf 9150620974244193681436)) (node (node (lf 62126769446953) (lf 9150593976835685220424) (lf 62126769446953) (lf 62126769446953)) (lf 15772475619) (lf 3309935) (lf 126450682921000)))) (node (node (node (node (lf 1597573) (lf 1117012562409111592) (lf 1597573) (lf 1597573)) (node (lf 101167016476820) (lf 1035945568885194828) (lf 101167016476820) (lf 101167016476820)) (lf 6913040457) (lf 3506557)) (node (node (lf 12013756563) (lf 9150666019036560490540) (lf 12013756563) (lf 12013756563)) (node (lf 117111478853765) (lf 9150666044325327929434) (lf 117111478853765) (lf 117111478853765)) (lf 16175169712) (lf 954873077803057163)) (node (node (lf 15944730714125) (lf 1008911876090232890) (lf 15944730714125) (lf 15944730714125)) (node (lf 8043744303020015894674) (lf 1130491477735243802) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17249018049) (lf 8486322014807327686684)) (node (node (lf 26940786663461) (lf 8265123235300205346880) (lf 26940786663461) (lf 26940786663461)) (node (lf 137453652033690) (lf 74773099577352) (lf 137453652033690) (lf 137453652033690)) (lf 3350935) (lf 963870381587218472))) (node (node (node (lf 13221568645) (lf 819749695282135084) (lf 13221568645) (lf 13221568645)) (node (lf 136902151184567) (lf 1080990361923141708) (lf 136902151184567) (lf 136902151184567)) (lf 7583899689) (lf 116553870016523)) (node (node (lf 10537312389) (lf 8043645207327418089526) (lf 10537312389) (lf 10537312389)) (node (lf 15503909059) (lf 9150666050922397696102) (lf 15503909059) (lf 15503909059)) (lf 2056419) (lf 1053959967663112203)) (node (node (lf 270367) (lf 1008922871206674490) (lf 270367) (lf 270367)) (node (lf 1761367) (lf 137999447359520) (lf 1761367) (lf 1761367)) (lf 3178765) (lf 8265042150715703230492)) (node (node (lf 128654404575394) (lf 981894675969966152) (lf 128654404575394) (lf 128654404575394)) (node (lf 15101304989) (lf 765696605356900378) (lf 15101304989) (lf 15101304989)) (lf 3375445) (lf 126450682773544))) (node (node (node (lf 352267) (lf 9150449846254446313516) (lf 352267) (lf 352267)) (node (lf 532535) (lf 8855446078252865290324) (lf 532535) (lf 532535)) (lf 7584194667) (lf 1035922479140667403)) (node (node (lf 14563942551) (lf 1116992771199696950) (lf 14563942551) (lf 14563942551)) (node (lf 58829979623499) (lf 137997836746760) (lf 58829979623499) (lf 58829979623499)) (lf 16712130791) (lf 1080990361923141643)) (node (node (lf 2885984291) (lf 1035953265466703930) (lf 2885984291) (lf 2885984291)) (node (lf 66526963769429) (lf 138001058709546) (lf 66526963769429) (lf 66526963769429)) (lf 3227927) (lf 8412679153700431380508)) (node (node (lf 1062946280693907620) (lf 8486466154184659615816) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123709823844512) (lf 101166881570864) (lf 123709823844512) (lf 123709823844512)) (lf 3408225) (lf 981894675969933352))) (node (node (node (lf 5435957261) (lf 9150539918246993887276) (lf 5435957261) (lf 5435957261)) (node (lf 14161584323) (lf 8634103164865969160278) (lf 14161584323) (lf 14161584323)) (lf 62129856929895) (lf 126450682773515)) (node (node (lf 1269787) (lf 9150593966940080570422) (lf 1269787) (lf 1269787)) (node (lf 62128917192781) (lf 1130496974890811412) (lf 62128917192781) (lf 62128917192781)) (lf 893021) (lf 1035913683047612444)) (node (node (lf 15369281699) (lf 1026926274868248640) (lf 15369281699) (lf 15369281699)) (node (lf 16711885013) (lf 138003205521482) (lf 16711885013) (lf 16711885013)) (lf 3227943) (lf 94561892663336)) (node (node (lf 132504104607917) (lf 9150611991234194735176) (lf 132504104607917) (lf 132504104607917)) (lf 15772442787) (lf 3482023) (lf 963886874261880872))))) (node (node (node (node (node (lf 155653) (lf 1117009263874179112) (lf 155653) (lf 155653)) (node (lf 1466419) (lf 9150639012831959007304) (lf 1466419) (lf 1466419)) (lf 129757741858980) (lf 3408249)) (node (node (lf 5436088337) (lf 8486484153190006341676) (lf 5436088337) (lf 5436088337)) (node (lf 42336097181763) (lf 8855491115348650704982) (lf 42336097181763) (lf 42336097181763)) (lf 13503521126143666995246) (lf 105558217064459)) (node (node (lf 85232590957989897477251082) (lf 8634112154473037873206) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 6107619411) (lf 1130491477466808342) (lf 6107619411) (lf 6107619411)) (lf 2056429) (lf 774704901707366428)) (node (node (lf 1026915284114751620) (lf 8412670166292385923136) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 9150593986187843240136) (lf 16845226064) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3309867) (lf 981879282806915112))) (node (node (node (lf 1089541) (lf 1035953265466703912) (lf 1089541) (lf 1089541)) (node (lf 3691307031) (lf 1035947767908483148) (lf 3691307031) (lf 3691307031)) (lf 8121016393) (lf 3506559)) (node (node (lf 1243039678052057092) (lf 963870381587251254) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1026930679425286276) (lf 8855473106447699329120) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 958547) (lf 125351037075467)) (node (node (lf 85837127663780156267462668) (lf 1116998268757737530) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 102762974726248130400632852) (lf 138001058578458) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3195139) (lf 1080949679992553500)) (node (node (lf 26940786647049) (lf 9150593972437638709312) (lf 26940786647049) (lf 26940786647049)) (node (lf 6241869853) (lf 765688908775505932) (lf 6241869853) (lf 6241869853)) (lf 3522881) (lf 1053942375476805672))) (node (node (node (lf 13221666949) (lf 981879282807029804) (lf 13221666949) (lf 13221666949)) (node (lf 16711688377) (lf 8265105231896812109908) (lf 16711688377) (lf 16711688377)) (lf 58830516477995) (lf 126450682626059)) (node (node (lf 10256777031044682629126) (lf 9150449851752004452406) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 5973286981) (lf 1130480481410842632) (lf 5973286981) (lf 5973286981)) (lf 1728691) (lf 1053962166686400523)) (node (node (lf 53328528777233) (lf 1117010363385823290) (lf 53328528777233) (lf 53328528777233)) (node (lf 16577667287) (lf 1130496975964553252) (lf 16577667287) (lf 16577667287)) (lf 3211535) (lf 981870486714155036)) (node (node (lf 90671650296583557193433100) (lf 7896161336625625464904) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6510338135) (lf 84668704178202) (lf 6510338135) (lf 6510338135)) (lf 3408215) (lf 954868679756480552))) (node (node (node (lf 81000833945388945089052676) (lf 9150485875051465343020) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4362477601) (lf 8855473099850629562452) (lf 4362477601) (lf 4362477601)) (lf 7584194637) (lf 100060658843659)) (node (node (lf 14563942549) (lf 8265105215404137693238) (lf 14563942549) (lf 14563942549)) (node (lf 44535388921925) (lf 1130488178260787212) (lf 44535388921925) (lf 44535388921925)) (lf 16577650871) (lf 1117024657037197323)) (node (node (lf 11476967587) (lf 1117024657037197370) (lf 11476967587) (lf 11476967587)) (node (lf 119311441764553) (lf 138001058758704) (lf 119311441764553) (lf 119311441764553)) (lf 3244315) (lf 9150566931048665137180)) (node (node (lf 385067) (lf 8412697192288196706376) (lf 385067) (lf 385067)) (node (lf 1859683) (lf 118759604600920) (lf 1859683) (lf 1859683)) (lf 3457381) (lf 1080973869248479272)))) (node (node (node (node (lf 548875) (lf 1035945568885194792) (lf 548875) (lf 548875)) (node (lf 1466515) (lf 1008922871206674508) (lf 1466515) (lf 1466515)) (lf 1892455) (lf 3187075)) (node (node (lf 1812111379) (lf 8634103141776224976940) (lf 1812111379) (lf 1812111379)) (node (lf 55531042086981) (lf 9150593986731289870426) (lf 55531042086981) (lf 55531042086981)) (lf 7584211025) (lf 1008911876090232843)) (node (node (lf 119857237680274) (lf 9150639002936354357302) (lf 119857237680274) (lf 119857237680274)) (node (lf 14295916739) (lf 1130500273559961622) (lf 14295916739) (lf 14295916739)) (lf 1941725) (lf 8486276978811053899804)) (node (node (lf 88859811120685952419553286) (lf 8043744292016778559552) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12765570287955625001034) (lf 828753600028393480) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3506477) (lf 1080958476085461032))) (node (node (node (lf 4630585349) (lf 1053968763756265512) (lf 4630585349) (lf 4630585349)) (node (lf 9076626847213796245654) (lf 1026943867054456908) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7584129097) (lf 1035913683047514123)) (node (node (lf 10537312403) (lf 1035927976698921014) (lf 10537312403) (lf 10537312403)) (node (lf 14430052547) (lf 8855473108646722584676) (lf 14430052547) (lf 14430052547)) (lf 811091) (lf 981901273039798283)) (node (node (lf 86322065875085) (lf 1035937872303685690) (lf 86322065875085) (lf 86322065875085)) (node (lf 121510599237829) (lf 137999044821018) (lf 121510599237829) (lf 121510599237829)) (lf 3318163) (lf 8412580074508629049372)) (node (node (lf 90067113590792198824411146) (lf 8855473088855513284672) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6241820749) (lf 76972122832908) (lf 6241820749) (lf 6241820749)) (lf 3293515) (lf 109955995090984))) (node (node (node (lf 319495) (lf 864785691555921964) (lf 319495) (lf 319495)) (node (lf 4094124077) (lf 8855401042256591503444) (lf 4094124077) (lf 4094124077)) (lf 13355929156955920744490) (lf 94561892663307)) (node (node (lf 118209782145171) (lf 9150485880549023481910) (lf 118209782145171) (lf 118209782145171)) (node (lf 48933703852041) (lf 1130491476527284232) (lf 48933703852041) (lf 48933703852041)) (lf 958549) (lf 1080987063388209163)) (node (node (lf 12953329821) (lf 1053962166686400570) (lf 12953329821) (lf 12953329821)) (node (lf 53332287348821) (lf 1130500274633703462) (lf 53332287348821) (lf 53332287348821)) (lf 3326223) (lf 1080949679992700956)) (node (node (lf 90673421238057828838834188) (lf 8486457146985404858440) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53332689952801) (lf 828759099599880230) (lf 53332689952801) (lf 53332689952801)) (lf 3359067) (lf 1026926274868150312))) (node (node (node (lf 11543879812) (lf 1008900880974053420) (lf 11543879812) (lf 11543879812)) (node (lf 140750441873584) (lf 9150566962934502342742) (lf 140750441873584) (lf 140750441873584)) (lf 7315497005) (lf 1080963973643681803)) (node (node (lf 12416458889) (lf 8265123229802647207990) (lf 12416458889) (lf 12416458889)) (node (lf 100344237589254090412032012) (lf 792710508083281932) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 140754200477912) (lf 864776894657396764)) (node (node (lf 12013887651) (lf 8486403099391829803072) (lf 12013887651) (lf 12013887651)) (node (lf 136903762043081) (lf 138000521347120) (lf 136903762043081) (lf 136903762043081)) (lf 3440925) (lf 8855464061865049227292)) (node (node (lf 35737416605737) (lf 8486511190180933402696) (lf 35737416605737) (lf 35737416605737)) (node (lf 15772459235) (lf 118753162035274) (lf 15772459235) (lf 15772459235)) (lf 3506539) (lf 119852807847976)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026940568519524392) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416491669) (lf 1117009263874179148) (lf 12416491669) (lf 12416491669)) (lf 135255434215590) (lf 3416479)) (node (node (lf 10403094675) (lf 9150620983040286703660) (lf 10403094675) (lf 10403094675)) (node (lf 125907571876035) (lf 8855473103149164445786) (lf 125907571876035) (lf 125907571876035)) (lf 13577312605488510795824) (lf 1053947873035026443)) (node (node (lf 1286173) (lf 954868679756480570) (lf 1286173) (lf 1286173)) (node (lf 14430134419) (lf 1130522263792844822) (lf 14430134419) (lf 14430134419)) (lf 210014640652382) (lf 7084369465202851627036)) (node (node (lf 15436406946) (lf 8634040102376557953088) (lf 15436406946) (lf 15436406946)) (node (lf 12765570287405265141786) (lf 882780299124572168) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3391803) (lf 900819985864507432))) (node (node (node (lf 9463472261) (lf 1117021358502264872) (lf 9463472261) (lf 9463472261)) (node (lf 1515703) (lf 1080989262411497548) (lf 1515703) (lf 1515703)) (lf 6778593321) (lf 100059182333963)) (node (node (lf 1220741) (lf 864791189114060854) (lf 1220741) (lf 1220741)) (node (lf 15503909065) (lf 9150666049822886068324) (lf 15503909065) (lf 15503909065)) (lf 2023651) (lf 1080980466318344203)) (node (node (lf 990879889489035404) (lf 119852807847994) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 972894631594852500) (lf 1130496975696117792) (lf 972894631594852500) (lf 972894631594852500)) (lf 3227913) (lf 900805692481929244)) (node (node (lf 129204227498147) (lf 9150666030031676768320) (lf 129204227498147) (lf 129204227498147)) (node (lf 14832853205) (lf 81370169344020) (lf 14832853205) (lf 14832853205)) (lf 3457357) (lf 119852807700520))) (node (node (node (lf 13422895236) (lf 8486367059599694495788) (lf 13422895236) (lf 13422895236)) (node (lf 4094009373) (lf 8412724220483030745172) (lf 4094009373) (lf 4094009373)) (lf 1126029664987136170) (lf 981879282806915083)) (node (node (lf 14563860629) (lf 1026920777310109750) (lf 14563860629) (lf 14563860629)) (node (lf 14564270217) (lf 1130500272620437512) (lf 14564270217) (lf 14564270217)) (lf 974951) (lf 1080989262411497483)) (node (node (lf 123158188531868) (lf 1035951066443415610) (lf 123158188531868) (lf 123158188531868)) (node (lf 66526963769431) (lf 137999850127398) (lf 66526963769431) (lf 66526963769431)) (lf 3277077) (lf 8486457122796149047324)) (node (node (lf 95119232770189) (lf 8043744296414825070664) (lf 95119232770189) (lf 95119232770189)) (node (lf 12986944728738600452128) (lf 101166478917674) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3490139) (lf 109956263641128))) (node (node (node (lf 1140957193) (lf 1080958476085723180) (lf 1140957193) (lf 1140957193)) (node (lf 1597507) (lf 8855446079352376918102) (lf 1597507) (lf 1597507)) (lf 16175177957) (lf 116553870163979)) (node (node (lf 972878685320429716) (lf 9150566945342316298294) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 100344827939109294114897932) (lf 137998105427980) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 140754200232120) (lf 981870486713860124)) (node (node (lf 55528357437477) (lf 963875879145537600) (lf 55528357437477) (lf 55528357437477)) (node (lf 15101272277) (lf 16845832302) (lf 15101272277) (lf 15101272277)) (lf 3178785) (lf 9150638988642703196188)) (node (node (lf 91880723694654925561987088) (lf 8486529204579442917448) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 15504007363) (lf 3342703) (lf 128649974612008)))) (node (node (node (node (lf 1335443) (lf 1026943867054456872) (lf 1335443) (lf 1335443)) (node (lf 11946721428) (lf 1080981565829988428) (lf 11946721428) (lf 11946721428)) (lf 6913040425) (lf 3539325)) (node (node (lf 7748434236364146507923) (lf 864791188308705334) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125907571875973) (lf 8486529217773582450784) (lf 125907571875973) (lf 125907571875973)) (lf 140753663525040) (lf 1026930672914726923)) (node (node (lf 18143888187405) (lf 1026926274868150330) (lf 18143888187405) (lf 18143888187405)) (node (lf 1744981) (lf 1130493676758532122) (lf 1744981) (lf 1744981)) (lf 17248952545) (lf 864776894657544220)) (node (node (lf 22542605918217) (lf 8412697187890150195264) (lf 22542605918217) (lf 22542605918217)) (node (lf 1810525) (lf 972852292611670024) (lf 1810525) (lf 1810525)) (lf 3408193) (lf 981884780365135912))) (node (node (node (lf 10000375941) (lf 8043600165833586163756) (lf 10000375941) (lf 10000375941)) (node (lf 16711622839) (lf 1117019159478976588) (lf 16711622839) (lf 16711622839)) (lf 8120770601) (lf 117653515862027)) (node (node (lf 14295474325) (lf 8265006136212335362102) (lf 14295474325) (lf 14295474325)) (node (lf 126458200129730) (lf 9150666053121420951658) (lf 126458200129730) (lf 126458200129730)) (lf 2056403) (lf 1080981565829988363)) (node (node (lf 253979) (lf 1080980466318344250) (lf 253979) (lf 253979)) (node (lf 52232775720983) (lf 1130522264463933472) (lf 52232775720983) (lf 52232775720983)) (lf 3244301) (lf 8486403079600620503068)) (node (node (lf 15704875170) (lf 1008916274136842312) (lf 15704875170) (lf 15704875170)) (node (lf 14832803997) (lf 828759098794573850) (lf 14832803997) (lf 14832803997)) (lf 3391829) (lf 131948912001064))) (node (node (node (lf 614411) (lf 900814488574951468) (lf 614411) (lf 614411)) (node (lf 483383) (lf 9150593983432754987092) (lf 483383) (lf 483383)) (lf 7315742821) (lf 1053936877918584843)) (node (node (lf 12416376969) (lf 7896161326730020814902) (lf 12416376969) (lf 12416376969)) (node (lf 58829979607107) (lf 1130522262853320712) (lf 58829979607107) (lf 58829979607107)) (lf 16712130775) (lf 1117019159478976523)) (node (node (lf 2886000675) (lf 1080989262411497530) (lf 2886000675) (lf 2886000675)) (node (lf 66526426865737) (lf 138000118399018) (lf 66526426865737) (lf 66526426865737)) (lf 3277079) (lf 8265123215508996046876)) (node (node (lf 1062944631225090188) (lf 8634040106774604464200) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1153045214430691488) (lf 972878686393663536) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3440993) (lf 1008916274136809512))) (node (node (node (lf 2214731785) (lf 8412679162496524402732) (lf 2214731785) (lf 2214731785)) (node (lf 15235326147) (lf 8855464093750886432854) (lf 15235326147) (lf 15235326147)) (lf 7584211051) (lf 128649974464519)) (node (node (lf 50029725442067) (lf 8486529194683838267446) (lf 50029725442067) (lf 50029725442067)) (node (lf 62128917192777) (lf 1130500273425743892) (lf 62128917192777) (lf 62128917192777)) (lf 892989) (lf 1053928081825529884)) (node (node (lf 11611185285) (lf 1035933474257207360) (lf 11611185285) (lf 11611185285)) (node (lf 136904298930377) (lf 16845094986) (lf 136904298930377) (lf 136904298930377)) (lf 3260711) (lf 864785690750451752)) (node (node (lf 12886352044) (lf 8634112164368642523208) (lf 12886352044) (lf 12886352044)) (lf 1876069) (lf 3359091) (lf 1008922871206674472))))) (node (node (node (node (node (lf 286725) (lf 981902372551442472) (lf 286725) (lf 286725)) (node (lf 3959873587) (lf 9150666034429723279432) (lf 3959873587) (lf 3959873587)) (lf 125909249589412) (lf 3424633)) (node (node (lf 5436219409) (lf 8855419034664868462636) (lf 5436219409) (lf 5436219409)) (node (lf 46734412161093) (lf 9150639020528540401750) (lf 46734412161093) (lf 46734412161093)) (lf 1974385) (lf 954868679756480523)) (node (node (lf 85232590957989897410068490) (lf 8855473083357955145782) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5839151123) (lf 1130493676490096662) (lf 5839151123) (lf 5839151123)) (lf 2056413) (lf 7084324429206577840156)) (node (node (lf 56628540153895) (lf 8486457142587358347328) (lf 56628540153895) (lf 56628540153895)) (node (lf 51133398212635) (lf 138003205570648) (lf 51133398212635) (lf 51133398212635)) (lf 3375405) (lf 1026915279751708712))) (node (node (node (lf 872488965) (lf 1053967664244621352) (lf 872488965) (lf 872488965)) (node (lf 828762948696850582) (lf 1053962166686400588) (lf 828762948696850582) (lf 828762948696850582)) (lf 8121016361) (lf 85764591550475)) (node (node (lf 1243039678521843716) (lf 981884780365168694) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 1026937276495052932) (lf 8855491120846208843872) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 958515) (lf 126450682920971)) (node (node (lf 85837127663781805736230924) (lf 963880277192015930) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 102762974726246480931749908) (lf 1130511268944838682) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3227907) (lf 1116978477548388380)) (node (node (lf 3288670217) (lf 8486529200181396406336) (lf 3288670217) (lf 3288670217)) (node (lf 6510321749) (lf 101164465602572) (lf 6510321749) (lf 6510321749)) (lf 3547567) (lf 1080963973643681832))) (node (node (node (lf 13221798021) (lf 1026915279751823404) (lf 13221798021) (lf 13221798021)) (node (lf 3959775259) (lf 8412679184486756958292) (lf 3959775259) (lf 3959775259)) (lf 13355938164705535475786) (lf 128649974317067)) (node (node (lf 84023517546408279781031942) (lf 8412616117599299239990) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 48933166948361) (lf 1130484879457419272) (lf 48933166948361) (lf 48933166948361)) (lf 1126035161941164210) (lf 1080983764853276683)) (node (node (lf 53330676293661) (lf 1008926169741606970) (lf 53330676293661) (lf 53330676293661)) (node (lf 14564384919) (lf 137999715909668) (lf 14564384919) (lf 14564384919)) (lf 3244303) (lf 1008892084881031196)) (node (node (lf 90673421238059478307651620) (lf 8043735289215570313288) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6376087639) (lf 84668704227354) (lf 6376087639) (lf 6376087639)) (lf 3424599) (lf 963875879145439272))) (node (node (node (lf 81000834017446539126980612) (lf 954857684640301100) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1441187618913386528) (lf 9150639019429028773972) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 7584194605) (lf 1008906378532012043)) (node (node (lf 12416360585) (lf 8412679167994082541622) (lf 12416360585) (lf 12416360585)) (node (lf 44535388921869) (lf 720652914045222924) (lf 44535388921869) (lf 44535388921869)) (lf 1117028512710705334) (lf 774704900767809564)) (node (node (lf 12013838499) (lf 900825483691229248) (lf 12013838499) (lf 12013838499)) (node (lf 136903762043093) (lf 138000521052208) (lf 136903762043093) (lf 136903762043093)) (lf 3277083) (lf 8412724189696705167388)) (node (node (lf 385063) (lf 8634058121173113978952) (lf 385063) (lf 385063)) (node (lf 7181475939) (lf 118759604731992) (lf 7181475939) (lf 7181475939)) (lf 3359083) (lf 1117002666804314152)))) (node (node (node (node (lf 286739) (lf 1080981565829988392) (lf 286739) (lf 286739)) (node (lf 12282388643) (lf 1026937269984591948) (lf 12282388643) (lf 12282388643)) (lf 61029808365607) (lf 3219847)) (node (node (lf 1812127763) (lf 8855464070661142249516) (lf 1812127763) (lf 1812127763)) (node (lf 55531042021381) (lf 8486529214475047567450) (lf 55531042021381) (lf 55531042021381)) (lf 7584210993) (lf 1026926274868150283)) (node (node (lf 14631010459) (lf 9150666024534118629430) (lf 14631010459) (lf 14631010459)) (node (lf 14295916691) (lf 138001058545686) (lf 14295916691) (lf 14295916691)) (lf 140754267504860) (lf 8855211860285916020764)) (node (node (lf 88859811120685952352403462) (lf 8265105220901695832128) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12765570287955625000986) (lf 828759097586614280) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3522861) (lf 1116987273641295912))) (node (node (node (lf 1409392645) (lf 1080990361923141672) (lf 1409392645) (lf 1409392645)) (node (lf 1107986675685179542) (lf 1080987063388209228) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 7584129065) (lf 1080949679992307723)) (node (node (lf 14295408787) (lf 1053942375476838454) (lf 14295408787) (lf 14295408787)) (node (lf 15503794371) (lf 9150621013826612281444) (lf 15503794371) (lf 15503794371)) (lf 679987) (lf 1026937269984591883)) (node (node (lf 720662262378037388) (lf 1080973869248479290) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 121510330671253) (lf 137999044952090) (lf 121510330671253) (lf 121510330671253)) (lf 3482023) (lf 8486367050803601473564)) (node (node (lf 90068884478223274941366282) (lf 9150620994035402981440) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6241820701) (lf 765693306822017044) (lf 6241820701) (lf 6241820701)) (lf 3375437) (lf 5100748840))) (node (node (node (lf 9740061023700435124228) (lf 7896071249239915102252) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4094124061) (lf 9150548947436481200212) (lf 4094124061) (lf 4094124061)) (lf 13355938164155175485482) (lf 864785690750451723)) (node (node (lf 117659959222418) (lf 954863182198439990) (lf 117659959222418) (lf 117659959222418)) (node (lf 5436416009) (lf 1130493675550572552) (lf 5436416009) (lf 5436416009)) (lf 991351) (lf 1117015860944044043)) (node (node (lf 15100813469) (lf 1080983764853276730) (lf 15100813469) (lf 15100813469)) (node (lf 48934106603593) (lf 138001058676774) (lf 48934106603593) (lf 48934106603593)) (lf 3178773) (lf 1116978477548535836)) (node (node (lf 90673421238059478307602444) (lf 8634031099575349706824) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 53332287299617) (lf 101166210482214) (lf 53332287299617) (lf 53332287299617)) (lf 3391835) (lf 1035933474257109032))) (node (node (node (lf 11544002701) (lf 1026915279751970860) (lf 11544002701) (lf 11544002701)) (node (lf 140750441873568) (lf 8412724221582542372950) (lf 140750441873568) (lf 140750441873568)) (lf 16175177963) (lf 1116992771199516683)) (node (node (lf 14563942537) (lf 8412697182392592056374) (lf 14563942537) (lf 14563942537)) (node (lf 100344827885064449117683724) (lf 1130500272888872972) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 140754200477880) (lf 900805692213231644)) (node (node (lf 15235113123) (lf 8855337980866691924032) (lf 15235113123) (lf 15235113123)) (node (lf 16711885015) (lf 16845832266) (lf 16711885015) (lf 16711885015)) (lf 3473693) (lf 9150611967044938924060)) (node (node (lf 62125695672361) (lf 8634085142770878251080) (lf 62125695672361) (lf 62125695672361)) (node (lf 15369789635) (lf 6308888650) (lf 15369789635) (lf 15369789635)) (lf 3539307) (lf 123151745384488)))) (node (node (node (node (lf 1204357) (lf 1035947767908483112) (lf 1204357) (lf 1204357)) (node (lf 12349489316) (lf 1008923970718318668) (lf 12349489316) (lf 12349489316)) (lf 7584145509) (lf 3441021)) (node (node (lf 14161191059) (lf 8855491092258906521644) (lf 14161191059) (lf 14161191059)) (node (lf 125908377182403) (lf 8855491117547673960538) (lf 125908377182403) (lf 125908377182403)) (lf 17181843692) (lf 1080969471201902603)) (node (node (lf 18143888236565) (lf 963875879145439290) (lf 18143888236565) (lf 18143888236565)) (node (lf 14698569923) (lf 137998776385558) (lf 14698569923) (lf 14698569923)) (lf 17249018097) (lf 8043600157037493141532)) (node (node (lf 126456052375714) (lf 8855401031261475225664) (lf 126456052375714) (lf 126456052375714)) (node (lf 137453719216338) (lf 7969876220142187741192) (lf 137453719216338) (lf 137453719216338)) (lf 3506491) (lf 100060658843688))) (node (node (node (lf 10000343173) (lf 1117024657037197352) (lf 10000343173) (lf 10000343173)) (node (lf 16711622839) (lf 1117018059967332428) (lf 16711622839) (lf 16711622839)) (lf 8121098313) (lf 105557411561483)) (node (node (lf 14295408773) (lf 7822284278442500816950) (lf 14295408773) (lf 14295408773)) (node (lf 1761475) (lf 8855491124144743727206) (lf 1761475) (lf 1761475)) (lf 2023635) (lf 1117009263874179083)) (node (node (lf 2214846491) (lf 123151745384506) (lf 2214846491) (lf 2214846491)) (node (lf 990909030104334484) (lf 1130500274231050272) (lf 990909030104334484) (lf 990909030104334484)) (lf 3260681) (lf 7822320292945868685340)) (node (node (lf 11544125602) (lf 954873077803089992) (lf 11544125602) (lf 11544125602)) (node (lf 14832853149) (lf 101165136740374) (lf 14832853149) (lf 14832853149)) (lf 3490125) (lf 123151745237032))) (node (node (node (lf 106507) (lf 8633941012189639344172) (lf 106507) (lf 106507)) (node (lf 4362559543) (lf 8486511196778003169364) (lf 4362559543) (lf 4362559543)) (lf 137454725906602) (lf 1008900880973791243)) (node (node (lf 10805764233) (lf 1035927976699068470) (lf 10805764233) (lf 10805764233)) (node (lf 118760746287240) (lf 138001058430984) (lf 118760746287240) (lf 118760746287240)) (lf 974935) (lf 1117018059967332363)) (node (node (lf 1335331) (lf 1080987063388209210) (lf 1335331) (lf 1335331)) (node (lf 66526426882121) (lf 137999850258470) (lf 66526426882121) (lf 66526426882121)) (lf 3162391) (lf 8855392004271011168284)) (node (node (lf 97318390243469) (lf 8265105225299742343240) (lf 97318390243469) (lf 97318390243469)) (node (lf 12986944727638820388896) (lf 93464797249578) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3539291) (lf 954873077803057192))) (node (node (node (lf 2214731789) (lf 1116987273641558060) (lf 2214731789) (lf 2214731789)) (node (lf 6644392003) (lf 9150593984532266614870) (lf 6644392003) (lf 6644392003)) (lf 16175177901) (lf 119852807700491)) (node (node (lf 972878684649324680) (lf 8486511180285328752694) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 53331750395977) (lf 1130488178797658132) (lf 53331750395977) (lf 53331750395977)) (lf 2056427) (lf 1008892084880736284)) (node (node (lf 11611185315) (lf 981890277923455040) (lf 11611185315) (lf 11611185315)) (node (lf 136903762026697) (lf 138001863524420) (lf 136903762026697) (lf 136903762026697)) (lf 3211553) (lf 9150666010240467468316)) (node (node (lf 91882494582086001678942224) (lf 8634103157169387765832) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 15504007331) (lf 3408241) (lf 131948912148520)))) (node (node (node (node (lf 1597587) (lf 1035951066443415592) (lf 1597587) (lf 1597587)) (node (lf 12349374612) (lf 1117010363385823308) (lf 12349374612) (lf 12349374612)) (lf 8121098343) (lf 3383707)) (node (node (lf 1220629) (lf 900819985864540214) (lf 1220629) (lf 1220629)) (node (lf 125908377182341) (lf 8634103170363527299168) (lf 125908377182341) (lf 125908377182341)) (lf 17181843632) (lf 1035937872303685643)) (node (node (lf 33537319477269) (lf 1035933474257109050) (lf 33537319477269) (lf 33537319477269)) (node (lf 46734814781461) (lf 1130494776270176282) (lf 46734814781461) (lf 46734814781461)) (lf 17248952513) (lf 963856087936090140)) (node (node (lf 26940786663433) (lf 8486484164185122619456) (lf 26940786663433) (lf 26940786663433)) (node (lf 6510321755) (lf 972852293685411848) (lf 6510321755) (lf 6510321755)) (lf 3440961) (lf 1008906378532012072))) (node (node (node (lf 11074117765) (lf 8412535047308448284716) (lf 11074117765) (lf 11074117765)) (node (lf 1581241) (lf 1080992560946430028) (lf 1581241) (lf 1581241)) (lf 1925227) (lf 119852807553035)) (node (node (lf 14295408773) (lf 8412580088802280210486) (lf 14295408773) (lf 14295408773)) (node (lf 1646665) (lf 137998105485324) (lf 1646665) (lf 1646665)) (lf 2056371) (lf 1117010363385823243)) (node (node (lf 253975) (lf 1117009263874179130) (lf 253975) (lf 253975)) (node (lf 12618104422856315822162) (lf 137999447474208) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3260685) (lf 8855337961075482624028)) (node (node (lf 1417261) (lf 1035937872303718472) (lf 1417261) (lf 1417261)) (node (lf 1008927827197329564) (lf 101165405126682) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3424597) (lf 136347495383080))) (node (node (node (lf 1155085) (lf 8486403088396713525292) (lf 1155085) (lf 1155085)) (node (lf 483359) (lf 8486529211176512684116) (lf 483359) (lf 483359)) (lf 7315742797) (lf 1116987273641295883)) (node (node (lf 14563860617) (lf 8265096208204882935862) (lf 14563860617) (lf 14563860617)) (node (lf 12175256454401242972170) (lf 137997836861448) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 16712130743) (lf 1080992560946429963)) (node (node (lf 3422904355) (lf 1117018059967332410) (lf 3422904355) (lf 3422904355)) (node (lf 66526963769417) (lf 138000118448170) (lf 66526963769417) (lf 66526963769417)) (lf 3293463) (lf 8412697168098940895260)) (node (node (lf 1062946280693858444) (lf 8855401035659521736776) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 140752589652128) (lf 107764488208452) (lf 140752589652128) (lf 140752589652128)) (lf 3490145) (lf 1026930672914726952))) (node (node (node (lf 3288473609) (lf 8486466138791496826924) (lf 3288473609) (lf 3288473609)) (node (lf 1728707) (lf 9150611998930776129622) (lf 1728707) (lf 1728707)) (lf 7584211047) (lf 128649974464523)) (node (node (lf 50031738724379) (lf 8634103147273783115830) (lf 50031738724379) (lf 50031738724379)) (node (lf 1728595) (lf 137998642003988) (lf 1728595) (lf 1728595)) (lf 761917) (lf 1080949679992406044)) (node (node (lf 15369347237) (lf 1053947873035124800) (lf 15369347237) (lf 15369347237)) (node (lf 15101272265) (lf 16845226058) (lf 15101272265) (lf 15101272265)) (lf 3309863) (lf 900814488306286632)) (node (node (lf 16107577516) (lf 8855473093253559795784) (lf 16107577516) (lf 16107577516)) (lf 7315693637) (lf 3391859) (lf 1026937269984591912))))) (node (node (node (node (node (lf 548869) (lf 1008923970718318632) (lf 548869) (lf 548869)) (node (lf 1499315) (lf 963886874261880908) (lf 1499315) (lf 1499315)) (lf 1062975421309026468) (lf 3449251)) (node (node (lf 1204243) (lf 9150566939844758159404) (lf 1204243) (lf 1204243)) (node (lf 55530505183301) (lf 9150666042126304673878) (lf 55530505183301) (lf 55530505183301)) (lf 7584211053) (lf 963875879145439243)) (node (node (lf 120407060603027) (lf 9150620988537844842550) (lf 120407060603027) (lf 120407060603027)) (node (lf 14430150867) (lf 1130494776001740822) (lf 14430150867) (lf 14430150867)) (lf 2105581) (lf 8043555121041219354652)) (node (node (lf 88858040197222780681601030) (lf 8855392024062220468288) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 52232909840411) (lf 7852638302) (lf 52232909840411) (lf 52232909840411)) (lf 3391789) (lf 1035922479140667432))) (node (node (node (lf 1409359877) (lf 1080989262411497512) (lf 1409359877) (lf 1409359877)) (node (lf 1107986675685277862) (lf 1080983764853276748) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 6912811049) (lf 85765799510027)) (node (node (lf 1220755) (lf 1008906378532044854) (lf 1220755) (lf 1220755)) (node (lf 1026937276696404100) (lf 9150639026026098540640) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 974947) (lf 128649974611979)) (node (node (lf 88521223397525) (lf 1008916274136809530) (lf 88521223397525) (lf 88521223397525)) (node (lf 102762974726248130400518164) (lf 137999044657178) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3252619) (lf 7896071240443822080028)) (node (node (lf 1400875) (lf 8855464081656258527296) (lf 1400875) (lf 1400875)) (node (lf 6510321741) (lf 101164465651724) (lf 6510321741) (lf 6510321741)) (lf 3260741) (lf 1116992771199516712))) (node (node (node (lf 73735) (lf 1080958476085575724) (lf 73735) (lf 73735)) (node (lf 11584825526706189451290) (lf 8486466160781729382484) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 13355938164705535475754) (lf 136347495235595)) (node (node (lf 12282159251) (lf 8486403093894271664182) (lf 12282159251) (lf 12282159251)) (node (lf 4899512329) (lf 1130485978969063432) (lf 4899512329) (lf 4899512329)) (lf 991349) (lf 1117012562409111563)) (node (node (lf 10625612834976808796176) (lf 1026940568519524410) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1108004270019068054) (lf 137999716040740) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3260687) (lf 1026906483658948636)) (node (node (lf 90673421184014633310388236) (lf 8265096218100487585864) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1843297) (lf 101165807829024) (lf 1843297) (lf 1843297)) (lf 3490135) (lf 981890277923356712))) (node (node (node (lf 94568470126724) (lf 963864884029259820) (lf 94568470126724) (lf 94568470126724)) (node (lf 106115288670369) (lf 9150666041026793046100) (lf 106115288670369) (lf 106115288670369)) (lf 7315693645) (lf 1026920777309929483)) (node (node (lf 14563844233) (lf 8855401025763917086774) (lf 14563844233) (lf 14563844233)) (node (lf 59928820162629) (lf 1130494775330652172) (lf 59928820162629) (lf 59928820162629)) (lf 2039929) (lf 819740897712603164)) (node (node (lf 15235063971) (lf 7896107289032050409536) (lf 15235063971) (lf 15235063971)) (node (lf 14564384981) (lf 138000521101360) (lf 14564384981) (lf 14564384981)) (lf 3293467) (lf 8855446047466539712540)) (node (node (lf 909359) (lf 8855419050058031251528) (lf 909359) (lf 909359)) (node (lf 7181492323) (lf 972885277557784644) (lf 7181492323) (lf 7181492323)) (lf 3391851) (lf 116553870311464)))) (node (node (node (node (lf 548883) (lf 1117010363385823272) (lf 548883) (lf 548883)) (node (lf 12282388627) (lf 1035944469373550668) (lf 12282388627) (lf 12282388627)) (lf 65428391780391) (lf 3375485)) (node (node (lf 3422740499) (lf 9150611975841031946284) (lf 3422740499) (lf 3422740499)) (node (lf 97926681115941660810297348) (lf 8855464095949909688410) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 62129856716849) (lf 1035933474257109003)) (node (node (lf 119857237680274) (lf 900825483422728250) (lf 119857237680274) (lf 119857237680274)) (node (lf 14698602707) (lf 137998776221718) (lf 14698602707) (lf 14698602707)) (lf 974959) (lf 9150359765465805717532)) (node (node (lf 127005875298467) (lf 8412679173491640680512) (lf 127005875298467) (lf 127005875298467)) (node (lf 12765570287955624935450) (lf 882806691161735176) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3178801) (lf 100059450884136))) (node (node (node (lf 2483134469) (lf 1117019159478976552) (lf 2483134469) (lf 2483134469)) (node (lf 1107986125593821334) (lf 1117015860944044108) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 8121000009) (lf 1116978477548142603)) (node (node (lf 1286293) (lf 1116992771199549494) (lf 1286293) (lf 1286293)) (node (lf 1761481) (lf 8855491123045232099428) (lf 1761481) (lf 1761481)) (lf 13651122103079349665842) (lf 1035944469373550603)) (node (node (lf 990879889489084564) (lf 1117002666804314170) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 990910679573217476) (lf 1130493677161185312) (lf 990910679573217476) (lf 990910679573217476)) (lf 3178761) (lf 8855301932278463594524)) (node (node (lf 90068884532267570048622602) (lf 8855491103254022799424) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6241755165) (lf 101165002522644) (lf 6241755165) (lf 6241755165)) (lf 3391821) (lf 116553870164008))) (node (node (node (lf 9740205138888510980100) (lf 8043645201829859950636) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4362575917) (lf 8265123246295321624660) (lf 4362575917) (lf 4362575917)) (lf 137454793089250) (lf 94563100622859)) (node (node (lf 10805764245) (lf 981884780365316150) (lf 10805764245) (lf 10805764245)) (node (lf 5973286921) (lf 1130494775062216712) (lf 5973286921) (lf 5973286921)) (lf 8121147479) (lf 1035953265466703883)) (node (node (lf 123708011454621) (lf 1117012562409111610) (lf 123708011454621) (lf 123708011454621)) (node (lf 66526426882133) (lf 137999849963558) (lf 66526426882133) (lf 66526426882133)) (lf 3195157) (lf 8265096193911231774748)) (node (node (lf 97318390292645) (lf 8855392028460266979400) (lf 97318390292645) (lf 97318390292645)) (node (lf 12986944728738600517712) (lf 101166210596902) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440987) (lf 1080969471201902632))) (node (node (node (lf 94568470126724) (lf 1035922479140929580) (lf 94568470126724) (lf 94568470126724)) (node (lf 140750441808032) (lf 8486511197877514797142) (lf 140750441808032) (lf 140750441808032)) (lf 15906726117) (lf 105557411708939)) (node (node (lf 14564139145) (lf 8486484158687564480566) (lf 14564139145) (lf 14564139145)) (node (lf 100344827939109294114947084) (lf 101164465954828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1153058410315055288) (lf 85767007567900)) (node (node (lf 8338730055520019054755) (lf 9150485886046581620800) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 123709622493385) (lf 16845832272) (lf 123709622493385) (lf 123709622493385)) (lf 3490077) (lf 8855473069064303984668)) (node (node (lf 62126769446957) (lf 8855446071655795523656) (lf 62126769446957) (lf 62126769446957)) (node (lf 15369789603) (lf 7382745168) (lf 15369789603) (lf 15369789603)) (lf 3285391) (lf 125351037075496)))) (node (node (node (node (lf 1335429) (lf 1080983764853276712) (lf 1335429) (lf 1335429)) (node (lf 12349489300) (lf 1026938369496236108) (lf 12349489300) (lf 12349489300)) (lf 8121016421) (lf 3473789)) (node (node (lf 10403111059) (lf 9150638997438796218412) (lf 10403111059) (lf 10403111059)) (node (lf 125908377215173) (lf 9150639022727563657306) (lf 125908377215173) (lf 125908377215173)) (lf 140753663525040) (lf 1116998268757737483)) (node (node (lf 18143888236557) (lf 981890277923356730) (lf 18143888236557) (lf 18143888236557)) (node (lf 14698569875) (lf 137998776516630) (lf 14698569875) (lf 14698569875)) (lf 17249018081) (lf 8412535038512355262492)) (node (node (lf 15436529831) (lf 9150548936441364922432) (lf 15436529831) (lf 15436529831)) (node (lf 1126020867820241050) (lf 972852292208951304) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3522875) (lf 954863182198259752))) (node (node (node (lf 11074084997) (lf 7084369473998944649260) (lf 11074084997) (lf 11074084997)) (node (lf 12953526455) (lf 1053968763756265548) (lf 12953526455) (lf 12953526455)) (lf 8121098281) (lf 5100601355)) (node (node (lf 1745045) (lf 7896071254737473241142) (lf 1745045) (lf 1745045)) (node (lf 1892547) (lf 9150639029324633423974) (lf 1892547) (lf 1892547)) (lf 2023603) (lf 1035945568885194763)) (node (node (lf 2214846487) (lf 136347495530554) (lf 2214846487) (lf 2214846487)) (node (lf 990910679573102740) (lf 137999447310368) (lf 990910679573102740) (lf 990910679573102740)) (lf 3293449) (lf 8043681221830785957916)) (node (node (lf 15704883371) (lf 963880277192048712) (lf 15704883371) (lf 15704883371)) (node (lf 15101305045) (lf 82469680971798) (lf 15101305045) (lf 15101305045)) (lf 3539277) (lf 125351036928040))) (node (node (node (lf 221195) (lf 8855301941074556616748) (lf 221195) (lf 221195)) (node (lf 532539) (lf 8634085149367948017748) (lf 532539) (lf 532539)) (lf 1941613) (lf 1026915279751708683)) (node (node (lf 12416458903) (lf 1080963973643862070) (lf 12416458903) (lf 12416458903)) (node (lf 50032947060803) (lf 137997836697608) (lf 50032947060803) (lf 50032947060803)) (lf 7986798679) (lf 1053968763756265483)) (node (node (lf 2617548835) (lf 1117015860944044090) (lf 2617548835) (lf 2617548835)) (node (lf 53332287332425) (lf 1130500274902138922) (lf 53332287332425) (lf 53332287332425)) (lf 3211543) (lf 9150539909450900865052)) (node (node (lf 130304007577765) (lf 8412679177889687191624) (lf 130304007577765) (lf 130304007577765)) (node (lf 140752589652184) (lf 93465871106090) (lf 140752589652184) (lf 140752589652184)) (lf 3318163) (lf 963880277192015912))) (node (node (node (lf 3288473613) (lf 8412670155297269645356) (lf 3288473613) (lf 3288473613)) (node (lf 1614019) (lf 8486529212276024311894) (lf 1614019) (lf 1614019)) (lf 15906676909) (lf 125351036928011)) (node (node (lf 972878685320413320) (lf 8855446061760190873654) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 62127843418185) (lf 1130494775867523092) (lf 62127843418185) (lf 62127843418185)) (lf 2056411) (lf 1026906483658653724)) (node (node (lf 125905692565667) (lf 1008911876090331200) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564368585) (lf 16844980298) (lf 14564368585) (lf 14564368585)) (lf 3244321) (lf 819749693805658152)) (node (node (lf 91882494649641645491159056) (lf 8855464086054305038408) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 15772442819) (lf 3457393) (lf 136347495530536)))) (node (node (node (node (lf 1597603) (lf 1080987063388209192) (lf 1597603) (lf 1597603)) (node (lf 1499191) (lf 1008926169741606988) (lf 1499191) (lf 1499191)) (lf 7584145481) (lf 3408255)) (node (node (lf 1243008891726479364) (lf 100060658876470) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1026937276696404162) (lf 8855464099248444571744) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 140753663525040) (lf 1053952271081603079)) (node (node (lf 85837127663781805736280084) (lf 1053947873035026490) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 48933972254741) (lf 1130496975293464602) (lf 48933972254741) (lf 48933972254741)) (lf 17248821441) (lf 981870486714007580)) (node (node (lf 3288670247) (lf 8855419045659984740416) (lf 3288670247) (lf 3288670247)) (node (lf 6241869909) (lf 74774173433864) (lf 6241869909) (lf 6241869909)) (lf 3473729) (lf 1026920777309929512))) (node (node (node (lf 13221601413) (lf 8486322023603420708908) (lf 13221601413) (lf 13221601413)) (node (lf 16711688377) (lf 1117021358502264908) (lf 16711688377) (lf 16711688377)) (lf 61030076801099) (lf 123151745089547)) (node (node (lf 1237015) (lf 8486367065097252634678) (lf 1237015) (lf 1237015)) (node (lf 5436416069) (lf 137999716098084) (lf 5436416069) (lf 5436416069)) (lf 1859795) (lf 1026940568519524363)) (node (node (lf 778271) (lf 1008923970718318650) (lf 778271) (lf 778271)) (node (lf 103367511432038939215151126) (lf 137999447605280) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293453) (lf 9150485866255372320796)) (node (node (lf 26941055131661) (lf 1053952271081635912) (lf 26941055131661) (lf 26941055131661)) (node (lf 53332690034775) (lf 101165405175834) (lf 53332690034775) (lf 53332690034775)) (lf 3490133) (lf 900825483422728232))) (node (node (node (lf 42334217805837) (lf 8633977040986658373676) (lf 42334217805837) (lf 42334217805837)) (node (lf 1581121) (lf 8855464092651374805076) (lf 1581121) (lf 1581121)) (lf 7315742765) (lf 100059450884107)) (node (node (lf 14564139159) (lf 8855392018564662329398) (lf 14564139159) (lf 14564139159)) (node (lf 12175328511995280900106) (lf 137997836992520) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 16577781975) (lf 1117021358502264839)) (node (node (lf 6644129827) (lf 1117019159478976570) (lf 6644129827) (lf 6644129827)) (node (lf 12691900407449987498056) (lf 138000118562858) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3162395) (lf 8486484144393913319452)) (node (node (lf 3288719403) (lf 9150548940839411433544) (lf 3288719403) (lf 3288719403)) (node (lf 140752589619360) (lf 972885284000301124) (lf 140752589619360) (lf 140752589619360)) (lf 3514795) (lf 1035937872303685672))) (node (node (node (lf 5435957257) (lf 8855401020266358947884) (lf 5435957257) (lf 5435957257)) (node (lf 1859779) (lf 8855473100950141190230) (lf 1859779) (lf 1859779)) (lf 7584210991) (lf 131948912001035)) (node (node (lf 85231410240267290920763402) (lf 8855464076158700388406) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5839167571) (lf 137998642298900) (lf 5839167571) (lf 5839167571)) (lf 1711431637323710524) (lf 1116978477548240924)) (node (node (lf 125905692565637) (lf 1116998268757835840) (lf 125905692565637) (lf 125905692565637)) (node (lf 16711950553) (lf 7852507216) (lf 16711950553) (lf 16711950553)) (lf 3195179) (lf 94563100622888)) (node (node (lf 16107700401) (lf 9150620998433449492552) (lf 16107700401) (lf 16107700401)) (lf 107598678076771388835266596) (lf 3252619) (lf 1035944469373550632))))))
set_option maxRecDepth 524288 in
private def p20391 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7dc16d810283372d4c2888b54800f150c30685a9000e066c081c5430c1a16a42b0813b01f6015c5be81f705ba091417182e502062dd45798113070b00fc034419b827603ec02b851103362dec1708b5e800f1504305852f000d0b5e25e84b105ae033406f822685af04ec02b84f50036021c04881bb020a04041228af8835f20b4240883082bf2d840e88af282bb15842bf85a902b9023609d80570119001e023800682bb09140f1813b00ae0e241c282db08820b7c0d881af08d600340ac815f02ba06f428780ff0226094c02f85fb157a019c55f42618bce184c110c61f0a2507de2a0860b0a5e2d8464b8b5518c22d1a0e0c19d044614da062c1e103ca2d2a046c08d0446031207dccd101f601fc5c040fb99a22dec6688b8900ae011c09d81e700e2150c30685610afe16a407d8c9716be11041228cc70362003407f40fb99a22e2402b813b008e079c03885430c1a15fc5a980fb16be1104122815b036103ee6688b531712015c09d804703ce01c41c2838901f62da40ce848d03ce01c42a285ff0af21504305858f158213d40fb8c0904c206f40dc815502c606240c38b45081e103411081c10bf503ee2a1860d0a461504305853919a2015c02384f503a206dc0dd8af1037a05540128cd300c20b5c07d801299a700940324cd1870e14445be419b808e13d464b81bb16a6058c0f2819b16892bb603e807315d914ce001804e833701c40cd80290a8a14cc0284ccf999a2df2003c007009d152e2a58070999b14445bd4cc787460914220838707120b6c0d781b105be2b042878253198d332e58a8387161d33265c4838716f933066608b6095f32ccc08a8af8998f057c0ae846b0bf5331664d8b1f16590b8622082e08abb078c2ae42db83c609140078011020a0b6c0d84cc38a222da2660c51116bd32fe0f381e516a914ae220894a831314ac0c445fd81760cd2257c6130bfa12ba65ec2570f1d228e12c88a29973096465c4cbb89ee31ce45c825b122d3186023819b005201325a3cb61195a2d1a57bc233045115f6012802715ce304457b455d83ce2d8229bc0470a6e175c2be8187001a00146304537808e14dc2ae8c7298df31bc0c54cb989ee32de12b88a4996b14445b048c19182247a2c1c5d70b0532ce6598b2c995b058c6564cb3848a2d820e8c4f503a206da658cc7b00e132be306854300e116762ce8264995b13d40e781b88e571cac12b8720995702340604ca9848a06aa653c39d06060efc1c64ca5994207fa651c0590355328628085030929327e12781eb04c932761198216992f13d464b4c9b821a326c1198c5b097a12c411445938c26164a29fc5830bae14fa64dc10d04662c8a64cc1d500cd1676302859c992f05a40dd4c9589fe180c309861081c3140407080e504d93236067826c821b2304646823d09ee1404591810d04d9309e61383d0992708f410a4c918c3e173630985cc821b052c08646058c0e18122a4c54900e116ee30985ba991f02bc10b4c8b847a09b2460c25f09ea23046454c8d89ea247c460c25b09ea095c4604c8b84b222b2644c4f5036d304627b80930256043a2a7c54f0c1a14c258fcb1f08822c9a5a0cc111591068e0d18b408427084c5624c87966e04dc5874c6780e2319c2bf4c858066014a641c0c11611320603e8077158506660cc819d159914ce2ff853298a7012c0ce8c5298ff020463f8b30818b01240388c71018931fe03e80eb159d164630e859098fb020403e8aca921313d4484847d1205314e013804c9813314c0fa45fb895e13fc60485fa80cf00f40334c6f98de15e263dc5410c1614e263cc01b037531de6348b3498eb20c40d487ba98e7013400180c08a5314a403849af89ea26bc24089aa98e31564637c5ff0a8914a6294854698db015c02c8b1e98d7182c2aa4c5180e2314429745658bde1592294c5290ab60302634c12918c5319e306854298cb051c0388c510ae5318e27b810c98c3030402685550c1614ba2bac147013e15d462fc60d0a9d317630985e68a5715f4038852b0a91316e27b8c568a4f14ec2938551013d31660ad818698af025c0884c5583e6314e038858f18a3182c2a04c4f82c206422fbc23509d914b629685f6989b141425d8297065d312e27b8110823f03f408f4c49828209c261dc207042d0f4e27f83d318761842623c4dd046a13ba622c4dd0a3208e42774c438a2a13aa620c167004130fe1e884cb05fe176c2de8322987b090410b4c3b8c26176261cc30706ce30de1dd80b1066130d611e80b7042d13a626384e89867136c1b68c318a3230be11f84ee8b7b181c2de45cb8c3a172a616c33d0b72170630e85c098570dc428b84ea98530f3c613c6050c0e176a612c4010a160cba611c4cb069a0bfc1904c2180860a9a60fc7e7142610c45064c1d8a2e13ca60dc4ff0bc2181c30a416782ca059c2624c19812a0c6260bc51909e5305626c84f098270dec2794c1195ae0e1c56e4c0f86220c4c2618215181b06040bc8020981713fc2e58c098c3a183a603c169036930160e28c0389fe16242fc8616980312d45ffc51704760dfc2774a4b949629641a78a7294970d4c1ac8a4a97fb131c26884e897f7094412988568e5f1cbc127870c97f30c2c186802097ef2fdc22f883097ef05f43c54bf5873a0efc5f9c30307150ba623183a705d12fc617b82fb145d) (ReplayFast.packedGroup 6 0x40c5c441898a0209bc0038ad316d2055e25e84b102ad061e56b80eb16d9057e0758b7082bb1404075826a82af0e1c0aa800f01b608ba0aac4bd09621404113826b001d02160428b6716720204038408580e202140418b34827f140428283dd09ee2d5c5998b5f16ba098c081c3870796266207dc441118100a61c38511005101fe65e879080f30f2c4a2402f89ee01fa011c02303562cb2011c057004613d40dd8017036e06f40e88cad034e12f4258813b005e0554117815d199e1404281849500f2055c07d813f0446040c2458b5081f703ec240890882af2d54111815682bb0ac4029415789ee2e0c0af8cc905ca233a017c007005e2b5a0aac02309ea06ec00d8017097a12c406d8227019a0abc029402f800e2b3c025802e81f713dc27a88ef12060b6446a4091800e2b7c2888adc80f313dc6658b1115c20b94028c93304b6233a017c007159e2b645668ac303ca00bc172807919620192011c023027603ea011cc6d004633146608ccf097a12c41178091097a12c41178051027e07dc007851104ce2dca09fc3871996088c5a94091848a13dc27a88a5115a02361c38441171101fe45284f5115a0b6444f40239982331401180d51982066c6628c6d00fe333412284f709ea110433d894b070e057459e860d0a8601c40418b8080ff3324014cb890a0a14041ee80291705014666785010a0a0f740cd805116a62e2459e8b8103ee012c0418caf02b901461c382cb005313dc1228511128a0f2c59f4023800e13dc27a8ad715be09142208b41129500462f78552800f001c64d8023192e00a462d82d70046325c01484f70222021c00d801105c2316c2ae804700a22c3c5ad805900e2011c2a285ff0ab201fc06040518046325c01484f70222024c043801b00220b8462d800719360b8c2ae804700b601c40038c9b192e011c2a285ff0ab201442208c8300ff087c0c840518a82182c297804715fe009c0d2804c8047001c07d8011197e008c1708c5b00a207045b24051997e00440118c5b097a12c41178051191206f402d84f70222021c631811305c2316c02380710a82151430585ff0a7214bc2ac82db00fe02342be806115ce01340e981a2811b016c02380710a8a17fc2bc85410c16163c29c81bd000e326c0ce81f518aa11e465c818903160b6400281570446019458281d315c101fe0238b0b03722d2a028c4f70222021c62d807f027d008e0038b2d00522c845938b1d00b603ec0ce807d000e326c02384f500e215042a2860b0bfe14bc2bc80231602088c046818708f205540284023833a01f400380230122314c57a4023800e011c630804d1636008c0158163004209dc592433984c6051a0f9c1f3162d0b8e5b28b5708822daa0e0cb4f03822c3a170c07b00fa31dc57642dd83c607845ab413f808e2c5c5b08b55027a088c16d855b0bde15ec0d08c5880ff13dc088808718b6001c64d804700b611045a48b09044603042ad85ef0a8e01c403d8073166631a45744029800e3312008c007193600a40088c9717062d742208b768023001c01480fb09ee13d465f8b2918b6044400d80870376004409f4029800e13dc07d82dd192e157401481110126325c2ae800701f601fc64d80471982016403885410c1614bc170844119990b8603f804715fe009c166804e85bb001c07d8cbf00fe13dc27a802918b6044400d8087037604fe0038c9b008e04fc02c80710a8a17fc2ac82db08822d3c0dc8b0e85b7011c58b81b916a904fe023813f16922c2402d822300e231c4641402980fe001c64d804709ea2cb458f8b27195a07440db805b16362b8c0de807100520b9463d806485af04f458b8b0f03e7110458441b9844603020d5c5111655066e0f181e5169104fe00384f709ea2c9c5ad8c79022103ee09e813f162a316c59540d781ae08ba003c007002301fc008400f997232ea003c00f05ae001c07d800f034e0b2a003c19b001e04ec02b8047197e06ac00380fb033a14042818b5d09362e0c0dc840b08fa040a0dcc0710a82182c2c784f5011a062410f8155197206e40de81f280a306e40de8c08801f06ac0078c970aba04ec02b804700e2150c30685a90afe15842a0860b0a5e325c00385010a06126c07d80f909ee07dc2888b7d16c232cc16d82dd00a1003e09d81ab197e13d400781bb036e05540de819b00ae011c03885450bfe15e407d819d18aa061c10f8cb8801f015c02380710a8618342d4857f0ac21504305852f000e1404281849b01f603e427b81f70a222df45b08cb305b6003c16ec94d05ee0b720d5c00716d6001c6614105891e040a007c0fb00ae011c007405181f6015c02384f7020a2534001800d00a207b40d5410389ee13d454a84811525001e081800705af325c07d82cb970614440fbc4f709ea2d7c5c482450a562dea081c13b000e325c2ae8057008e01c407d84f70a02140c27a81030a222d7c122894b08f612544a6418d87960522046cc6f00e1001e0038011970214445c1400f8a660412003c0fb00ae011c09d8cbf00e2150c30685a90206001c00782e11999003e2888b7b16be0b740e882e515e1001e02380fb00ae04ec65f80710206150c30685610336001c16582bd0a8a17fc2bc8273001e0044082808d06720aec205825b031902360468511162a2e141a280d905ad040e2a1860d0afe158409d805716fa)) (q (ReplayFast.packedGroup 6 0x1b3c36b845387ca112a228c51f0a19113e1808390881f046c030440d87e2030a1ffc3b902650f7e04b810887b30df41ef850907b10fe604c81088447305c60e8152818304f411180c087ef0c3c1d880ea879b060c1048216867311bc19c408587f2021213fc27f04fa13121e5c20704290f2628e826c87330fac2004397806601a21c3c03d070d0e5601d80688713091409d80fe870f0754035433b8756055219cc3eb01f50c9e13b82a0864b007c151416782ce060a191c461028d0c8660d82e085d3153404f42e58a4e018213dc27b04f21312116c14903460f3a112c225096e08b2171c05919510136023804c809f011c02742e189920ffa07fc05701fd019602a8064835b01640d6410180ae0402030c05500c10b7e02d82de81830124060406380aa018a16ec2f905d10b6e265832685af132c19242cb89960c8a137c4cb0641084e5fd872e83ef181c2e241f58c0e17820a3c613028d07ce30985ae83cb184c2c340138bfe004a0e8c5ff0b9107062ff8550820b182c08241b98b4a168a0dbc5a50b2d06c62d2858c835716942b841a38bbe17720cec5df0ba5066e2ef85c68333177c2df418d8bbe16d20c5c5df0add06262fc85e8830f17e42d9415f8bf2178a0aec61d0bc905662cc85f282af175c2f841558c3613fa0a4c61909fd051e30884fe827f183c27f41278c2e13fa087c61509fd004e2928012820b148400940fb89ea114a077c4f7072d03ae27b839481c313d422840c589ea1152061c4f5089d024627b8398800f001c56d40878aee051a042c3f7004101e62fc858880e30dac017c4db09d500a62c085ff0ab2008e09d804b044632aa00dc60b0abd003e00d8b6d0046003c00d80f9097a12c462d8229021a1404135802900f1006e0078023000e006c0758ad700b6318c093811318d2316c0038ad3158e32045618ac503c2012409e802d005e32c4030402f800e06f40df8c8915a1006e0078023000e006c56b8b65166e0394040826301de2de462d8b0f15fa02240248b37190e318c08981470aee17fc2ac80c306762dea00dc00f005e325c16e8023012203940778023001e325c16e8071027a012427b8111010e006c06280850185031659d833b1679006e0118c630226003c64b82dd00e204f4024805b003602041318c648037008c024800f192e0b7407c8afb05c6043410f801b010b156c2f78547010901c602d800f192e0b74280826f0046316c5818b0b04c601c464b84f503e61a42048cc5b000e2b4c63e8ac7159604f4131800718b62b1c024805b18c6044c632402f8046316c048800f000e00bc56b8b4f16ca321c59b8b0f01ca088c040826315fa006c077855516f2182c2b98149079a2dda017c023001e316c25e84b1045e1404137802f01de316c04880c500b601c409e808518b6024427b8c630222044c04380e0810b016c04240e1827a15042a2860b0bfe15cc2ac80c104462d2c5988c7f067101c662d8b03161604e4040826300e21504305857302922c4c1e48b14805f016c0628c5b0122001c5678ad318fa2b1c5658223027a098c03887910a8a06642ff85590426006e04480c0801f003c0118c5b09ee12f4258802f0222006c0c8822904ce3292017c00f192e008c62d80f9097a12c42808503027e09b411481fb021a313c0c881db005e005c6088104805300a40c8402f801e325c0038ad715a2110456f400f804600bc62d84bd096208bc631812701f2043462d84bd001e085a06bc00715a9003e13380eb001e001c5678ad7158e088c07d407981ae003a017c02318b612f4258822f00f203e4086850509ee13d401781d101c100be0118c5b097a12c41178501027e09b407c810d18b62db400781f305b2043c017413f8a02140c11e849503fd043e1118b4908822d52070c1bb0036043c09980e101ca003c5b680d785b22c3406b802e820b03cc169805281f70b6401740d784462d32017c02f11650246024804b160d01e607c810d000e13d456b8adf08822b440dd80298036312a011c023192e331403c8029097a12c404880d701d6035411480fb16e5035e014809102ba00a425e84b100f2024406a80eb04522dcc06b80fb81f62db206bc0230052325c04880d70a0604140ed8033029601a2082cca103f9035e07584bd0962313c06a822880f3008c0148007192e2b440758b588053140403c826f0046325c28184f500522d9459b8b5b04c6091448f8b7d08f6125c490409b818e026a046c161030500a601180790a0209bc64b813f005209145b48b3d04c6023203ccccf0046329409d8c9718da140413680d702aa041459e808300f105565c0802916b901e6280850507ba157427a8079020a2e245af82450882056433d8c67036104160148cb480f313dc5a18b45165e09141c3807881af08dc62740238046035c591800701d62b22011c02301ae2c740628b2116320204593805b0272012c03885410c1615cc1318b2b163202040c68b28820700dc029402f84ae00ba07dc4f5048a03ea06bc10301ae001c0c340d7820a040c011800701ae057c56e40d7897a12c41c3815501ae003a082c501004609ac08180eb0121023627b84f5122e023448f4103999e008c0c48023012212e425884130a0209bc282850309360f740818b3f167a2ce41c3810482071404281849b04c6040c0ab89af091e2e02081c4f71706) (q (ReplayFast.packedGroup 6 0x1b6c28b85190d921a3c27f85888b7f048c2c445b1865a0b9c36d845708c611742d2c6d90dae14542df42eb8d4a14e4140809d0d3a016c02a86af184214bc1d582a70b4a0bac17882f50be21b222d2c05700b616c42d685bd0b96308c16d844f0d6e0d5c36083f70d910a9e02d805508ae12b42cc82f0853f0a7c00c82a68a731a742d286af0a721b241ab805b0d4a0bd45f545398d3a1694357852f05ce1b6c02b805b0a2e14e422786c109ee181c286460d8982101a305c1990291181e34e85a50d5e016c02b8539089e1b042ee805508ae1a9414282f10b6216f461183f70d6d174e2a281268a730b9c36d85170b4a1abc29784cb005e1b042ee84f70ba206240ce82e70db6145c02d80590a721b64224860b0dae115c23885d3029114e617386db0a2e14e2017c5d103120b9c36d802f05020a2436784ad0c0d182e2e8818900b6016422485bf0dad00be1cf85cf0b7a0b9c01786da8a5f0b9c36d8509073614bc364852b0b9e1a942de8285005f308c01786b68a5f0e6c28482e70db6016c02a860b0a5e18ac35282f5050a0bac2d885b70b7a06ac61184ff0d6e1a3c26d8c2e8c170e6c02d80550ba2061c35282f5050a0baa303c401096613aa2d2c05700b601542eb86c10b4a142c1cd83b70d4a1b2417a838f0ba2061c17782eb08ba119c14086d707321b3a2d2c5d70d820cc418382fd0d6e17341e285d90c0e1694364839d079e0bd435245a5896a0b9c2d286da8c0f12d417386db06a21b242d2c517180213bc33482430b4917fe1e085fb873a0f422ebc3b306120cc2173c2e70bae1b3a2f3c45b08a516fe27a850c85bb0a0416e86a48b471414352457785160bc217ec05700b60bf418483070d821adc299c3c507250b9e17386a48893116422443e3895a1432173c5330c06317425682e70d920f8c1d785a2895b016c02c845708e611bc2df86d887c714cc30185cd05ce1b2429581f30c0a12b4263805b00aa17c408782f105020f8c286851f0d1e092433c454382fa086a1f1c05700b612ec27b83350d82113c35742e78a66180c62e85cd03e612b42a186af074a17a42f382810d4a0b9c22e857685cf0a041d285e900b60154177840107c60b9a2f9c23d0439179e35284ad0a66180c0f985cd0a861abc1d285e900b60154178845d08d61b5c32c83eb0b0f05f4201454380ae016c02a85210b0e0e3c36083b3066a0a0414b869d0d4a0bd417545338a861a7426685330d920d742744543899a150c2f345e980b6016422b847308de1a9436c86d70a0a166422445e78a661b2425684cd09d20d641a986af0d6e0a5c2f0c307066514ce25686a50bc217a42f985f90d5e0eac2f385330c5517e614b83368a67053429945f3899a150a2f3c5e90d4a131c29981510bce1a3c0c582510292115c2f8c45d08c61b5c36c84f50b6514ce2f785330db117be28d83e08bd31a942858509073614ac2e881870312016c02a8059092a1b64231844905e21b5c14083988bcf015c02a814102a20484128868e8bc3133434e85e109d1179609381890895178e25f84030802011413c82a08bc312b41a4835b06aa1abc35b83b70b930c1c198458582ba1612256c4ad0b92177e35785dd87561a922ebc4310c85172625680bb0b8b18ac1d786a4895b027402b80550b8a13ec25681230bb915ce27180c9045112b62b485910b8a13ec02b8059095a1b0402d85cb0ae60e422e2c5c5015e171e2c0862a8b8b12b4360809d098e015c02d8055027e05242e5818b089e048c2e345b584a61772256c4c700b601542da84ad0b8a1b64239845508ea1b3c2f581890d4a19640c685c9024d12b62da84ad0d920ec427b809d0bae143428f868f04a21776057862a8baf131c0a4818b00ae015409185a38c56168c33c45c58b6a131c02d80590bae04fc0ae85c48baf10a436784770ba7151432c45c985e2094c14585c78c5602ec35745c588921b5c23784290d9d16fe36b844988f611222dac457095a1b241d884f70b5e1b642d9c51b0a1916be23186a48b530fac06145a584b21a3a2d1c25b0cd2095c347856f8462157e28f814f04d912b604e855f016e1abc1ac805b00aa15bc301859303e616ec16584ad0b4613ec17786a48b47015c02c85708adf02dc2b786ae8b3305742d6430f8af61b0417e830f05961adc2dd83c30b2f17641e7458f89c603241b383468b1b0a5c612455f8abe02dc3574589816218aa1c7c3c1071d161e02b805b05fa0c241c886c08b03093433c457f833215f630484e88af7015c02d844f0602173c2bcc5bd0595157e04e8359099a157c2dd8c5d05960b6c25586a505cf0a0402d805905f20b9c14586d908961b3c239857787321b5a2b9c4ad0ae3091c33c456f86b2158626684e88abf180c274455d8a3a14322adc605059612a4274455985f2155623182ee8aa70fbc1f6802089ff0ea427f455182ba04fa2a3c30901d5113e1cf844e8a8b092c33c4543869213a22a0c0bb043514e6286845588ae115229bc3a10d4914ce21b86428a57015c02d839b07620edc295452f80ae016c1dd83b50a571b0422786ae8a4f06ac0aa452587d6100a291c3751885141602d80550a09114e02d805908a514861d386a48a1f072c0b986428a0b0be417744ff80ae01541288145024112e6653848f88f2173a246c14104d911e630284e888ab016c02c847308da) (ReplayFast.packedGroup 6 0x15ae0e7854f82c606d22a2c42f085227f229fc41d0846105c4fb453785560082297c3e505c114ae2638bfd049e3252290cc91071913f60df80610a7e328a27dc1a3029112ee162831f009e153c05044b181320442256c0450041129e1f9845589c21312229c345012f025c06643e3833a188c2e8818908f611142538512861f0f0c246830e87270544136430f89fa0d2c61f42fd85fe0d2c16542ef86fe3072176c1a30c450b9e28c823f09e50b761db8450854f1374075c51509d901c60498108805f01c43158581005e17ac153802f0bd60bb42f681ab00ae0154038862b05fa048c04e819d031a062407586c90a5612ec09384cb0d5d00be17386db005e0b741778517054e03ac36442ef805e0bb417786d9054e0bf40c5805500e218ac02b81210282067407586c90a5617ba176c2fd03160154038862b00ae04840a0819d054e03ac364852b0bde0e4a153c19b05ce1b6c17686c906f20db415386ae85df00bc0ce818b05fa01c4315805700aa04840a082ef01d61b2429583e081d7062c07542ef85fa00bc0c6830f05db0b9c1bf86da805f0bf401786af09960bb416e814885db00bc35782e70db60bb41778515072716bc36c42ef85ce0bbc36d40eb85fa01c431582e70db6015c02a8123013a03ac196c4b718790bbe12084ef0cf2137412d866885db0b9c36d832d09f60bf4038862b05ce1b6c02b805505da13fc090868f028214642db42ed85ce1b6c2b581f706da0a9e35b83c305fe0bb2017c2e70db60de417782a7005e1a94233845d0d9e1b5c1f5829708010bbe17e82dd0292165417742fd80e21712177c2dd00ae0164252857085bb01c42e342a780e218ac22b84ad0d9e1a942648453075e1b5c0a4847104a61962038c39305de17ac03884550db101c617785eb0726115c03886cf09920b7436482e70db6145c15386c100b6016422486d70a6e11c40a48659049e16fa177c39308ae0b7436483b905de0a9c360805700b601540c6819d089e1abc17e832f0d4a0a041d082f087270b7436483b905ce1b6c28b82ef0c1d01c616e86c907720b9c36d851705de00bc15386c100ae016c03884eb0d6e12c418183c5072617440c483e285bb0bbc15386c105ce1b6c02b805b00b20e741c785cf0ba216f40c381890a421abc180852f0a8a1b3c2bb85150db2112436b83eb05ba10022bbc2e70db600bc03884eb0d6e12cc1a58401050209ba2a2c2a70d820e7402d8057071e17440c385210d5e0154352853988ce15da297c45708aa168c36c452180b6015c15386c1073a0e3c2e8818705de0eec05d84ba8a1f0cbc25f8400897700bc02d8055066e17e414086cf0d4a119c17842ed86920bb2177c2a70d820b9c36d82ef065b0dfc36442ef86920b9c36d805700b60e741e0838f0b9e07dc1bc836d0d5e1adc18082ed89aa0cf2153c0af054d0bae184832e854f0b9c36d82a705d61b241d286af06f2175a175c2a705ce1b6c17785de854f0ed427b82e70db60a9c36c85150a1a115c23a847308aa196436781890a8a132409342a7876a13dc17582a70a190bae22b82eb05da0c3e2d186c885db0bac22b82e70db6016c02a805905da1b5c224818905de1abc26581270d4a15141788659051611dc36742ef86e2175a176c45705ce1b6c02d805508de1b3c35282ef05e20bdc145869d0d5e0dec2eb42eb88ae016c02c85ad030e057422484ad0dae1b3c23884c90ba61962153c2e70db6146434782570cf10a26236850c81d70b9c36d84ff18621a3a017c2e70db600bc28b86c905121abc1d28539013a1a741ab857b0d82145436c82fb061e142407542898d3a0b9c36d802f0a2e1b2428a86d905f61424153832f06120c1c17e86c10d6e17341ce83c106a2165a017c539013a1a7402b805b00aa0bb4364802f073614bc35783bb07661a9431586c105ea0e3c2e885d5030e06ac17784fb024500be15382e70db600bc357832f096a13aa017c2ed0d920a2432c82a70d3a00bc1ab86c109ee143423b84750d4a1b3c36c828705ee2f9a144c50f05da1b2415382890d5e0cbc17584bb0d9e143429085e88513143c17686c90a72027434e84cb005e16941d286c1065a049c27b82890312143425686ce8a1f16d429c42ed85ce1b6c17686590a1e094c127862b0b7f1a3c0a785b7847e09b2176c69d0c0e0a9c17686cf08ee14342db84bb065e1aba176c69d0c0e016c02a85bf0a1a115c23a84710d4a1b6436b828705d9143e34e8607054e0b9c36d85f10d9e132423482eb0d5e177414486110c16143a175c32f05fa174403c82ea8c230b9c12086da8be30b9c36d84eb0d3a181c15384b5096217c4286832f095a1abc0c484cb0bba049a303c3b70a5e1aba2f8c46b0d4916fe17386070db516de29782e70db6145c01786c10b6313dc286402f80ae016c017844e8b4b14bc17386db08ae117c23285a48b131454286450f984613bc26d86b6865b132c1d2835705b7182c16d42eb88d2015402c850e854f14e435282eb054e0ebc2c442ed85ee114c2cc82ec854f14e435282eb0b620cb4140805b00aa0bc42d685b702ba06ac15382950d9e114c36b84f50b7e196423885f10a1916fe04e805700aa16fa153c28100aa016c352853905d616c417885b703560cb402182a3054e18422dfc5bf04a61622308c2e70db617c4307c50d0c0f12c427545f185ce)))) (q (q (ReplayFast.packedGroup 6 0x2cde11a8c14966b0e0462145f78a2a13742fb4a3186d613c22a2c545021d222e518888a9667213c0b987c6966302bc10d44b9899e12e2597c31118192cb604e821a965707bc0f687c6965308f46474b27879e0bec5204b25846a30ea1c6c5cb07192c8e1c082e695930f0c5644b2183e21e0a58fc2f909252c7611d84f096370a6c2024b19875628b2110c14704412c5e1f48404959b133c5664adf88e617f255ec4730811282656f8a08949f30a42744a4d80d604c233cc0c90cf1290e00b801f0541282652183a7073a2822521ca0b0742293a22ac3e908a9169618085a49387270c21184250fa9270e4e5843b0ffd07160f681c486ab0d5455e89c314990d561aa8b19162d0d565218a5b06aa271a58cc34f06b6275258bc9f1069a29d2526ca4d06a2274223cc4c708f12c5656285da96270b6458645f1874e17c2130c2d904c121c6438845d08be11644394b1185f20bd44f34897912e117422f8874912f225c2358a3e961f0f0c1a982ed0b552c3617a8bec96170eec0588377066d2c261c08c14947b051c44ac59b04c921c64388a3d08d62252438c46308ca21c2557c33d03ee173a4facaaf085210d44fa4aaf955e10bc500459d87821672583c8f304b22682582c4e107ea1312581c3c5078229d23b4cb0315160e8c3b44b03873a0ea43b14b0185ea0f3a57fcc2709d12bf6218879495f711cc32c4af989be131257acaf50e9a0e9c3b44af5875e0ea45174af386ee0cc2576caed074e0ea43a34af1875e1bd2576ca2b075e1d9224dc475093507fe24a81ff09312ba6234814695cf0c0417f8a6a95c7119c145859695c30c042cb4adf873e0eac1d28a1e89e70e042794add8786144a56dc3ab024d165e265859695b3138c064834687b705441ed4ad7869e0d645364a3188b62b5a2a2c1f50a89222e445846908ce21c2445c88b08d628c256bc45f08ba21b23a7cc0303951d0656b8ad90e820e9c3a74ad987520ebc5054ad787560e941d6874495ab00f40344ad38eae0ebc5094ad188ba116c51a4445828a111202ec05d03b929a6550834b14f917a61e185e88bcb10ec211882285db0bb41e7459d878629a2255c4290856280a0f0c4cf03c1123e1888020888b1674274416d82da1284251844b088a0e420b6c13f0bca172c255416382da058c201438b899a0d64247838a959f0d641ad89ee959b0d3c23c4acb828a0492564c4d308fa144a4e1c35306ba270a1c5c30107150c4e18984c4889b0f9c240844c958f095c4ae4ac583ee0cf205fc0bf067d2b0e1ab834b13b52b060bf8406893707e424d44fb828a13ea55fc46102a926be26489ae94930d445244abd86ae0d641a589de935f116c1f285e48e5f133423c41e186a611e2001c1e10005190e1d7864284cf00c4133454588b61cba08fc24d023d028604580a084c311ec1304533882e1512207c02d081d14161818532871f0e741c7449f88c61412171c51b093d078e0f182e28b8b0edc2e2452f88b614ba308c2430c210bf61d282fc8a4b11cc292494d8a2e304a4a5c05700b62c9a2d4c46f0b512516057831c895712ac1c8493385f20f3a32bc05b0d722fd436143dd87ba195c237865a87bb11dc23886d0829f053c1ee469b86f60dc434d828b0d31247e60181c892130d8c1974267863e028a0a9c26702a5240e0b0819491830fac2378402915b092412687268f2310a420e89588e5f0a2c29746db8db61cbc231846114611cbe36d8aaf08ce28f236dc45908ba116c51946d9876e0cc235bc42b0d6d1b5e27184e105751b3e215841f086a2ab2364c6c9083a10dc3ef46c98fca10844ff46c18d6e27e421b87dc8d6f10e421a88288d5f1054215842913fd14fe4fc853f13e51a960b18182823f0e8c08f469d87ea008224dc51d09351a4628a824109d907fe0fd847503fd1a3e28d860c809b009c03e804c89f713ec1ea43198632131233dc26507aa068c2d0457d867a066c2be467989c608ba050c02d023202822b1c1c10ac519a626784e88c1b11d428645fd87d2100a2d5c4cd0a25159e1dd85fc8acb0ecc286453d88e6100211cc4dd0472184a27ec4770a19127617f826e85bf07c413241df876a14320b7c47702fa183410a4157897e130c0b74101876a04ca07fc08b02320402002c2df0906055c2d54003848a06fc00280ff000600340ef40058ace15942c1853d05c6001403041df83be13f224cc4990a0e12722dfc5bf090511160c485d087c7138c26243dd87720f7218ec2331875098622c83c1063a12ac254826108890c761e0845907c60e2a170c4ab063a0b82321c2530c8519661f484008c8711ac02f862b824e061c179461d841602b410d438b873a0f041c5461b85260a6c010461988d2093c0b981eb0399185e1b985d68c2b1364309c51909d9184628c837909dd183e11e85190725182e20184c10429168e11e85190b45181e26c84ec8be30be411645ef8986085a2f4c4fb07a1177e0a882708bbb147c11e83928ba70eac23c45c788e614322e2c36f065d16fe0ab854888f311e4087455b874a131c1ac8149021e06642ad45b785b20e2a2a8c551088d16d6260821a8b5f056c08245a587820e322d1c14b04d915e62bc810e8b2f182c13745818aee05840c884e1040e085c06782288af700fc035416b82d605b4262457782c2064a2b8c0b304390b065ef82c117c1) (ReplayFast.packedGroup 6 0x81c11980b3043132a611983ca8cf3081c33c4ca5840e314c118826d0b02089a651c25104921c7a39bc3ad0e6d2e760fc826a97372e6c2888b9c8157082c05585428e9f094c235805f075e1d3a650c297066612fc29e4a4d869e09be17f828b075609ba357c0150156293205ec17b017a086a29fc509026507ee6278c5903f514ce29f85330d5e281264dc1a90f55076e0b48c4f03b5325e03d804e9923095c49444ad84f612b248ec2d1007122f648e88bd04b6246a48ec25904ae22a2455c91d04b222aa1a1c343068213125b0cb591922095c644825916c132465ae8359117722ec12d8918868f138c1a34c8f811214a2540ca810862202a33dc251075219ea27dc25109f5322612b8c8784b2229a44ec2591139320e12b87aa9157095c45540398072014a507c3ad075e283a640c30715f1174e26785d298ff0bfc1a782ca92130a5c48445f9876e0dbc2fc4c7d8482136a63dc38109b209042784c7989ee31de1d8850c947b051451e44fb875213ea638c4b7042931be22e83af028d31b61d483a50ea12b0623b829d15810c9622c847880df094c1d48146802f005c192403b807601ba634c20904292da623b8b6898cf11dc201456589ee1592019c03300d5163e183858e985b127417f8c2c8b6f0c0c2db4c2187e2308252ec093012a03ba518c3bb066924261838908923b247412d88be90df132c1d6814690d321ac4348829106a1054417486b90d621bc413841d104521be20b8429105921ae2128431086e2aaa434c869156610845564869883610b455c486788662aca0dac4310df905ae0b581b4804b0094027484b88ee10020b4c16903211dfe54d8a5d06b22ab2046c08d0bf7081c1188041042d16c61df85fa89b7136c51844f396da16c4010436b8efe13cc425836b10ea10c421b843b10da21cc42d8adf15f605e40c088658526186c41ccb6d0b63029c10b436b909613cc1b588390c2a16c2425c36b047a20e42d8c259109513ce3bf886f084a109c210887510b621cc120851509e50dae6338875046a1374636887307961dfc1b5842110dd0dae270877f06d6219c634887318da21d4218843b10da216c57d847305020a5c4328c2907360e941cf886b10d2146c2d84c6d846a03aa634c4e1040e10dc216843910ea21b442d823502f213b428385010cb2115461d80950c350dae270877f18ce21d411a84f109da0dac28a885b087221ca633c77f084a10dc4378c6710e515ce103857298cf08cc2708207086210ec436885b15f62b7c1498c0d018e08a2632c0b706ee0cca630c4c3096e0d1a62dc3f1082531661188c3a98ab09340a34c5384620f2a2b9c2330ae5312e2ec861f079e122c2894c29869e30a42b04c4388c61fca620c45908ba1fd261fcab108ce28fa25dc02709750c160448305067d24ce1d3893295e703f465340b1877602c45794c3186ee175a617c2970a792bfe1d2835915fd30961bb8c249853180c2dd849c984b0a5c1754c23852e1962610c46d01f5053e28f814e881f01d4207449f874e127a5b3c47716cd0bae1d982ea97ff13745ff4529809214a260ec51f0725306e01b8c4095d3132457442a180860a8260ac0cd0416085a36cc3730db10f6e1b983da87a305141d483d09827304c55d8463147d304e22c845d148130461f682950801000e03b800298130e7c57040f1825a025c0784b71898212cc11445b386020b5a0b1c5b316e205f40b14c01874e07825b3c3ef02ee100a581cb0316ce2a2a0b1c47303b6100c0b183eb17f706ec0ed422d878608b25bcc18116f12fae10384a697bf10944b54bcb861a30325e4c29506160cd25c6c46b08be25f2189c4df06252e2e5c58a5b074e284a5c5c3a5075628ba5b8cb7109312dee5bd840297130e941d38970970727ac21287da970311cc24a4b71969207ea5aac47308052d260a5851d191529ae5358b4915092cbe11e8b6487c71fec0c28a54845f0f8c5b88b2e81bf089c06f822e8b6716cc01e8b5500d516ce2d98473080e2dee2608b3087c7081c1f14b5596aa13040be8b3096ab11cc2d98b5496f330345b68b788b6715ec5bd85b296fb138410784c496f711cc5b4c17d0bf92d665ac8b6896f302ac10b489d84ae22725bbc25b12152dd613b8b6c80ff2dac03f4b739312095c49e45b3807e16cc0354b7189c60c4a5b6c20904160082397c4c70e5d083e106820f004116ce0be85b296d7096412d87a896d3248c12d88c296cf0f0c53545b38b660a5461c82ba8c3b187410d8209004116ce01f847305420fb4201452582fa1492098c3b90b650446088813083bb05f40ee4b65815e0872451c25711452d861ac88a096bf2f6c1318bc896bb244c12d88b496b3096412b88ae83432d645e581a117192d6e36487e313fa1094502458787d611c42c34b5785ea2d5a5acc19f034a2e2a2e9c4c7069e174a4dcc2fb162226e25abc28506ae2f9a5aac17d080d2d4e1dc845096a310c43c54b4f84ee0aea5a6c41915712d2e217843108521f8a5a4c2d914392d1e21887ce871b0e3409f45858b0a07225a2c4d90a2e0dec275452189aa0f1418185210a252d0e52983ab14552d061dd8330888f0f9c2234a4586a629120f0c4c703c11a7626f84c507e70fcc34e4b3f960a008259ec4310f8912e61a984b8967710b440c42e9820a0ba259cc417086220722a2c4c90a89)) (q (ReplayFast.packedGroup 6 0xf40ea81fb0ad600845e68bd304e616ba0ddcbaf004e044c5df808b013e004429a8c3b042e082c10e804f034a06ec5f04275808a2dd20d2c2c5034a01145ee426182060872080c10118ad080e0448077005a027c2a681c118d614ec03081bf17a6301c0fbc0c11799013610e821704160af4026831b02fa2ebc0fb8b9101ba2f8418f820283ef085c10e817b187607da101c29f17b907de0d28be1041606ee1a280cc834b0b14052cb7517b901365d782bd02062e44013804d014a028c089808901162ed41ef8bbe809b06f415e81031722009c0e080110a7614d40268ba700e60184089811902122efa026c2bd02062e440ea8bd9034a013204ac4c5042e025425640c588ee03145b3861a82ff12dc0b5c4c1082505660ac8a3508d6223a0acc46908ce21d209ac46908ce0daa08dc463027d03e639d84250dd90316200855302fe102205ac359122502861d383af0ecd01a643785d909960a1417a835705b60f5408d862a807304240774005898212dc25e84c3016a00e41b3837701520de41b983490142131c0028069099e03140b5820301f1031601c837306ee0d9c1bc80a9014201a42678349000a131c10180c501f306ec16c40c580720dcc1bb836706f202a406280a100d20d2400282030606133c26383c5067a170c0cd85cd095e188c2d5843b087e2fcc282839b074603e437a814b025d01a61a48005057604d44ea842f14da01a421a8a72826b0aec1e0813502b2277413089b682b301a44eb84310fad04d621a8b13143601a450b84310fd1001615d85670a8e0aec2058203000a27b421a842f154a01a454e40058606133c263839d077e0cf42e1819b03ee173425786230bb62fd4653865704ea16c41e78135010619ec0f3848b000a120c17a81590d3e152a050c2bb08160d2418d80a10dc22fac50186df154e0c0c1ce83bf09aa0cf42e1819b03ee173431185db194e19ec2ff83cf03ce04ec04182fb0b7d02862a3834908820a74220830305760d241ce83bf09aa028419e81f70bb6110c0348b271381110e1df80a10886132451a4443877e0c0c10180a1067a170c25783e5146911062a3849914e90b6618183bf067a170c2e684af17ea10fc2218bd6818b151c15d8349018a11042bd84b105b226dc21a8a1b00d210bc50b42d987820b645f682f50afb259c12b89248af70aec258856793b610d4541842f00d229e2258c4cf06060efc2be444189320c0c1df8441147e280c38284d51629126653589df143a2c0c5864441877e1354050897f04ae24da062c547069203145538a75053b2c0c51784d5014103161a480c514e20f1426683030af903161a4816b0576031450a898d0742117449f82490e5d031626383490406133c18180c5078a0cf42e184af07ca10d451580691459031626783490189028618180a082d727c44ea89ed13761334062c303078a028655785b6807305ac1b383770152151c15d837906e600e44f080a100d2278c4f484310fb101a626084b715f62b7c0b18473053a01a42098499041e076c0fd40a18a8e03144f389e508f61b3c5f740398a8e0de41b980391516151c21d881080730ddc0b580a117de0afc1668be900722e7a050c36706ee0de40b582bb100a10344258547081a02a4261831b0376110425889d30af6083c2b38a25027602822b3c567007e11d419a8509092915ee2a3840d08820d2425889d309860c6c09d80a1144a159c24d88ce8acf15ec2b3806c88832ecc5d68441176128965d48bab08822e8a4e9cbb917862f14220c44105ea2892467c5610c12068c38288cf04b225d2425c547152e274c51482f510962fb24e9cbef05ea28a2402c547018a201454b8a9905f611ec5f748058a8e1b3c5f68bef100a212e22081bb17a9201621a8a9482d70d9c1bb854706f20dcc07f8b03087620441e18804818b130425b84bd098602d6061847102d60312054c0a9016a008233dc4d515b916de1d085b6800704ec001460186ee32c21edc51f07b5179628e884a8b4b08ec655402580e600922a3c3b30a8d0e6623783988ac7132c566454588ce15122acc3a70ab115261cf85a4841b08345824365885e179207fc9d307862782050c0ff0ac6028209ec049027a1522182c1450cf50a8e1b282a2826f309c334408785fe133c1ac83a509d22bfc30186010c1216ec2e081a318fe127419f8305079e00c409b809f010607040434cb1816a0a641994579899615e21c6c3a301fa0e325cec2810cb10f6e1db83da956f14745ce41c588ca0712240cab71572120455d4ab788f611f455b4c03846613cc0598c3a839b094c02f83af18060732037c46b00dd172611a83ca865f085425b84ee85470c1c2e4832f008609dc151422f840e08ba657c0af01ed2fae542836714c9111e240844696030d4c334426f869609ba382c3a7160114de28e8288868f0d1c06585368e072fac38282490e052fae127824b0e352d36129824d10910b6e26582da83c70c7c052402982b600a40f1448f812a123a59fc20717d62cfa425c4750ac9149e2a9884a823f0934293811e8217024c0854b118a360a22555c8a3116d26e6514846b110d1b3e4dc8b11144d14ce29986cf169a10bc2118aaa969b1b3c55983fb0d9e2d32656c24d08f11036236840c851313d41444cab8702137427845b58b6a101258dc3e9163517ee2fd8c528433) (q (ReplayFast.packedGroup 6 0xbac1068317852202a2131c94504c50b4e1e184c705a50c561d383a51419012e0258b3e85a7312c169814684c70c5413186db04c60c4418b895b049a0ea418d8c59013a1cbc2ad8349016a297a18bc311075210dc18b87b7049a07842b98808866b031c07a42d38922121c587426385a60c54002831f066a1cac1038262866b10744d282570f21098e27a84e107e23204262830904c50b4e19a82d3062a0d1421b8c59013a1e143fe87b7049611942ad434598da256c3b58a5f111a13341ac8cad066f11ac51942d3866a0c5427a820718a617ec62c886b062205d427083f105a601341314335863e0cae21b83298f96095c3db431f92b60c6e12b89a684c70c6c21b87b71012098c409431b92b629ec1318a8e862f10dc22c8824862b2a7c21b881a86231dac21b86f685d3297c21b87fc85a7123c57c41d386221a720e0c1c105a61cd200dc1d300350b9639d825310b90aee06082ba85c70edc1b083d685b313dc1d8845085a707041d489c681830b4c12d80c085a72314218879281ff03fc1e083c513a90aee465825b125d0aae28f85de8037006c4da429d82e20a0e04e85f2837706ec39a83ad0746271213ac89d1162227412d890e84e709543df4267808a2fe2131c0fd0971091611981fa840710944f941fb816e30ea0fbc3030229078e0f183af075226ea0f1c739074e1cca0edc17517f1075e4f5835313b10756125847883a70eb41d5873283830eb41d28738837f165c254847883770e7c39b41a58862105c3ef4191834e0ce20b2c15112d5056e28d849482770bfc2bc413782fa11dc305412f817615042618a30825b02ec2a084c3066104a628e85c682330ea45274115849a0e32084c0bb013d0416238850c82030d4c09b40f786ee03b661b84c30a81037605d85ef1461036e1d68c2881b302dc30b40cd8496093438740a588ae030c4454005819a30d410584c3014a02dc2f9823d000a0cd4022802117920f32002c0cd016a02dc61a84c1014a17cc285832b0802060c00c800481ab035406c8aad086627fa06cc427083627e206ac7e51052106441740cd816e08f42f98c35096e184405a837702fa2adc04540b5816e17cc61a84c30666011411e820b096e184405280b500420a540458045156e060a060c7ab086224a205ac60109e60a4402740a5841230d2050c29706ea13ac28385090a1d027e1dd833680a712cc25a83750b1900d601a8052813327d455884ab1575025e10c80528117022c5a586c113ee10ec413408b81162814433883481171adc360842d0fc902261a78a7e810313242658a6080fb11d4171406382c2018c06880db042e081c0c84077855a2db2039c8df130e095449d40638aee313c2088061840e2bda026c4f70099013e5fc8c64809b1314025c317062a0082024c359100100ce1a78359100d00c64ca825911cd00b64d38b47136500a61948c18804f0e9c578402594962aa4543834b14cd008e050874b075228b200dc3af07561cd2009cad3075a0eac3a64003975e008c01483df177e022c61d821d042e0594105800317b232642b58c4f174e2f4c5e6802d0232056c025802500262e4400d8273004201145ee80cd068a12ec5f0401b8116015c1744013975e00a401183df177e015c0458c3b043a085c0018bd919322e9c08c8c4f179a15ac5e9815b0096004c1058165096e130c5b780370206306c06e83cd04e62f8430d801b17b9009603a8024802700b40de817b16da09cc009853b00c2103c012c073172203545e34003843a2ebc011802907be2efc0138025174e0464001854f17a5009e10e802300522ebc02683df177e04ec0f4808b004e2e4406a8bc704d2045404082630e3615d4122802d17a6074c5d340278116009c03e804f0a62317c04f811915aa2e9a014c02300522b5410e4029843a2ebc5d3802d176a02240118031037a085c1058109177e04640148bd900ee0b92014c0230062085c1058109177e30ec0de8bb503ae073c0ed8bd300522f32018cbaf174e00b45da8089004600c45ec81fb179a03042ab8c5f0066027a018c54f174e2ebc0118bd3006200ce08c8bbf0212026410b4031837e01dc5d7802d176a0224172402580ce008e5d78113187608740198bb500462e9c0168024804700cc0188023009203ca019c02300660404096403380462f1c10b820b16de087401884c3096e30ec60d8c8501ba02c45f08063177e04bc28483b904da13bc01981d303aa2f4c5ec824504c6248c05a891880c70aac04b4031843a008c61d8113175e2e440138025176a06ec22980f6804b02240184023804a008a024c2d3190900965d781131876087410b80d5176a02240128ba7005a00c604f854d18d6313c0fb402581da2f8406a8bb5011201241058165006e044c0948021177e09cc01981d317a6029400dc0570062099c2a6801b020a07040ad8bcc80472e440118baf004e085c10e8113037604a406c8ba717c20694012853118be078c13a8bdc80472ebc5c880271876044c5da808900c6027c5df854d18d6006c0e08023179907060b4838917a5018e5d780270226022404f80110a6a070429d854d008e085c10e8c3b02522e9c02a8073004a018403181bd040609d45ec8bdd0ad6313c1418bd30b5e2f320ddcbaf177e022c02b8027008e085c105821d02ca044c04f854d037601cc03e8ba717b2) (ReplayFast.packedGroup 6 0x26e04d843b140224b40d48860813731d43c5409581b6081c1198ca902f2060404a850308aa09f4279409581b60fa4654818102f208cc0318401012a0df41e882d1014e0cd204ac0db07d2100414084e1195205e41038181009a25145b48573012a10d421b81bb0faa1df437687d906c211941298ae0812b036c08c857307d2100414084e1195205e41038181009a251404a843b0376273c61489dc812b036c1f48401050213846548179040e0604026894504662da408c878b0dfa205c3f18801075a094c180809b0b2e2fdc27a8094835f12a423d81ae86371ffc20e880085970b2c20e87ff069e202a165c801069e203211bc507046e0e4a117c7e7075e1bc20eec3ab0ddd03463e087c30ba61f1204dc43506b62002031c233187632a404d806301a2089205fc47703b9026e08c809b0822036c05f834904560a5c16a422b8456012420e831b10390126024881e845710dc2128aa306b2298a05fc1190136104406d80bf009f0a5c06581790302013a06fc4ab0f9d032e20285b507da103a05fc09b0232125424c8ca901be10dc2128aa314c608cc2668425086e036c0be84110342032c1008a7f18b20bfc1e1809d059616e42e080bf0449032e0c08179040e138c11580cb045e140c1e840df81b632a408c809b0822122c04d8ca90ae613344a2823301b605f424c81190822037c1128401063a115c28380cf01a609b4100801f16be0cf4255c41d0f9912a62548830867b207c400833d101912a620e882a81bf130425980df05a9126604d85771951125624a8437084a298c1d28aa2892b125420e881d074a1ffa24ac81f074a2002208c41109ce1b243f1842513f9104621d8435084620b2156c24b0ef504565258437006700cc08a409b81b6026c1568293082232a2156c0db07d2101404d82ad0821026e06d84e10136140c654820704fe1042248c7bf086e25b204dc0db0bfa0fa420089450135122e14984108233046428d8b8101b5121e3e984251379110e4fd845f10b9006e00d8423141d11060a38c6f08be0daa201c4c70876108c3c386f90c861fc20ebc359069e285208cc0db023211cc1198403030205e40eb88650a79100e11984030432075a1e8c61b0aa610021b3c2971615083e212895283af2dc4063855283271c2c23587488233083c06d81630882064c1b3844303ae13342748609034604641e8845288870c1c56c41198b1e04621b3c4cd06920d9c27481190c12114c0d183d1888610944f589d907a21cea221c6ed0fae0f443ed41d78886121c21281d6890f1f5c1a987da88870d741c44119899a10ec21183890886202c37c83c30231064e11980db0326031c243855303020862243c0db041e064c0648b4f0a79120e3be86ed0e9e1f4a229cbdf0f7d064e06d820f16e214f452181930449110e21d842307120bd43f84441841e110411b851d191a3162220c23718a615dc112443f800a0e0a117cc0d07da08ba208c17918050f461e183d0881f0fbc05443898876108c40e420f81b6058c2398afb15be026e02283e909c20fd46088413041e063c1c4802117f202a4631809a87eb011419343e1849e0944384431787561d22175c8510496246a077c3770bae0c5c17540db81de036c194c329082e10c43dc82570f990ca61948425134a095c4ac43db84ae1f2a1abc35906ae1dfa1d9c41708622ce418dc3590ffd060e4d284250f95007e381831b049a094c4204019803e00640c14357884a1ff20f0c35707b6080c57681e086af105c2188b3906ae30043f842038406206a06dc3b301b50f6e404842514ed0ece11b851d156e08c46298c5906cb09b404680cf04490d5e27384171501080e2128a9a834b0d940d2836504061f72049c4e1012503fe1ab87aa81df138407f80db0936024e103823118a60234113403986120ecc01c809301dd0f566108c5b0936301a1e6c3a507561fb20edc46d092902f605e81da8783094438e438997f22df207fc0ff0466081c2708227031e0ab4601433d874a0f0c263813f0b820bfc19e41f7948a294a08ac7f906a61fea07fc20701fe02dc64e40ff83ee0e2407f820709c204540c7827f1805045610384e1082609fc1fa8c0281ff139c1c1811509ee03fc5c243bf842e034c114438981b6146c0ff43758dd210c439040ff81fe10ec217859d1035045608a83610862275c1a789c886c31f5c1a787d486af10bc3db431b84a21c0a0fbc2b90cf2063c6014115887610bc1ad87fc81b715cc2738869022a10a406d843109ce022c40681f70a3e10c4214837d02a215bc1ab86fd0f761fd440b824d075e0c0c1ed8801069e2b8a0fbc4e7022a10a40168431101a022c06d84c7128a1bf41b08801063602dc40b87bb078a07da1b0c2ff085210c44a286fd075a0d3c1288ae30fe9036e273808b06c204542188429098e207c40680db10020ddc05b87bb0bae07dc1df881683ef0ddc2eb87f5102e119c0fb40db81b604521b9c2570f75036e1a984cf075210c421484c709d2036c30183fd18aa1eea1b0c115086210a44a286fc863f0f0c043411589ce21a427381150566022a131c46b0399045608a8263046e307208ac115063d0cae04e831c822b10dc404832b086e251413184e7098e022c188851f02a20df43f7846306ae204c18183c5022a1eda1abc3b107c10d162708226863713dc1be83090c2e))))) (q (q (q (ReplayFast.packedGroup 6 0x2da4438874107eb131c08780630c0a19a45fe8798864b006c15983248767060458d432580c601bc1488a4b05d22da4438874108f10ba63a0806f00c60e4c21b842910362094174879f06b20c921c9c74100de0c542688049072611e2024c20300920d642188a5e8407080c54f439380de1b6a194c329083a10dc37c438994fe109440641e38712078c46e438986b20d4c46d437591ee0d6446f41b5836a1daa1abc39d0e8907de1fa81f6864b1344192433d88b2310a194c6fd084a1dba139c06304e61e9218ac06311fe10c43d2430790120d4c40d42cb859610c440f835310190bae037886a85972a7c1a98a7a81130b2c212808914c50b9626784d111c90a4626784d111cd09ce2128904840710c440f41f794220ebc3aa41f5816e086a0f1c34f11c501be037801b03c601bc24d827083c703140be81cd03c3029c10d41d5867a0baa0c9cad703ed01be03781930036073403181d5165222ac031842500fd073626082090416070630d853c837706ec3db84170f7106ee218842512b1064e0ea806f16920ca20b2c315168501be0378165030711cc0ad416584e201bc00d815107b101be0dd81d50036064c1a481c1000a026c037827305c901be002809b016e222c1c983490036131c08781e104b207d418385e10c020a04148806f02e2187204dc183082e10c43e6406f9116018c263806f0136078c0b2852f039a060c0f5879e838311cc6178c11081e32820c9c1bb0036064c6178297097e31920c9c1c103aa0e4c266872f0326109410184410fe611ac3c442038dde117437d41bb89ce080c0318b610406007c3a081d500c61cbc0dd825900fe10941c488d48407080c0ea801b06ea07761d984e706ae0772101c01b04060dd611e83748327064c1c48441146d0dd6239860b030205e425883d084071d0444581c10e5d01c6038821683bb2ce410141c18382096c1ba825303b9104614c829116d9100e20188d107562372201c3a7074a23321fbc215043a02e45b641c18136092c0e043e18296322a18bc4e701f210c418b439395da10c4013c0270fda0ea43774317862e307c1d78750862f0eb41d5874685cb093c1f084310dc90a1605b8c3084e7094c128839308622142138c063045f01fc21888bc83c7018c37384310e2d07763bc843110890756158801a8383018c3c78431115105960318afd11a503e611783ad03b9026e031883d08621dda037c06311fa10c43d1401b8136104404d84ad0136006c03780f9084a075422982550f5503e60378425003612bc04d82850956131c0e0406f8036026c0378285091612ac0ea80f908a6095449540f9898e0a1407c848710ba146c239825f02ca08f4138860b03d205c40e6406f8036026c14284ab098e0754257806f084a070413987aa83831df4239823d0c1605c464d848280df026c00d8b8303aa1344257848701f2078c1428063098e217417281c10fbe01bc2cd8441069202d42298145193d07060e088c708860b944f589cb09a20d6423c401b81360a14256801a850b0694034c17d16ce319c55e84c107da150c02180a70041006e211843b0136006c37c83af0fe1006e00d84230876026c0318403000a1e1c3f887a10f9a11ac295401b8846026c034801b062e1d4a034c28500d10e26235845d11210a16211843b0136270c3c387f1080612cc142846b1812165c40a82ff07ee202a034c4230876026c4e183890f0e1be43f884b308d601a2259c78704a61be2258c01d09e512be04d87e1084a27ea201c2c90586100a220c4c709d2110430144ad82c60692255c09b034912a61d2847883ab018c3c98425118d026e0ea809b00c609d2248c17917f104b61dd80bb179204b45e583308917122c42d845d10bd122e22f846b137d0dae1b5874b07421d821b5c3af0746289a1adc7cf04aa1eea18ec0631179075604d843b00c601fa04dc005063a2da41b5809b03aa273c21b87d483ab026c21d836b086a200204dc36b06b6026c031849103aa096446441d5886e018c24882590f25026e1ad806303aa10dc04d814f0f2613443f0877d0fb61eac1ac83a504960c9204dc35b03aa10dc24584c702e20dac04d8482891708f4254831c83ab018c1b5835b11921344430848b0956053c430848b159e27bc1d281d5125912ae03188c909a21cf41fa825308f2177456744998932092412788468933215c125892086b710d421d836b0f161eec125835b07561fd21adc36b00c610d421d831d0f4a134424c835b08f112a658b8215043a010c5ba449988ae2fdc2fe448b8916280422f886089171164232885e87eb0eb41d5874a8727094c128877a86d70c7456f83f515f50d86126824b0dc90cf6124824f10890cd6273842f05750c7603180ff818210ec21780ff0637096c3cf42d385722db213ec0e301d209b211bc31b084a298a113c18f044d04ce01e80410265084e12782490ef210dc42341bb971a0dac22e885481bf037c21b84251355036e06d8425083a310441840db81b62ad422e8a38835f0ea4169411988ee114206dc45908c628da04ac09514b20e9c5084095874a2c62031c24502320254208806301b632a4119894506fa05f42b981bb08ae11bc11b81af086e1094531821314fe174c51c41af859606bc5f241bb812a036c654818102f2046420883d1003a300a04dc09b086a10dc3be8c9b0fc1) (ReplayFast.packedGroup 6 0xcc2139c23d029632ba04cc099057e0b1c5cb4223940a270417c89f082a30eec14f4007800a001a07ac17304c5038610182ba800f09cc003407184ee13ca003c0f5000e01c46498091118212dc1ea80d480e303d403880b3047a001c2368ab701c216a435240f5800e16a411b808a81332f9c1668b94812308fc6388612800f08f41158099000e08f410a820900e202cc27984c116aa12dc34882b701a9001e04c800700e308f428e8217096e1a446458151070603d2003c23d0132147402080a7052a054407180cf04460d54003858100e20a9406a84730b8e178c04883bc854b08f411282b709e630345cd8a4305820aea14ac23d0792026207acc3b01e9026604c8273847a08ae081803481330a5411b85dd0456324c2f984c1016602645ba8404845708dc11e822b052a09cc07a8041014e0a940bc82e914021f8421b8a0285d30ba413b802085d3006c51f8a6516ae2a9a152c237052a0262139c295046e09cc00d8abb054a280a139cc59014e0a5411b82070bf608ac139800709c202640bc827e81eb305407a4073849a01ca165c23d040508ae11585dd07050a5600d8294806b00d410e427f84fe0082021c043008a0872101c203059a0afc5c742ad94fa0f1454842a58872107c41742958bba0a5214dc3ad073e1d8a14ac23d046e0a541c1835508f62f9214ac38306aa2aa454383c317c50a4617a8a408457146411e822a84fb2ac455d842d106509e6485825b12c109ce13989db139a0d2c4f6427384e62b0c1a68a7084e7292452b42378a3208f460b822b8c2612dc13e821684270bfc187857884072e441638bdc822b0e9c1d083af0eb503e61d183a10e8902a608a80a8819703e4065407187f201c2062c17d018906d65058353140d06961d3893082df05f40b7821505260a6c5b6419f922a092c426414d89ee0ec4347412f8d9613fc316412d83d621fa06ec1ed1099036e06e829501b5031623b8b7a815702ac062411584a2092438840f984a2093c38040f186ae1d0a06ac1a501a900a613c80288103131c04040df8756151206dcb7907ed01be45683c100dd032e3898253106d02a644d824d0e2501be4568914809309ec02182a4803702a4024801b006308f409b4023833e2f6a00dc0490152008c037801b019607dc01840cb803602a40248023086e07dc05cc3610dd2094c3bc40498152008c037801b017211dc5b4817d01be1024128829b00920ca205cc02300de126421b8213055a1ea205ac7bb0862256a054c06f09ce21a400d8063015202d405c8037015202d4218802300de139c01682490f7502e6218802300de06d412687ba816b02a403780230036018c4ad8249049a269c01b876a815310dc214802300de006c03180a9006e1f2c12487b6815310dc2148311049a1eda044c76504a6222201ec87704a61d42018c0310e46092c3864031849a094c423402380c6008c20e843700621e840318031003600f40118437067a0acc3cb87950ba61e6201ec03d009e006a01ec031004610dc21480630f3d00c6018803d09a2008c21b842900de1b6c054808908f102a601880a9007a008c21b8429060d02a6037801b09ce0acc434408990360e9c3f7403d881e00c6044801b007a308c2858909052e2c5c0118437067a00c41d9812f02f22fe40548349004e10dc1fa4089804610dc0188089015b0f343fd83a70fcd022600d803d004610dc19e803109a2131c0a3860309d20acc019403d8036013c011843700de0cf401884d1045500c600d8031052e17e42e280cb015a0c2c606403180de006c01881f7007a04b2024cb670156186c293403d8772053405783ff01720c0a011c06f007a0c54031806f011200f400d827300460d9c1ba88f711ae0e9c14840238112008c08a403d81b602d4044806f0db6080c268803d1872034460080f8807b080c02484a9064900de057823d1652052c2f98077056600dc01e80f081b702d4268808900de006c06d8367046e025414882b3149508de044806f04571254115847883ef02bc11e8b29029617cc104820b03020f44283826c816b1344044806f0036131c05a81f707260a141b586db028e180c27482b3059507de17580b58112008c08a84c701b601bc194808903ee0ea40a3860309a208ac2744089816a01bc18a80b500de006c13982b3011102d603780b50bba006c159812c80631774018806f025b096406f40b5811202d403782e8816b006c1be80b506c50226266801b06fa036c04480af029a0ee409683ff017208dc181cb6900d508de0378389046e174c181408980de131c06d802300620224194823709d20eb464a436380de139c11e855f006221a2097c0bb025e28c40c0849086671b742f386d28523036c23c806f0036018c159829081730a6c09980b90b690c0e3fa8425147107de40f84251545008e037801b052e032c0bc818117f21714011806301520d8c148834901b611e2054c297066616341f680a881b701bc06d8b6910e103e63fa843114650346406843114f501ce18183c5071900c6037801b00c604542118b6910e217741598031086e03e406880730f2e09543d740738ac61e6412a87b08063018c00d806f022a108c15985dd16d213340fb887108f200c41a7807288470454207c5dd04e10c9652f843110010ba627382590059045600d82b300de0ba408a8325086e)) (q (ReplayFast.packedGroup 6 0x3c2079c4d5078630b2078c3c30441030e0618aa905222812021c115008502860eb81b4808703c4050804281df13d40fa404b89ee012a058c471161602c414c84bf05c22fe2068c4f5020902e627b80ee81530eac4c040a5804e2d24001802709ce0fec01b8868813703f42a4407d84b61eea013c3fb004e03e421484170862006c3ca87f10fea00b412c87c0805b308428e846d0ad6125a013c4670852105c2178431004e026c5b580a8804f00b407c802702ea05ec00284e70006006c27a8431085201f42b086030b76126c434880107e201dc52681d301a101f600d84e703ba00cc03b8260804f10c405c8003000a10c401680270862119c273872f03ba0acc019402d805a006c214843102b61fd2016c46700fa10a420b842f0862026c00d84e702b600b412886fc8137026c00d407d81f205c4214807d085210c40ed86fd098e029413181e901e5076e00d851f03b503ee0d380fa81f332a407c801f010a22f2105c4370f6d08261ca8bfa83f30a2c16b40ef8612083407741f782e6072a07ccca901f107d61f88b7c81f303e40fa8431058d07d600f80f908621bac12687a881f310c400f80f90f8209643ca40f988ce10a420b842f003e006c042809b8136096418a87930f42056c159879d18021e6204dc01b09ce026c01687bf0566056c3e28c010f9103d60f680f481e3045407840a1873a03e2029c053014106be26a81ae83c3118c2f84037928a00da0ddc1f70005007e00f808509ce08f40748ab710d101f603e8135862a096c05a40f3847a0aaa074c003016717cc64980b300ed01f60fc807c81cb13d423882dc803f314c00f40a5814a10a45a840a58f0a10dc446401f89ce17cc057801e809303240794041875e0bc200fc01f010a08bc00180410862109402480030566096c47d40418006010420b804904b60acc3d04049856606ea020c31b0f6d00e609a80e8803f007c01c804116b2001c0408159002605240cc80490be6177404e827b04b623a446c88e104de23e2024c01312ba24f44a1893705160bfc14182d68083001402040398072082c10484c10082000c30d840480832d6400fc01f0be602cc01c8003010a130403b801b008221a200fc039010a039426080a5003e0c5c024415b88da056a074c78508d61fba072c0850072130426180b70db2039415d80a5087610bc16d40e589860ada042c8c1003500e60f0803919262d6201cc1f50072006c46083171926006c460840d003e0084024c1510ac6033201cc21b010a00e4127821509ca13dc02480e901ca0b5406a424f9926230415f40859926093c10d8869057e02cc0428040849f324c10d84e5016e0afc27a824e85c306cc07d424f88de0fac12741c783da071a083c3b5020e1aba16dc7b70f0a1fbc40d880904963002167cb3b15310b365688c3e859706144a442c988c611844bc42c78492094437442c383d61112160c2c10ec60e843a642c1875e0e8c51440bf83f211d40be80bf070a102215fc01b16b106560ca890318d10ad615a88e0857329a453042b5856a23a215bc41118c907060bc81c0856b0d2c47c403380662084407834b100507062a981c0854b07b413141118732006a01fc03f022109b61368731049a248a127c24f080d0a8657382d6823f0e8c08f405d83d2017214fc771075e28ea14dc4c9064109ee53e8a6105fa2a8201ac035148109ce43c8a1300be1d5a136c25104921c92133c2f90609093e13d831880d70be427d403f807e01aa111c3ab12710846233815481c7322445d40a7814e216405380e283fb0ebc02f891e83bf0fc42a780fa82d705ac12d8259122105ae44f8257116501ae035811081c313dc0ef409981320384559415f824e0b6c2cb815f05c10546555825b11462452071c2510e1d038623084671481033e14d8a5107461d5a066cb5d04ae096445040c397e2088a060c3790662142427740a784a6093c398409988c6118451a40438752287a020c46d018500d61458a6680430084232846308c221b2010c021066e2232010c46708d221ca001c23d0006040c01a80038bba08f406b8002800f03345a687248007000c2b980068007001c6198099047a030400182170086080c5ad4003800602640678041014e07f40038175056a0082067c23d042a130404580430809030611e800709be030410e8217189e05aa060c00701820fa40678041042205e40e940cf818200140038b1705720a82060c00505760a7c1654003813208f4060821d019e240c0d0800304cd033e11e80c1042e08740028007019e060416940cf853e0382060c099000a030411e80b3019e240c0d0808b0422029c003855304ce0d0c13940cf847a08542608b6d011609dc20240c1800a08f400380a70166033c10883f30d3a074c6078161034203041a08272819f02cc10a820909e60ae4003400382a2000a04cc00718661474003809909c6329204cc51d047a001c002826d056a026410e82170416010c60680e08133033c07180b3014e0a846308021042a05e404c82ba8087010c5ba42958a8605f42608c6684e70c9c04cc099059e0b0c1648b9284cf1f943ef841d0fc5098627a83f103a70c4c0e9802082a3054417a82fb0fe9054640f82f70fd9030606087e4800f001c057823d04c2001c2d18151000e053c21f415184e6001a00bc151053e005c05d80ed04ce) (q (ReplayFast.packedGroup 6 0x254263846702d605a40568b010c06051c12487ae82d71fe4233809505161ec412481bf04aa078a0b4c4cf149a0d3c2bf4143882e0acc0a1825908621e820a1c417014a10c43d4825b056622fa09ec0bb06ee00fa08bc16902fe2cc2078c429086201f2061c31d0173018c013408f855e13f4151405186962f8a015c24b05d5003612683a907861354028846305f2030c05c847f01e2078409f814904b60f4c12e8591031a050c24f824d022600ac02f8117178a0f7c5db813d0a52160c006808f035a091a015c2f3175600ac1cb8b9881e3014417c83c316fd02e61d483c309aa02e2061c47b01732e1c1104053899201ca028c05104ae014a028c051017208bc061825b048623541c08c44818702e402885a502d502e612683a90186095c05c40c38616088c02840b992f2259416484c905f60d44116405380a20ea402980b912ca0bec1a882e10b5225f205cc2230615014e028822f00a62c8c12b897a80a7014402980f104ae090c341405380a6096c12b88cd047225c2028c24d035e1aa405c80c3045e00ec0788051142503c612683a9078613541a580f10bb2187c1e785130912096c04140f18b7621bc24e84571739030e12681af04ae000c4bf40b9849a06bc35483a9078612141e38a3501321324078830704b601cc01d85d911b228a40418a1301722704061830880a309341d48c2500a203f4290847b035e079c51f405180a2018c514422f849a0ea423e8ac901e2187c2e68af3035e08bc1428a29146a3094509428588fa0ea412680f11592187c11785cd15e62c8c142825712e10a16029828514410c2e185825700062592185c41f04ae000c4bd430986a20f3a183c4c90645077e0be85c8832f08d40cb408788621f0a03ec08700fa1e92043c087106a08e41b987ce810f018c3d2835b010e000c05281f5104d021e18481131002077c40f8307101a0f0c12f808686131e940138259104e1f3c11e808502f20c240014307860e1f3c001823d0ae60294413808502f20c260c084f305260442183c25900c61e92024c23b009105de14b817683f30eac0fc4305873e16ca0d7c353035d07060c081c0806f00dc00141df8bba1f3c0ef8bff00c620d206dc24101b50bd6120832e80bb05c402e42ed9922000c4b440fb81f61d3a175c46502910b1e1f5829185220ce20efc2590f4900a63da802903bd066e129819a805300a448c822312a608fc3da8239114e083e0ca82c483bf255c0ef820e805300a464340eb96ce0a544608208805300a4031895680530b1c11a80291612254411a84dd01d6255420a895280531ed4163823509ba03ac4aa81f104be05bc63e80290842254a163c2f505da0c1417589530bee0b1a182c955124e10e43da430384822d9217ac957124e10ec3da42ed92a2249c21987b485d7249c21387b483bf255c00d82eb12a20aec042846f03bd0bae21889568183090406042c788e60b1c2fe42e984ae26ca170c47b05a50a6e1f2829a85b70fac61740f781ee03e20fac2970221079e14b8398827704ec3f2419b875e11ac087413b9382218c39f896f00be07ac57581f48273000c1db836f189a1142041c4d507860bfc1a584cb0bd204ec1168149044204e4041819b03ce323c19f42c5830a011a132c05f15d5069626e8b1c832f1374278820709ba0efa0b2c195008d02b60568a5902ca296c21b87fa82cb1fec0568a5902ca2604210822314a902b60b28981015a294c0cb82d714b5065e0568a530ff605944c0822308362952056c1651302069411c88dd04460f8c0cb80ac834b069456f8a5b02ca2604016801a834b1fec52d842514a9059612b8938815b08fc02340a3847a007441c407b94ce1084401404797a214445e740118b4e0044051402b808e0b1403d8c510056325a054c5150c0d025604a80a90e8225140d28402812b059404a80ad086e09920b2c265141213dc1cd812902ca0b5e03180a484cb2e2c2d18740844708fc30a41a584aa0692054cb89015225da0d2c1a5044624d20d2c3a5034902fe26c84ea80bb051412881b90356099402e8aca80d7118c035403b92be00ec12b89ac8157000c05580be853f121443440f5899203d201dc95f0076096c483403b928a314c01d817d10d200ec092c231156d00ee629817118b202744178231053e28ec4af8771049a224c01d805f15de0a9455c851d00be11ac0aa8263035607a4624812485ab153c610424384862c2213ac00304e90b4e1e182ed0cf50a462a78b54818302dc14880c085a323041cc804502f20b4c13041fb848207ea024c36d00910b1e1f484d9189e104a15dc17d01090ade001896d04ae24b2026c4d90d2100a610384e107d217dc11a820107962d8c276817903021154283804d080200a459242ab800615f214cc3b916210a462618c3c850722140f58816813f0b4432c403f8776175c5a0809f061a00fa13dc54f0671093e0368aea845f0bfc26983c3069619ec5628620844b132c56d412d8006320c3df40dd81ba1e043e281ef1019037609680dd132904b60f8812c843707d44e0420d8fa2095c3de41f58e7e218c0eec1eb04c5076e0be83ca82ef05dc0ed85c482ef11dc1f78177080d076e25f8ac117f1075e27a846f16a5074e1f38550811b2adc04641b5991a08920afc6ff049a1ef208ac48d0bd10416264815e81e3132423084d708fa) (ReplayFast.packedGroup 6 0x17dc09c40018286000407281ac800304e4072800b0002077c0e740018002002c008800904ae04e428b80d1076e19ca004c009074609440c180e500ae016c265844f0b96095c338811b02fd002600481be80170004008800900161afc07280090d12094409c851701a20edc35081e30d55002e00081390a2e0044005808f008206bc12883a300ae016c02a84c908ce078c0f081490356063409082f101a2050414383b707b21a62020c0e500ae016c02a868d017e119c227828b00821742047c3a30272145c072805700b6015428285d1030e03441db808f0d1a14e4342408f84ae09645ff865e800304e428b80110012015c02d8059027a17ac0ce81b70002023c1d1844f0a0a02fc128816d135e117435140bf8272145c095811901ca1a140b48686811f0024072805b00b21a2435f8251135e0ebc35040018012004409c8517027a17ac0ce81b7031a17b40d5818901ca060c04786890d8a0004350408f8306002400881390a2e04f42f5819d036e0574095811901ca015c02d83a3089e14141c884a302d60edc1b88177011e02fc155817f083e00ba0b5c6850d66094422c813e827b04e428b800900ae016c02c813d036e1124226816b005e060c05f86c506e2113c35941b780ae016c361844f0a0a1ac417186b882d7015c02d80590bce113435f802f089e136461586ac827b04e402d8059033a04f40b58449089a0ccc026802e82d7002407286930d861b4412883a30992052423386a6827b03940b5805b00b2113409e4169876e023a0a1c01101ca050c12682510cdd050e1d480090272039402b805b00aa050c344838f0baa06ac091809d164a073a0a1c0e5001213fc0db8568801305a407280090d2a050c09586290d06127c23185ad030e164433783a900ae01641268247094a049a004c0e5025605a4314800908e204e428a85650d0a1a0c337824d03c6149434641e380b60154233828b044a01060c3804082d3050c0088251075213fc0d582570ce2078433b800904ae05a4292867e83c3132410841698286004427f82570ada061c02d80550ab219c20a6c4c9157d050e0048471027204ac08c80e5029a050c345414d801211c409c812b0232095c01481438a2e31da004c0e502d60024008813901ca05fc0a1814d0cde096c2fb81e0829b0ea412b816908ba19c20a1c14304ae05343454143829a00a209ecb69005d002602d8059001211242f685eb031206ac0c6800b0022000409e40118256039431382570c51002e0a180e50d050026072816a8003116400580090002015c02d805500b209441d78041044a15544d7812305ee0044147416980b6016412884ff0ada06ac0c481e2827b03940958629075e117409c811900b6015402c844902d217ac345818d0a2e0ec42aa82f109fa0bdc34d83d682731a0407282570d2d04ae0958139128a19b209cc13d0257039409c82350272015c02d8055174a04ac5de4139839e095c09c41f784ae192a0e7c1cf0cdd079e24f864e83c7112c2508154825704ac59241e18cc2095c32f41cf84b619820dbc1b70d1206fe12b8674836f172c02b805b071d06be12b8676835b1a2c12b802882ff1a5412b867e82d719f412b86928287095c33841398cde04a612c865e81cb04a430780e48233318c4a540e58252016c02c80e50dc204640a186d503061b8c09c86b502fe17ac22441398252050c36a81190271050e08c80e50dc2050c31785e70bda06dc0b581ad0cb905ae2f385ed0362116c0d786468233142c281845701ca1b840a1862f0252016c02a80590c8e05ac36a8119030619743718253089207b42c2416b8c8e115c07286e1028618bc2f385ed036206bc32e847502d506be02a805904a607da072c1430c5e039432e86470d5206bc236846f0dc603d436a41af81ca197409486a908d6050c31783af04a613d402b805b08a20b641db86c70d6a113c2658c0a81cb04a407284710d6a05fc2ca81ad8d02050c31781290a3e015c02a8059049a091c102866d05b208c41e58c59021609ac64c81cf174105fe094851f00ae016c0ce844f18f21b1a0b5c42d0dc5050e094817f0abd04f612d8680825308dc340805b00ae04a409e82370d8e001435a844f0b9e16f412d866d18b215cc04e82fd0d7904f6366823f044608e40ca863f005e0b143324129846e04f431783b50d9a016c02a80030d520e9c09485370dc615640c681430daa0d9c35a84cb02d61974015868082d706b40014143827a18bc1da81290a6e1b8c216864682531b3435483a7027a18bc1da84f700b6016437081690dc604a42ae86d508ea26bc0a1865c82d3016c02a80590ab21664224414384961a0209ec6cd027a19740a180030d5205ac37181690daa06b60b7817f84621a0412d866c82d3016c02a8559030e0ea4264816882d704f432e81430752016c02a85e501561ad436a8081051601040c38169824e093434041438d52117423386e10b0e1b5209ec13d08d61aa209ec2530752015c02a8059000a1ad42658155035606c4091829d0395034e03080d3187502c605083fb0669028605080b1027a02940a188b304b624420a1c0a502d22d72058c01b0162009a09ec0a502862cf4050c0270142006c058c0b1027a009a050c143086205ac05087e90cd2180c2dd8431012a131c0bf8249028e0ff424e87e682ff10c43d6416b8862)))) (q (q (ReplayFast.packedGroup 6 0x12607c817101ae131c031801b004e11b4206804910261bcc3c187eb01230fac07d404989ea009c212843b151a031c02480910035035e03182bb004e204c2128a8d003610dc2068a8e812302140b883eb08de0aec263840d01221bcc3c180fb0fd50246263842511061d7c4ce81dd144500be65180d7049a1ecc48b8091129e08e4017822305962292048c0d7049a1ecc0488431128d035e65180910de61ca43ae80d708621d8a06bc6f3047200bc1118715030a1d7a048cca301ae0aec0be80e1049a1ca4048876281c3245c048894e81af035c383824d1085035e12582530e3d012628e804881ab064c15c40d384b6091446140cb82e60772064c2df03720532063c00b04e9021e15d8003081a021a05bc1a703a5022e022834b132d021e05b808b098e11cc04383eb118205c40b180c70dd61dec07d87c0818f23040b88425098e0fac0b1847310a61cb407d897a816f022c04388c102e2002c05b8259001613340b18183019610944638719107e23d41ae82c2816f131c1f5816308e609643bb86e701f61e52045c00b00c22d62043c06100160afa030c2370a2a07fa008c0111322095c4a04011846e00ec00882d714ed00460088a6f030629fc01d843710150046002801114ee00ec1e384c7148e02541ac82bb10fa158430289410496043c2358a18802300ec1e38010808b2d7403080451309020e28b82410c0d0186030898708421f0a030c083131201844c284250f85020e03089850f8617dc02a88b480c3018402689890306021c4c14061809a01844c18adf13120aec16a801a80c300444c440458562002a000c0010105002e1038233042a018402281a502e22514119800b0006018c04581db0402019c09d406180c208cc1228045034a05c44a2800b025a000c03180d512de27440ed84cb0435018602281a502e22514005812d00060914031896f13a2132c10d800b128a018c39f824513a2000c4b7825102e205f4176840d1406037c4e04045808a08cc069404580c208cc103821709c213742718233001604b400180e7016e06841c18045040205f4299404589c21374022406189c215da022c18301a9002e00582770dae0184064800b123a09dc36b82070466031c06b827f008a0862064c00b01c209dc36b8207046603241138b4e81c309dc36b8060801708cc0058202818305ec2b840a3818202dc19640498092171a00ac0150145034630385070bf902fe21984191029025e141899e811f2a2c51e89a080f32a345a28a8880b72cac590884e80b305d40c781b302ad015e26c8b3480ab0614020c24102c900be11f822302c900b63cd825b0f6500ae265833a8017040c04b400988be111a000c00100c6002c09480088017095c004c0010036002400082d70056002c000840d005e1094320402b8016010402a800880170004031800100560104005807d084a00bc3358bfd0876044415b82970d660d3c15986ba801700b40c1800b0056000402d863d0c7e15841c5801b06ba18e416d812c80830024000802b0082018c21b84e9083a00bc000801b014a000c32082d103ea18ec1a7863880831334000400b8012000c020800b00ae00b60008009003e109400d802d005d015e00084c700b2190431b82bb010a07043188171020e1d3c312400b8002006c000802b00160104004800300ae01e4369866b08de2ff416c86cb03ea0d6435940578082002400180010c8202140bc8181047a015a03cc4370001015e15484f2808301e4004402b801200ac020805700f30b5c0004057800219dc12d80630ccd015600086d300160292024c18305b60ef2020c0010c0618140318001057617342c981e50002131c02b805b008219fc325851d08e6060c014838f0cea0384313819b0ce10106000808502e2010412d86488083015c02a80590496091c0e5820508d6198a015c00900160004052802b0cce096c33b402b80020aec3018c5d00b601642248001014a180c0f280410da2196c2328001010a19140b8802a8083015c0868001014a01241ee80410ca6193c02d80570c061734227865103e6127c16e86548083180c0f9804080930004052860303e6079402d805500b2119402481710056072c32082530c4a075c31f85590c6d012600f800080830b640f386548057015402c81c68017018c000400980121a5400084370c690026005851b001218a41dc80010512006a008c0630161002e000801b0002002c34680b100122514314400b80020fac15d8290801300243268001057618d4218868c8013000408980f902e21a0c26380590e9d00060728009039e0044072800100121934129813900ae01545ff823b0d160ea401581210246050404e80490d0e19bc006800a80570024072813903f61a14265818b00222ffc34583a904760004326866f0056002e1538694801300040fb800b00120964319400b8022094402b805500b207ac0058041039213e4090818b0b42327a005c00b02e200240088139028a023c03c8255005101e609c800b02e201e2047c66500f3145c1bf82f4808301e42cf8c9e801700440f5825100aa01640e1858b031613fc00481390482096417786648013000409c812b01ca015c26e8009090a07bc1008235040e2eec1ef8228801300240b885c9027100260088251027204ac02a8059001201f40f581c30b16062c5ff812e8013) (ReplayFast.packedGroup 6 0x2aec0e08c5280370ac4001400d802e1dcc553800d150a0acc14f4017809a018c00b804d0036010c00f825b12b1005e00d80170086109447d401d82f2300c00cc01d03820062010cc5318b214741b2401f884a005a00dc04d0036007c0ad803c803f013403180ff0566013403180ff003e03dc01c801b05aa010200fc03900860134031801b09ce025406a85610c0616ec00f82d50042012c12f872f005e00e4026801b00c6007c16a8021004e012e02184e701aa0254172804a803f0134021806309ce035404a82e5003603e400f81171841007e00f8039009a010c010804b83aa11e2020c04d007b005c21b8134807300e401e804d0936096c020403d8086013403180390936005c21b88fe80730134138402f8086022401e803904a600bc43d403980860c7c3ac402f87520f0c080811d18fd009e1f08b2902962cbc2808509098612dc0998166802f005c01c81f5004d005e01c802f004e0ddc00b403980960f1c0218095009a1edc3fe804b06b2010c02780510e5e00e424d83da80a3010c124824b0f96126c3c2404f80861fbc02584cd09d218240d1802700fa24cc20e83c310460acc404404b8086018c025804d0f9609643cf404d8b52006a025c027002a012c04281790c360442025c0430bba206a024c4f5094e03ba021c0f10172251400d82990161010605a8429041500be00280c2805725740178573005500be56389a90082240462c8231005e0ab4007895d128a1db408580fd178100be021802f00822402017cac7135231641188c53009600bc28f8577036900be56389a918b2314c1188a7d005e01243b6404b958e26a42fd8c5304623164103802f0eda01341d8834502c22974025404d958e26a4629823118b229f4024c95d15420034559851d011a06d2021c0410ae62402020c25b12b900fe10f820f007500be017895c802f02ec08480ed168200fc00b8411017900be4a2802b84b62402008c01100c200b2008c011131e00bc4ca4011802201bc015802d02fa0c0a015c19f002300b40158995008600ac4ca802d0082013400840418f8a0614205821f008200b2021c5f7116d00ae015898f005f10b43e2402b805a028c0168061132a00ac4c9847b0f8a11640228973044a14b4210801116d2020c06e8b1f131900ae4b9802d00c200ac39388c102fa019c017884d04020374132402f805a01844ca87c502e205f4152884c805700b403089950f8a118c06d8045005623040d8817102fa21340c881c4805b265c00d80270f8a00bc016898f010a10dc212899505aa0042017c0270576263c016c063003610a4050815b1329009e005801b01fe031c21d8435010e01f2007c02d001e009c639402d800600b463e802d005e2d14007837b05ce267428b8c470f8e015445c402f801e00b4017898b13320f0c051824107020144022402f964600b2007c00f128a035a016c02d009200bc013801b009e06f402182c700b5013e02b804f009200b415d894680af095c016802f0036010c3e3840d084a2672027c049005a006c02182c711010126021802d004e006c23684f5001e04c40584043804e010c3cd802f0091010e0168437004e0394017c02f005a009c052402f808616a40174043803600b2017c00f005e2d24547402f902610dc016c00f129e096c4a288f2804f2514007c097004e2c8c01380a3005e003c0218091004e025c0358b45005a01e404a808f099209644278b3300ae013c1318974811f1e6c41d88b911d607ac5748145112901e603c88ec80d70244016806b00b7016c4cd406b811e01ac047809104b2106c477408f811e024601385a5012d010e013802d0de61d7439482590e2a17dc2168760801f009c04b802d001e204c3ae8a21008623b403c8055151901e611182591335010e40982390bee266c54781f10086102c59b80790692099a021c5f7151e204c2108a8c801f010c007809100fa106c5494091885a105440a406b88362672007c027012e003c120894c801f009c00780a30779003e23a800e8087009c04b84d9168a010c2918475077a003e00785888087009c04b8b450086088c017806b0e861fac4ba8a27143e0514064406b804e025c5a284c9015202fc379807d102201ac1a481a5012102fe01380a9085a009c04b82590b4a23c2054c2230f8e10b44cf4027805a009c54880a9134202fc24d82ce817f009c514802d1522132440c8763110e05cc20d874f01ea00ec54c840d129e06a454b40a9804e095c4a74097818e009c04b802d152210cc40c40978482031c04b80cf085601f405480be81c310cc06340cf818e10cc04bc02d0006266c005805b84b223b2027c05b012d00b6016847702fa03aa016c027005e00b407080e7110e1d8c40c8a99009e11940f680cf14a2132c08784210b7a00ec1d98a2904c605c41578b1705020a4c1508b6d1659039e070802d1646039c2d280e481cf038407387c7084231ec4ce40e781c2095c12c85a511490386001800b005a0384072c8f104b2267a070c003018e038421c87c681c3002c06384390121035e12c8cb6812309643cd408f8f36012612c87c6805b009c030802d0016000c583402d804e018440c81830ed21d8c443802f009e294426589b9170214744d081eb011d009e02480f902e2035c26380630036009c0168437151e2214513876108de0242016c0630059)) (q (ReplayFast.packedGroup 6 0x10840b880e9007500360048015001a11ec02984cb0026004404c83c7001e17d40a38007002e0062007c01100b6002402581ed0132003c24940178096002c001823d128a0154159801680330f1c0048013002a003423d8053014a003c0334015801600540dd8011004e002a00ac05309960044004804d0096016c03180f508420a94015803b02e200e2009c0130016053c04a4011803200bc00c8043003e00240088015001602646298c5902fa0274015857300820bfc20a81f9007606640a4803701910066004801916d2011200cc03b003200ac20a8008803300c400540158012132c04080eb003d003e01482f900c5002600580090a3a02640078025002a006410e809d0036007c04280330112010200dc00b000608540e6802b016600b200cc009001e002c001849b0032006c0bc818109e5006e004800f004a008400a80950016147424d80990102006c01e808500820454125804a8037002400780250036005400e80a9006a01aa00ec00b003a000a01ac0090016003c01280210102147404a849b013204541f080068043002c001801b002a036c019801d8562005a00dc00b0936008400580030936007200ac00b055e000a004c009002a02341268056802b2514028400f847a002a004c015011e0eac265800b013205240cc8009001e00940378051006a00ac1378869015617ec00d403580a2003c005817d18a500962ee800a801f002c0248079001e09ec004400f80fa002c00180150132023c1d5802b006a05cc08288690bba0acc0124009811e003400a80090056037c0b8800b01d221a4004c0150996026404783ab001600240278079001e07f4602808d02e22cba027c00b02fa01266298050801307a404c80150996023c1d581270312002c001804905620022007c00f0019002603c800900190126006809908ee2da40be803b017e02dc0ec400980760024007c1a900ad002e007800b01aa015a022c42d005500e623785fc801702f400580cf08420ac401d401b840e012402c82608023007c1d580428003096c000400f803601a401580810022014c05080dd0026030c026800f0516018a007c099029206640aa804b00a611d420d803b04b201541958305001e1034014805d01cd004605e89450022095c0274011803601a40408011017a030c04c8013017601cc07e81490332062c09f85cb001601a401581bd06020cac04d811f060a07e4091857900ea0a34032853b03a202c2008c0bb01b2006c022800d0022161c015401184ae0a2c1fd801b0756003c04b805f001600e41598011011603ca02fc25b010d011600d843d008a00ac02f817101be0374061405f995202f2022c4750189003e05a851b001e1832016c41b0075006e04c80cf01ba004c053802d0056020400d8045012201dc14581730836031c073404581ba011412b804c808b026406e80a7002600b404080cf005603b40aa81b104ae017c30c401b8126020c02280cb003500b606e80a7019e02640c1802d0106011400d80d7015a07ac0608145049e01b4577815315c900b606e80cf013203940c180a70172021c005809700020abc01640e58306029c26580ed0183004c0a3859b04ae327c0268145005102e610f80bc8133026405c85a9018103165b3817d018a082414a409981ca126c018809881cb03bc072806281df0364072c46708ba039401540ed84ae016a075c42116d200ea073c29b001903962c3800c81bb251405e40d984ae0242028c05104b6015a02fc05b00be018a01cc03b0056106c01c849b10d1031e206803a81630af4058400f8762003a05ac4f7001d02261d2821280030e94000406786960b4a009c0c70026036405a403f8142096402a402f805e096c025400d80ce003412b8088802f005c01f402b802e00aa069c01701a5036e00b82b48117005c04540d7802e09ca06ac01705d101ee00b807a8077005c01d40cf802e0832064c01702bd031e00b82c08187005c13640a7802e029a01ac0170069026600b8098800f005c0034013802e004a060c01702b102fe00b8480817b005c5ac40bb802e2dca05cc017112d02d600b8af48163005c1af40ab802e2a1a054c01711d1029600b89428143005c4914097802e268a049c0171425024600b897e811f005c520408d802e1dd2044c0171361021e00b88c2810b005c4104083802e21e203cc017113101de00b885880df005c554406b802e23e2033c01712c1018e00b893680b7005c4244057802e258a02ac017115d014e00b893c80a3005c486404f802e1cc2026c0170e49012e00b87bc8087005c3fb4041802e203a01ec0170f1900e600b87d0805f005c3d3401f802e200a00dc0170ead005600b8a66801b005c4b0800d14ca00e45bb400d802e00540068aa7005e006c3b9800312c2007c00782af02ee2a14029802a8073005c00a800d154e00bc4b0801f001e006c3b98003099601cc542836918a617ec62c8175091e0d1a006c017003600e44b083c7001900e600b8961002a096c092890a805f005c609801701560b3200fc0150936005c4b0801b09ee0054006851f076213f413e400d802e2aec0018015001a096c0be8c531215006e00b80150006251411e8b291066242c01f80c100ed005600b827900360054049401b802e00540158833083600ea00ac017002a08f44198003003600ec01f84211216) (q (ReplayFast.packedGroup 3 0x65c00080050006181c06883e90a0e05e40c080710801000e000800500c2000c09b8200800701fc00181950341000e00080a3019a0014030807f000e038c001816f09b600241c0820102a206541a58023008d002600086070a0e027a002c07f117a03840008005161222aa003c2ef0001000e001822a800b22f420d807e80070904000c00504ae00040018245007d0016001800101a60282001c0050003002c00182b100760034008800f000e00242428099084201ec157804100021774042400f801608f4597814b015e0f8429f838704d10036005800d0052147c1f0800b0012004402d804b00c6014c265804d054a) (ReplayFast.packedGroup 0 0x2090400082370002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20391 : (runProg 6 (evenMask 217) (s20391,get4 s20391 0) p20391).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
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
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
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
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h31 h52 h63 h64 h76 h84 h90 h93 h94 h99 h102 h103 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u104 := (R u103 (R u99 (R u71 Z2010 71) 99) 103)
  have u101 := (R u103 (R u99 (R u71 Z2016 71) 99) 103)
  have u111 := (R u103 (R u99 (R u71 Z2021 71) 99) 103)
  have u119 := (R u103 (R u99 (R u71 Z2022 71) 99) 103)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s20391 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5154 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1234 u72 72) u84 84),Z5702,(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,(R (R Z2607 u116 116) u122 122),Z3858⟩,⟨⟨(R u7 Z342 7),Z5286,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1712,Z5809,Z1712,Z1712⟩,(R u63 Z2836 63),(R Z4415 u93 93)⟩,⟨⟨Z621,Z5497,Z621,Z621⟩,⟨(R u57 Z2089 57),Z6172,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3195 126),Z4922⟩,⟨⟨(R u90 Z910 90),Z5610,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u76 Z2288 76),(R (R Z6680 u104 104) u111 111),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3521,(R Z5064 u84 84)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5176 u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u31 Z1352 31),(R Z5726 u102 102),(R u31 Z1352 31),(R u31 Z1352 31)⟩,(R u52 Z2673 52),Z3883⟩,⟨⟨(R Z462 u12 12),(R Z5421 u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1760 u102 102),Z5841,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u57 Z2935 57),(R Z4523 u102 102)⟩,⟨⟨Z676,(R Z5518 u93 93),Z676,Z676⟩,⟨Z2157,Z6252,Z2157,Z2157⟩,Z3317,(R Z4973 u93 93)⟩,⟨⟨(R u52 Z980 52),Z5630,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u62 Z2356 62),Z6920,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3618,(R Z5097 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5222 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5750 u102 102),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,Z2735,(R Z4167 u84 84)⟩,⟨⟨(R Z514 u12 12),Z5439,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1831,(R Z5942 u111 111),Z1831,Z1831⟩,(R u121 Z2962 121),Z4631⟩,⟨⟨Z758,(R Z5554 u93 93),Z758,Z758⟩,⟨(R u99 Z2217 99),Z6352,(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3382,(R Z5002 u102 102)⟩,⟨⟨Z1089,(R Z5661 u102 102),Z1089,Z1089⟩,⟨(R u63 Z2404 63),(R (R Z7359 u28 28) u111 111),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3716,(R (R Z5116 u84 84) u102 102)⟩⟩,⟨⟨⟨Z268,Z5255,Z268,Z268⟩,⟨(R u31 Z1608 31),Z5777,(R u31 Z1608 31),(R u31 Z1608 31)⟩,(R u62 Z2783 62),Z4319⟩,⟨⟨(R u76 Z583 76),Z5471,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1897 u39 39),Z6036,(R Z1897 u39 39),(R Z1897 u39 39)⟩,(R u121 Z3059 121),Z4715⟩,⟨⟨(R u65 Z840 65),(R Z5582 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2269,(R Z6492 u119 119),Z2269,Z2269⟩,Z3443,Z5033⟩,⟨⟨(R u31 (R u7 Z1137 7) 31),Z5680,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R Z2506 u104 104),(R (R Z7759 u28 28) u104 104),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3778,(R Z5134 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5159 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5709 u102 102),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R (R Z2612 u116 116) u122 122),Z3863⟩,⟨⟨(R u1 Z389 1),Z5292,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1726,Z5817,Z1726,Z1726⟩,Z2881,Z4439⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),Z5503,(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R u121 Z2115 121),Z6188,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3202 126),Z4931⟩,⟨⟨Z940,Z5615,Z940,Z940⟩,⟨Z2313,(R (R Z6708 u111 111) u119 119),Z2313,Z2313⟩,Z3531,(R Z5069 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5181 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1390 u95 95),(R Z5730 u102 102),(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R u52 Z2677 52),Z4071⟩,⟨⟨(R u76 Z470 76),(R Z5425 u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u103 (R u99 Z1792 99) 103),Z5850,(R u103 (R u99 Z1792 99) 103),(R u103 (R u99 Z1792 99) 103)⟩,(R u57 Z2940 57),(R Z4547 u102 102)⟩,⟨⟨Z680,(R Z5526 u93 93),Z680,Z680⟩,⟨Z2171,(R Z6276 u104 104),Z2171,Z2171⟩,Z3324,Z4983⟩,⟨⟨Z1032,Z5641,Z1032,Z1032⟩,⟨(R u62 Z2364 62),(R (R Z7024 u101 101) u111 111),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3663,(R (R Z5102 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5233 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u62 Z1504 62),Z5757,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R Z2743 u61 61),Z4195⟩,⟨⟨(R u76 Z529 76),Z5451,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u52 Z1835 52),Z5968,(R u52 Z1835 52),(R u52 Z1835 52)⟩,(R u62 (R u57 Z2970 57) 62),Z4655⟩,⟨⟨(R Z783 u12 12),(R Z5561 u93 93),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z2242,Z6404,Z2242,Z2242⟩,Z3388,(R Z5007 u102 102)⟩,⟨⟨Z1100,Z5666,Z1100,Z1100⟩,⟨Z2461,(R Z7449 u28 28),Z2461,Z2461⟩,Z3727,(R Z5120 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z5260 u102 102),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1653 u94 94) u95 95),Z5790,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,(R u62 Z2790 62),Z4351⟩,⟨⟨(R u76 Z588 76),Z5479,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1945,Z6056,Z1945,Z1945⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4907 u84 84) u93 93)⟩,⟨⟨(R u65 Z849 65),Z5592,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2273,(R Z6524 u111 111),Z2273,Z2273⟩,Z3451,Z5040⟩,⟨⟨Z1182,Z5685,Z1182,Z1182⟩,⟨(R u121 Z2535 121),(R (R Z7816 u111 111) u119 119),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3806,(R (R Z5139 u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5165 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u90 Z1322 90),(R Z5714 u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,(R u99 Z2659 99),Z3874⟩,⟨⟨(R u65 Z415 65),Z5303,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1740,Z5826,Z1740,Z1740⟩,(R u52 Z2890 52),Z4453⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R (R Z5510 u93 93) u102 102),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R u121 Z2123 121),(R Z6216 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u63 (R u31 Z3231 31) 63),(R Z4952 u93 93)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5620,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R Z2320 u61 61),(R (R Z6843 u28 28) u104 104),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3589,(R Z5089 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5187 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1421 90),(R Z5739 u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u52 Z2681 52),(R Z4123 u84 84)⟩,⟨⟨(R u76 Z479 76),Z5431,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5858,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,(R u121 Z2954 121),Z4575⟩,⟨⟨(R Z703 u94 94),(R (R Z5532 u93 93) u102 102),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z2185 u122 122),Z6300,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3352,Z4989⟩,⟨⟨Z1049,Z5648,Z1049,Z1049⟩,⟨(R u126 Z2377 126),(R (R Z7160 u101 101) u111 111),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3674,(R (R Z5106 u84 84) u93 93)⟩⟩,⟨⟨⟨Z164,Z5241,Z164,Z164⟩,⟨(R u62 Z1516 62),Z5766,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R (R Z2769 u101 101) u119 119),Z4215⟩,⟨⟨(R u76 Z574 76),(R Z5457 u102 102),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u99 Z1848 99),Z5984,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u57 Z3022 57),Z4679⟩,⟨⟨(R u76 Z803 76),(R Z5566 u93 93),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z2247,(R Z6432 u104 104),Z2247,Z2247⟩,Z3415,Z5015⟩,⟨⟨Z1105,Z5670,Z1105,Z1105⟩,⟨(R Z2477 u64 64),(R (R Z7596 u28 28) u119 119),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3738,(R Z5125 u84 84)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u39 39),(R Z5264 u102 102),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R Z1658 u94 94),Z5798,(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u126 Z2807 126),(R (R Z4379 u93 93) u102 102)⟩,⟨⟨(R u76 Z593 76),Z5485,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1949,(R Z6092 u111 111),Z1949,Z1949⟩,(R (R Z3121 u116 116) u122 122),(R Z4911 u84 84)⟩,⟨⟨Z864,(R Z5598 u102 102),Z864,Z864⟩,⟨Z2280,(R (R Z6560 u28 28) u111 111),Z2280,Z2280⟩,Z3458,Z5049⟩,⟨⟨Z1200,Z5691,Z1200,Z1200⟩,(R u121 Z2544 121),Z3824,(R (R Z5143 u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5170 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5720 u102 102),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,(R u52 Z2669 52),Z3878⟩,⟨⟨(R u65 Z430 65),Z5310,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1753,Z5835,Z1753,Z1753⟩,(R (R (R Z2927 u104 104) u116 116) u119 119),Z4475⟩,⟨⟨Z657,(R Z5514 u93 93),Z657,Z657⟩,⟨Z2131,Z6236,Z2131,Z2131⟩,(R u126 Z3303 126),Z4961⟩,⟨⟨Z971,Z5625,Z971,Z971⟩,⟨(R (R Z2347 u101 101) u111 111),(R (R Z6875 u104 104) u111 111),(R (R Z2347 u101 101) u111 111),(R (R Z2347 u101 101) u111 111)⟩,Z3613,(R Z5093 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5211 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1427,(R Z5744 u102 102),Z1427,Z1427⟩,(R u52 Z2685 52),(R Z4151 u84 84)⟩,⟨⟨(R u90 Z483 90),Z5435,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u99 Z1805 99),Z5866,(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R u121 Z2958 121),Z4607⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z5544 u93 93),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z2189,(R Z6332 u104 104),Z2189,Z2189⟩,Z3372,Z4995⟩,⟨⟨(R (R Z1074 u69 69) u93 93),(R Z5655 u102 102),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨(R u126 Z2390 126),(R Z7340 u111 111),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3707,(R (R Z5110 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5245,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5771,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,(R u62 Z2774 62),Z4235⟩,⟨⟨(R u76 Z579 76),(R Z5462 u102 102),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1879,(R Z6012 u104 104),Z1879,Z1879⟩,(R u121 Z3046 121),Z4699⟩,⟨⟨(R u1 Z817 1),(R Z5572 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2254,(R Z6456 u28 28),Z2254,Z2254⟩,Z3425,Z5023⟩,⟨⟨(R Z1124 u94 94),Z5675,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2502 u104 104) u111 111),(R (R Z7692 u28 28) u104 104),(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,Z3759,(R Z5130 u84 84)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5275,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u65 Z1694 65),Z5803,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2826,(R Z4403 u93 93)⟩,⟨⟨Z599,Z5492,Z599,Z599⟩,⟨Z2044,Z6124,Z2044,Z2044⟩,(R u62 Z3191 62),(R Z4916 u84 84)⟩,⟨⟨(R u90 Z899 90),(R Z5602 u102 102),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u76 Z2284 76),(R Z6660 u101 101),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3501,(R (R Z5059 u84 84) u93 93)⟩,⟨⟨Z1223,Z5696,Z1223,Z1223⟩,(R u121 Z2551 121),Z3830,(R Z5148 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5155 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1235,Z5703,Z1235,Z1235⟩,(R (R Z2608 u116 116) u122 122),Z3859⟩,⟨⟨(R u7 Z343 7),Z5287,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1713,Z5811,Z1713,Z1713⟩,(R Z2848 u39 39),(R Z4427 u102 102)⟩,⟨⟨Z623,Z5499,Z623,Z623⟩,⟨(R u57 Z2095 57),Z6176,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3197 126),(R Z4923 u93 93)⟩,⟨⟨(R Z913 u84 84),Z5611,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2289,(R (R Z6688 u104 104) u119 119),Z2289,Z2289⟩,Z3524,(R Z5065 u84 84)⟩⟩,⟨⟨⟨Z35,(R Z5178 u84 84),Z35,Z35⟩,⟨(R u31 Z1358 31),(R Z5727 u102 102),(R u31 Z1358 31),(R u31 Z1358 31)⟩,(R u52 Z2674 52),Z3885⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z5422 u93 93),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R Z1761 u102 102),Z5844,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u57 Z2936 57),(R Z4531 u102 102)⟩,⟨⟨Z677,(R Z5519 u93 93),Z677,Z677⟩,⟨Z2159,(R Z6256 u28 28),Z2159,Z2159⟩,Z3319,(R Z4976 u93 93)⟩,⟨⟨Z982,Z5636,Z982,Z982⟩,⟨(R u62 Z2358 62),(R Z6979 u111 111),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3619,(R Z5098 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5227 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u76 Z1439 76),Z5754,(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2738,(R Z4171 u84 84)⟩,⟨⟨(R Z515 u12 12),Z5441,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u52 Z1832 52),Z5956,(R u52 Z1832 52),(R u52 Z1832 52)⟩,(R u121 Z2963 121),Z4635⟩,⟨⟨Z773,(R Z5557 u93 93),Z773,Z773⟩,⟨(R u99 Z2223 99),Z6356,(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3384,(R Z5004 u102 102)⟩,⟨⟨Z1097,Z5663,Z1097,Z1097⟩,⟨(R u63 Z2407 63),(R (R Z7385 u101 101) u111 111),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3718,(R Z5117 u84 84)⟩⟩,⟨⟨⟨Z269,Z5256,Z269,Z269⟩,⟨(R u31 Z1614 31),Z5780,(R u31 Z1614 31),(R u31 Z1614 31)⟩,(R u62 Z2786 62),(R Z4327 u102 102)⟩,⟨⟨(R u76 Z585 76),Z5474,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1925,Z6040,Z1925,Z1925⟩,(R u121 Z3060 121),Z4723⟩,⟨⟨(R u65 Z843 65),(R Z5584 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2270,(R Z6496 u28 28),Z2270,Z2270⟩,Z3445,Z5034⟩,⟨⟨(R u31 (R u7 Z1143 7) 31),Z5681,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2507,(R (R Z7763 u28 28) u111 111),Z2507,Z2507⟩,Z3780,(R Z5135 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5160 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5710 u102 102),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2613,Z3866⟩,⟨⟨(R u1 Z392 1),Z5299,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1729,Z5821,Z1729,Z1729⟩,(R u52 Z2884 52),Z4443⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5504,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u121 Z2117 121),Z6192,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3207 126),Z4932⟩,⟨⟨Z942,Z5617,Z942,Z942⟩,⟨(R Z2316 u61 61),(R Z6808 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3533,(R Z5070 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5183 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1391,(R Z5732 u102 102),Z1391,Z1391⟩,(R u52 Z2678 52),Z4103⟩,⟨⟨(R u90 Z472 90),(R Z5426 u93 93),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u99 Z1793 99),Z5854,(R u99 Z1793 99),(R u99 Z1793 99)⟩,(R u57 Z2945 57),Z4559⟩,⟨⟨Z683,(R Z5527 u93 93),Z683,Z683⟩,⟨Z2173,(R Z6284 u111 111),Z2173,Z2173⟩,Z3326,Z4985⟩,⟨⟨Z1044,Z5644,Z1044,Z1044⟩,⟨(R u62 Z2365 62),(R (R Z7028 u104 104) u111 111),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3668,(R (R Z5103 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5236 u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u62 Z1509 62),Z5758,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R Z2744 u61 61),(R Z4199 u93 93)⟩,⟨⟨Z535,Z5452,Z535,Z535⟩,⟨Z1836,Z5972,Z1836,Z1836⟩,(R u62 (R u57 Z2971 57) 62),Z4663⟩,⟨⟨(R u76 Z796 76),(R Z5562 u93 93),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z2243,Z6408,Z2243,Z2243⟩,Z3390,(R Z5009 u102 102)⟩,⟨⟨Z1101,Z5667,Z1101,Z1101⟩,⟨Z2463,(R Z7578 u28 28),Z2463,Z2463⟩,Z3733,(R Z5121 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z5261 u102 102),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1654 u94 94) u95 95),Z5794,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,(R u62 Z2792 62),Z4359⟩,⟨⟨(R u76 Z589 76),Z5481,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1946,Z6057,Z1946,Z1946⟩,(R (R Z3118 u116 116) u122 122),(R Z4908 u84 84)⟩,⟨⟨(R u65 Z854 65),Z5593,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2276,(R Z6532 u119 119),Z2276,Z2276⟩,Z3454,Z5044⟩,⟨⟨Z1193,Z5688,Z1193,Z1193⟩,⟨(R u121 Z2538 121),(R (R Z7833 u101 101) u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3808,(R (R Z5140 u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5166 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z1328 90),(R Z5715 u102 102),(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R (R Z2661 u116 116) u119 119),Z3875⟩,⟨⟨(R u65 Z418 65),Z5305,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1741,Z5829,Z1741,Z1741⟩,(R Z2902 u64 64),Z4455⟩,⟨⟨Z652,(R Z5511 u93 93),Z652,Z652⟩,⟨(R u121 Z2125 121),Z6220,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4953⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5621,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R Z2321 u61 61),(R Z6858 u104 104),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3591,(R Z5090 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5188 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5740 u102 102),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,(R u52 Z2682 52),(R Z4131 u84 84)⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z5432 u102 102),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u99 Z1799 99),Z5860,(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u121 Z2955 121),Z4579⟩,⟨⟨(R Z704 u94 94),(R (R Z5534 u93 93) u102 102),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z2186 u122 122),Z6304,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3353,(R Z4991 u102 102)⟩,⟨⟨Z1056,Z5650,Z1056,Z1056⟩,⟨(R u126 Z2380 126),(R (R Z7164 u104 104) u111 111),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3675,(R (R Z5107 u84 84) u93 93)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z5242,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u62 Z1520 62),Z5768,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R Z2770 u101 101),Z4223⟩,⟨⟨(R u76 Z576 76),(R Z5458 u102 102),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u99 Z1853 99),Z5988,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u63 (R u57 Z3029 57) 63),Z4683⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z5567 u93 93),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z2248,(R Z6440 u111 111),Z2248,Z2248⟩,Z3417,Z5016⟩,⟨⟨Z1108,Z5672,Z1108,Z1108⟩,⟨(R Z2478 u64 64),(R (R Z7647 u28 28) u104 104),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3739,(R (R Z5127 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5265 u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1659,Z5799,Z1659,Z1659⟩,(R u126 Z2809 126),(R Z4383 u93 93)⟩,⟨⟨(R u76 Z595 76),Z5486,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1950,(R Z6100 u119 119),Z1950,Z1950⟩,(R (R Z3123 u116 116) u122 122),(R Z4913 u84 84)⟩,⟨⟨Z877,(R Z5599 u102 102),Z877,Z877⟩,⟨(R u76 Z2281 76),(R (R Z6568 u28 28) u119 119),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3469,Z5052⟩,⟨⟨Z1203,Z5693,Z1203,Z1203⟩,(R u121 Z2547 121),Z3825,(R (R Z5144 u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5172 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5722 u102 102),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,(R u52 Z2670 52),Z3879⟩,⟨⟨Z436,(R Z5418 u93 93),Z436,Z436⟩,⟨Z1754,Z5838,Z1754,Z1754⟩,(R (R Z2928 u104 104) u119 119),Z4491⟩,⟨⟨Z663,(R Z5515 u93 93),Z663,Z663⟩,⟨Z2136,Z6240,Z2136,Z2136⟩,(R u126 Z3304 126),(R Z4966 u93 93)⟩,⟨⟨Z973,Z5626,Z973,Z973⟩,⟨Z2348,(R Z6878 u111 111),Z2348,Z2348⟩,Z3615,(R Z5094 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5214,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u76 Z1430 76),(R Z5745 u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u52 Z2686 52),(R Z4155 u84 84)⟩,⟨⟨(R u90 Z485 90),Z5436,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5869,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,(R u121 Z2959 121),Z4611⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z5548 u93 93),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z2196,Z6336,Z2196,Z2196⟩,Z3375,Z4997⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u93 93),(R Z5656 u102 102),(R (R (R Z1075 u69 69) u87 87) u93 93),(R (R (R Z1075 u69 69) u87 87) u93 93)⟩,⟨(R u126 Z2393 126),(R Z7343 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3708,(R (R Z5112 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5247 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z5772,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,(R u62 Z2777 62),Z4239⟩,⟨⟨(R u76 Z580 76),Z5464,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1888,Z6016,Z1888,Z1888⟩,(R u121 Z3047 121),Z4703⟩,⟨⟨(R u1 Z823 1),(R Z5574 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2256,(R Z6472 u101 101),Z2256,Z2256⟩,Z3427,Z5029⟩,⟨⟨(R Z1127 u94 94),Z5676,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2503 u111 111),(R Z7693 u28 28),(R Z2503 u111 111),(R Z2503 u111 111)⟩,Z3760,(R Z5131 u84 84)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5279,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1695 65),Z5804,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u63 Z2827 63),(R Z4405 u93 93)⟩,⟨⟨Z606,Z5494,Z606,Z606⟩,⟨Z2047,Z6128,Z2047,Z2047⟩,(R u62 Z3192 62),(R Z4917 u84 84)⟩,⟨⟨(R u90 Z907 90),(R Z5603 u102 102),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z2285,(R (R Z6664 u101 101) u111 111),Z2285,Z2285⟩,Z3503,(R Z5060 u84 84)⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u87 87),Z5698,(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,Z2560,Z3833,(R Z5150 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5157 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u57 Z1248 57),Z5705,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2610 u116 116) u122 122),Z3860⟩,⟨⟨(R u7 Z344 7),Z5289,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1723,Z5812,Z1723,Z1723⟩,Z2878,Z4431⟩,⟨⟨Z625,Z5500,Z625,Z625⟩,⟨(R u57 Z2099 57),Z6180,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 Z3198 126),Z4924⟩,⟨⟨Z926,Z5612,Z926,Z926⟩,⟨Z2304,(R Z6692 u111 111),Z2304,Z2304⟩,Z3527,(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5179 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1388 u95 95),(R Z5728 u102 102),(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u52 Z2675 52),(R Z4051 u84 84)⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R Z5423 u93 93),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R Z1763 u102 102),Z5847,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u57 Z2937 57),(R Z4535 u102 102)⟩,⟨⟨Z678,(R Z5523 u93 93),Z678,Z678⟩,⟨Z2161,Z6264,Z2161,Z2161⟩,Z3321,(R Z4977 u93 93)⟩,⟨⟨(R u52 Z989 52),Z5638,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u62 Z2360 62),(R (R Z6995 u28 28) u101 101),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3620,(R Z5099 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5229 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u31 Z1461 31),Z5755,(R u31 Z1461 31),(R u31 Z1461 31)⟩,(R Z2740 u61 61),(R Z4175 u84 84)⟩,⟨⟨Z519,Z5448,Z519,Z519⟩,⟨Z1833,Z5960,Z1833,Z1833⟩,(R (R u121 Z2964 121) u122 122),Z4639⟩,⟨⟨Z774,(R Z5559 u93 93),Z774,Z774⟩,⟨(R u99 Z2224 99),(R Z6392 u111 111),(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3385,(R Z5005 u102 102)⟩,⟨⟨Z1098,Z5664,Z1098,Z1098⟩,⟨(R u63 Z2413 63),(R (R Z7389 u104 104) u111 111),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3719,(R Z5118 u84 84)⟩⟩,⟨⟨⟨Z270,(R Z5258 u102 102),Z270,Z270⟩,⟨(R (R Z1632 u28 28) u64 64),Z5784,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R u62 Z2787 62),Z4343⟩,⟨⟨(R u76 Z586 76),Z5475,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1928,Z6041,Z1928,Z1928⟩,(R Z3069 u127 127),(R Z4904 u84 84)⟩,⟨⟨(R u65 Z845 65),(R Z5587 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2271,(R Z6512 u101 101),Z2271,Z2271⟩,Z3446,Z5036⟩,⟨⟨(R u31 (R u7 Z1146 7) 31),Z5683,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u57 Z2512 57),(R (R Z7765 u28 28) u119 119),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3801,(R Z5136 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5162 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 Z1276 121),(R Z5711 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2626,Z3868⟩,⟨⟨(R u1 Z398 1),Z5300,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1732,Z5823,Z1732,Z1732⟩,(R u52 Z2885 52),Z4447⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),Z5506,(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R u121 Z2119 121),(R Z6196 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126),Z4934⟩,⟨⟨Z943,Z5618,Z943,Z943⟩,⟨(R Z2318 u61 61),(R Z6829 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3534,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5184 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1392 u95 95),(R Z5735 u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R u52 Z2679 52),Z4111⟩,⟨⟨(R u90 Z476 90),(R Z5427 u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u99 Z1794 99),Z5855,(R u99 Z1794 99),(R u99 Z1794 99)⟩,(R u57 Z2947 57),Z4567⟩,⟨⟨(R Z699 u94 94),(R Z5529 u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z2180,(R Z6292 u119 119),Z2180,Z2180⟩,Z3335,Z4986⟩,⟨⟨Z1046,Z5645,Z1046,Z1046⟩,⟨(R u62 Z2367 62),(R Z7115 u111 111),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3671,(R (R (R Z5104 u84 84) u93 93) u102 102)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5238,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u62 Z1510 62),Z5759,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R Z2745 u61 61),Z4203⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5454 u102 102),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u52 Z1837 52),Z5976,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u63 (R u57 Z3019 57) 63),Z4667⟩,⟨⟨(R u76 Z797 76),(R Z5563 u93 93),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z2244,(R Z6412 u28 28),Z2244,Z2244⟩,Z3412,(R Z5010 u102 102)⟩,⟨⟨Z1102,Z5668,Z1102,Z1102⟩,⟨Z2472,(R (R Z7592 u28 28) u104 104),Z2472,Z2472⟩,Z3735,(R Z5122 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z5262 u102 102),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1655 u94 94) u95 95),Z5796,(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,(R u126 Z2800 126),Z4363⟩,⟨⟨(R u76 Z590 76),Z5482,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1947,Z6060,Z1947,Z1947⟩,(R (R Z3119 u116 116) u122 122),(R Z4909 u84 84)⟩,⟨⟨(R u65 Z856 65),Z5595,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u76 Z2278 76),(R (R Z6548 u28 28) u101 101),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3455,Z5045⟩,⟨⟨Z1195,Z5689,Z1195,Z1195⟩,⟨(R u121 Z2541 121),(R (R (R Z7834 u101 101) u104 104) u111 111),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3809,(R (R Z5141 u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5167 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5718 u102 102),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,(R u52 Z2667 52),Z3876⟩,⟨⟨(R u65 Z422 65),Z5307,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1746,Z5832,Z1746,Z1746⟩,(R (R (R Z2925 u104 104) u116 116) u119 119),Z4459⟩,⟨⟨Z653,(R Z5512 u93 93),Z653,Z653⟩,⟨(R u121 Z2126 121),(R Z6224 u111 111),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3301 126),Z4958⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5622,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R Z2342 u101 101) u111 111),Z6859,(R (R Z2342 u101 101) u111 111),(R (R Z2342 u101 101) u111 111)⟩,Z3595,(R (R Z5091 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5190 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1424 90),(R Z5741 u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u52 Z2683 52),(R Z4139 u84 84)⟩,⟨⟨(R u76 Z481 76),Z5433,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u103 (R u99 Z1802 99) 103),Z5863,(R u103 (R u99 Z1802 99) 103),(R u103 (R u99 Z1802 99) 103)⟩,(R u121 Z2956 121),Z4583⟩,⟨⟨(R u7 Z707 7),(R (R Z5535 u93 93) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z2187 u122 122),Z6308,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3355,Z4992⟩,⟨⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R Z5653 u102 102),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R u126 Z2384 126),(R (R Z7252 u28 28) u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3677,(R (R Z5108 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5243,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u31 Z1554 31),Z5769,(R u31 Z1554 31),(R u31 Z1554 31)⟩,(R (R Z2771 u101 101) u119 119),Z4227⟩,⟨⟨(R u76 Z577 76),(R Z5459 u102 102),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5992 u28 28),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R u63 (R u57 Z3030 57) 63),Z4687⟩,⟨⟨Z811,(R Z5569 u93 93),Z811,Z811⟩,⟨Z2250,(R Z6448 u119 119),Z2250,Z2250⟩,Z3422,Z5018⟩,⟨⟨Z1114,Z5673,Z1114,Z1114⟩,⟨(R Z2480 u64 64),(R (R Z7679 u104 104) u111 111),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3741,(R Z5128 u84 84)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z5266 u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u1 Z1678 1),Z5800,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u126 Z2813 126),(R Z4391 u93 93)⟩,⟨⟨(R u76 Z596 76),Z5489,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z2041,Z6108,Z2041,Z2041⟩,(R u126 (R u121 Z3155 121) 126),(R Z4914 u84 84)⟩,⟨⟨(R u90 Z895 90),(R Z5600 u102 102),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z2282,(R Z6628 u119 119),Z2282,Z2282⟩,Z3470,Z5054⟩,⟨⟨Z1205,Z5694,Z1205,Z1205⟩,(R u121 Z2548 121),Z3827,(R (R Z5145 u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5173 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5723 u102 102),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,(R u52 Z2671 52),Z3881⟩,⟨⟨Z440,(R Z5419 u93 93),Z440,Z440⟩,⟨Z1758,Z5839,Z1758,Z1758⟩,(R (R (R Z2929 u104 104) u116 116) u119 119),Z4495⟩,⟨⟨Z664,(R Z5516 u93 93),Z664,Z664⟩,⟨Z2145,Z6244,Z2145,Z2145⟩,(R u126 Z3305 126),(R Z4970 u93 93)⟩,⟨⟨Z976,Z5627,Z976,Z976⟩,⟨(R u62 Z2351 62),(R Z6880 u119 119),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3616,(R Z5095 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5216,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5747 u102 102),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,Z2719,(R Z4159 u84 84)⟩,⟨⟨(R u90 Z486 90),Z5437,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1818,Z5878,Z1818,Z1818⟩,(R u121 Z2960 121),Z4615⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z5549 u93 93),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R Z2210 u35 35),(R Z6340 u111 111),(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3376,Z4999⟩,⟨⟨Z1076,(R Z5658 u102 102),Z1076,Z1076⟩,⟨(R Z2396 u102 102),(R (R Z7356 u28 28) u101 101),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3710,(R (R Z5113 u84 84) u93 93)⟩⟩,⟨⟨⟨Z247,Z5253,Z247,Z247⟩,⟨(R u63 (R u31 Z1569 31) 63),Z5774,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,(R u62 Z2780 62),Z4247⟩,⟨⟨(R u76 Z581 76),Z5466,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1893 u39 39),(R Z6020 u111 111),(R Z1893 u39 39),(R Z1893 u39 39)⟩,(R u121 Z3048 121),Z4711⟩,⟨⟨(R u1 Z828 1),(R Z5575 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z2259,(R Z6476 u104 104),Z2259,Z2259⟩,Z3428,Z5030⟩,⟨⟨(R Z1128 u94 94),Z5677,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2504 u104 104) u111 111),(R (R Z7743 u28 28) u104 104),(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,Z3762,(R Z5132 u84 84)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5280,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5805,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R u63 Z2830 63),(R Z4407 u93 93)⟩,⟨⟨Z609,Z5495,Z609,Z609⟩,⟨Z2083,(R Z6148 u101 101),Z2083,Z2083⟩,(R u62 Z3193 62),(R Z4918 u84 84)⟩,⟨⟨(R u90 Z908 90),(R Z5604 u102 102),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u76 Z2286 76),(R (R Z6672 u101 101) u119 119),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3505,(R Z5061 u84 84)⟩,⟨⟨(R (R (R Z1231 u72 72) u84 84) u87 87),Z5699,(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,(R u52 Z2572 52),Z3835,(R Z5151 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5158 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5708 u102 102),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R Z2611 u122 122),Z3861⟩,⟨⟨Z387,Z5290,Z387,Z387⟩,⟨Z1724,Z5814,Z1724,Z1724⟩,(R u52 Z2879 52),Z4435⟩,⟨⟨Z632,Z5501,Z632,Z632⟩,⟨(R u121 Z2112 121),Z6184,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 Z3201 126),Z4929⟩,⟨⟨Z938,Z5614,Z938,Z938⟩,⟨Z2310,(R (R Z6705 u111 111) u119 119),Z2310,Z2310⟩,Z3528,(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5180 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1389 u95 95),(R Z5729 u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u52 Z2676 52),(R Z4067 u93 93)⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z5424 u93 93),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R Z1764 u102 102),Z5848,(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u57 Z2939 57),(R Z4539 u102 102)⟩,⟨⟨Z679,(R Z5525 u93 93),Z679,Z679⟩,⟨Z2162,(R Z6272 u101 101),Z2162,Z2162⟩,Z3322,Z4982⟩,⟨⟨Z1023,Z5640,Z1023,Z1023⟩,⟨(R u62 Z2362 62),(R (R Z6996 u28 28) u104 104),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3637,(R Z5100 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5232 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1472 u61 61),Z5756,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R Z2741 u61 61),(R Z4183 u84 84)⟩,⟨⟨(R u76 Z522 76),Z5449,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u52 Z1834 52),Z5964,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u62 (R u57 Z2966 57) 62),Z4643⟩,⟨⟨(R Z779 u12 12),(R Z5560 u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z2238 u111 111),(R Z6400 u119 119),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3386,(R Z5006 u102 102)⟩,⟨⟨Z1099,Z5665,Z1099,Z1099⟩,⟨Z2454,(R (R Z7448 u28 28) u104 104),Z2454,Z2454⟩,Z3722,(R Z5119 u84 84)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5259 u102 102),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1649,Z5786,Z1649,Z1649⟩,(R u62 Z2789 62),Z4347⟩,⟨⟨(R u76 Z587 76),Z5478,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1936,Z6052,Z1936,Z1936⟩,Z3071,(R Z4906 u84 84)⟩,⟨⟨(R u65 Z847 65),Z5589,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u76 Z2272 76),(R Z6516 u104 104),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3447,Z5039⟩,⟨⟨(R u31 (R u7 Z1149 7) 31),Z5684,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u57 Z2518 57),(R Z7808 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3803,(R (R Z5138 u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5163 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 Z1277 121),(R Z5712 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2631,Z3873⟩,⟨⟨(R u1 Z401 1),Z5301,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1736,Z5825,Z1736,Z1736⟩,Z2888,Z4451⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5509 u93 93),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u121 Z2121 121),(R Z6212 u101 101),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u63 (R u31 Z3229 31) 63),Z4935⟩,⟨⟨Z958,Z5619,Z958,Z958⟩,⟨(R Z2319 u61 61),(R Z6840 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3545,(R (R Z5088 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5185 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1393 u95 95),(R Z5736 u102 102),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u52 Z2680 52),Z4115⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z5429 u93 93),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5857,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,(R (R u57 Z2948 57) u61 61),Z4571⟩,⟨⟨(R Z701 u94 94),(R Z5530 u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z2183 u122 122),Z6296,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3351,Z4988⟩,⟨⟨Z1047,Z5647,Z1047,Z1047⟩,⟨(R u62 Z2368 62),(R (R Z7132 u28 28) u104 104),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3672,(R (R Z5105 u84 84) u93 93)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5239,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u62 Z1515 62),Z5761,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R (R Z2766 u101 101) u119 119),(R Z4211 u102 102)⟩,⟨⟨(R u76 Z573 76),(R Z5456 u102 102),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u52 Z1838 52),Z5980,(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R u57 Z3021 57),Z4675⟩,⟨⟨Z800,(R Z5564 u93 93),Z800,Z800⟩,⟨Z2245,(R Z6428 u101 101),Z2245,Z2245⟩,Z3413,Z5014⟩,⟨⟨Z1103,Z5669,Z1103,Z1103⟩,⟨(R Z2475 u64 64),(R (R Z7594 u28 28) u111 111),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3737,(R Z5124 u84 84)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z5263 u102 102),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R (R Z1656 u94 94) u95 95),Z5797,(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,(R u126 Z2803 126),(R Z4371 u93 93)⟩,⟨⟨(R u76 Z592 76),Z5483,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1948,(R Z6061 u28 28),Z1948,Z1948⟩,(R Z3120 u122 122),(R (R Z4910 u84 84) u102 102)⟩,⟨⟨Z859,Z5596,Z859,Z859⟩,⟨Z2279,(R (R Z6552 u28 28) u104 104),Z2279,Z2279⟩,Z3456,Z5048⟩,⟨⟨Z1197,Z5690,Z1197,Z1197⟩,⟨(R u121 Z2542 121),(R (R (R Z7847 u104 104) u111 111) u119 119),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3823,(R (R Z5142 u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5169 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5719 u102 102),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,(R u52 Z2668 52),Z3877⟩,⟨⟨(R u65 Z424 65),Z5308,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1752,Z5833,Z1752,Z1752⟩,(R (R Z2926 u116 116) u119 119),Z4463⟩,⟨⟨Z654,(R Z5513 u93 93),Z654,Z654⟩,⟨(R u121 Z2128 121),(R Z6232 u119 119),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3302 126),Z4960⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5623,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R Z2346 u101 101),(R Z6874 u104 104),(R Z2346 u101 101),(R Z2346 u101 101)⟩,Z3596,(R Z5092 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5209,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u76 Z1426 76),(R Z5743 u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u52 Z2684 52),(R (R Z4147 u84 84) u102 102)⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z5434,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u103 (R u99 Z1803 99) 103),Z5864,(R u103 (R u99 Z1803 99) 103),(R u103 (R u99 Z1803 99) 103)⟩,(R u121 Z2957 121),Z4603⟩,⟨⟨(R u7 Z710 7),(R (R Z5540 u93 93) u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z2188 u122 122),(R Z6328 u101 101),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3357,Z4994⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u93 93),(R Z5654 u102 102),(R (R (R Z1073 u69 69) u87 87) u93 93),(R (R (R Z1073 u69 69) u87 87) u93 93)⟩,⟨(R u126 Z2386 126),(R (R Z7284 u104 104) u111 111),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3679,(R (R Z5109 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5244,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z5770,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,Z2772,Z4231⟩,⟨⟨(R u76 Z578 76),(R Z5461 u102 102),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1876,(R Z6008 u101 101),Z1876,Z1876⟩,(R u57 Z3032 57),Z4695⟩,⟨⟨(R u1 Z814 1),(R Z5570 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2253,Z6452,Z2253,Z2253⟩,Z3424,Z5019⟩,⟨⟨Z1115,Z5674,Z1115,Z1115⟩,⟨(R (R Z2501 u104 104) u111 111),(R (R Z7686 u111 111) u119 119),(R (R Z2501 u104 104) u111 111),(R (R Z2501 u104 104) u111 111)⟩,Z3756,(R Z5129 u84 84)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5271,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5802,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R u126 Z2816 126),(R Z4399 u93 93)⟩,⟨⟨(R u76 Z598 76),Z5491,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z2042,Z6120,Z2042,Z2042⟩,(R u126 (R u121 Z3156 121) 126),(R Z4915 u84 84)⟩,⟨⟨Z897,(R Z5601 u102 102),Z897,Z897⟩,⟨(R u76 Z2283 76),(R (R Z6656 u101 101) u104 104),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3471,(R Z5058 u84 84)⟩,⟨⟨Z1207,Z5695,Z1207,Z1207⟩,(R u121 Z2550 121),Z3829,(R (R Z5146 u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5175 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1341,(R Z5725 u102 102),Z1341,Z1341⟩,(R u52 Z2672 52),Z3882⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z5420 u93 93) u102 102),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1759 u102 102),Z5840,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R (R Z2930 u104 104) u116 116),Z4497⟩,⟨⟨Z675,(R Z5517 u93 93),Z675,Z675⟩,⟨Z2151,Z6248,Z2151,Z2151⟩,(R u126 Z3306 126),(R Z4971 u93 93)⟩,⟨⟨(R u52 Z977 52),Z5629,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u62 Z2354 62),(R (R Z6882 u111 111) u119 119),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3617,(R Z5096 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5217,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z1433 90),(R Z5748 u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,Z2731,(R Z4163 u84 84)⟩,⟨⟨Z493,Z5438,Z493,Z493⟩,⟨(R u52 Z1830 52),Z5898,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u121 Z2961 121),Z4627⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z5552 u93 93),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z2212,(R Z6348 u119 119),Z2212,Z2212⟩,Z3378,Z5000⟩,⟨⟨Z1079,(R Z5659 u102 102),Z1079,Z1079⟩,⟨Z2402,(R (R Z7357 u28 28) u104 104),Z2402,Z2402⟩,Z3713,(R Z5115 u84 84)⟩⟩,⟨⟨⟨Z267,Z5254,Z267,Z267⟩,⟨Z1606,Z5776,Z1606,Z1606⟩,(R u62 Z2781 62),(R Z4315 u93 93)⟩,⟨⟨(R u76 Z582 76),Z5470,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1894 u39 39),(R Z6028 u119 119),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u121 Z3058 121),Z4713⟩,⟨⟨(R u1 Z830 1),(R Z5579 u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z2267 u12 12),(R Z6484 u111 111),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3441,Z5031⟩,⟨⟨(R u7 Z1132 7),Z5678,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2505 u104 104) u111 111),(R Z7744 u28 28),(R (R Z2505 u104 104) u111 111),(R (R Z2505 u104 104) u111 111)⟩,Z3763,(R Z5133 u84 84)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5282,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5808,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R u63 Z2834 63),(R Z4411 u93 93)⟩,⟨⟨Z620,Z5496,Z620,Z620⟩,⟨(R u57 Z2086 57),(R Z6168 u119 119),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z4919 u84 84)⟩,⟨⟨Z909,(R Z5606 u102 102),Z909,Z909⟩,⟨(R u76 Z2287 76),(R (R Z6677 u104 104) u111 111),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3519,(R (R Z5062 u84 84) u102 102)⟩,⟨⟨(R (R (R Z1233 u72 72) u84 84) u87 87),Z5700,(R (R (R Z1233 u72 72) u84 84) u87 87),(R (R (R Z1233 u72 72) u84 84) u87 87)⟩,Z2585,Z3854,(R Z5152 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20391 ok20391)
